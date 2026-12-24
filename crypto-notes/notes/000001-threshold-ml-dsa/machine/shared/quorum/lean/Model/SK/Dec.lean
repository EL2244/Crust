import Model.SK.Fair
namespace E2E.SK.F
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
variable {K : Kem1} {α β : Type} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K} {P : RProc K}

theorem FB.and {cd : Codec} {m : Prop} {md : Bool} {p : BH K → α → Prop} {q : α → Prop} {T : BP K α} {h e c g}
    (H : FB cd U m md p T h e c g) (A : All q T) : FB cd U m md (fun h' x => p h' x ∧ q x) T h e c g := by
  induction T generalizing h e c g with
  | ret x => exact ⟨H, A⟩
  | ask x k ih => exact ⟨H.1, H.2.1, fun a ha => ih a (H.2.2 a ha) (A a)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb) (A b)
theorem All.mono {Q A : Type} {p p' : α → Prop} (h : ∀ x, p x → p' x) {T : Prog Q A α} (hT : All p T) : All p' T := by
  induction T with
  | ret x => exact h x hT
  | ask q k ih => exact fun a => ih a (hT a)
  | coin d k ih => exact fun b => ih b (hT b)
theorem All.bind' {Q A : Type} {p' : β → Prop} (T : Prog Q A α) {f : α → Prog Q A β} (hf : ∀ x, All p' (f x)) : All p' (T.bind f) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact ih
  | coin d k ih => exact ih
theorem all_ite {Q A : Type} {p : α → Prop} {c : Prop} [Decidable c] {a b : Prog Q A α} (ha : c → All p a) (hb : ¬ c → All p b) :
    All p (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

def wgt (P : RProc K) : Nat := if P.dead ∨ P.rid.isSome ∨ P.cts = [] then 0 else 1
def pot (s : RWorld K) : Nat := s.okRun.length + (s.procs.map wgt).sum
theorem wgt_le (P : RProc K) : wgt P ≤ 1 := by unfold wgt; split <;> omega
theorem sum_set (l : List (RProc K)) (n : Nat) {P' : RProc K} (h : wgt P' = 0) :
    ((l.set n P').map wgt).sum + ((l[n]?).map wgt).getD 0 = (l.map wgt).sum := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => cases n with
    | zero => simp [h]; omega
    | succ n => have := ih n; simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem?_cons_succ]; omega
def Spent (s : RWorld K) (n : Nat) (t : RWorld K) : Prop :=
  t.okRun = s.okRun ∧ (t.procs = s.procs ∨ ∃ P', (P'.dead ∨ P'.rid.isSome) ∧ t.procs = s.procs.set n P')
theorem zero_of {P' : RProc K} (h : P'.dead ∨ P'.rid.isSome) : wgt P' = 0 := if_pos (h.imp_right .inl)
theorem Spent.le {n t} (h : Spent s n t) : pot t ≤ pot s := by
  obtain ⟨a, b | ⟨P', b, c⟩⟩ := h <;> unfold pot
  · rw [a, b]; exact Nat.le_refl _
  · have := sum_set s.procs n (zero_of b); rw [a, c]; omega
abbrev Sp (s : RWorld K) (n : Nat) (T : RP K) : Prop := All (fun r => Spent s n r.2) T
macro "spent " h:term:max : term => `(by refine ⟨rfl, .inr ⟨_, ?_, rfl⟩⟩; exact $h)
macro "used " h:term:max : term => `(by refine ⟨rfl, _, ?_, rfl⟩; exact $h)

section
variable {n : Nat} (r : P.rid.isSome)
theorem sp_refuse {j} : Sp s n (rrefuse s n P j) := spent (.inl rfl)
include r
theorem sp_emit {t : RWorld K} (e1 : t.okRun = s.okRun) (e2 : t.procs = s.procs) {rid x hs} : Sp s n (emit U t n P rid x hs) :=
  All.bind' _ fun _ => All.bind' _ fun _ => by
    show Spent s n _
    unfold Spent
    rw [← e1, ← e2]
    refine ⟨rfl, .inr ⟨_, ?_, rfl⟩⟩
    exact .inr r
macro "spem " h:term:max : term => `(by refine sp_emit ?_ ?_ ?_ <;> first | exact $h | rfl)
omit r in
theorem sp_receive {x sum rc k} (hk : ∀ c th, Sp s n (k c th)) : Sp s n (receive U s n P x sum rc k) :=
  All.bind' _ fun _ => All.bind' _ fun _ => all_ite (fun _ => sp_refuse) fun _ => All.bind' _ fun _ => hk _ _
omit r in
theorem sp_onOk {v k} (hk : ∀ v, Sp s n (k v)) : Sp s n (ronOk s n P v k) := by
  cases v with
  | drop => exact spent (.inl rfl)
  | complain j => exact spent (.inl rfl)
  | ok y => exact hk y
omit r in
theorem sp_echo {th nm sent len x k} (hk : ∀ v, Sp s n (k v)) : Sp s n (echoIn U s n P th nm sent len x k) :=
  All.bind' _ fun _ => all_ite (fun _ => sp_refuse) fun _ => sp_onOk hk
omit r in
theorem sp_spread {th nm sent x k} (hk : ∀ v, Sp s n (k v)) : Sp s n (spreadIn U s n P th nm sent x k) :=
  All.bind' _ fun _ => all_ite (fun _ => sp_refuse) fun _ => sp_onOk hk
omit r in
theorem sp_fin {rid} : Sp s n (rfin U s n P rid) :=
  all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => All.bind' _ fun _ => All.bind' _ fun _ => spent (.inl rfl)
omit r in
theorem sp_handed {tags} : Sp s n (rhanded U s n P tags) := all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => All.bind' _ fun _ => sp_refuse
theorem sp_write {rid k d} : Sp s n (rwrite U s n P rid k d) := All.bind' _ fun _ => spem r
attribute [local irreducible] form in
theorem sp_passed {rid cs first} : Sp s n (rpassed U cap E s n P rid cs first) := by
  unfold rpassed
  split
  · exact all_ite (fun _ => All.fail _) fun _ => spem r
  · exact all_ite (fun _ => All.fail _) fun _ => All.bind' _ fun _ => spem r
  · split
    · exact sp_write r
    · exact All.fail _
omit r in
theorem sp_last {x sum rc} : Sp s n (rlast U s n P x sum rc) := by
  refine sp_receive fun _ _ => sp_echo fun _ => ?_
  split
  · exact spent (.inl rfl)
  · exact All.fail _
attribute [local irreducible] form valV readLong in
theorem sp_keygen {rid cs x sum rc} : Sp s n (rkeygen U E s n P rid cs x sum rc) := by
  unfold rkeygen
  refine all_ite (fun _ => sp_last) fun _ => sp_receive fun c th => all_ite (fun _ => all_ite (fun _ => sp_refuse) fun _ => ?_) fun _ =>
    all_ite (fun _ => ?_) fun _ => all_ite (fun _ => ?_) fun _ => ?_
  · exact All.bind' _ fun _ => spem r
  · exact sp_echo fun _ => All.bind' _ fun _ => All.bind' _ fun _ => spem r
  · exact sp_spread fun _ => All.bind' _ fun _ => spem r
  · exact sp_echo fun _ => all_ite (fun _ => sp_refuse) fun _ => by refine sp_write ?_; exact r
attribute [local irreducible] form valV readLong in
theorem sp_batch {rid cs x sum rc} : Sp s n (rbatch U s n P rid cs x sum rc) :=
  all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => sp_receive fun _ _ => all_ite
    (fun _ => sp_spread fun _ => All.bind' _ fun _ => spem r) fun _ => sp_echo fun _ => spent (.inr r)
attribute [local irreducible] form vtags tagsFor in
theorem sp_begin {rid cs k ms I M} : Sp s n (rbegin U E s n P rid cs k ms I M) :=
  all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ =>
    All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => spent (.inr r)
omit r in
theorem sp_unseal {φ tags} : Sp s n (runseal U s P φ tags) :=
  all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => All.bind' _ fun _ => all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ =>
    All.bind' _ fun _ => ⟨rfl, .inl rfl⟩
attribute [local irreducible] form valV readLong picksOf tagsFor shut in
theorem sp_online {cs k t φ x sum lk} : Sp s n (ronline U E s n P cs k t φ x sum lk) := by
  unfold ronline
  refine all_ite (fun _ => All.bind' _ fun _ => all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => All.bind' _ fun _ =>
    all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => All.bind' _ fun o => ?_) fun _ => all_ite (fun _ => All.bind' _ fun _ =>
      all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => All.bind' _ fun _ => spent (.inr r)) fun _ => ⟨rfl, .inl rfl⟩
  cases o with
  | none => exact ⟨rfl, .inl rfl⟩
  | some L => exact All.bind' _ fun _ => All.bind' _ fun _ => spent (.inr r)
omit r in
theorem sp_check {rid φ j ys} : Sp s n (rcheck U s P rid φ j ys) :=
  all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => All.bind' _ fun _ => ⟨rfl, .inl rfl⟩
attribute [local irreducible] shut in
theorem sp_free {t φ g bit x} : Sp s n (rfree s n P t φ g bit x) :=
  all_ite (fun _ => spent (.inr r)) fun _ => all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ =>
    all_ite (fun _ => All.bind' _ fun _ => spent (.inr r)) fun _ => sp_refuse
omit r in
theorem sp_inPhase {t f} (hf : ∀ (P : RProc K) rid cs k φ, P.rid.isSome → Sp s n (f P rid cs k φ)) : Sp s n (inPhase s n t f) := by
  unfold inPhase; split
  · split
    · next r _ _ _ => exact all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => hf _ _ _ _ _ (by rw [r]; rfl)
    · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inl rfl⟩
attribute [local irreducible] Par.step in
theorem sp_run {rid x sum rc} : Sp s n (rrun U cap E s n P rid x sum rc) := by
  unfold rrun
  refine all_ite (fun _ => ⟨rfl, .inl rfl⟩) fun _ => sp_receive fun c th => all_ite (fun _ => sp_refuse) fun _ =>
    All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => ?_
  dsimp only
  split
  · exact All.bind' _ fun _ => spem r
  · refine sp_passed ?_; exact r
  · exact spent (.inr r)
  · exact spent (.inr r)
end
def Used (s : RWorld K) (n : Nat) (t : RWorld K) : Prop :=
  t.okRun = s.okRun ∧ ∃ P', (P'.dead ∨ P'.rid.isSome) ∧ t.procs = s.procs.set n P'
attribute [local irreducible] Par.step in
theorem us_first {n ns cts rc} : All (fun r => Used s n r.2) (rfirst U cap s n P ns cts rc) := by
  unfold rfirst
  refine All.bind' _ fun u => ?_
  match u with
  | none => exact used (.inl rfl)
  | some (rid, th, pk, rk) =>
    refine All.bind' _ fun _ => All.bind' _ fun _ => ?_
    dsimp only
    split
    · exact used (.inr rfl)
    · exact All.fail _
theorem Used.eq {n t} (hP : s.procs[n]? = some P) (h : Used s n t) : pot t + wgt P = pot s := by
  obtain ⟨a, P', b, c⟩ := h
  have := sum_set s.procs n (zero_of b)
  rw [hP] at this
  unfold pot; rw [a, c]; exact (Nat.add_assoc ..).trans (congrArg _ this)
theorem pot_app {t : RWorld K} (e : t.procs = s.procs ++ [P]) : pot t + s.okRun.length = pot s + t.okRun.length + wgt P := by
  unfold pot; rw [e]; simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem all_nil {γ δ : Type} {p : α → Prop} {f : γ → BP K δ} {g : List δ → BP K α} (h : All p (g [])) :
    All p ((RO.each f []).bind g) := h
theorem al_hello {p hd name per seed} : All (fun r => r.2.okRun = s.okRun ∧ ∃ P, r.2.procs = s.procs ++ [P] ∧ (hd.kind = .batch → P.cts = []))
    (rhello U s p hd name per seed) := by
  unfold rhello
  refine All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => ?_
  by_cases k : hd.kind = .batch
  · have e : ∀ i, keyPlaces (U.par hd) i = [] := fun _ => by unfold keyPlaces; rw [show (U.par hd).kind = .batch from k]
    rw [e]
    exact all_nil (All.bind' _ fun _ => ⟨rfl, _, rfl, fun _ => rfl⟩)
  · exact All.bind' _ fun _ => All.bind' _ fun _ => ⟨rfl, _, rfl, fun x => absurd x k⟩
def use (s : RWorld K) : RCmd K → Nat | .first n .. => ((s.procs[n]?).map wgt).getD 0 | _ => 0
theorem use_le (s : RWorld K) (q : RCmd K) : use s q ≤ pot s := by
  cases q <;> try exact Nat.zero_le _
  next n _ _ _ =>
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  show ((s.procs[n]?).map wgt).getD 0 ≤ (s.procs.map wgt).sum
  generalize s.procs = l
  induction l generalizing n with
  | nil => simp
  | cons a l ih => cases n with
    | zero => simp
    | succ n => have := ih n; simp only [List.map_cons, List.sum_cons, List.getElem?_cons_succ]; omega
theorem al_step (np : Nat) (named : Bool) (q : RCmd K) :
    All (fun r => pot r.2 + use s q ≤ pot s + q.isKeyed) (rstep U cap E np named s q) := by
  have sp : ∀ {n} {T : RP K}, Sp s n T → All (fun r => pot r.2 + 0 ≤ pot s + 0) T := fun a => All.mono (fun _ x => x.le) a
  have rf : pot s + 0 ≤ pot s + 0 := Nat.le_refl _
  cases q with
  | hash x => exact All.bind' _ fun _ => rf
  | ro x => exact All.bind' _ fun _ => rf
  | ek p => exact All.bind' _ fun _ => rf
  | setEk p e => show pot (ite _ _ _) + 0 ≤ _; split <;> exact rf
  | okRun p a => show (s.okRun.length + 1) + (s.procs.map wgt).sum + 0 ≤ s.okRun.length + (s.procs.map wgt).sum + 1; omega
  | approve p a => exact all_ite (fun _ => rf) fun _ => rf
  | withdraw p a => exact rf
  | task p hd name per seed =>
    refine all_ite (fun _ => rf) fun _ => all_ite (fun _ => All.fail _) fun _ => all_ite (fun k => ?_) fun _ => ?_
    · refine All.mono (fun r ⟨a, P, b, c⟩ => ?_) al_hello
      have := pot_app b; have z : wgt P = 0 := if_pos (.inr (.inr (c k)))
      show pot r.2 + 0 ≤ pot s + 0
      rw [a] at this; omega
    · split
      · next x hx =>
        refine All.mono (fun r ⟨a, P, b, _⟩ => ?_) al_hello
        have := pot_app (s := s) b; have := wgt_le P
        have l : r.2.okRun.length = s.okRun.length - 1 := by rw [a]; exact List.length_erase_of_mem (List.mem_of_find?_eq_some hx)
        have := List.length_pos_of_mem (List.mem_of_find?_eq_some hx)
        show pot r.2 + 0 ≤ pot s + 0
        omega
      · exact rf
  | drop n =>
    simp only [rstep]; split
    · exact sp (n := n) (spent (.inl rfl))
    · exact rf
  | copy n =>
    simp only [rstep]; split
    · next P e =>
      refine all_ite (fun _ => All.fail _) fun _ => ?_
      have := pot_app (s := s) (t := { s with procs := s.procs ++ [P] }) rfl; have := wgt_le P
      show pot { s with procs := s.procs ++ [P] } + 0 ≤ pot s + 1
      dsimp only at *; omega
    · exact Nat.le_succ _
  | first n ns cts rc =>
    simp only [rstep]; split
    · next P e =>
      have u : use s (.first n ns cts rc) = wgt P := by simp only [use, e, Option.map_some, Option.getD_some]
      rw [u]
      refine all_ite (fun c => ?_) fun _ => All.mono (fun _ x => Nat.le_of_eq (x.eq e)) us_first
      show pot s + wgt P ≤ pot s + 0
      rw [zero_of c]; exact rf
    · next e => show pot s + use s _ ≤ pot s + 0; simp only [use, e]; exact rf
  | fin n =>
    simp only [rstep]; split
    · split
      · exact sp sp_fin
      · exact rf
    · exact rf
  | handed n tags =>
    simp only [rstep]; split
    · exact all_ite (fun _ => rf) fun _ => sp sp_handed
    · exact rf
  | reply n x sum rc =>
    simp only [rstep]; split
    · split
      · next r _ => exact sp (sp_run (by rw [r]; rfl))
      · next r _ =>
        split
        · exact sp (sp_keygen (by rw [r]; rfl))
        · exact sp (sp_batch (by rw [r]; rfl))
        · exact sp sp_last
      · exact rf
    · exact rf
  | request n ms I M =>
    simp only [rstep]; split
    · split
      · next r _ _ => exact sp (sp_begin (by rw [r]; rfl))
      · exact rf
    · exact rf
  | «unseal» n t tags => exact sp (sp_inPhase fun _ _ _ _ _ _ => sp_unseal)
  | phase n t x sum lk => exact sp (sp_inPhase fun _ _ _ _ _ r => sp_online r)
  | check n t j ys => exact sp (sp_inPhase fun _ _ _ _ _ _ => sp_check)
  | free n t g bit x => exact sp (sp_inPhase fun _ _ _ _ _ r => sp_free r)
  | hear p name x => exact All.bind' _ fun _ => rf

variable {cd : Codec} {h : BH K}
theorem ok_dec (np : Nat) (named : Bool) (w : WInv False U h s) (q : RCmd K) :
    OK cd U False true (rstep U cap E np named s q) h (255 * use s q) 256 32768 := by
  have a := ok_step (cd := cd) (md := true) (cap := cap) (E := E) np named w q
  cases q with
  | first n ns cts rc =>
    simp only [rstep]; split
    · next P e =>
      have u : use s (.first n ns cts rc) = wgt P := by simp only [use, e, Option.map_some, Option.getD_some]
      have p := w.procs _ (List.mem_of_getElem? e)
      rw [u]
      refine fb_ite (fun _ => w) fun c => (ok_first (L := 255 * wgt P) w p ?_ (by have := wgt_le P; omega)).mono fun _ => by omega
      unfold wgt; split
      · next z => rw [(z.resolve_left fun y => c (.inl y)).resolve_left fun y => c (.inr y)]; exact Nat.le_refl _
      · exact p.cts.1
    · exact w
  | _ => exact a.mono fun _ => by simp [isFirst, RCmd.isMsg, RCmd.isRo, on]
theorem FB.dec {p : BH K → α → Prop} {T : BP K α} {e c g} (H : FB cd U False true p T h e c g) {β : Type} {f : α → BP K β} {n : Nat}
    (le : e ≤ n) (hf : ∀ h' x, p h' x → Budget BQ.isDec (f x) (n - e)) : Budget BQ.isDec (T.bind f) n := by
  induction T generalizing h e c g n with
  | ret x => exact (hf h x H).mono (by omega)
  | ask q k ih =>
    have a := (H.2.1 id).1
    exact ⟨Nat.le_trans a le, fun x => ih x (H.2.2 x False.elim) (by omega) fun h' y z => (hf h' y z).mono (by omega)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb) le hf
theorem wake_pot (s : RWorld K) (q : RCmd K) : pot (s.wake q) = pot s := by cases q <;> rfl
attribute [local irreducible] rstep in
theorem dec_via (cd : Codec) (np : Nat) (named : Bool) (T : Prog (RCmd K) (RAns K) α) {qA : Nat} (hb : Budget RCmd.isKeyed T qA)
    (w : WInv False U h s) : Budget BQ.isDec (T.via (rctrl U cap E np named) s) (255 * (pot s + qA)) := by
  induction T generalizing h s qA with
  | ret x => trivial
  | ask q k ih =>
    have u := use_le (s.wake q) q
    have v := wake_pot s q
    have := hb.1
    exact ((ok_dec (cd := cd) np named (w.wake q) q).and (al_step np named q)).dec (by omega)
      fun h' r z => (ih r.1 (hb.2 _) z.1).mono (by have := z.2; omega)
  | coin d k ih => exact fun b x => ih b (hb b x) w

theorem dec_plain (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (E : Env) (T : Prog (RCmd K) (RAns K) α)
    (fin : α → RWorld K → BP K Bool) (hf : ∀ o s, Budget BQ.isCall (fin o s) 0) {qA : Nat} (hb : Budget RCmd.isKeyed T qA) :
    Budget BQ.isDec ((T.via (rctrl U cap E np named) {}).bind fun r => fin r.1 r.2) (255 * qA) :=
  have cd : Codec := ⟨fun _ => [], fun _ => 0, fun _ => rfl, fun _ => Nat.zero_le _, fun _ _ x => nomatch x⟩
  Budget.mono ((dec_via (h := []) cd np named T hb ⟨fun _ x => (by cases x), fun _ _ x => (by cases x), fun _ _ x => (by cases x)⟩).bind
    (m := 0) fun _ => (fb_onlyH (cd := cd) (U := U) (m := False) (md := true) (h := []) (hf _ _)).budgets.1)
    (by show 255 * (0 + 0 + qA) + 0 ≤ _; omega)
theorem budget_le {Q A α : Type} {c c' : Q → Nat} (h : ∀ q, c' q ≤ c q) {T : Prog Q A α} {n : Nat} (H : Budget c T n) :
    Budget c' T n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨Nat.le_trans (h q) H.1, fun a => (ih a (H.2 a)).mono (by have := h q; omega)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb)

theorem _root_.E2E.RO.hopFair (K : Kem1) : StmtFair K := fun cd U cap np named pr _ A fin hf =>
  have hf' : ∀ E o s, Budget BQ.isCall (if pr s then fin E o s else .ret false) 0 := fun E o s => by
    split
    · exact hf E o s
    · trivial
  have g := fun E => fair_plain cd U cap np named E (A E) (fun o s => if pr s then fin E o s else .ret false) (hf' E)
  ⟨fun nk cm => E_mono _ fun E => (g E).1 nk cm, fun E qR qM _ h1 h2 h3 =>
    have b := (g E).2 qR qM qM h1 h2 (budget_le (fun q => by cases q <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) h2)
    ⟨b.1, b.2.1, b.2.2.1, dec_plain U cap np named E (A E) _ (hf' E) h3⟩⟩

end E2E.SK.F
