import Model.S2.LinkA
namespace E2E.S2.Lk
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
set_option linter.unusedSectionVars false
variable {K : Kem1} [Tb K] {α σ : Type} (st : Step σ (KemQ K.toKem) (KemA K.toKem)) (k : σ) (cd : Codec)

theorem own_plain (s : ISt K) (v : Bytes) {c : KCall K} (h : plainCall c) : own s (.key v c) = none := by
  simp only [own, owner_plain h v, Option.map_none]
theorem seal_le (s : ISt K) (v : Bytes) (th i w) (l : List (KN K)) (f : ISt K → Big → KP K α) {Ψ : α × σ → Rat} (hΨ : ∀ r, 0 ≤ Ψ r) :
    (nx s (.key v (.stream th i w))).E (fun r => ((ISt.exposeAll l r.1 fun t => t.call (.key v (.stream th i w)) f).run st k).E Ψ) ≤
      ((ISt.exposeAll l s fun t => t.callG (.key v (.stream th i w)) f).run st k).E Ψ := by
  have o : ∀ t : ISt K, own t (.key v (.stream th i w)) = none := fun t => own_plain t v ⟨nofun, nofun, nofun⟩
  have nc : ∀ (t : ISt K) b, ¬ clash t (.key v (.stream th i w)) b := fun _ _ c => c.1
  have rc : ∀ (t : ISt K) b, record t (.key v (.stream th i w)) b = add [(.key v (.stream th i w), b)] t := fun t b => if_neg id
  cases e : look s.ro (.key v (.stream th i w)) with
  | some b =>
    simp only [nx, o, e, E_pure]
    refine exposeAll_add st k [] hΨ (t₀ := s.ro) (fun t ht => le_of_eq' ?_) l s rfl
    rw [callG_run]
    simp only [nx, o, ht, e, E_pure]
    exact call_ans st k (.inr ⟨o _, ht ▸ e⟩) f Ψ
  | none =>
    simp only [nx, o, e, if_neg (nc _ _), E_pure, rc]
    refine exposeAll_add st k _ hΨ (t₀ := s.ro) (fun t ht => le_of_eq' ?_) l s rfl
    rw [callG_run]
    simp only [nx, o, ht, e, if_neg (nc _ _), E_pure, rc]
    have lk : ∀ (c : Call K) b, look (add [(c, b)] t).ro c = some b := fun c b => if_pos rfl
    exact call_ans st k (.inr ⟨o _, lk _ _⟩) f Ψ

theorem box_le (s : ISt K) (q : BQ K) (hq : ¬ ∃ c, Peek s q c) {Ψ : (BA K × ISt K) × σ → Rat} (hΨ : ∀ r, 0 ≤ Ψ r) :
    Skel.Q.pv Tb.g (fun t => ((boxI cd true t q).run st k).E Ψ) (preO true (need s q) s) ≤ ((boxG cd true s q).run st k).E Ψ := by
  cases q with
  | ro c =>
    simp only [need, boxG]
    rw [if_neg fun z => hq ⟨c, rfl, z⟩]
    exact le_of_eq' (one_eq st k s c _ _ Ψ fun _ _ => rfl)
  | derive a c =>
    refine le_of_eq' ?_
    simp only [need, boxG]
    cases e : s.name a with
    | val v => exact one_eq st k s _ _ _ Ψ fun t m => by simp only [boxI, m.name, e]
    | _ => simp only [valPt, preO, Skel.Q.pv, boxI, e]; cases c <;> rfl
  | eval a c =>
    refine le_of_eq' ?_
    simp only [need, boxG]
    have key : ∀ n, s.name a = n → ¬ isVal n → Skel.Q.pv Tb.g (fun t => ((boxI cd true t (.eval a c)).run st k).E Ψ) (preO true
        (match s.bytes n with | some v => if own s (.key v c) = some (n, c) then [.key v c] else [] | none => []) s) =
        ((boxI cd true s (.eval a c)).run st k).E Ψ := fun n e nv => by
      cases s.bytes n with
      | none => rfl
      | some v =>
        dsimp only
        split
        · next o =>
          have u : ∀ t : ISt K, t.name a = n → boxI cd true t (.eval a c) = t.under n c fun s x => .ret (.big x, s) := fun t et => by
            have np : ¬ plainCall c := fun p => by rw [own_plain s v p] at o; cases o
            simp only [boxI, et]
            cases n <;> first | exact (nv trivial).elim | skip
            all_goals cases c <;> first | rfl | exact (np ⟨nofun, nofun, nofun⟩).elim
          rw [pre_cons, u s e]
          simp only [nx, o, E_map, ISt.under, Prog.run, E_bind]
          refine E_congr_supp fun r hr => ?_
          show ((boxI cd true _ _).run st k).E Ψ = _
          rw [u { s with priv := r.2 } e, under_some st k (lazy_spec hr).1]; rfl
        · rfl
    cases e : s.name a with
    | val v => exact one_eq st k s _ _ _ Ψ fun t m => by simp only [boxI, m.name, e]
    | _ => refine (key _ e id).trans ?_; simp only [boxI, e]; cases c <;> rfl
  | check a c n tag =>
    refine le_of_eq' ?_
    simp only [need, boxG]
    cases e : s.name a with
    | val v => exact one_eq st k s _ _ _ Ψ fun t m => by simp only [boxI, m.name, e]
    | _ => simp only [valPt, preO, Skel.Q.pv, boxI, e]; rfl
  | «seal» a th i w m hs =>
    simp only [need, boxG]
    cases e : s.bytes (s.name a) with
    | some v =>
      dsimp only
      rw [pre_cons]
      refine Rat.le_trans (le_of_eq' (E_congr_supp fun r hr => ?_)) (seal_le st k s v th i w _ _ hΨ)
      have mo := (nx_spec hr).1
      have nm : r.1.name = s.name := funext mo.name
      simp only [preO, Skel.Q.pv, boxI, nm, mo.bytes, e]
    | none =>
      refine le_of_eq' ?_
      simp only [preO, Skel.Q.pv, boxI, e]
      cases s.oldest (s.name a) <;> cases s.pend.find? fun e => e.sk = s.name a ∧ e.m = m ∧ e.hs = hs.map s.name <;> rfl
  | pair a b i j cx lo hi =>
    refine le_of_eq' ?_
    simp only [need, boxG]
    cases ea : s.name a with
    | val v =>
      simp only [ISt.halfG, valPt, List.cons_append, List.nil_append]
      rw [pre_cons, callG_run]
      refine E_congr_supp fun r e => ?_
      obtain ⟨m, lk⟩ := nx_spec e
      rw [m.name b]
      cases eb : s.name b with
      | val v' =>
        dsimp only
        rw [pre_cons, callG_run]
        refine E_congr_supp fun r' e' => ?_
        obtain ⟨m', lk'⟩ := nx_spec e'
        simp only [preO, Skel.Q.pv, boxI, (m.trans m').name, ea, ISt.half]
        rw [call_ans st k (lk.more m')]
        simp only [(m.trans m').name, eb]
        rw [call_ans st k lk']
      | _ =>
        simp only [preO, Skel.Q.pv, boxI, m.name, ea, ISt.half]
        rw [call_ans st k lk]
        simp only [m.name, eb]
    | _ =>
      cases eb : s.name b with
      | val v' =>
        simp only [ISt.halfG, eb, valPt, List.nil_append]
        exact one_eq st k s _ _ _ Ψ fun t m => by simp only [boxI, m.name, ea, eb, ISt.half]
      | _ => simp only [ISt.halfG, eb, valPt, List.nil_append, preO, Skel.Q.pv, boxI, ea, ISt.half]
  | vkey th i w l =>
    refine le_of_eq' ?_
    simp only [need, boxG]
    rw [← comps_eq, List.flatMap_map]
    refine pre_congr _ fun t m => ?_
    have nm : t.name = s.name := funext m.name
    simp only [boxI, nm]
  | _ => exact Rat.le_refl

def AS {Q A β : Type} (p : β → Prop) : Prog Q A β → Prop
  | .ret x => p x
  | .ask _ k => ∀ a, AS p (k a)
  | .coin d k => ∀ b, d.Supp b → AS p (k b)
theorem AS.supp {Q A β τ : Type} {p : β → Prop} {P : Prog Q A β} (h : AS p P) {s : Step τ Q A} {t : τ} {r} (hr : (P.run s t).Supp r) : p r.1 := by
  induction P generalizing t with
  | ret x => cases supp_pure hr; exact h
  | ask q k ih => obtain ⟨a, _, hr⟩ := supp_bind hr; exact ih a.1 (h a.1) hr
  | coin d k ih => obtain ⟨a, ha, hr⟩ := supp_bind hr; exact ih a (h a ha) hr
theorem AS.fail {Q A β : Type} (p : β → Prop) : AS p (Prog.fail : Prog Q A β) := fun b => b.elim
theorem AS.ite {Q A β : Type} {p : β → Prop} {c : Prop} [Decidable c] {a b : Prog Q A β} (h : AS p a) (h' : AS p b) :
    AS p (if c then a else b) := by split <;> assumption
section
variable {p : α → Prop} {s : ISt K} (T : Tru s)
include T
theorem as_under (n c) {f : ISt K → Big → KP K α} (h : ∀ t b, Tru t → AS p (f t b)) : AS p (s.under n c f) := fun _ _ => h _ _ T
theorem as_callG (c : Call K) {f : ISt K → Big → KP K α} (h : ∀ t b, Tru t → AS p (f t b)) : AS p (s.callG c f) := by
  unfold ISt.callG
  split
  · exact as_under T _ _ h
  · exact h _ _ T
  · intro b hb
    cases supp_pure hb
    exact .ite (AS.fail _) (h _ _ (tru_record T c))
theorem as_reveal (l) {f : ISt K → KP K α} (h : ∀ t, Tru t → AS p (f t)) : AS p (ISt.reveal l s f) := by
  induction l generalizing s with
  | nil => exact h _ T
  | cons x l ih => exact .ite (AS.fail _) (ih (s := { s with opened := x :: s.opened }) T)
theorem as_expose (n) {f : ISt K → KP K α} (h : ∀ t, Tru t → AS p (f t)) : AS p (s.expose n f) :=
  .ite (h _ T) fun _ _ => as_reveal T _ h
theorem as_exposeAll (l) {f : ISt K → KP K α} (h : ∀ t, Tru t → AS p (f t)) : AS p (ISt.exposeAll l s f) := by
  induction l generalizing s with
  | nil => exact h _ T
  | cons x l ih => exact as_expose T x fun _ tr => ih tr
theorem as_tie (a b) {f : ISt K → Bytes → KP K α} (h : ∀ t d, Tru t → AS p (f t d)) : AS p (s.tie a b f) :=
  .ite (h _ _ T) (.ite (fun _ _ => h _ _ T) (as_expose T a fun _ tr => as_expose tr b fun _ tr => h _ _ tr))
theorem as_tieAll (l) {f : ISt K → List Bytes → KP K α} (h : ∀ t d, Tru t → AS p (f t d)) : AS p (ISt.tieAll l s f) := by
  induction l generalizing s f with
  | nil => exact h _ _ T
  | cons x l ih => exact as_tie T _ _ fun _ _ tr => ih tr fun _ _ tr => h _ _ tr
theorem as_unlock (n : KN K) {f : ISt K → KP K α} (h : ∀ t, Tru t → AS p (f t)) : AS p (s.unlock cd n f) := by
  unfold ISt.unlock
  split
  · refine as_exposeAll T _ fun t tr => .ite (AS.fail _) (h _ fun y z m v => ?_)
    rcases List.mem_append.1 m with m | m
    · obtain ⟨e, _, m⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m)
      cases m; exact absurd trivial v
    · exact tr y z m v
  · exact h _ T
theorem as_unlockAll (l : List (KN K)) {f : ISt K → KP K α} (h : ∀ t, Tru t → AS p (f t)) : AS p (ISt.unlockAll cd l s f) := by
  induction l generalizing s with
  | nil => exact h _ T
  | cons n l ih => exact as_unlock cd T n fun t tr => ih tr
theorem as_send (n c) {f : ISt K → Big → KP K α} (h : ∀ t b, Tru t → AS p (f t b)) : AS p (s.send cd n c f) := by
  unfold ISt.send
  split
  · exact h _ _ T
  · exact fun x _ => as_reveal (s := { s with priv := ((n, c), x) :: s.priv }) T _ fun t tr => as_unlockAll cd tr _ fun _ tr => h _ _ tr
theorem as_sendAll (l) {f : ISt K → KP K α} (h : ∀ t, Tru t → AS p (f t)) : AS p (ISt.sendAll cd l s f) := by
  induction l generalizing s with
  | nil => exact h _ T
  | cons x l ih => exact as_send cd T _ _ fun _ _ tr => ih tr
theorem as_half (n c) {f : ISt K → KN K → KP K α} (h : ∀ t u, Tru t → AS p (f t u)) : AS p (s.halfG n c f) := by
  unfold ISt.halfG; split
  · exact as_callG T _ fun t b tr => h t _ tr
  · exact h _ _ T
theorem as_comps {th i w} (l : List (Id × KN K)) {f : ISt K → List (Id × KN K) → KP K α}
    (h : ∀ t u, Tru t → AS p (f t u)) : AS p (ISt.compsG th i w l s f) := by
  induction l generalizing s f with
  | nil => exact h _ _ T
  | cons x l ih =>
    obtain ⟨j, n⟩ := x
    cases n with
    | val v => exact as_callG T _ fun t b tr => ih tr fun t' u tr' => h t' _ tr'
    | _ => exact ih T fun t' u tr' => h t' _ tr'
theorem boxG_tru (q : BQ K) : AS (fun r => Tru r.2) (boxG cd true s q) := by
  cases q with
  | hash x => exact fun _ _ => T
  | ro c => simp only [boxG]; refine .ite T (as_callG T _ fun _ _ tr => ?_); exact tr
  | ek p => intro a; cases a <;> first | exact T | exact AS.fail _
  | mention y => exact T
  | tell a => exact T
  | hedge p => exact T
  | sum a b => exact T
  | derive a c =>
    simp only [boxG]; split
    · refine as_callG T _ fun _ _ tr => ?_; exact tr
    · exact T
    · split <;> exact T
    · exact T
  | enc cv tk i j p =>
    simp only [boxG]; split
    · exact T
    · intro a; cases a <;> first | exact AS.fail _ | exact .ite (AS.fail _) T
  | encTo cv tk i j e => simp only [boxG]; split; exact T; exact fun _ _ => T
  | dec p ct => intro a; dsimp only; split <;> first | exact AS.fail _ | exact T
  | pair a b i j cx lo hi =>
    simp only [boxG]
    refine as_half T _ _ fun t u tr => as_half tr _ _ fun t' v tr' => ?_
    split <;> exact tr'
  | eval a c =>
    simp only [boxG]; split
    · refine as_callG T _ fun _ _ tr => ?_; exact tr
    · refine as_send cd T _ _ fun _ _ tr => ?_; exact tr
    · split
      · exact T
      · exact fun _ _ => .ite (AS.fail _) T
    · refine as_under T _ _ fun _ _ tr => ?_; exact tr
  | check a c n tag =>
    simp only [boxG]; split
    · refine as_callG T _ fun _ _ tr => ?_; exact tr
    · exact T
  | vkey th i w l =>
    simp only [boxG]
    refine as_comps T _ fun t r tr => .ite tr (.ite tr (as_sendAll cd tr _ fun _ tr' => ?_))
    exact tr'
  | «seal» a th i w m hs =>
    simp only [boxG]; split
    · refine as_exposeAll T _ fun _ tr => as_callG tr _ fun _ _ tr' => ?_; exact tr'
    · exact T
    · exact fun _ _ => T
    · refine .ite (as_tieAll T _ fun _ _ tr => ?_) (as_exposeAll T _ fun _ tr => ?_) <;> exact tr
end

end E2E.S2.Lk
