import Model.AX.Fair5
import Model.AX.Lost
import Model.AX.Read
/-! The parties call the store fairly under adaptive corruption, and the counts of their calls. -/
namespace E2E.AX.F
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO E2E.AK E2E.SK E2E.SK.F
variable {K : Kem1} {α β : Type} {cd : Codec} {m : Prop} {md : Bool} {X X' : Cx} {U : Setup}

abbrev AH (K : Kem1) := List (BQA K × BAA K)
def AnsA (h : AH K) : BAA K → Prop
  | .a y => F.Ans (AK.base h) y
  | .adv _ n => n = (makers (AK.base h)).length
  | _ => True
def kA (md : Bool) : BQA K → Nat | .q x => ke md x | .adv _ => 0 | .corruption _ => if md then 0 else 2
def FA (cd : Codec) (m : Prop) (md : Bool) (post : AH K → α → Prop) : AP K α → AH K → Nat → Nat → Nat → Prop
  | .ret x, h, _, _, _ => post h x
  | .ask q k, h, e, c, g => (m → FairA cd h q) ∧ (¬ m → kA md q ≤ e ∧ q.cost BQ.isCheck 0 ≤ c ∧ q.cost (gc md) 1 ≤ g) ∧
      ∀ a, (m → AnsA h a) → FA cd m md post (k a) ((q, a) :: h) (e - kA md q) (c - q.cost BQ.isCheck 0) (g - q.cost (gc md) 1)
  | .coin d k, h, e, c, g => ∀ b, d.Supp b → FA cd m md post (k b) h e c g
theorem FA.fail {p : AH K → α → Prop} {h e c g} : FA cd m md p (Prog.fail : AP K α) h e c g := fun b _ => b.elim
theorem FA.mono {p : AH K → α → Prop} {T : AP K α} {h e c g e' c' g'} (H : FA cd m md p T h e c g)
    (le : ¬ m → e ≤ e' ∧ c ≤ c' ∧ g ≤ g') : FA cd m md p T h e' c' g' := by
  induction T generalizing h e c g e' c' g' with
  | ret x => exact H
  | ask q k ih =>
    exact ⟨H.1, fun n => by have := H.2.1 n; have := le n; omega, fun a ha => ih a (H.2.2 a ha) fun n => by have := le n; omega⟩
  | coin d k ih => exact fun b hb => ih b (H b hb) le
theorem FA.bind {p : AH K → α → Prop} {p' : AH K → β → Prop} {T : AP K α} {f : α → AP K β} {h e c g E C G}
    (H : FA cd m md p T h e c g) (hf : ∀ h' x, p h' x → FA cd m md p' (f x) h' (E - e) (C - c) (G - g))
    (le : ¬ m → e ≤ E ∧ c ≤ C ∧ g ≤ G) : FA cd m md p' (T.bind f) h E C G := by
  induction T generalizing h e c g E C G with
  | ret x => exact (hf h x H).mono fun _ => by omega
  | ask q k ih =>
    refine ⟨H.1, fun n => by have := H.2.1 n; have := le n; omega, fun a ha => ?_⟩
    refine ih a (H.2.2 a ha) (fun h' x x2 => (hf h' x x2).mono fun n => ?_) fun n => ?_
    · have := H.2.1 n; have := le n; omega
    · have := le n; omega
  | coin d k ih => exact fun b hb => ih b (H b hb) hf le
theorem FA.triv {p : AH K → α → Prop} {T : AP K α} {h e c g} (H : FA cd m md p T h e c g) : FA cd m md (fun _ _ => True) T h e c g := by
  induction T generalizing h e c g with
  | ret x => trivial
  | ask q k ih => exact ⟨H.1, H.2.1, fun a ha => ih a (H.2.2 a ha)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb)
def Fl (l : List Party) (h : AH K) : Prop := ∀ p a, (.corruption p, a) ∈ h → p ∈ l
theorem FB.up {p : BH K → α → Prop} {T : BP K α} {h : AH K} {e c g} (H : FB cd X m md p T (AK.base h) e c g) (td : m → Tidy X (AK.base h))
    (fl : Fl X.gone h) : FA cd m md (fun h' x => p (AK.base h') x ∧ (m → Tidy X (AK.base h')) ∧ Fl X.gone h') (up T) h e c g := by
  induction T generalizing h e c g with
  | ret x => exact ⟨H, td, fl⟩
  | coin d k ih => exact fun b hb => ih b (H b hb) td fl
  | ask q k ih =>
    rw [AX.up]
    refine ⟨fun hm => let z := (td hm).fair (H.1 hm); ⟨z.1, z.2.1, fun p a x => z.2.2 p (fl p a x)⟩, H.2.1, fun a ha => ?_⟩
    cases a <;> first | exact FA.fail | skip
    exact ih _ (H.2.2 _ ha) (fun hm => (td hm).cons (H.1 hm) _) fun p a x => fl p a ((List.mem_cons.1 x).resolve_left nofun)
theorem FA.budgets {p : AH K → α → Prop} {T : AP K α} {h e c g} (H : FA cd False md p T h e c g) :
    Budget (kA md) T e ∧ Budget (BQA.cost BQ.isCheck 0) T c ∧ Budget (BQA.cost (gc md) 1) T g := by
  induction T generalizing h e c g with
  | ret x => exact ⟨trivial, trivial, trivial⟩
  | ask q k ih =>
    have a := H.2.1 id; have b := fun x => ih x (H.2.2 x False.elim)
    exact ⟨⟨a.1, fun x => (b x).1⟩, ⟨a.2.1, fun x => (b x).2.1⟩, ⟨a.2.2, fun x => (b x).2.2⟩⟩
  | coin d k ih => exact ⟨fun b x => (ih b (H b x)).1, fun b x => (ih b (H b x)).2.1, fun b x => (ih b (H b x)).2.2⟩
theorem ra_step {nk cm : Nat} (h : AH K) (s : BSt K × RO.KSt K.toKem) (q : BQA K) (f f' : BAA K × (BSt K × RO.KSt K.toKem) → Rat)
    (hl : (makers (AK.base h)).length = s.1.vals.length)
    (H : ∀ a t, AnsA h a → (makers (AK.base ((q, a) :: h))).length = t.1.vals.length → f (a, t) ≤ f' (a, t)) :
    ((boxRA K cd nk cm).step s q).E f ≤ ((boxRA K cd nk cm).step s q).E f' := by
  cases q with
  | q x =>
    refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm))
    exact box_step cm (kemSys K.toKem nk 0 true) (AK.base h) s x _ _ hl fun a t y z => H (.a a) t y z
  | adv c =>
    refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm))
    exact E_mono _ fun r => H _ _ hl.symm (show (makers (AK.base h) ++ [_]).length = (s.1.vals ++ [_]).length by simp [hl])
  | corruption p =>
    have W : ∀ F : RO.KSt K.toKem → K.EK × K.DK → Dist (BAA K × (BSt K × RO.KSt K.toKem)), (∀ t x, (F t x).E f ≤ (F t x).E f') →
        (withKey K.toKem nk s.2 p F).E f ≤ (withKey K.toKem nk s.2 p F).E f' := fun F hF => by
      unfold withKey; split
      · exact hF _ _
      · split
        · rw [E_zero_dist, E_zero_dist]; exact Rat.le_refl
        · rw [E_bind, E_bind]; exact E_mono _ fun x => hF _ _
    exact W _ fun t x => by rw [E_map, E_map]; exact E_mono _ fun r => H _ _ trivial hl
attribute [local irreducible] boxRA FairA in
theorem FA.run {nk cm : Nat} {p : AH K → α → Prop} {T : AP K α} {h e c g} (H : FA cd True md p T h e c g) (I : AH K → (boxRA K cd nk cm).σ → Prop)
    (hS : ∀ h s q (f f' : BAA K × (boxRA K cd nk cm).σ → Rat), I h s → (∀ a t, AnsA h a → I ((q, a) :: h) t → f (a, t) ≤ f' (a, t)) →
      ((boxRA K cd nk cm).step s q).E f ≤ ((boxRA K cd nk cm).step s q).E f') (s) (hl : I h s) (v : α → Rat) :
    (T.run (boxRA K cd nk cm).step s).E (fun r => v r.1) ≤ ((T.via (fairA cd) h).run (boxRA K cd nk cm).step s).E fun r => v r.1.1 := by
  induction T generalizing h e c g s with
  | ret x => simp only [via, Prog.run, E_pure]; exact Rat.le_refl
  | ask q k ih =>
    simp only [via, fairA, if_pos (H.1 trivial), Prog.bind, Prog.run, E_bind]
    exact hS h s q _ _ hl fun a t ha ht => ih a (H.2.2 a fun _ => ha) t ht
  | coin d k ih => simp only [via, Prog.run, E_bind]; exact E_mono_supp fun b x => ih b (H b x) s hl

theorem WInv.cor {h : BH K} {s : RWorld K} (w : WInv m U h s) (g y) : WInv m (U.recor g y) h s :=
  ⟨fun P x => let a := w.procs P x; let b := a.shape
    ⟨⟨b.1, b.2, b.3, b.4, b.5, b.6, b.7, b.8⟩, a.cts, a.own, a.sv, a.pk, a.cs, a.sk, a.round, a.rk, a.seeds, a.psk, a.bat, a.tie⟩, w.disk, w.eks⟩
theorem WInv.more {U' : Setup} {h : BH K} {s : RWorld K} (w : WInv m U h s) (a : More U U') : WInv m U' h s := by
  obtain ⟨g, y, rfl, -⟩ := a; exact w.cor g y
theorem Tidy.move {h : BH K} (t : Tidy X h) (a : ∀ q ∈ X.met, (X.V.com q.1).bad q.2 = false → (X'.V.com q.1).bad q.2 = false)
    (b : ∀ q : Party, (X.V.com q.1).bad q.2 = true → (X'.V.com q.1).bad q.2 = true) (c : X.met ⊆ X'.met) : Tidy X' h := fun q y x => by
  have z := t q y x
  cases q <;> first | trivial | skip
  · obtain ⟨z1, rfl, z3⟩ := z; exact ⟨(C_at ..).trans (a _ z3 ((C_at ..).symm.trans z1)), rfl, c z3⟩
  · exact (C_at ..).trans (b _ ((C_at ..).symm.trans z))
/-- f: the corrupted parties with a key; r: the parties for which a ciphertext may have been made. -/
structure ZJ (m : Prop) (h : AH K) (z : ZA K) (f r : List Party) : Prop where
  w : WInv m z.U (AK.base h) z.s
  td : m → Tidy ⟨z.U.less z.gone, f, r⟩ (AK.base h)
  fl : Fl f h
  cor : ∀ p ∈ f, Cor z.U p
  read : ∀ q ∈ r, q ∈ z.met ∧ Read z.s q
def ZI (m : Prop) (h : AH K) (z : ZA K) : Prop := ∃ f r, ZJ m h z f r
theorem ite_or {α : Type _} {c : Prop} [Decidable c] {a b : α} {p : α → Prop} (x : c → p a) (y : ¬ c → p b) : p (if c then a else b) := by
  split
  · exact x ‹_›
  · exact y ‹_›
/-- A task is refused, or it leaves a process with its head. -/
theorem task_cases (U cap E np named) (s : RWorld K) (p hd name per seed) : rctrl U cap E np named s (.task p hd name per seed) = .ret (.quiet, s) ∨
    SK.All (fun r => ∃ P ∈ r.2.procs, P.hd = hd ∧ (hd.desc = p.1 ∨ hd.newDesc = p.1)) (rctrl U cap E np named s (.task p hd name per seed)) := by
  have hello : ∀ t : RWorld K, RAdmit U s p hd name → SK.All (fun r => ∃ P ∈ r.2.procs, P.hd = hd ∧ (hd.desc = p.1 ∨ hd.newDesc = p.1))
      (rhello U t p hd name per seed) := fun t A =>
    SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => SK.All.bind' _ fun _ => SK.All.bind' _ fun _ =>
      ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, by
        have := congrArg (·.1) (admit_at A); unfold partyAt at this
        split at this <;> first | exact .inl this | exact .inr this | exact .inl this.symm | exact .inr this.symm⟩
  simp only [rctrl, rstep, RWorld.wake]
  refine ite_or (p := fun T : RP K => T = .ret (.quiet, s) ∨ SK.All _ T) (fun _ => .inl rfl) fun c => ite_or (p := fun T : RP K => T = .ret (.quiet, s) ∨ SK.All _ T) (fun _ => .inr (SK.All.fail _)) fun _ => ite_or (p := fun T : RP K => T = .ret (.quiet, s) ∨ SK.All _ T) (fun _ => .inr (hello _ (not_not.1 c).2.2.1)) fun _ => ?_
  split
  · exact .inr (hello _ (not_not.1 c).2.2.1)
  · exact .inl rfl
theorem FA.and {p : AH K → α → Prop} {p' : α → Prop} {T : AP K α} {h e c g} (H : FA cd m md p T h e c g) (a : SK.All p' T) :
    FA cd m md (fun h x => p h x ∧ p' x) T h e c g := by
  induction T generalizing h e c g with
  | ret x => exact ⟨H, a⟩
  | ask q k ih => exact ⟨H.1, H.2.1, fun y ha => ih y (H.2.2 y ha) (a y)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb) (a b)
theorem bad_add {p q : Party} (l : List Party) (ne : q ≠ p) : (((U.add p).less l).com q.1).bad q.2 = ((U.less l).com q.1).bad q.2 := by
  have : ¬ (q.2 = p.2 ∧ q.1 = p.1 ∧ U.Can (q.1, p.2)) := fun c => ne (Prod.ext c.2.1 c.1)
  simp only [Setup.add, Setup.addOn, Setup.less, Setup.recor, Cmt.bad, this, decide_false, Bool.or_false]; rfl
theorem bad_can {p : Party} (l : List Party) (c : U.Can p) : ((U.less l).com p.1).bad p.2 = false := by
  simp only [Setup.less, Setup.recor, Cmt.bad, c.2.1, Bool.and_false]
theorem bad_corruption {p : Party} (l : List Party) (c : U.Can p) (q : Party) :
    (((U.add p).less (p :: l)).com q.1).bad q.2 = ((U.less l).com q.1).bad q.2 := by
  by_cases e : q = p
  · subst e; rw [bad_can l c]; simp [Setup.less, Setup.recor, Cmt.bad]
  · rw [bad_add _ e]; simp [Setup.less, Setup.recor, Cmt.bad, e]
theorem cor_add {p q : Party} (c : Cor U q ∨ (q = p ∧ U.Can p)) : Cor (U.add p) q := by
  rcases c with c | ⟨rfl, c⟩
  · exact (Bool.or_eq_true _ _).mpr (.inl c)
  · exact (Bool.or_eq_true _ _).mpr (.inr (@decide_eq_true _ (_) ⟨rfl, rfl, c⟩))

variable {cap : Caps} {E : Env} {np : Nat} {named : Bool} {h : AH K} {z : ZA K}
attribute [local irreducible] rctrl in
theorem fa_ctrl (I : ZI m h z) (q : RCmdA K) : FA cd m md (fun h' r => ZI m h' r.2) (rctrlA cap E np named z q) h
    (510 * q.cost RCmd.isMsg 1) (256 * q.cost RCmd.isMsg 1) (q.cost RCmd.isRo 0 + 32768 * q.cost RCmd.isMsg 1) := by
  obtain ⟨f, rd, I⟩ := I
  have off : ∀ {V p}, WInv m V (AK.base h) z.s → WInv m V (AK.base h) { z.s with eks := upd z.s.eks p none } := fun {_ p} w =>
    ⟨w.procs, w.disk, fun q e x => by
      by_cases y : q = p
      · exact nomatch (if_pos y).symm.trans x
      · exact w.eks q e ((if_neg y).symm.trans x)⟩
  unfold rctrlA; dsimp only
  cases q with
  | corrupt p =>
    dsimp only; split
    · show ZI m h (z.free p)
      rcases free_cases z p with e | ⟨c, e⟩ <;> rw [e]
      · exact ⟨f, rd, I⟩
      · refine ⟨f, rd, off I.w, fun hm => (I.td hm).move (fun q y x => ?_) (fun q x => ?_) fun _ y => y, I.fl, I.cor, I.read⟩
        · have : q ≠ p := fun e => let ⟨P, a, b⟩ := (I.read q y).2; b.elim (e ▸ (c.2 P a).1) (e ▸ (c.2 P a).2)
          simpa [Setup.less, Setup.recor, Cmt.bad, this] using x
        · simp only [Setup.less, Setup.recor, Cmt.bad, Bool.and_eq_true, decide_eq_true_eq] at x ⊢
          exact ⟨x.1, fun y => x.2.1 (List.mem_filter.1 y).1, x.2.2⟩
    · next c =>
      have c := Classical.not_not.1 c
      have kept := fun q x => cor_add (p := p) (.inl (I.cor q x))
      split
      · refine ⟨fun _ a x => Bool.noConfusion (c.2.1.symm.trans (I.cor p (I.fl p a x))), fun _ => ⟨by cases md <;> simp [kA, RCmdA.cost],
          Nat.zero_le _, by simp [BQA.cost, RCmdA.cost]⟩, fun a _ => ?_⟩
        cases a <;> first | exact FA.fail | skip
        exact ⟨p :: f, rd, I.w.more (more_add _ p),
          fun hm => (I.td hm).move (fun q _ y => (bad_corruption _ c q).trans y) (fun q y => (bad_corruption _ c q).trans y) fun _ y => y,
          fun q a x => (List.mem_cons.1 x).elim (fun e => by cases e; exact List.mem_cons_self) fun x => List.mem_cons_of_mem _ (I.fl q a x),
          fun q x => (List.mem_cons.1 x).elim (fun e => cor_add (.inr ⟨e, c⟩)) (kept q), I.read⟩
      · next n =>
        refine ⟨f, rd, off (I.w.more (more_add _ p)), fun hm => (I.td hm).move (fun q y x => (bad_add _ fun e : q = p => n (e ▸ (I.read q y).1)).trans x)
          (fun q x => (bad_add _ fun e : q = p => ?_).trans x) fun _ y => y, I.fl, kept, I.read⟩
        subst e; exact Bool.noConfusion ((bad_can _ c).symm.trans x)
  | c x =>
    dsimp only; split
    · exact ⟨f, rd, I⟩
    · next n =>
      have st : ∀ p, partySlot z.s x = some p → p ∉ f := fun p e y => n ⟨p, e, I.cor p y⟩
      have go : ∀ V l j, WInv m V (AK.base h) z.s → (∀ h' s, WInv (K := K) m V h' s → WInv m z.U h' s) → May ⟨z.U.less z.gone, f, j ++ rd⟩ V z.s x →
          SK.All (fun r => ∀ q ∈ j, q ∈ z.met ∧ Read r.2 q) (rctrl V cap E np named z.s x) →
          FA cd m md (fun h' r => ZI m h' r.2) (goA cap E np named z V x l) h (510 * x.isMsg) (256 * x.isMsg) (x.isRo + 32768 * x.isMsg) :=
        fun V l j w b y u => ((((ok_ctrl np named w x y).up (fun hm => (I.td hm).move (fun _ _ y => y) (fun _ y => y) (List.subset_append_right _ _))
          I.fl).and (all_up u)).and (all_up (read_ctrl ..))).bind (fun h' r a => ⟨f, j ++ rd, b _ _ a.1.1.1, a.1.1.2.1, a.1.1.2.2, I.cor, fun q y =>
            ((List.mem_append.1 y).elim (a.1.2 q) fun y => (I.read q y).imp id (a.2 q)).imp (List.mem_append_right _) id⟩) fun _ => by omega
      have no : ∀ V, SK.All (fun r => ∀ q ∈ ([] : List Party), q ∈ z.met ∧ Read r.2 q) (rctrl V cap E np named z.s x) := fun V =>
        (read_ctrl ..).mono fun _ _ => nofun
      split
      · refine ⟨fun _ => trivial, fun _ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_add_right _ _⟩, fun a _ => ?_⟩
        cases a <;> first | exact FA.fail | skip
        exact ⟨f, rd, I.w.ext (Ext.cons _ _), fun hm => (I.td hm).cons (cd := cd) (q := .mention _) trivial _,
          fun p a x => I.fl p a ((List.mem_cons.1 x).resolve_left nofun), I.cor, I.read⟩
      · exact go _ _ [] I.w (fun _ _ w => w) ⟨st, nofun, nofun⟩ (no _)
      · split
        · exact go _ _ [] I.w (fun _ _ w => w) ⟨st, nofun, nofun⟩ (no _)
        · exact ⟨f, rd, I⟩
      · next p hd name per seed =>
        split
        · next k =>
          rcases task_cases (z.U.less z.gone) cap E np named z.s p hd name per seed with e | e
          · rw [e]; exact ⟨f, rd, I⟩
          · refine go _ _ (z.met.filter fun q => q = p ∨ hd.desc = q.1 ∨ hd.newDesc = q.1) (I.w.cor ..)
              (fun _ _ w => w.cor (fun d => (z.U.com d).cor) fun d => (z.U.fit d).2.2.2) ⟨st, nofun, fun _ _ _ _ _ y => ?_⟩
              (e.mono fun r ⟨P, a, b⟩ q y => ⟨(List.mem_filter.1 y).1, P, a, ?_⟩)
            · cases y
              refine ⟨rfl, List.mem_append_left _ (List.mem_filter.2 ⟨k.1, by simp⟩), fun j a b =>
                List.mem_append_left _ (List.mem_filter.2 ⟨k.2 j a b, decide_eq_true (.inr ?_)⟩)⟩
              unfold partyAt; split
              · exact .inl rfl
              · exact .inr rfl
            · rw [b.1]; exact (of_decide_eq_true (List.mem_filter.1 y).2).elim (· ▸ b.2) id
        · exact ⟨f, rd, I⟩
      · next a _ _ b => exact go _ _ [] I.w (fun _ _ w => w) ⟨st, a, fun _ _ _ _ _ e => absurd e (b _ _ _ _ _)⟩ (no _)
attribute [local irreducible] rctrlA in
theorem fa_via (T : Prog (RCmdA K) (RAnsA K) α) {qR qM : Nat}
    (hb : ¬ m → Budget (RCmdA.cost RCmd.isRo 0) T qR ∧ Budget (RCmdA.cost RCmd.isMsg 1) T qM) (I : ZI m h z) :
    FA cd m md (fun h' r => ZI m h' r.2) (T.via (rctrlA cap E np named) z) h (510 * qM) (256 * qM) (qR + 32768 * qM) := by
  induction T generalizing h z qR qM with
  | ret x => exact I
  | ask q k ih =>
    refine (fa_ctrl I q).bind (fun h' r w' => (ih r.1 (qR := qR - q.cost RCmd.isRo 0) (qM := qM - q.cost RCmd.isMsg 1)
      (fun n => ⟨(hb n).1.2 _, (hb n).2.2 _⟩) w').mono fun n => ?_) fun n => ?_
    all_goals (have := (hb n).1.1; have := (hb n).2.1; omega)
  | coin d k ih => exact fun b x => ih b (fun n => ⟨(hb n).1 b x, (hb n).2 b x⟩) I
theorem fa_prog (cd : Codec) (md : Bool) {pr} {A : RAdvA K α} {fin : EndA K α} (hf : OnlyHA fin) {qR qM : Nat}
    (hb : ¬ m → Budget (RCmdA.cost RCmd.isRo 0) (A E) qR ∧ Budget (RCmdA.cost RCmd.isMsg 1) (A E) qM) :
    FA cd m md (fun _ _ => True) (rprogA U cap np named pr A fin E) [] (510 * qM) (256 * qM) (qR + 32768 * qM) :=
  (fa_via (z := { U := U }) _ hb ⟨[], [], ⟨nofun, nofun, nofun⟩, fun _ _ _ x => (by cases x), fun _ _ x => (by cases x), nofun, nofun⟩).bind (fun h r ⟨_, _, I⟩ => by
    split
    · exact ((fb_onlyH (hf E r.1 r.2.U r.2.s)).up I.td I.fl).triv.mono fun _ => by omega
    · trivial) fun _ => by omega
theorem budget_half {Q A : Type} {c c' : Q → Nat} (e : ∀ q, c q = 2 * c' q) {T : Prog Q A α} {n : Nat} (H : Budget c T (2 * n)) : Budget c' T n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨by have := H.1; have := e q; omega, fun a => ih a ((H.2 a).mono (by have := e q; omega))⟩
  | coin d k ih => exact fun b x => ih b (H b x)

theorem _root_.E2E.AX.hopFairA (K : Kem1) : StmtFairA K := fun cd U cap np nk cm named pr _ A fin E hf => by
  have H := fa_prog (m := True) (U := U) (cap := cap) (E := E) (np := np) (named := named) (pr := pr) (A := A) (qR := 0) (qM := 0) cd true hf
    fun n => absurd trivial n
  have := H.run (nk := nk) (cm := cm) (fun h s => (makers (AK.base h)).length = s.1.vals.length) ra_step ({}, {}) rfl ind
  generalize rprogA U cap np named pr A fin E = T at this ⊢
  simp only [fairT, Dist.Pr, out, E_map, E_bind, E_run_map, id]
  exact Rat.le_trans (le_of_eq' (E_pure ..)) (Rat.le_trans this (le_of_eq' (E_pure ..).symm))
theorem _root_.E2E.AX.hopCountA (K : Kem1) : StmtCountA K := fun U cap np named pr _ A fin E qR qM hf h1 h2 => by
  have b := fun md => (fa_prog (m := False) (U := U) (cap := cap) (np := np) (named := named) (pr := pr)
    ⟨fun _ => [], fun _ => 0, fun _ => rfl, fun _ => Nat.zero_le _, nofun⟩ md hf fun _ => ⟨h1, h2⟩).budgets
  have e : kA (K := K) true = BQA.cost isKem 0 := funext fun q => by rcases q with x | _ | _ <;> first | rfl | (cases x <;> rfl)
  exact ⟨(b true).2.1, (b true).2.2, e ▸ (b true).1,
    budget_half (fun q => by rcases q with x | _ | _ <;> first | rfl | (cases x <;> rfl)) ((b false).1.mono (by omega))⟩

end E2E.AX.F
