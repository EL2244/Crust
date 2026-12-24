import Ml87.Nilas.Proof.UDefersTarget
-- A copy of `Nilas.Proof.UDefers` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step C: run `u`'s secrets drawn when they are shown

In the game where Offer `u` picks the group and the group's runs from `u + 1` on are targets, run `u` is no target. Its handles
are deferred one at a time (`ShortLived.Veiled.backs_step`); the targets read pads only under labels that run `u` does not
hold, as long as the flag is fair, since then no two runs are twins. Once the flag is not fair the verdict is fixed. -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-! ## Which commitments a move makes -/
theorem CommitsOk.bind {a : Handle P U} {X : Set Label} {J J' : Set (Handle P U)} {α β : Type} {p : Steps.Boxed P I U α}
    {f : α → Steps.Boxed P I U β} (hp : CommitsOk a X J J' p) (hf : ∀ y, CommitsOk a X J J' (f y)) :
    CommitsOk a X J J' (p >>= f) := by
  induction p with
  | ret y => exact hf y
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    rcases x with c | x
    · exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    · exact fun r => ih r (hp r)
theorem commitsOk_commitAt {a : Handle P U} {J J' : Set (Handle P U)} (ℓ k : ℕ) (x : Label) (p : PMF Pair) (f : Pair → x.Pd P.b)
    (h : handle P U ℓ k = some a → a ∉ J ∧ a ∈ J') : CommitsOk a Set.univ J J' (commitAt P I U ℓ k x p f) := by
  unfold commitAt
  split
  next h' e => exact ⟨fun x' p' f' c => by cases c; exact ⟨(h e).1, (h e).2, trivial⟩, fun _ => trivial⟩
  · trivial
/-- The run at which a move may commit. -/
def commitsAt : Move P I → Held P I → ℕ → Prop
  | .offer .., s, ℓ => ℓ = s.2.next
  | .commit ℓ', _, ℓ => ℓ = ℓ'
  | _, _, _ => False
theorem commitsOk_boxHost {a : Handle P U} {J J' : Set (Handle P U)} (x : Move P I) (s : Held P I)
    (h : ∀ ℓ k, commitsAt x s ℓ → handle P U ℓ k = some a → a ∉ J ∧ a ∈ J') :
    CommitsOk a Set.univ J J' (Steps.boxHost P I U x s) := by
  have hid {α : Type} {p : Steps.Boxed P I U α} (hp : Hides p) : CommitsOk a Set.univ J J' p := by
    induction p with
    | ret y => trivial
    | draw q k ih => exact fun b => ih b (hp b)
    | ask x k ih =>
      rcases x with c | x
      · exact ⟨fun x' p' f' e => by have := hp.1; subst e; exact this.elim, fun r => ih r (hp.2 r)⟩
      · exact fun r => ih r (hp r)
  cases x with
  | offer p L i =>
    simp only [Steps.boxHost]
    split
    · split_ifs
      · exact CommitsOk.bind (hid (quiet_routeOwn _).hides) fun _ =>
          CommitsOk.bind (commitsOk_commitAt _ _ _ _ _ (h _ 0 rfl)) fun v => by split <;> trivial
      · trivial
    · trivial
  | commit ℓ =>
    simp only [Steps.boxHost]
    split
    · split_ifs
      · trivial
      · split
        · exact CommitsOk.bind (commitsOk_commitAt _ _ _ _ _ (h _ _ rfl)) fun v => by split <;> trivial
        · trivial
      · split <;> trivial
    · trivial
  | point x => exact hid (quiet_map _ (quiet_route x)).hides
  | «open» ℓ S ds salt sum terms =>
    refine hid ?_
    simp only [Steps.boxHost]
    split
    · split_ifs
      · trivial
      · exact Hides.bind (quiet_own _).hides fun y => by
          split
          · exact Hides.bind (quiet_notes _ _ _).hides fun _ => Hides.bind (Hides.bind (hides_showAt _ _) fun _ => trivial)
              fun _ => trivial
          · trivial
    · trivial
  | reveal ℓ n salt ds sum ctx M =>
    refine hid ?_
    simp only [Steps.boxHost]
    split
    · split_ifs
      · trivial
      · exact Hides.bind (quiet_own _).hides fun y => by
          split
          · exact Hides.bind (quiet_notes _ _ _).hides fun _ => Hides.bind (Hides.bind (hides_showAt _ _) fun _ => trivial)
              fun _ => trivial
          · trivial
    · trivial
  | finish ℓ ops => exact hid (quiet_own _).hides
  | answer ℓ n ops => exact hid (quiet_own _).hides
  | other p ctx M => exact hid (quiet_own _).hides
  | corrupt p => exact hid (Hides.bind (hides_fold _ s) fun t => (quiet_own _).hides)

/-! ## What the moves keep -/
theorem keyOk_put {s : Held P I} (hk : KeyOk s.2) {ℓ r r'} (e : s.2.runs ℓ = some r) {α : Type} {e' : Except Abort α}
    (k : Keeps P r (e', r')) : KeyOk (s.put ℓ r').2 := fun m q hq => by
  have hq' : update s.2.runs ℓ (some r') m = some q := hq
  by_cases c : m = ℓ
  · subst c
    obtain rfl := Option.some.inj ((update_self m (some r') s.2.runs).symm.trans hq')
    obtain ⟨kk, ek, lk⟩ := hk m r e
    exact ⟨kk, by rw [k.1.p]; exact ek, by rw [k.1.L, k.1.i]; exact lk⟩
  · exact hk m q ((update_of_ne c ..).symm.trans hq')
theorem keyOk_plain (J) (x : Move P I) (d : Desk P I U) (G : d.s.2.Good) (hk : KeyOk d.s.2) :
    Leaves (fun y => KeyOk y.2.s.2) (plain P I J x d) :=
  (leaves_plain (X := fun _ g => KeyOk g) J (keyOk_boxHost x d.s G hk)).mono fun _ h => h.1
theorem keyOk_host (J) (pick start : ℕ) (x : Move P I) (d : Desk P I U) (G : d.s.2.Good) (hk : KeyOk d.s.2) :
    Leaves (fun y => KeyOk y.2.s.2) (host P I J pick start x d) := by
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => hk) _)
  | offer p L i =>
    refine Leaves.map _ ((keyOk_plain _ _ d G hk).mono fun y hy => ?_)
    dsimp only
    split_ifs <;> exact hy
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    next r e =>
      split_ifs
      · refine Leaves.bind (leaves_boxed (leaves_via (keeps_open S ds salt sum terms r) _) ∅ d.b) fun y k => ?_
        split
        · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_
          show KeyOk (Desk.after _ _ _).s.2
          rw [(holds_after ..).2]; exact keyOk_put hk e (keeps_trans k (keeps_op y.1.2 (Except.ok ()) _))
        · show KeyOk (Desk.after _ _ _).s.2
          rw [(holds_after ..).2]; exact keyOk_put hk e k
      · exact keyOk_plain _ _ d G hk
    · exact keyOk_plain _ _ d G hk
  | commit ℓ => exact keyOk_plain _ _ d G hk
  | finish ℓ ops => exact Leaves.map _ ((keyOk_plain _ _ d G hk).mono fun y hy => by
      show KeyOk (Desk.raise _ _ _).s.2; rw [raise_s]; exact hy)
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    next r e =>
      refine Leaves.map (P := fun y : Except Abort Seed × Desk P I U => KeyOk y.2.s.2) _ ?_
      have k' : ∀ (c : Prop) (y : Except Abort Seed × Desk P I U), KeyOk y.2.s.2 →
          KeyOk (if y.1.isOk then y.2.record c ℓ n r.count else y.2).s.2 := fun c y hy => by
        split_ifs
        · rw [(record_sb y.2 c ℓ n r.count).1]; exact hy
        · exact hy
      split_ifs
      · refine (Leaves.bind (leaves_boxed (leaves_via (keeps_reveal n salt ds sum ctx M r) _) ∅ d.b) fun y k => ?_).mono
          fun y hy => k' _ y hy
        split
        · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_
          show KeyOk ((Desk.after _ _ _).raise _ _).s.2
          rw [raise_s, (holds_after ..).2]
          exact keyOk_put (s := (d.s.1, { d.s.2 with log := _ })) hk e (keeps_trans k (keeps_nonces y.1.2 (Except.ok ()) _))
        · show KeyOk (Desk.after _ _ _).s.2
          rw [(holds_after ..).2]; exact keyOk_put hk e k
      · exact Leaves.mono (P := fun y : (Move.reveal ℓ n salt ds sum ctx M : Move P I).Reply × Desk P I U => KeyOk y.2.s.2)
          (keyOk_plain J _ d G hk) fun y hy => k' _ y hy
    · exact keyOk_plain _ _ d G hk
  | answer ℓ n ops =>
    refine Leaves.bind (keyOk_plain _ _ d G hk) fun y hy => ?_
    split_ifs
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | corrupt p => exact Leaves.map _ ((keyOk_plain _ _ d G hk).mono fun y hy => by
      show KeyOk (Desk.raise _ _ _).s.2; rw [raise_s]; exact hy)
  | other p ctx M => exact keyOk_plain _ _ d G hk

/-- A clash is raised only for a run of the group, so a group is set. -/
def Desk.ClashOk (d : Desk P I U) : Prop := d.flag = .clash → d.grp.isSome
/-- The flag after a move that raises no clash. -/
def FlagFrom (d d' : Desk P I U) : Prop := (d'.flag = d.flag ∨ d'.flag = .lost) ∧ d'.grp = d.grp
theorem flagFrom_after (d : Desk P I U) (s b) : FlagFrom d (d.after s b) := by
  refine ⟨?_, by unfold Desk.after; exact raise_grp ..⟩
  unfold Desk.after; rw [raise_flag_eq]; dsimp only; split_ifs <;> simp
theorem FlagFrom.raise {d d' : Desk P I U} (h : FlagFrom d d') (c : Prop) : FlagFrom d (d'.raise c .lost) := by
  refine ⟨?_, (raise_grp ..).trans h.2⟩
  rw [raise_flag_eq]; split_ifs
  · exact .inr rfl
  · exact h.1
theorem FlagFrom.clashOk {d d' : Desk P I U} (h : FlagFrom d d') (ok : d.ClashOk) : d'.ClashOk := fun c => by
  rcases h.1 with e | e
  · rw [h.2]; exact ok (e ▸ c)
  · rw [e] at c; cases c
theorem flagFrom_plain (J) (x : Move P I) (d : Desk P I U) : Leaves (fun y => FlagFrom d y.2) (plain P I J x d) :=
  Leaves.map _ (Leaves.of_forall (fun _ => flagFrom_after ..) _)
theorem flagFrom_openTarget {ℓ S ds salt sum terms r} (d : Desk P I U) :
    Leaves (fun y => FlagFrom d y.2) (openTarget P I ℓ S ds salt sum terms r d) := by
  refine Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun y _ => ?_
  split
  · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_
    exact flagFrom_after _ _ _
  · exact flagFrom_after ..
theorem flagFrom_revealTarget {ℓ n salt ds sum ctx M r} (d : Desk P I U) :
    Leaves (fun y => FlagFrom d y.2) (revealTarget P I ℓ n salt ds sum ctx M r d) := by
  refine Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun y _ => ?_
  split
  · refine leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_
    exact (flagFrom_after ..).raise _
  · exact flagFrom_after ..
theorem clashOk_host (J) (pick start : ℕ) (x : Move P I) (d : Desk P I U) (ok : d.ClashOk) :
    Leaves (fun y => y.2.ClashOk) (host P I J pick start x d) := by
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => ok) _)
  | offer p L i =>
    refine Leaves.map _ ((flagFrom_plain _ _ d).mono fun y hy => ?_)
    dsimp only
    split_ifs with c c'
    · exact fun _ => rfl
    · exact fun cl => by have := hy.clashOk ok cl; rw [hy.2] at this; exact this
    · exact hy.clashOk ok
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    · split_ifs
      · exact (flagFrom_openTarget d).mono fun y h => h.clashOk ok
      · exact (flagFrom_plain _ _ d).mono fun y h => h.clashOk ok
    · exact (flagFrom_plain _ _ d).mono fun y h => h.clashOk ok
  | commit ℓ => exact (flagFrom_plain _ _ d).mono fun y h => h.clashOk ok
  | finish ℓ ops => exact Leaves.map _ ((flagFrom_plain _ _ d).mono fun y h => (h.raise _).clashOk ok)
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    next r e =>
      refine Leaves.map (P := fun y : Except Abort Seed × Desk P I U => y.2.ClashOk) _ ?_
      have k' : ∀ (y : Except Abort Seed × Desk P I U), FlagFrom d y.2 →
          (if y.1.isOk then y.2.record (start ≤ ℓ ∧ d.InGroup ℓ) ℓ n r.count else y.2).ClashOk := fun y hy => by
        split_ifs
        · intro cl
          unfold Desk.record at cl ⊢
          rw [raise_grp]
          rw [raise_flag_eq] at cl
          dsimp only at cl ⊢
          split_ifs at cl with c
          · obtain ⟨-, ⟨r', -, eg⟩⟩ := c.2.1
            rw [hy.2, eg]; rfl
          · exact hy.clashOk ok cl
        · exact hy.clashOk ok
      split_ifs
      · exact (flagFrom_revealTarget d).mono fun y h => k' y h
      · exact Leaves.mono (P := fun y : (Move.reveal ℓ n salt ds sum ctx M : Move P I).Reply × Desk P I U => FlagFrom d y.2)
          (flagFrom_plain J _ d) fun y h => k' y h
    · exact (flagFrom_plain _ _ d).mono fun y h => h.clashOk ok
  | answer ℓ n ops =>
    refine Leaves.bind ((flagFrom_plain _ _ d).mono fun y h => h.clashOk ok) fun y hy => ?_
    split_ifs
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | corrupt p => exact Leaves.map _ ((flagFrom_plain _ _ d).mono fun y h => (h.raise _).clashOk ok)
  | other p ctx M => exact (flagFrom_plain _ _ d).mono fun y h => h.clashOk ok
theorem fairOk_plain (J) (x : Move P I) (d : Desk P I U) : Leaves (fun y => y.2.FairOk) (plain P I J x d) :=
  Leaves.map _ (Leaves.of_forall (fun _ => fairOk_after _ _ _) _)
theorem FairOk.record {d : Desk P I U} (h : d.FairOk) (c : Prop) (ℓ n k : ℕ) : (d.record c ℓ n k).FairOk := by
  unfold Desk.record
  dsimp only
  refine FairOk.raise ?_ _ _
  exact h
theorem fairOk_host (J) (pick start : ℕ) (x : Move P I) (d : Desk P I U) (h : d.FairOk) :
    Leaves (fun y => y.2.FairOk) (host P I J pick start x d) := by
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => h) _)
  | offer p L i =>
    refine Leaves.map _ ((fairOk_plain _ _ d).mono fun y hy => ?_)
    dsimp only
    split_ifs <;> exact hy
  | «open» ℓ S ds salt sum terms =>
    simp only [host]
    split
    · split_ifs
      · refine Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun y _ => ?_
        split
        · exact leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => fairOk_after _ _ _
        · exact fairOk_after _ _ _
      · exact fairOk_plain _ _ d
    · exact fairOk_plain _ _ d
  | commit ℓ => exact fairOk_plain _ _ d
  | finish ℓ ops => exact Leaves.map _ ((fairOk_plain _ _ d).mono fun y hy => FairOk.raise hy _ _)
  | reveal ℓ n salt ds sum ctx M =>
    simp only [host]
    split
    next r e =>
      refine Leaves.map (P := fun y : Except Abort Seed × Desk P I U => y.2.FairOk) _ ?_
      have k' : ∀ (y : Except Abort Seed × Desk P I U), y.2.FairOk →
          (if y.1.isOk then y.2.record (start ≤ ℓ ∧ d.InGroup ℓ) ℓ n r.count else y.2).FairOk := fun y hy => by
        split_ifs
        · exact FairOk.record hy _ _ _ _
        · exact hy
      split_ifs
      · refine (Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun y _ => ?_).mono fun y hy => k' y hy
        split
        · exact leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ =>
            FairOk.raise (fairOk_after _ _ _) _ _
        · exact fairOk_after _ _ _
      · exact Leaves.mono (P := fun y : (Move.reveal ℓ n salt ds sum ctx M : Move P I).Reply × Desk P I U => y.2.FairOk)
          (fairOk_plain J _ d) fun y hy => k' y hy
    · exact fairOk_plain _ _ d
  | answer ℓ n ops =>
    refine Leaves.bind (fairOk_plain _ _ d) fun y hy => ?_
    split_ifs
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | corrupt p => exact Leaves.map _ ((fairOk_plain _ _ d).mono fun y hy => FairOk.raise hy _ _)
  | other p ctx M => exact fairOk_plain _ _ d

/-! ## One move -/
theorem Veiled.Backs.mono' {X X' : Set Label} (hX : X ⊆ X') {a : Handle P U} {t : Box P U} {K L}
    (h : Veiled.Backs X a t K L) : Veiled.Backs X' a t K L :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun m e => hX (h.2.2.2.2 m e)⟩
theorem raise_withb (d : Desk P I U) (X : Box P U) (c : Prop) (f : Flag) :
    ({ d with b := X } : Desk P I U).raise c f = { d.raise c f with b := X } := by
  unfold Desk.raise; split_ifs <;> rfl
theorem record_withb (d : Desk P I U) (X : Box P U) (c : Prop) (ℓ n k : ℕ) :
    ({ d with b := X } : Desk P I U).record c ℓ n k = { d.record c ℓ n k with b := X } := by
  unfold Desk.record Desk.raise Desk.InGroup
  dsimp only
  split_ifs <;> rfl
theorem fixed_leaves {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {Q : α → Prop} {p : Prog Z V α} (hp : Leaves Q p) :
    ∀ y ∈ (fixed g p).support, Q y := by
  induction p with
  | ret a => intro y hy; rw [show fixed g (Prog.ret a) = PMF.pure a from rfl, PMF.support_pure] at hy; rw [hy]; exact hp
  | draw q k ih =>
    intro y hy
    rw [show fixed g (Prog.draw q k) = q.bind fun b => fixed g (k b) from rfl, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, -, hb⟩ := hy
    exact ih b (hp b) y hb
  | ask z k ih => intro y hy; exact ih (g z) (hp (g z)) y hy
theorem ran_gives (W : Widths) (γ : (z : All P I) → All.Ans P I z) (s : ℕ) {α : Type} {Q : α → Prop} {p : Low P I α}
    (hp : Leaves Q p) (t : Signers P) : ∀ y ∈ (ran U W γ s p t).support, Q y.1 :=
  fixed_leaves γ (leaves_out hp _ t)
/-- The labels of run `u`'s commitments. -/
def runLabels (u : ℕ) (d : Desk P I U) : Set Label := {x | ∃ r, d.s.2.runs u = some r ∧ ∃ k, labelOf r k = some x}
theorem backs_run {u : ℕ} {a : Handle P U} (ha : a.1.val = u) {d : Desk P I U} (ok : d.Ok) {K L}
    (h : Veiled.Backs Set.univ a d.b K L) : Veiled.Backs (runLabels u d) a d.b K L := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun m e => ?_⟩
  obtain ⟨-, r, er, lr⟩ := ok.2 a m e
  exact ⟨r, ha ▸ er, _, lr⟩
/-- A point of the adversary leaves the box as it was. -/
theorem route_same (J : Set (Handle P U)) (x : Point I.PK P.b) (b : Box P U) :
    Leaves (fun y => y.2 = b) (boxed P I U J (Steps.route P I U x) b) := by
  cases x <;> first
    | exact Leaves.bind (leaves_via (Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)) _) fun y hy => hy
    | exact Leaves.bind (Leaves.map _ (Leaves.of_forall (fun _ => rfl) _)) fun y hy => hy
end Nilas.U
