import RobustTables.Witness.Controls.First

/-! # Control: a leaf needs its salt

With no salt the root of a batch follows from the Commits, so two calls of the oracles test a guess of a Commit before it is sent. -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (bits)
open MoulinTables.Wire.Witness.Controls (fixed_each)
variable {p : Profile} {X : Firm p}

/-- The Commit that `j` forms for the attempt `a`. -/
def commitOf (G : Fix X) (C' : Finset p.Party) (key : Key) (m : Named X.R) (x : Nonce p.seeds) (a : Name) (j : p.Party) : Sent :=
  let c := claimed C' m a x.x x.mask (G.ahead (.inr a)) j
  X.cut (X.commitTerms key.1.2 a j c.μ (G.ahead (.inl (.noise a j c.η c.shares)))
    fun l => if l ∈ (members a).erase j then G.ahead (.inl (.pad a s(j, l) (c.keys l))) else 0)
/-- The root over one leaf. -/
def rootOf (G : Fix X) (a b : Name) (j : p.Party) (s : Salt) (m : Sent) : Dig := G.ahead (.inl (.root b j [G.ahead (.inl (.leaf a j s m))]))
/-- No other salt and Commit give the root of the guess under the salt 0. -/
def Apart (G : Fix X) (a b : Name) (j : p.Party) (guess : Sent) : Prop := ∀ s m, rootOf G a b j s m = rootOf G a b j 0 guess → s = 0 ∧ m = guess
/-- The lock, and the test of a guess against the root. -/
def tests (j : p.Party) (a b : Name) (guess : Sent) : X.Player Prop := do
  let t ← act (.lock j b); let d : Dig ← act (.ask (.leaf a j 0 guess)); let t' : Dig ← act (.ask (.root b j [d]))
  pure (t = some t')

variable {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {F : X.Front} {W : X.Held} {V : Vault p} {j : p.Party} {a b : Name} {guess : Sent}
theorem fixed_lock (h : F.MayLock C j b) (one : X.leaves b j = [a]) : let m := commitOf G C' key (F.at' (some (.attempt a))) (V.nonces a) a j
    fixed G.all (moveBy r C C' Q key (.lock j b) (F, W, V)) = (if r.salt then unif Salt else pure 0).map fun s =>
      (some (rootOf G a b j s m), { F.move j b .locked with formed := update F.formed j (update (F.formed j) a (s, m)) }, W, V) := by
  have e (c : X.Claimed) : fixed G.all (remake Firm.early key.1.2 a j c) = .pure (X.cut (X.commitTerms key.1.2 a j c.μ (G.ahead (.inl (.noise a j c.η c.shares)))
      fun l => if l ∈ (members a).erase j then G.ahead (.inl (.pad a s(j, l) (c.keys l))) else 0)) := by
    rw [remake, fixed_bind]
    refine (PMF.pure_bind _ _).trans ?_
    rw [fixed_bind, fixed_each (a := fun l => if l ∈ (members a).erase j then G.ahead (.inl (.pad a s(j, l) (c.keys l))) else 0) _ fun l => by
      split_ifs <;> rfl, PMF.pure_bind]
    rfl
  have t : fixed G.all (truth C' F V a j) = .pure (claimed C' (F.at' (some (.attempt a))) a (V.nonces a).x (V.nonces a).mask (G.ahead (.inr a)) j) := rfl
  have k (z : X.Early) : fixed G.all (Firm.early z) = .pure (G.ahead (.inl z)) := rfl
  have k₁ (s m) := k (.leaf a j s m)
  have k₂ (l) := k (.root b j l)
  simp only [moveBy, if_pos h, one, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, fixed_bind, t, e, PMF.pure_bind, fixed_sample, k₁, k₂, fixed_pure,
    PMF.bind_bind]
  rfl
theorem fixed_tests (h : F.MayLock C j b) (one : X.leaves b j = [a]) : let m := commitOf G C' key (F.at' (some (.attempt a))) (V.nonces a) a j
    (fixed G.all (runBy r C C' Q key (tests j a b guess) (F, W, V))).map (fun y => (y.1, y.2.1.formed j a)) =
      (if r.salt then unif Salt else pure 0).map fun s => (rootOf G a b j s m = rootOf G a b j 0 guess, s, m) := by
  intro m
  rw [tests, runBy, serve_seq, fixed_bind]
  refine (congrArg (fun z => PMF.map _ (PMF.bind z _)) ((congrArg _ (run_act ..)).trans (fixed_lock h one))).trans ?_
  rw [PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun s => (PMF.pure_map _ _).trans ?_)
  simp only [update_self, Option.some.injEq]; rfl
theorem salt_rare (s : Salt) : (unif Salt).toOuterMeasure {t | t = s} = .ofReal (bits 256) := by
  rw [Set.setOf_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    bits, Real.rpow_neg two_pos.le, show (256 : ℝ) = (256 : ℕ) by norm_num, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow two_pos.le]
  norm_num

/-- **From a stated state: with no salt, two calls test a guess of the Commit.** Party `j` may lock a batch in which it has one leaf, and the oracles have no
collision with the guess. With no salt the test holds just if the guess is the Commit that `j` has formed. Under the true rule the salt is uniform, and the test
holds with a chance of `2^-256` at most, also on the true Commit. -/
theorem salt_needed (h : F.MayLock C j b) (one : X.leaves b j = [a]) (apart : Apart G a b j guess) :
    (∀ y ∈ (fixed G.all (runBy { salt := False } C C' Q key (tests j a b guess) (F, W, V))).support, (y.1 ↔ (y.2.1.formed j a).2 = guess) ∧
      (y.2.1.formed j a).2 = commitOf G C' key (F.at' (some (.attempt a))) (V.nonces a) a j) ∧
    (fixed G.all (Firm.move C C' Q key (.lock j b) (F, W, V))).map (fun y => (y.2.1.formed j a).1) = unif Salt ∧
    (fixed G.all (runBy {} C C' Q key (tests j a b guess) (F, W, V))).toOuterMeasure {y | y.1} ≤ .ofReal (bits 256) := by
  refine ⟨fun y hy => ?_, ?_, ?_⟩
  · have m := (PMF.mem_support_map_iff (fun y : Prop × X.State => (y.1, y.2.1.formed j a)) _ _).2 ⟨y, hy, rfl⟩
    rw [fixed_tests h one, if_neg id, PMF.mem_support_map_iff] at m
    obtain ⟨s, hs, e⟩ := m
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hs
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [← e₁, ← e₂]
    exact ⟨⟨fun z => (apart _ _ z).2, fun z => congrArg _ z⟩, rfl⟩
  · rw [← moveBy_all, fixed_lock h one, if_pos trivial, PMF.map_comp]
    simp only [comp_def, update_self]; exact PMF.map_id _
  · have m := congrArg (fun z : PMF (Prop × Salt × Sent) => z.toOuterMeasure {y | y.1}) (fixed_tests (r := {}) (C' := C') (Q := Q) (G := G) (key := key) (W := W)
      (V := V) (guess := guess) h one)
    simp only [PMF.toOuterMeasure_map_apply, if_true] at m
    exact (le_of_eq m).trans (salt_rare 0 ▸ MeasureTheory.measure_mono fun s hs => (apart _ _ hs).1)

/-- The items of batch 0, its lock and the test of a guess. -/
def guessing (j : p.Party) (guess : Sent) : X.Player Prop := do let _ ← firstItems; tests j 0 0 guess
theorem Threes.leaves (h : Threes X) (hj : j ∈ members a) : X.leaves a j = [a] := by simp [Firm.leaves, h.attempts, hj]
/-- **Played from the first state.** Let `j` be an honest member of attempt 0, and let the oracles have no collision with the guess. With no salt the test holds
at an end just if the guess is the Commit that `j` has formed. In the game it holds with a chance of `2^-256` at most. -/
theorem salt_played (three : Threes X) (hj : j ∉ C ∧ j ∈ members 0) (hk : KeyTest key.2) (apart : Apart G 0 0 j guess) :
    (∀ y ∈ (fixed G.all (runBy { salt := False } C C' Q key (guessing j guess) ({}, {}, {}))).support, y.1 ↔ (y.2.1.formed j 0).2 = guess) ∧
    (fixed G.all (played C C' Q key (guessing j guess))).toOuterMeasure {y | y.1} ≤ .ofReal (bits 256) := by
  refine ⟨ends_then (P := fun t s => t ↔ (s.1.formed j 0).2 = guess) (firstItems_ends hk) fun _ F W V h y hy =>
    ((salt_needed (h.mayLock three hj.1) (three.leaves hj.2) apart).1 y hy).1, ?_⟩
  rw [← runBy_all, guessing, runBy, serve_seq, fixed_bind, ← mean_ind, mean_bind]
  refine mean_le _ fun y hy => ?_
  rw [mean_ind]
  exact (salt_needed ((firstItems_ends hk y hy).mayLock three hj.1) (three.leaves hj.2) apart).2.2
/-- **Witness.** Some oracles have no collision with a guess that is the true Commit at some end, where the test then holds. -/
theorem salt_met (three : Threes X) (hj : j ∉ C ∧ j ∈ members 0) (hk : KeyTest key.2) (G₀ : Fix X) : ∃ (G : Fix X) (guess : Sent), Apart G 0 0 j guess ∧
    ∃ y ∈ (fixed G.all (runBy { salt := False } C C' Q key (guessing j guess) ({}, {}, {}))).support, y.1 := by
  obtain ⟨-, x, -, hx, -⟩ := sure_items p key
  let guess := commitOf G₀ C' key {} x 0 j
  let G : Fix X := { G₀ with ahead := fun
    | .inl (.leaf _ _ s m) => if s = 0 ∧ m = guess then 0 else 1 | .inl (.root _ _ l) => l.headD 0 | z => G₀.ahead z }
  have apart : Apart G 0 0 j guess := fun s m e => by
    by_contra c
    simp only [rootOf, G, if_neg c, and_self, if_true, List.headD_cons] at e
    exact absurd (show (1 : Fin 256) = 0 from congrFun e 0) (by decide)
  obtain ⟨⟨e, F, W, V⟩, hs, hV⟩ := firstItems_reaches (r := { salt := False }) (C := C) (C' := C') (Q := Q) (G := G) hk hx
  have h := firstItems_ends hk _ hs
  obtain ⟨y, hy⟩ := (fixed G.all (runBy { salt := False } C C' Q key (tests j 0 0 guess) (F, W, V))).support_nonempty
  have t := (salt_needed (h.mayLock three hj.1) (three.leaves hj.2) apart).1 y hy
  refine ⟨G, guess, apart, y, mem_seq.2 ⟨_, hs, hy⟩, t.1.2 (t.2.trans ?_)⟩
  rw [show F.at' (some (.attempt 0)) = {} from h.zero _, show V.nonces 0 = x from hV]; rfl

end RobustTables.Witness.Controls
