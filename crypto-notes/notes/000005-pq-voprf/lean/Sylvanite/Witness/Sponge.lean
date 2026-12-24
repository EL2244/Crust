import Sylvanite.Proof.Math.Sponge.Hat
/-! Distinguishers that show what indifferentiability needs. -/
open ENNReal
namespace Sylvanite.Sponge
open Final PMF
variable {M R C α : Type} (S : Sponge M R C)

theorem eval_walk (π : Equiv.Perm (R × C)) (p : List R) (s : R × C) :
    (S.walk p s).eval (S.world π) = PMF.pure (p.foldl (fun s b => π (S.xor s.1 b, s.2)) s) := by
  induction p generalizing s with
  | nil => rfl
  | cons b p ih => exact ih _

private theorem cost_walk' (p : List R) (s : R × C) : (S.walk p s).Cost S.calls p.length := by
  induction p generalizing s with
  | nil => exact .pure ..
  | cons b p ih => exact Comp.Cost.query' ih (by simp [calls, add_comm])

variable [DecidableEq M] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] [DecidableEq R]
  [DecidableEq C] {l : ℕ}

/-- Computes the hash of `m` through the permutation and compares it with the oracle's answer. -/
def compare (m : M) : Prog M R C Bool :=
  (S.walk (S.pad m) S.iv).bind fun s => .query (.inr m) fun a : R => .pure (decide (a = s.1))

omit [DecidableEq M] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] [DecidableEq C] in
theorem cost_compare (m : M) : (S.compare m).Cost S.calls (2 * (S.pad m).length) :=
  (S.cost_walk' _ _).bind' (fun _ => .query _ _ 0 fun _ => .pure ..) (by simp [calls, two_mul])

omit [DecidableEq M] [Nonempty R] [Nonempty C] in
theorem rpm_compare (m : M) : S.rpm.run (S.compare m) = PMF.pure true := by
  rw [show S.rpm.run (S.compare m) = _ from S.model_run _ _]
  simp only [compare, ← Comp.bind_def, Comp.eval_bind, eval_walk, pure_bind, Comp.eval_query,
    Comp.eval_pure]
  exact (congrArg _ (funext fun π => congrArg PMF.pure (decide_eq_true rfl))).trans (bind_const ..)

section
omit [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq R]
variable {τ : Type} (h : PermQ (R × C) → τ → Comp M (fun _ => R) ((R × C) × τ))

theorem extend_run (t₀ : τ) (c : Prog M R C α) :
    ((rom M fun _ => R).extend (RE := fun _ => R × C) h t₀ fun _ => 1).run c = (Comp.run
      ((rom M fun _ => R).extend (RE := fun _ => R × C) h t₀ fun _ => 1).step c (t₀, [])).map Prod.fst :=
  (congrArg (PMF.bind · _) (PMF.pure_map ..)).trans (PMF.pure_bind ..)

theorem pr_fresh {t₀ t : τ} {L : Log M fun _ => R} {m : M} {k : R → Prog M R C α} (E)
    (hm : L.get m = none) :
    Pr (Comp.run ((rom M fun _ => R).extend (RE := fun _ => R × C) h t₀ fun _ => 1).step
      (.query (.inr m) k : Prog M R C α) (t, L)) E = Ex (uniformOfFintype R) fun a => Pr (Comp.run
        ((rom M fun _ => R).extend (RE := fun _ => R × C) h t₀ fun _ => 1).step (k a)
        (t, ⟨m, a⟩ :: L)) E :=
  (pr_bind_ex ..).trans ((ex_map ..).trans
    ((congrArg (Ex · _) (ro_of_none (unif fun _ => R) hm)).trans (ex_map ..)))
end

theorem ex_guess {R σ : Type} [Fintype R] [Nonempty R] [DecidableEq R] (z : R) (s : R → σ) :
    (Ex (uniformOfFintype R) fun a => Pr (PMF.pure (decide (a = z), s a)) fun o => o.1 = true) =
      (Fintype.card R : ℝ≥0∞)⁻¹ := by
  rw [Ex, tsum_eq_single z]
  · simp
  · intro a ha; simp [ha]

omit [Fintype C] [Nonempty C] [DecidableEq C] in
/-- A simulator that never asks the oracle passes the comparison with probability `1 / |R|`. -/
theorem blind_compare {τ : Type} (h : PermQ (R × C) → τ → Comp M (fun _ => R) ((R × C) × τ))
    (hq : ∀ q t, (h q t).QBound 0) (t₀ : τ) (m : M) :
    Pr (((rom M fun _ => R).extend (RE := fun _ => R × C) h t₀ fun _ => 1).run (S.compare m))
      (· = true) = (Fintype.card R : ℝ≥0∞)⁻¹ := by
  set X := (rom M fun _ => R).extend (RE := fun _ => R × C) h t₀ fun _ => 1
  have walk : ∀ p s t, ∀ o ∈ (Comp.run X.step (S.walk p s) (t, [])).support, o.2.2 = [] := by
    intro p
    induction p with
    | nil => intro s t o ho; obtain rfl := (mem_support_pure_iff ..).1 ho; rfl
    | cons b p ih =>
      intro s t o ho
      obtain ⟨u, hu, ho⟩ := (mem_support_bind_iff ..).1 ho
      obtain ⟨⟨v, L⟩, hv, rfl⟩ := (mem_support_map_iff ..).1 hu
      obtain rfl : L = [] :=
        List.length_eq_zero_iff.1 (Nat.le_zero.1 (run_ro_length _ (hq _ _) [] _ hv))
      exact ih _ _ o ho
  rw [extend_run, Privacy.Pr_map, compare, ← Comp.bind_def]
  refine (congrArg (Pr · _) (Comp.run_bind ..)).trans ?_
  rw [pr_bind_ex]
  refine (ex_congr _ ?_).trans (ex_const _ _)
  rintro ⟨s, t, L⟩ ho
  obtain rfl : L = [] := walk _ _ _ _ ho
  exact (pr_fresh h _ rfl).trans (ex_guess ..)

/-- Blocks absorbed as they are, with no capacity. -/
def flat (xor : R → R → R) (h : ∀ a b, xor a (xor a b) = b) (iv : R) : Sponge (R × List R) R Unit where
  xor := xor
  xor_xor := h
  iv := (iv, ())
  pad m := m.1 :: m.2
  pad_ne _ := nofun
  unpad | [] => none | b :: p => some (b, p)
  unpad_iff := by rintro (_ | ⟨b, p⟩) ⟨b', p'⟩ <;> simp [eq_comm]

/-- Four hash queries that steer two messages to the same state. -/
def collide (xor : R → R → R) (b b' : R) : Prog (R × List R) R Unit Bool :=
  .query (.inr (b, [])) fun a : R => .query (.inr (b', [])) fun a' : R =>
  .query (.inr (b, [xor a b])) fun u : R => .query (.inr (b', [xor a' b])) fun v : R =>
  .pure (decide (v = u))

omit [Nonempty R] in
theorem rpm_collide (xor : R → R → R) (h iv) (b b' : R) :
    (flat xor h iv).rpm.run (collide xor b b') = PMF.pure true := by
  rw [show (flat xor h iv).rpm.run (collide xor b b') = _ from model_run _ _ _]
  refine (congrArg _ (funext fun π => congrArg PMF.pure (decide_eq_true ?_))).trans (bind_const ..)
  simp [world, hash, absorb, flat, h]

/-- Without capacity no simulator helps: a random oracle collides with probability `1 / |R|`. -/
theorem rom_collide {τ : Type} (xor : R → R → R) {b b' : R} (hb : b ≠ b')
    (h : PermQ (R × Unit) → τ → Comp (R × List R) (fun _ => R) ((R × Unit) × τ)) (t₀ : τ) :
    Pr (((rom _ fun _ => R).extend (RE := fun _ => R × Unit) h t₀ fun _ => 1).run (collide xor b b'))
      (· = true) = (Fintype.card R : ℝ≥0∞)⁻¹ := by
  rw [extend_run, Privacy.Pr_map]
  refine (pr_fresh h _ rfl).trans ((ex_congr _ fun a _ => ?_).trans (ex_const ..))
  refine (pr_fresh h _ ?_).trans ((ex_congr _ fun a' _ => ?_).trans (ex_const ..))
  · simp [Log.get_eq_none, hb.symm]
  refine (pr_fresh h _ ?_).trans ((ex_congr _ fun u _ => ?_).trans (ex_const ..))
  · simp [Log.get_eq_none]
  refine (pr_fresh h _ ?_).trans (ex_guess ..)
  simp [Log.get_eq_none, hb.symm]

end Sylvanite.Sponge
