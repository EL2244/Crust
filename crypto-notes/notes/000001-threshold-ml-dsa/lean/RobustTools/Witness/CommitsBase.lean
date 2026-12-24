import RobustTools.Proof.Commits
import SeedEngine.Proof.ChainTable
/-! A small setting for commit and reveal at real sizes, and rules to follow a caller through the steps. -/
noncomputable section
namespace RobustTools.Witness.Commit
open Finset Function Classical Common Committing Proof.Commit
open scoped ENNReal

/-- Three holders, of which the last is corrupt, one key, one ring of 256 bits, digests of 512 bits, and salts of the given type. -/
abbrev toy (Salt : Type) [Fintype Salt] [Nonempty Salt] : Committing (Fin 3) where
  Key := Unit
  Blind := Unit
  Rg := Unit
  Salt := Salt
  Dg := Fin 512 → Bool
  V _ := Fin 256 → ZMod 2
  corrupt := {2}
  least := 2 ^ 256
  large _ := by simp

section Runs
variable {H : Type} [Fintype H] {S : Committing H} {α β : Type}
/-- A host for the acts of a caller. -/
abbrev Host (S : Committing H) := (x : S.Act S.Goal) → S.State → S.Code (x.Ans (Sums S) × S.State)
/-- The chance that the caller returns a true proposition. -/
def chance (host : Host S) (A : Caller S Prop) : ℝ≥0∞ := mean (S.oracle.law (A.serve host (.start S))) fun r => ind r.1
/-- One act of a caller. -/
def act (x : S.Act S.Goal) : Caller S (x.Ans (Sums S)) := call x

/-- Each result under the function `h` meets `P`. -/
def Always (h : S.Hash → S.Dg) (p : S.Code α) (P : α → Prop) : Prop := ∀ r ∈ (fixed h p).support, P r
variable {h : S.Hash → S.Dg} {host : Host S}
omit [Fintype H] in
theorem always_pure {a : α} {P : α → Prop} (e : P a) : Always h (pure a) P := fun _ hr => (PMF.mem_support_pure_iff _ _).1 hr ▸ e
omit [Fintype H] in
theorem always_act {x : S.Act S.Goal} {k : x.Ans (Sums S) → Caller S α} {s : S.State} {P : α × S.State → Prop}
    (e : Always h (host x s) fun r => Always h ((k r.1).serve host r.2) P) : Always h ((act x >>= k).serve host s) P := fun r hr => by
  rw [act, serve_seq, serve_call, fixed_seq, PMF.mem_support_bind_iff] at hr
  obtain ⟨a, ha, hr⟩ := hr
  exact e a ha r hr
omit [Fintype H] in
theorem always_hash {z : S.Hash} {s : S.State} {P : S.Dg × S.State → Prop} (e : P (h z, s)) : Always h ((·, s) <$> call z) P :=
  always_pure (h := h) e
omit [Fintype H] in
theorem always_draw {s : S.State} {κ j a y} {P : Option S.Dg × S.State → Prop}
    (e : ∀ d, P (some (h (point s κ j a y d)), sealed s κ j a y d)) : Always h (s.draw κ j a y) P := fun r hr => by
  obtain ⟨u, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨salt, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  exact (PMF.mem_support_pure_iff _ _).1 hr ▸ e (u, salt)
theorem always_commit {b} {s : S.State} {κ j a y} {P : Option S.Dg × S.State → Prop} (c : s.Open κ j a ∧ ¬ s.Split κ a ∧ y.Ok)
    (e : ∀ d, P (some (h (point s κ j a y d)), sealed s κ j a y d)) : Always h (steps b (.commit κ j a y) s) P := by
  rw [steps, if_pos c]; exact always_draw e
/-- The list gives the root under `h` and sums to zero. -/
def Gives (h : S.Hash → S.Dg) (κ : S.Key) (a : S.Frame) (ρ : S.Dg) (E : H → S.Entry × S.Salt) : Prop :=
  h (.root κ fun l => if l ∈ a.P then some (h (.commit κ l (E l).1 (E l).2)) else none) = ρ ∧ ∀ c ∈ a.rings, ∑ l ∈ a.P, (E l).1 c = 0
theorem always_test {b} {s : S.State} {κ j E x ρ} {P : Option Prop × S.State → Prop} (hx : s.seat κ j = some x) (r : x.root = some ρ)
    (c : ¬ x.listed ∧ ¬ x.gone) (e : P (some (Gives h κ x.frame ρ (update E j (x.m, x.salt)) ∧ (b → s.May κ x)),
      s.put κ j { x with listed := True })) : Always h (s.test κ b j E) P := by
  rw [test_yes hx r c, Always, Prog.map_eq, ← Prog.bind_eq, fixed_seq, fits, fixed_seq, fixed_leaves, PMF.pure_bind]
  simp only [Finset.mem_toList]
  exact fun r hr => by
    obtain ⟨_, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
    exact (PMF.mem_support_pure_iff _ _).1 hr ▸ e

theorem always_list (b : Prop) {s : S.State} {κ j E x ρ} {k : Option Prop → Caller S α} {P : α × S.State → Prop}
    (hh : host (.list κ j E) s = s.test κ b j E) (hx : s.seat κ j = some x) (r : x.root = some ρ) (c : ¬ x.listed ∧ ¬ x.gone)
    (e : Always h ((k (some (Gives h κ x.frame ρ (update E j (x.m, x.salt)) ∧ (b → s.May κ x)))).serve host
      (s.put κ j { x with listed := True })) P) : Always h ((act (.list κ j E) >>= k).serve host s) P :=
  always_act (hh ▸ always_test hx r c e)

theorem mean_of_always {A : Caller S Prop} {c : ℝ≥0∞} (e : ∀ h, Always h (A.serve host (.start S)) fun r => ind r.1 = c) :
    chance host A = c := by
  rw [chance, oracle, Env.mean_law]
  refine (mean_pure _ _).trans ((mean_congr _ fun r hr => ?_).trans (mean_const _ c))
  exact e (fun z => (r.2 z).getD (Classical.arbitrary _)) _ ((SeedEngine.Proof.Chain.support_fixed _ _ r hr).2 _ fun z a e => by simp [e])
end Runs

/-- All three holders send, in the one ring. -/
abbrev whole {Salt : Type} [Fintype Salt] [Nonempty Salt] : (toy Salt).Frame := ⟨univ, univ, ()⟩
/-- The last commit fixes the honest sum to zero. -/
abbrev fixing {Salt : Type} [Fintype Salt] [Nonempty Salt] : (toy Salt).Goal := fun _ => some (0, ⊥)
/-- The last commit leaves the honest sum uniform, as a tested wire that is not zero does. -/
abbrev loose {Salt : Type} [Fintype Salt] [Nonempty Salt] : (toy Salt).Goal := fun _ => none

theorem honest_set : (univ : Finset (Fin 3)) \ {2} = {0, 1} := by decide
theorem small (a b c : ℕ) (ha : a ≤ 100) (hb : b ≤ 100) (hc : c ≤ 100) :
    (a : ℝ≥0∞) / (2 ^ 256 : ℕ) + b / (2 ^ 256 : ℕ) + c ^ 2 / (2 ^ 512 : ℕ) < 1 := by
  have one (x y : ℕ) (h : 4 * x ≤ y) : (x : ℝ≥0∞) / y ≤ 1 / 4 := by
    rcases Nat.eq_zero_or_pos x with rfl | p
    · simp
    · rw [ENNReal.div_le_iff (by simp; omega) (by simp), one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      exact_mod_cast (mul_comm 4 x ▸ h)
  calc _ ≤ 1 / 4 + 1 / 4 + 1 / 4 := add_le_add (add_le_add (one _ _ (by omega)) (one _ _ (by omega)))
        (by rw [← Nat.cast_pow]; exact one _ _ (le_trans (by nlinarith : _ ≤ 40000) (le_trans (by norm_num : _ ≤ 2 ^ 16) (Nat.pow_le_pow_right two_pos (by norm_num)))))
    _ < 1 := by
      rw [← ENNReal.add_div, ← ENNReal.add_div, ENNReal.div_lt_iff (by simp) (by simp)]; norm_num
end RobustTools.Witness.Commit
