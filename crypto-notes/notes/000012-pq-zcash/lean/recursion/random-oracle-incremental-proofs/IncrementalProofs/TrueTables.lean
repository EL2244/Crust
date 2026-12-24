import IncrementalProofs.GeneralTightness
import IncrementalProofs.BlockCube
import IncrementalProofs.RunFamilies
/-! The true tables of a call of Batch, as configurations of one run. -/
open Classical Finset
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
variable {Cf Cq : Type} [AddCommGroup Cf] [Module K Cf] [AddCommGroup Cq] [Module K Cq]

theorem num_lt : ∀ {m : ℕ} (t : Fin m → Bool), num t < 2 ^ m
  | 0, _ => by simp [num]
  | m+1, t => by have := num_lt (Fin.tail t); rw [num, pow_succ]; split_ifs <;> omega
theorem num_surj : ∀ (m s : ℕ), s < 2 ^ m → ∃ t : Fin m → Bool, num t = s
  | 0, s, h => ⟨Fin.elim0, by simp [num] at *; omega⟩
  | m+1, s, h => by
      obtain ⟨t, ht⟩ := num_surj m (s / 2) (by rw [pow_succ] at h; omega)
      refine ⟨Fin.cons (decide (s % 2 = 1)) t, ?_⟩
      simp only [num, Fin.cons_zero, Fin.tail_cons, ht, decide_eq_true_eq]; split_ifs <;> omega
theorem num_toB {lam n : ℕ} (p : Row lam (n+1)) :
    num (toB (n+1) p) = num p.1 + num (toB n p.2) * 2 ^ lam := by
  rw [← num_merge _ lam (bits lam (n+1)) rfl]; congr 1
  funext i
  refine Fin.addCases (m := lam) (n := bits lam n) (fun i => ?_) (fun i => ?_) i
  · simp [toB, merge]
  · simp [toB, merge]

def Ch.io {dx lam t : ℕ} : ∀ {n}, Ch K dx lam t n → Row lam n → Row lam t
  | _, .nil, y => y
  | _, .snoc c _ ph _, y => c.io (ph y)
theorem Ch.io_plus {dx lam t : ℕ} : ∀ {n} (c : Ch K dx lam t n) (p : Row lam (n+1)),
    c.plus.io p = (p.1, c.io p.2)
  | _, .nil, _ => rfl
  | _, .snoc c _ ph _, p => c.io_plus (p.1, ph p.2)

namespace Sys
variable {S : Sys K Cf Cq} {I : Type}
theorem L_eq : S.L = 2 ^ S.lam := by
  have := Fintype.card_congr S.num; simpa using this.symm
theorem L_pow (j : ℕ) : S.L ^ j = 2 ^ bits S.lam j := by rw [L_eq, bits_eq, ← pow_mul, mul_comm]

/-- (1,row_t) on the run from c0 i -/
def rowT (S : Sys K Cf Cq) (j0 : ℕ) (c0 : I → Cf) (i : I) (t : Fin (bits S.lam j0) → Bool) : K × Cf × Cf :=
  (1, S.F^[IncrementalProofs.num t] (c0 i), S.F^[IncrementalProofs.num t + 1] (c0 i))
/-- the true table of Batch(j,io,..) -/
def tab (c0 : I → Cf) {t n : ℕ} (c : Ch K S.dx S.lam t n) (j : ℕ) (i : I) (y : S.R n) : Cf × Cf :=
  (S.F^[IncrementalProofs.num (toB t (c.io y)) * S.L ^ j] (c0 i),
    S.F^[S.L ^ j] (S.F^[IncrementalProofs.num (toB t (c.io y)) * S.L ^ j] (c0 i)))
variable [Module.Finite K Cf] {c0 : I → Cf}

theorem tab_valid {t n j : ℕ} (c : Ch K S.dx S.lam t n) (i : I) : S.Valid j (tab c0 c j i) :=
  fun _ => rfl
theorem tab_snoc {t n n' j : ℕ} (c : Ch K S.dx S.lam t n) (h : n' ≤ n) (ph φ) :
    tab c0 (c.snoc h ph φ) j = fun i y => tab c0 c j i (ph y) := rfl
def HNum (S : Sys K Cf Cq) : Prop := ∀ d, (S.num d : ℕ) = IncrementalProofs.num d
theorem tab_plus (H : S.Hyp) (hn : S.HNum) {t n j : ℕ} (c : Ch K S.dx S.lam t n) (i : I) :
    tab c0 c.plus j i = S.plusT fun y => S.Mrow j (tab c0 c (j+1) i y) := by
  funext p
  have a : (tab c0 c.plus j i p).1 = (S.blk (S.Mrow j (tab c0 c (j+1) i p.2)) p.1).1 := by
    rw [blk_M]; simp only [tab]
    rw [c.io_plus, num_toB (n := t) (p.1, c.io p.2), ← Function.iterate_add_apply, hn, ← L_eq]; congr 1; ring
  refine Prod.ext a ?_
  have := (star_row j (S.Mrow j (tab c0 c (j+1) i p.2))).2 (by rw [dd_M H]; exact ⟨rfl, rfl⟩) p.1
  rw [← a] at this; exact this.symm

def gam {T Z : Type} (Γ : Option (T × (I → Z))) (i : I) : Option (T × Z) := Γ.map fun g => (g.1, g.2 i)

theorem ip_extend {Y Y' V : Type} [Fintype Y] [Fintype Y'] [AddCommGroup V] [Module K V] (ph : Y' ↪ Y)
    (W : Y → K) (u : Y' → V) : ip (fun y => W (ph y)) u = ip W (Function.extend ph u 0) := by
  refine Fintype.sum_of_injective ph ph.injective _ _ (fun y hy => ?_) fun y => ?_
  · rw [Function.extend_apply' _ _ _ hy]; simp
  · rw [ph.injective.extend_apply]

theorem ip_plusT {n : ℕ} (r : S.P (n+1)) (N : S.R n → S.Mv) :
    ext (S.blk (ip (eqn n r.2) N)) r.1 = ip (eqn (n+1) r) (S.plusT N) := by
  rw [ip_succ]
  simp only [ip, ext, plusT, blk, smul_sum, Finset.sum_apply, Pi.smul_apply, Prod.ext_iff,
    Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_smul]
  constructor <;> (rw [sum_comm]; simp only [mul_comm])

end Sys
end IncrementalProofs
