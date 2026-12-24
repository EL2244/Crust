import Potluck.Spec.TightTests
import Faest.Proof.Irred
import Faest.Spec.Tables.All
/-! The moduli of the regenerated tables are irreducible, by trial division. -/
namespace Faest
namespace Tight.Moduli

/-- `m` has degree `d > 0` and no divisor of degree between 1 and `d / 2`. -/
def trial (m d : Nat) : Bool := 0 < d && m.log2 == d && (List.range (2 ^ (d / 2 + 1))).all fun g => g < 2 || pmod m g != 0

theorem irred_of_trial {m d} (h : trial m d = true) : Irred m ∧ m.log2 = d := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨d0, rfl⟩, h⟩ := h
  have big (g t) (e : m = clmul t g) (h1 : 1 ≤ g.log2) : ¬ g.log2 < m.log2 / 2 + 1 := fun h2 => by
    have hg : g ≠ 0 := by rintro rfl; simp at h1
    have := (Nat.le_log2 hg).1 h1
    exact (h g ((Nat.log2_lt hg).1 h2)).resolve_left (by omega) ((pmod_eq_zero_iff hg).2 (e ▸ Cong.mul_self t g))
  refine ⟨⟨d0, fun g t e h1 => ?_⟩, rfl⟩
  have hl : m.log2 = t.log2 + g.log2 := by
    rw [← log2_clmul (by rintro rfl; simp [e] at d0) (by rintro rfl; simp at h1), ← e]
  have := big g t e h1; have := big t g (e.trans (clmul_comm ..)); omega

theorem of_trial {C : Ctx} (h : ∀ i < C.P.tau, trial (C.T.Mi i) (C.P.d i) = true) : C.ModuliIrreducible := by
  intro i hi a ha b hb e
  obtain ⟨q, l⟩ := irred_of_trial (h i hi)
  rw [← l] at ha hb
  refine Classical.byContradiction fun n => q.mul_ne (fun c => n (.inl ?_)) (fun c => n (.inr ?_)) ((pmod_eq_zero_iff q.ne_zero).1 e)
  · exact c.eq_of_lt q.ne_zero ha (Nat.two_pow_pos _)
  · exact c.eq_of_lt q.ne_zero hb (Nat.two_pow_pos _)

def moduli (s : ParamSet) : List (Nat × Nat) := (List.range s.params.tau).map fun i => (s.rawTables.Mi.getD i 0, s.params.d i)

theorem small : ∀ x ∈ moduli .f256f ++ moduli .f128f, trial x.1 x.2 = true := by decide +kernel
theorem large : ∀ x ∈ moduli .f256s, trial x.1 x.2 = true := by decide +kernel
theorem among (s) : ∀ x ∈ moduli s, x ∈ moduli .f256f ++ moduli .f128f ∨ x ∈ moduli .f256s := by cases s <;> decide +kernel

end Tight.Moduli
open Tight.Moduli

theorem regenTables_irred (s : ParamSet) (b : Bool) : (faest s s.regenTables b).ModuliIrreducible :=
  of_trial fun i hi => (among s _ (List.mem_map_of_mem (a := i) (List.mem_range.2 hi))).elim (small _) (large _)

end Faest
