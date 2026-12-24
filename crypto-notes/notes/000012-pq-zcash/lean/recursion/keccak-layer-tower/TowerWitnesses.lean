import Instances

/-! An adversary for nonce_chain and a schedule of checkpoints for jun_iff, at the page's sizes. -/
open Finset BigOperators FiniteOracles
namespace Chain
variable {M : Type} [Fintype M] [DecidableEq M]
set_option synthInstance.maxSize 1024

/-- the name of a first round -/
abbrev first (m : M) : Name M := ⟨0, fun _ => m⟩

/-- the honest attempt at a first round, as an adversary against 108-bit challenges -/
noncomputable def sysAdv (m : M) : Adv (sys M) (Bits 108) :=
  ofDT _ (attempt (sys M) (first m) 0) fun ω q hq σ e => ⟨_, ((attempt_ok _ _ rfl 0 ω).2 q hq).2 σ e, rfl⟩

lemma sysAdv_mem (m : M) (ω τ s) : s ∈ (sysAdv m).Qs ω τ ↔
    ⟨τ, some (.inr s)⟩ ∈ (attempt (sys M) (first m) 0).trace (ans (C := Bits 108) ω) := by
  simp [sysAdv, ofDT]

lemma sysAdv_Fm (m : M) (ω) : ((sysAdv m).Fm ω).card ≤ 1 := by
  refine (card_le_card fun τ h => ?_).trans (card_singleton (first m)).le
  obtain ⟨q, hq, rfl⟩ := (mem_filter.1 h).2
  simp only [attempt, DT.trace, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> exact mem_singleton_self _

lemma sysAdv_Qs (m : M) (ω) : ∑ τ, ((sysAdv m).Qs ω τ).card ≤ 1 := by
  rw [Fintype.sum_eq_single (first m) fun τ h => ?_]
  · refine card_le_one.2 fun a ha b hb => ?_
    simp only [sysAdv_mem, attempt, DT.trace, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with h | h | h <;> cases h
    rcases hb with h | h | h <;> cases h
    rfl
  · refine card_eq_zero.2 (eq_empty_of_forall_notMem fun s hs => ?_)
    simp only [sysAdv_mem, attempt, DT.trace, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with e | e | e <;> exact h (congrArg Sigma.fst e)

lemma zero_density : 𝔼 c : Bits 108, χ (c = 0) = 1 / 2 ^ 108 := by
  rw [Fintype.expect_eq_sum_div_card, sum_eq_single 0 (fun z _ h => χ_neg h) (by simp), χ_pos rfl]
  simp; norm_num

/-- nonce_chain applied to sysAdv, with 0 as the bad challenge: the event has probability at least 2^-132, and the
bound is 2^-131 + e^-98. -/
theorem sysAdv_flips (m : M) :
    let p := 𝔼 ω, χ (∃ τ, ∃ s ∈ (sysAdv m).Qs ω τ, Flip (sys M) (fun _ _ c => c = 0) ω τ s)
    1 / 2 ^ 132 ≤ p ∧ p ≤ 1 / 2 ^ 132 * 2 + 1 * Real.exp (-98) := by
  constructor
  · have := attempt_flips (C := Bits 108) (sys M) (first m) rfl 0 fun _ _ c => c = 0
    rw [zero_density] at this
    simp only [sysAdv_mem]
    refine le_trans (le_of_eq ?_) this
    simp; norm_num
  · refine nonce_chain (sys M) (sysAdv m) _ (fun _ => 1 / 2 ^ 108) _ 1 98 2 1 (fun i => (4 + 8 * i) ^ 2)
      (fun _ _ => zero_density.le) (fun _ => by simp; norm_num) (by positivity) (fun i => ?_) (fun i => ?_)
      population_gap (fun τ => ?_) (fun ω => ?_) fun ω => by exact_mod_cast sysAdv_Fm m ω
    · have : (0 : ℝ) ≤ i := by positivity
      nlinarith
    · gcongr; omega
    · have h : ((sys M).lvl τ : ℝ) ≤ 199 := by exact_mod_cast Nat.le_of_lt_succ τ.1.2
      have : ((4 + 8 * ((sys M).lvl τ : ℝ)) ^ 2) ^ 2 ≤ ((4 + 8 * 199) ^ 2) ^ 2 := by gcongr
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      push_cast; linarith
    · have a : ∑ τ, (((sysAdv m).Qs ω τ).card : ℝ) ≤ 1 := by exact_mod_cast sysAdv_Qs m ω
      have b : (((sysAdv m).Fm ω).card : ℝ) ≤ 1 := by exact_mod_cast sysAdv_Fm m ω
      linarith
end Chain

namespace VirtualKeccak
/-- the last layer's schedule: 24 rounds at depth 8, with two checkpoints -/
def lastGeo : Geo 24 8 1 := geo (by decide)

/-- The checkpoints stand after rounds 4 and 16. Given the true first one, the junction holds for the true second one
and for no other state. -/
theorem lastGeo_jun (a b : St) : let f := fwd (keccakLin offs) (fun r => ofNat (RC.getD r 0)) 0
    lastGeo.p = ![4, 16] ∧
      (Jun (keccakLin offs) (fun r => ofNat (RC.getD r 0)) lastGeo ![f 4 a, b] ↔ b = f 16 a) := by
  intro f
  refine ⟨by decide, ?_⟩
  have := in_eq (keccakLin offs) (fun r => ofNat (RC.getD r 0)) lastGeo a
  rw [jun_iff, Fin.forall_fin_two, show (![f 4 a, b] : Fin 2 → St) 0 = fwd _ _ 0 (lastGeo.p 0) a from rfl, this]
  exact and_iff_right rfl
end VirtualKeccak
#print axioms Chain.sysAdv_flips
#print axioms VirtualKeccak.lastGeo_jun
