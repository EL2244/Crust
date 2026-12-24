import Refine.NunatakCores.Proof.View.Place
import Refine.NunatakCores.Proof.Profile.Facts
/-! # Rows exist, and the tests can pass and fail -/
noncomputable section
namespace Refine.NunatakCores.Witness
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.NunatakCores.Proof Classical
open nunatak_cores.profile (Profile)
open Fips204 (R Rq)
open Refine.Mldsa (centre1 intProduct)

/-- Two of three in the exact form, with three blocks. -/
def twoOfThree : Profile := ⟨.Exact, 3#usize, 1#usize, 3#usize, 18#usize, 15#usize, 14#usize, 0#usize,
  Array.make 4#usize [288#usize, 1#usize, 18#usize, 1#usize], 1#usize, 0#usize, false⟩
theorem row : Row twoOfThree := ⟨by simp [twoOfThree, table, constants, nats], by simp [twoOfThree], by simp [twoOfThree], by simp [twoOfThree],
  by simp [twoOfThree]⟩

/-- A profile with no nonce, among four holders on two slots. It is no row. -/
def bare : Profile := ⟨.Coarse, 4#usize, 1#usize, 2#usize, 0#usize, 18#usize, 5#usize, 10#usize,
  Array.make 4#usize [0#usize, 0#usize, 0#usize, 0#usize], 2#usize, 0#usize, false⟩
theorem wide : Wide bare ∧ ¬ Row bare :=
  ⟨⟨rfl, by simp [bare, nats], by simp [bare], by simp [bare]⟩, fun h => by simpa [bare] using h.stages⟩

/-- A view with the value x in all places of ψ' and ψ, and zeros elsewhere. -/
def flat (x : ℕ) : Shown := ⟨[], List.replicate 1536 0, [], List.replicate 1536 0, [], byPlace 6 0, [], .replicate 256 0, byPlace 6 fun _ => x,
  byPlace 5 fun _ => x⟩
theorem zeros {α : Type} [Zero α] [Inhabited α] {l : ℕ} (h : l < 1536) : (List.replicate 1536 (0 : α))[l]! = 0 := by
  have one (n : ℕ) (h : l < n) : (List.replicate n (0 : α))[l]! = 0 := by simp [h]
  exact one _ h
theorem low {x l : ℕ} (hx : x < q) (h : l < 1536) : lowPart (flat x) l = x := by
  simp only [lowPart, flat]
  rw [place_byPlace (n := 6) _ h, zeros h, Nat.cast_zero, add_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hx]
theorem high {x l : ℕ} (hx : x < q) (h : l < 1280) : (place (flat x).psi l).val = x := by
  simp only [flat]
  rw [place_byPlace (n := 5) _ h, ZMod.val_natCast, Nat.mod_eq_of_lt hx]
theorem near {p : Profile} (h : Row p) {l : ℕ} (hl : l < 1536) : |(ends p (flat 4190208) l).1| < 2 ^ 13 ∧ |(ends p (flat 4190208) l).2| < 2 ^ 13 := by
  have w : place (flat 4190208).w1 l = 0 := place_byPlace (n := 6) _ hl
  have c := abs_lt.1 (h.atCore_small l).2.2.2.2.2
  have m := h.maskSum_le
  have f := h.f_le
  simp only [ends, low (show 4190208 < q by norm_num) hl, w]
  split
  · norm_num
  · have e : ((4190208 : ℕ) : ℤ) + 0 - 8 * G = 0 := by norm_num
    have t : (T p : ℚ) ≤ 9 := by unfold T; exact_mod_cast (by omega : p.f.val + 1 ≤ 9)
    have t0 : (0 : ℚ) ≤ T p := Nat.cast_nonneg _
    have u : ⌈((0 - 15 * T p : ℤ) / 16 : ℚ)⌉ ≤ 0 := Int.ceil_le.2 (by push_cast; linarith)
    have v : -10 < ⌈((0 - 15 * T p : ℤ) / 16 : ℚ)⌉ := Int.lt_ceil.2 (by push_cast; linarith)
    rw [e, abs_lt, abs_lt]
    omega

/-- Under each row and each t, some view passes all tests. -/
theorem passes (p : Profile) (h : Row p) (t : Vector Rq 6) :
    ∃ s, (∀ i < p.stages.val, BlockPasses p s i) ∧ HintsPass p t s ∧ NoncePasses p s := by
  have hq : 4190208 < q := by norm_num
  refine ⟨flat 4190208, fun i hi l h1 h2 => ?_, ?_, fun l hl => ?_⟩
  · have hl : l < 1536 := h2.trans_le (h.block_eq.1 ▸ Nat.mul_le_mul_right _ hi)
    obtain ⟨-, -, a, b, -⟩ := h.atCore_small l
    obtain ⟨c, d⟩ := near h hl
    rw [abs_lt] at a b c d
    rw [low hq hl, show (flat 4190208).rest[l]! = 0 from zeros hl]
    simp only [β, γ₂, q]
    omega
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun l hl => ?_)).trans_le (Nat.zero_le _)
    have hl := Finset.mem_range.1 hl
    obtain ⟨c, d⟩ := near h hl
    have z : place (shift t (flat 4190208)) l = 0 := by
      have h1 : l / 256 < 6 := by omega
      have h2 : l % 256 < 256 := by omega
      rw [place, getElem!_pos (shift t _) _ h1, getElem!_pos ((shift t _)[l / 256]) _ h2]
      have z (j : Fin 256) : (centre1 (flat 4190208).c)[j] = 0 := by
        rw [show (flat 4190208).c = .replicate 256 0 from rfl]; simp [centre1, Fips204.modpm]
      simp only [shift, intProduct, Vector.getElem_map, Vector.getElem_ofFn, z]
      simp
    rw [abs_lt] at c d
    simp only [z, γ₂]
    omega
  · obtain ⟨a, b, -, -, c, -⟩ := h.atNonce_small hl
    have m := h.maskSum_le
    have f := h.f_le
    rw [abs_lt] at a b c
    simp only [high hq hl, β, G, B, q, T]
    omega

/-- Control: under each row, a view with zeros fails the test of each block and that of the nonce. -/
theorem fails (p : Profile) (h : Row p) : (∀ i < p.stages.val, ¬ BlockPasses p (flat 0) i) ∧ ¬ NoncePasses p (flat 0) := by
  have pos {r : ℕ} (hr : r < lines p) : 0 ≤ (onLine p r).nonce.2 ∧ 0 ≤ (onLine p r).block.2 := by
    rw [lines, h.chain_eq] at hr
    rw [onLine_eq, h.chain_eq]
    exact (by decide +kernel : ∀ x ∈ allRows, ∀ a : Bool, ∀ r < (chainOf x.2.2.1 (1 < x.2.1) a).lines.length,
      0 ≤ (lineOf x.1 x.2.2.1 x.2.2.2 (chainOf x.2.2.1 (1 < x.2.1) a) r).nonce.2 ∧
      0 ≤ (lineOf x.1 x.2.2.1 x.2.2.2 (chainOf x.2.2.1 (1 < x.2.1) a) r).block.2) _ h.mem _ r hr
  obtain ⟨b1, -, b3, -⟩ := h.block_eq
  refine ⟨fun i hi u => ?_, fun u => ?_⟩
  · have hl : i * block p < 1536 := (Nat.mul_lt_mul_of_pos_right hi (by omega)).trans_eq b1
    have := (u _ le_rfl (by rw [Nat.succ_mul]; omega)).1
    have g : 0 ≤ (atCore p (i * block p)).block.2 := (pos (h.line_lt (Nat.mod_lt _ (by omega)))).2
    rw [low (by norm_num) hl, show (flat 0).rest[i * block p]! = 0 from zeros hl] at this
    simp only [β] at this
    omega
  · have := (u 0 (by norm_num)).1
    have g : 0 ≤ (atNonce p 0).nonce.2 := (pos (h.line_lt (by norm_num))).1
    rw [high (by norm_num) (by norm_num)] at this
    simp only [β] at this
    omega

end Refine.NunatakCores.Witness
