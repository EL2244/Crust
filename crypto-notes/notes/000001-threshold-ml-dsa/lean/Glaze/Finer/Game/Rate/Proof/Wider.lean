import Common.Tools.SpectrumChain
import Glaze.Finer.Game.Rate.Proof.Bridge
import Glaze.Finer.Game.Rate.Proof.Ramp
import Glaze.Finer.Game.Rate.Proof.Cert17of25
import Glaze.Finer.Game.Rate.Proof.Cert13of19
import Glaze.Finer.Game.Rate.Proof.Cert17of25All
import Glaze.Finer.Game.Rate.Proof.Cert13of19All
import Glaze.Finer.Game.Rate.Proof.Cert5of7
import Glaze.Finer.Game.Rate.Proof.Cert5of7Six
import Glaze.Finer.Game.Rate.Proof.Cert5of7All
-- A copy of `Glaze.Game.Rate.Proof.Wider` for cells of 11 bits and more signers.
/-! # The rate on all rows -/
namespace Glaze.Game.Rate
open Common Common.Spectrum Finset
deriving instance DecidableEq for Rule

/-- The row has a job, and each test that keeps the served deals passes with the chance `1/R` at least. -/
def Bounded (ρ : Row) (R : ℝ) : Prop := 0 < R ∧ (∃ J w, Meets ρ J w) ∧ ∀ pass : Deal ρ → Prop, (∀ d, (∀ S, #S = ρ.T' → ∀ i ∈ S,
  Served ρ ρ.rules ((d.heldBy i).share S i - ρ.cut S i (d.heldBy i).estimate)) → pass d) → 1 ≤ R * ((deal ρ).toOuterMeasure {d | pass d}).toReal

variable {ρ : Row} {ε R : ℚ} {J : Job} {H : Spectrum.Chain} (h1 : J.first H = true) (h2 : J.Later H.δ' H.n' H.last H.S.s H.links)
  (h3 : J.total H ≤ ε)
/-- The numbers that the kernel compares. -/
def Adds (ρ : Row) (J : Job) (H : Spectrum.Chain) (a b C ε R : ℚ) : Prop := let w := (ρ.rules.headD ⟨1, 1, 1, 1, 1, 1⟩).w
  rules J w H = ρ.rules ∧ Meets ρ J w ∧ (J.a = a / w ∧ J.b = b / w) ∧ (0 ≤ J.μ / w ∧ J.μ / w * b ≤ J.μ) ∧ 0 ≤ C ∧ 0 ≤ ε ∧ 0 < R ∧ 1 ≤ R * (1 - ρ.N.choose ρ.T' * ρ.T' * (C * ε))
instance (a b C : ℚ) : Decidable (Adds ρ J H a b C ε R) := by unfold Adds; infer_instance

include h1 h2 h3
theorem bounded_of_cert {a b C : ℚ} (h : Adds ρ J H a b C ε R) (m : ∀ μ₀ : ℚ, 0 ≤ μ₀ → μ₀ * b ≤ J.μ → ∀ S, #S = ρ.T' → ∀ i ∈ S, Mgf (deal ρ)
    (fun d => loads ρ ((d.heldBy i).share S i - ρ.cut S i (d.heldBy i).estimate)) a b μ₀ (.ofReal C)) : Bounded ρ R := by
  obtain ⟨l, k, e, μ, C0, ε0, R0, hR⟩ := h
  have R0 : (0 : ℝ) < R := by exact_mod_cast R0
  refine ⟨R0, ⟨J, _, k⟩, fun pass keep => le_trans (by exact_mod_cast hR) (mul_le_mul_of_nonneg_left (pass_ge (ε := (C * ε : ℚ))
    (by exact_mod_cast mul_nonneg C0 ε0) (fun S hS i hi => ?_) keep) R0.le)⟩
  rw [← l, Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast C0)]
  exact (miss_le k e (m _ μ.1 μ.2 S hS i hi) h1 h2).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by exact_mod_cast h3)))
theorem ramp_of_cert {C : ℚ} (hρ : ρ ∈ rows) (h : Ramp ρ J.μ C ∧ Adds ρ J H ρ.rampA ρ.rampB C ε R) : Bounded ρ R :=
  bounded_of_cert h1 h2 h3 h.2 fun _ _ m _ hS _ hi => mgf_ramp hρ h.1 m hS hi
omit h1 h2 h3

theorem bounded : ∀ p ∈ rows.zip rates, Bounded p.1 p.2 := by
  intro p hp
  simp only [rows, rates, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact_mod_cast ramp_of_cert (C := 1.001) (R := 1.14) Cert17of25.first Cert17of25.later Cert17of25.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.002) (R := 1.18) Cert13of19.first Cert13of19.later Cert13of19.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.001) (R := 1.001) Cert17of25All.first Cert17of25All.later Cert17of25All.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.005) (R := 1.001) Cert13of19All.first Cert13of19All.later Cert13of19All.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.01) (R := 1.15) Cert5of7.first Cert5of7.later Cert5of7.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.135) (R := 1.06) Cert5of7Six.first Cert5of7Six.later Cert5of7Six.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.095) (R := 1.01) Cert5of7All.first Cert5of7All.later Cert5of7All.total (by simp [rows]) (by decide +kernel)

theorem rateDealer : RateDealer := fun p hp L => by
  obtain ⟨R0, ⟨J, w, k⟩, h⟩ := bounded p hp
  refine trier_sound k _ L R0 (h _ fun d hd S hS _ i hi => ?_)
  obtain ⟨a, ha, c⟩ := hd S hS i hi
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem ha), c _ (propose_rounds _ _ _)⟩

theorem rateKept : RateKept := ⟨propose_rounds, fun ρ L => ⟨rfl, fun d h S hS _ i hi => by
  obtain ⟨a, ha, c⟩ := h S hS i hi
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem ha), c _ (propose_rounds _ _ _)⟩⟩, fun p hp Δ R s ⟨cut, keep⟩ => by
  obtain ⟨R0, -, h⟩ := bounded p hp
  have k := h Δ.pass fun d hd => keep d fun S hS i hi => by rw [Dealer.rest, cut]; exact hd S hS i hi
  have e := s.rate
  have p0 := (mul_pos_iff_of_pos_left R0).1 (zero_lt_one.trans_le k)
  exact le_of_mul_le_mul_left (by linarith) p0⟩
end Glaze.Game.Rate
