import Glaze.Game.Rate.Proof.Bridge
import Glaze.Game.Rate.Proof.Ramp
import Glaze.Game.Rate.Proof.Cert5of7
import Glaze.Game.Rate.Proof.Cert6of9
import Glaze.Game.Rate.Proof.Cert7of10
import Glaze.Game.Rate.Proof.Cert8of12
import Glaze.Game.Rate.Proof.Cert9of13
import Glaze.Game.Rate.Proof.Cert11of15
import Glaze.Game.Rate.Proof.Cert13of19
import Glaze.Game.Rate.Proof.Cert14of20
import Glaze.Game.Rate.Proof.Cert8of8
import Glaze.Game.Rate.Proof.Cert12of12
import Glaze.Game.Rate.Proof.Cert16of16
import Glaze.Game.Rate.Proof.Cert20of20
/-! # The rate on all rows -/
namespace Glaze.Game.Rate
open Common Common.Spectrum Finset
deriving instance DecidableEq for Rule

/-- The row has a job, and each test that keeps the served deals passes with the chance `1/R` at least. -/
def Bounded (ρ : Row) (R : ℝ) : Prop := 0 < R ∧ (∃ J w, Meets ρ J w) ∧ ∀ pass : Deal ρ → Prop, (∀ d, (∀ S, #S = ρ.T → ∀ i ∈ S,
  Served ρ ρ.rules ((d.heldBy i).share S i - ρ.cut S i (d.heldBy i).estimate)) → pass d) → 1 ≤ R * ((deal ρ).toOuterMeasure {d | pass d}).toReal

variable {ρ : Row} {ε R : ℚ} {J : Job} {H : Spectrum.Chain} (h1 : J.first H = true) (h2 : J.Later H.δ' H.n' H.last H.S.s H.links)
  (h3 : J.total H ≤ ε)
/-- The numbers that the kernel compares. -/
def Adds (ρ : Row) (J : Job) (H : Spectrum.Chain) (a w C ε R : ℚ) : Prop := rules J w H = ρ.rules ∧ Meets ρ J w ∧ (J.a = a / w ∧ J.b = 1) ∧
  J.μ = 3 / 5 ∧ 0 ≤ C ∧ 0 ≤ ε ∧ 0 < R ∧ 1 ≤ R * (1 - ρ.N.choose ρ.T * ρ.T * (C * ε))
instance (a w C : ℚ) : Decidable (Adds ρ J H a w C ε R) := by unfold Adds; infer_instance

include h1 h2 h3
theorem bounded_of_cert {a w C : ℚ} (h : Adds ρ J H a w C ε R) (m : ∀ S, #S = ρ.T → ∀ i ∈ S, Mgf (deal ρ)
    (fun d => loads ρ ((d.heldBy i).share S i - ρ.cut S i (d.heldBy i).estimate)) a w (J.μ / w : ℚ) (.ofReal C)) : Bounded ρ R := by
  obtain ⟨l, k, e, -, C0, ε0, R0, hR⟩ := h
  have R0 : (0 : ℝ) < R := by exact_mod_cast R0
  refine ⟨R0, ⟨J, w, k⟩, fun pass keep => le_trans (by exact_mod_cast hR) (mul_le_mul_of_nonneg_left (pass_ge (ε := (C * ε : ℚ))
    (by exact_mod_cast mul_nonneg C0 ε0) (fun S hS i hi => ?_) keep) R0.le)⟩
  rw [← l, Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast C0)]
  exact (miss_le k e (m S hS i hi) h1 h2).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by exact_mod_cast h3)))
theorem even_of_cert (hρ : ρ ∈ rows.drop 8) (h : Adds ρ J H ρ.evenA ρ.evenB (1 + 1 / 10 ^ 7) ε R) : Bounded ρ R :=
  have w0 := h.2.1.2.2.1
  bounded_of_cert h1 h2 h3 h fun _ hS i _ => by
    rw [cut_even hρ, h.2.2.2.1]; exact mgf_even hρ (by positivity) (div_mul_cancel₀ _ w0.ne').le hS i
theorem ramp_of_cert (hρ : ρ ∈ rows.take 8) (h : Adds ρ J H ρ.rampA ρ.rampB ρ.rampC ε R) : Bounded ρ R :=
  have w0 := h.2.1.2.2.1
  bounded_of_cert h1 h2 h3 h fun _ hS _ hi => by rw [h.2.2.2.1]; exact mgf_ramp hρ (div_mul_cancel₀ _ w0.ne').le hS hi
omit h1 h2 h3

theorem bounded : ∀ p ∈ rows.zip rates, Bounded p.1 p.2 := by
  intro p hp
  simp only [rows, rates, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact_mod_cast ramp_of_cert (R := 1.17) Cert5of7.first Cert5of7.later Cert5of7.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (R := 1.14) Cert6of9.first Cert6of9.later Cert6of9.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (R := 1.39) Cert7of10.first Cert7of10.later Cert7of10.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (R := 1.4) Cert8of12.first Cert8of12.later Cert8of12.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (R := 1.26) Cert9of13.first Cert9of13.later Cert9of13.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (R := 1.06) Cert11of15.first Cert11of15.later Cert11of15.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (R := 1.55) Cert13of19.first Cert13of19.later Cert13of19.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (R := 1.13) Cert14of20.first Cert14of20.later Cert14of20.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast even_of_cert (R := 1.16) Cert8of8.first Cert8of8.later Cert8of8.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast even_of_cert (R := 1.13) Cert12of12.first Cert12of12.later Cert12of12.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast even_of_cert (R := 1.17) Cert16of16.first Cert16of16.later Cert16of16.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast even_of_cert (R := 1.23) Cert20of20.first Cert20of20.later Cert20of20.total (by simp [rows]) (by decide +kernel)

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
