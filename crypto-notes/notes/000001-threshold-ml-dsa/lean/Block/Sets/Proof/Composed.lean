import Block.Proof.Composed
import Block.Sets.Proof.CheapToCore
import Block.Signer.Main
/-! # The steps join -/
noncomputable section
namespace Block.Sets
open Common Common.Threshold Moulin
open MoulinTracked.Signer (Loss bound lines18 bound_figure)
open BlockSigner (Holds toLattices toForgery)
set_option exponentiation.threshold 6000
attribute [local instance] lines18

theorem online_of (a : ToCore) (b : Simulated) : Online := fun Q C A h => (a Q C A h.1).trans (b Q _ h.2)
theorem secure_of (on : Online) [U : Rules] {N : ℕ} {l : Loss} (ideal : Holds U.D N fun _ => l) : Secure N l := by
  intro Q C A α n M fit hb ha a1 a2 calls sends room
  obtain ⟨c, s⟩ := counted Q C A n M calls sends
  obtain ⟨f, t, m⟩ := (ideal .signing U.R (signer Q) α (fit.2 ▸ hb) ha a1 a2).1 _ _ _ c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (48 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e] at f m
  simp only [ mul_one_div, BlockSigner.Form.price, BlockSigner.Form.factor, one_mul, add_zero, BlockSigner.Form.game] at f t m
  have o := on Q C A fit
  have r : (signer Q).resharings = Q.resharings := rfl
  rw [r] at f t
  unfold Caps.extra
  exact ⟨by linarith, by linarith⟩
theorem maps_of (on : Online) : Maps := fun {U} => ⟨fun h =>
    have := BlockSigner.Main.four_maps.1 U.D (by revert h; cases U.D <;> simp)
    ⟨secure_of on this.1, secure_of on this.2⟩,
  fun h => ⟨secure_of on (h ▸ BlockSigner.Main.four_maps.2.1), secure_of on (h ▸ BlockSigner.Main.four_maps.2.2)⟩⟩
theorem inNumbers_of [U : Rules] {N a E : ℕ} {c k p : ℝ} (H : Secure N ⟨a, c, 1 / 2 ^ E⟩) (a1 : 1 ≤ a) (c1 : 1 ≤ c)
    (hE : E ≤ 131) (hk : 1.0175 * (1.0001 * c) ≤ k) (p0 : 0 ≤ p) (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) :
    InNumbers N k p E := fun Q C A n M fit hr hb ha calls sends hn => by
  obtain ⟨t, f⟩ := H Q C A 4096 n M fit hb ha (by norm_num) (by norm_num) calls sends (by omega)
  obtain ⟨x0, x1⟩ := hashed_le hn
  have e0 : 0 ≤ Q.extra n M := add_nonneg (div_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two) (by positivity))
    (by unfold Caps.checks; positivity)
  have one : forgery Q C A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have f0 : 0 ≤ toForgery .signing U.D U.R (signer Q) (reduction Q C A) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h0 : 0 ≤ hashed n M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  have h1 : hashed n M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right x1 (by positivity)) le_rfl).trans (by norm_num)
  have b1 := bound_figure (w := forgery Q C A - Q.extra n M) hr a1 c1 hE hk p0 hp (by linarith)
    (BlockSigner.Main.base_positive .signing U.D U.R (signer Q) (reduction Q C A)) le_rfl (sub_le_iff_le_add.2 t)
  have b2 := bound_figure (w := forgery Q C A - Q.extra n M) (Z := toForgery .signing U.D U.R (signer Q) (reduction Q C A) + 1 / 2 ^ 300)
    hr a1 c1 hE hk p0 hp (by linarith) (add_nonneg (add_nonneg f0 h0) (by positivity)) (by rw [add_assoc]; exact add_le_add le_rfl h1)
    (sub_le_iff_le_add.2 f)
  exact ⟨sub_le_iff_le_add.1 b1, sub_le_iff_le_add.1 b2⟩
theorem figure_of (h : Maps) : Figure := fun {_} => by
  refine ⟨fun d => ⟨inNumbers_of (h.1 d).1 ?_ ?_ ?_ ?_ ?_ ?_, inNumbers_of (h.1 d).2 ?_ ?_ ?_ ?_ ?_ ?_⟩,
    fun d => ⟨inNumbers_of (h.2 d).1 ?_ ?_ ?_ ?_ ?_ ?_, inNumbers_of (h.2 d).2 ?_ ?_ ?_ ?_ ?_ ?_⟩⟩ <;> norm_num
end Block.Sets
