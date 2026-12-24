import Block.Statement.Composed
import Block.Proof.CheapToCore
import MoulinTracked.Signer.Main
/-! # The steps join -/
noncomputable section
namespace Block
open Common Common.Threshold Moulin
open MoulinTracked.Signer (Kit Loss Holds bound toLattices toForgery lines18)
set_option exponentiation.threshold 6000

theorem online_of (a : ToCore) (b : Core.Simulated) : Online := fun Q C A h => (a Q C A h).trans (b Q _)
theorem composes_of (on : Online) (count : Counted) : Composes := by
  rintro _ cap l ideal Q C A α n M hcap ⟨h1, a1, a2, calls, sends, room⟩
  obtain ⟨c, s⟩ := count Q C A n M calls sends
  obtain ⟨f, t, m⟩ := (ideal Q.signer α hcap a1 a2).1 _ _ _ c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (48 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := on Q C A h1
  have r : Q.signer.resharings = Q.resharings := rfl
  rw [r] at f t
  unfold Bounded Caps.extra reduction
  exact ⟨by linarith, by linarith⟩
theorem secure_of (h : Composes) [Kit] {N : ℕ} {l : Loss} (ideal : Holds (MoulinTracked.Signer.Within N) fun _ => l) : Secure N l :=
  fun Q C A α n M hb ha w => h _ _ ideal Q C A α n M ⟨hb, ha⟩ w
theorem lines_of (h : Composes) : Lines :=
  ⟨@secure_of h lines18 _ _ MoulinTracked.Signer.Main.lines18.1, @secure_of h lines18 _ _ MoulinTracked.Signer.Main.lines18.2⟩
theorem wideLines_of (h : Composes) (w : WideSigner) : WideLines := ⟨@secure_of h wide18 _ _ w.1, @secure_of h wide18 _ _ w.2⟩

theorem hashed_le {n M : ℕ} (hn : n + M ≤ 2 ^ 180) : 1 ≤ hashed n M ∧ hashed n M ≤ 2 ^ 192 := by
  have : ((n + 462 * M + 64 * (48 * M + 2) : ℕ) : ℝ) ≤ (2 ^ 192 : ℕ) := Nat.cast_le.2 (by omega)
  unfold hashed; push_cast at this
  have := n.cast_nonneg (α := ℝ); have := M.cast_nonneg (α := ℝ)
  exact ⟨by linarith, by linarith⟩
theorem checks_le (Q : Caps) (h1 : Q.names = 1) (hr : Q.resharings ≤ 2 ^ 22) (hb : 238 * Q.blocks ≤ 2 ^ 64) (ha : Q.attempts ≤ 2 ^ 60) :
    Q.checks ≤ 0.8 / 2 ^ 71 := by
  have r : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hr
  have b : (Q.blocks : ℝ) ≤ 2 ^ 57 := by exact_mod_cast (show Q.blocks ≤ 2 ^ 57 by omega)
  have a : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast ha
  have c : Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 57 + 2 ^ 60) / 16476570255361 ^ 3 := by
    rw [Caps.checks, h1, show ((Moulin.P : ℕ) : ℝ) = 16476570255361 by norm_num]
    exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
  exact c.trans (by norm_num)
/-- The added terms, with room for the last term of the bound on the ideal signer. -/
theorem extra_le (Q : Caps) (n M : ℕ) (h1 : Q.names = 1) (hr : Q.resharings ≤ 2 ^ 22) (hb : 238 * Q.blocks ≤ 2 ^ 64)
    (ha : Q.attempts ≤ 2 ^ 60) (hn : n + M ≤ 2 ^ 180) : Q.extra n M ≤ 0.81 / 2 ^ 71 := by
  obtain ⟨x0, x⟩ := hashed_le hn
  have y : hashed n M * (hashed n M - 1) ≤ 2 ^ 192 * 2 ^ 192 := mul_le_mul x (by linarith) (by linarith) (by positivity)
  have z : hashed n M * (hashed n M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 192 * 2 ^ 192 / 2 / 2 ^ 512 := by gcongr
  exact (add_le_add z (checks_le Q h1 hr hb ha)).trans (by norm_num)
theorem small : Small := fun Q n M h1 hr hb ha hn => (extra_le Q n M h1 hr hb ha hn).trans (by norm_num)

theorem inNumbers_of [kit : Kit] {N a E : ℕ} {c k p : ℝ} (H : Secure N ⟨a, c, 1 / 2 ^ E⟩) (a1 : 1 ≤ a) (c1 : 1 ≤ c)
    (hE : E ≤ 131) (hk : 1.0175 * (1.0001 * c) ≤ k) (p0 : 0 ≤ p) (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) :
    InNumbers N k p E := fun Q C A n M hr hb ha w hn => by
  obtain ⟨t, f⟩ := H Q C A 4096 n M hb ha w
  obtain ⟨x0, x1⟩ := hashed_le hn
  have e0 : 0 ≤ Q.extra n M := add_nonneg (div_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two) (by positivity))
    (by unfold Caps.checks; positivity)
  have one : forgery Q C A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have f0 : 0 ≤ toForgery Q.signer (reduction Q C A) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h0 : 0 ≤ hashed n M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  have h1 : hashed n M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right x1 (by positivity)) le_rfl).trans (by norm_num)
  have b1 := MoulinTracked.Signer.bound_figure (w := forgery Q C A - Q.extra n M) hr a1 c1 hE hk p0 hp (by linarith)
    (MoulinTracked.Signer.positive Q.signer (reduction Q C A)) le_rfl (sub_le_iff_le_add.2 t)
  have b2 := MoulinTracked.Signer.bound_figure (w := forgery Q C A - Q.extra n M) (Z := toForgery Q.signer (reduction Q C A) + 1 / 2 ^ 300)
    hr a1 c1 hE hk p0 hp (by linarith) (add_nonneg (add_nonneg f0 h0) (by positivity)) (by rw [add_assoc]; exact add_le_add le_rfl h1)
    (sub_le_iff_le_add.2 f)
  exact ⟨sub_le_iff_le_add.1 b1, sub_le_iff_le_add.1 b2⟩
theorem figure_of (h : Lines) (w : WideLines) : Figure :=
  ⟨⟨@inNumbers_of lines18 _ _ _ _ _ _ h.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @inNumbers_of lines18 _ _ _ _ _ _ h.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    @inNumbers_of wide18 _ _ _ _ _ _ w.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    @inNumbers_of wide18 _ _ _ _ _ _ w.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
end Block
