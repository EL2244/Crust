import Ml87.Glaze.Centred.Proof.Dealt.Tools
import Ml87.Glaze.Centred.Statement.Joined
-- A copy of `Glaze.Centred.Proof.Joined.Join` at the constants of ML-DSA-87.
/-! # The centred row under a generated key: the theorem from its parts -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Joins
open Finset hiding image
set_option exponentiation.threshold 600

attribute [local irreducible] Law.Calls lattices solver' recast' unnamed' planting primitiveTerms client generationLoss redrawn Keyed.shifted served in
theorem unforged_of (h₁ : Served) (h₂ : Provides) (h₃ : Plants) (h₄ : Picks) (h₅ : NamesShifted) (h₆ : RedrawnShifted) (h₇ : Shifted) (hP : Game.Priced) :
    Unforged := by
  intro Γ π _ P e test C U n Qr R _ R₀ j A ready e0 e1 meets sub cnt B
  obtain ⟨a₃, c₃⟩ := h₃ Γ π _ test C U n Qr R R₀ A ready.row.1 ready.row.2 ready.rests.1 sub cnt
  obtain ⟨a₄, c₄⟩ := h₄ Γ _ test C U { n with qM := 2 * n.qM } Qr R _ ready.row.1 ready.sized ready.rests.1 sub c₃
  obtain ⟨a₅, c₅⟩ := h₅ Γ _ test C U (keyed n) Qr _ c₄
  obtain ⟨a₆, c₆⟩ := h₆ Γ _ test C U (keyed n).unnamed Qr _ _ 16384 _ ready.rests.1 ready.rests.2 (by positivity) (by norm_num) (price_nonneg e)
    (fun t u => hP _ (ready.sized t) _ (P.row t) e e0 e1 (meets t u)) c₅
  obtain ⟨a₇, c₇⟩ := h₇ Γ test C (keyed n).unnamed Qr U j _ ready sub c₆
  refine ⟨?_, fun o a key => Law.calls_mono (c₇ o a key) (calls_le ready.caps.1)⟩
  have a₈ := a₄.trans (mul_le_mul_of_nonneg_left (a₅.trans (add_le_add_left (a₆.trans (redrawn_mono _ _ _ ENNReal.toReal_nonneg a₇)) _)) (by positivity))
  refine (h₁ ..).trans_le ((h₂ ..).trans ((add_le_add_left (a₃.trans (add_le_add_left a₈ _)) _).trans_eq ?_))
  rw [add_comm, add_comm _ (generationLoss ..), ← add_assoc, add_comm (redrawn ..)]; rfl

theorem generationLoss_le {n : Numbers} {x N : ℕ} {R : ℝ} (hN : N ≤ 25) (one : 1 ≤ R) (hx : x ≤ 2 ^ 20 * R) (tot : (keyed n).unnamed.total ≤ 2 ^ 128) :
    generationLoss n x N ≤ R / 2 ^ 100 := by
  have q : n.q + 2 ^ (N + 3) * (n.qM + 1) ≤ 2 ^ 129 := by
    have := Nat.mul_le_mul_right (n.qM + 1) (Nat.pow_le_pow_right two_pos (by omega) : 2 ^ (N + 3) ≤ 2 ^ 28)
    simp only [keyed, guessed, Numbers.unnamed, Numbers.total] at tot
    have add (y : ℕ) (_ : y ≤ 2 ^ 28 * (n.qM + 1)) : n.q + y ≤ 2 ^ 129 := by omega
    exact add _ this
  replace q : (n.q + 2 ^ (N + 3) * (n.qM + 1) : ℝ) ≤ 2 ^ 129 := by exact_mod_cast q
  exact le_trans (b := 16 * 2 ^ 129 / 2 ^ 256 + (2 ^ 20 * R) * 2 ^ 129 / 2 ^ 256 + 64 * (2 ^ 129) ^ 2 / 2 ^ 512)
    (by unfold generationLoss; dsimp only; gcongr <;> norm_num) (by norm_num; linarith)
theorem secretLoss_le {n : Numbers} {N : ℕ} (hN : N ≤ 25) (tot : (keyed n).unnamed.total ≤ 2 ^ 128) : secretLoss n N ≤ 1 / 2 ^ 100 := by
  have q : n.q + 3 * n.qM + N + 1 ≤ 2 ^ 131 := by simp only [keyed, guessed, Numbers.unnamed, Numbers.total] at tot; omega
  replace q : (n.q + 3 * n.qM + N + 1 : ℝ) ≤ 2 ^ 131 := by exact_mod_cast q
  exact le_trans (b := (2 ^ 131) ^ 2 / 2 ^ 512) (by unfold secretLoss; gcongr) (by norm_num)
/-- The setting of a list is ready for key generation. -/
theorem ready_of (hL : Centred.ListSound) (hW : Centred.WeightsServe) (hH : Heavy.Specifies) {ρ : Row} (row : ρ ∈ rows) (fixed : ρ.fixed) (L : Listing ρ)
    {Qa Qs q qM : ℕ} (a : Qa ≤ 2 ^ 72) (s : Qs ≤ 2 ^ 64) (cap : (Numbers.proved 1 Qa Qs q qM).total ≤ 2 ^ 180) :
    Ready (L.setting ρ.cut) ρ.passes (.proved 1 Qa Qs q qM) := by
  obtain ⟨-, checks, rate⟩ := hL ρ row L ρ.cut
  obtain ⟨-, un, zero⟩ := hW ρ row
  obtain ⟨R, sound⟩ := rate zero
  have sp := specified hL hH row L _ (q := q) (qM := qM) sound.rate a s cap
  obtain ⟨f, c₁, c₂, c₃, c₄, c₅, -⟩ := sp.caps
  exact ⟨⟨row, (by decide +kernel : ∀ ρ ∈ rows, ρ.fixed → ρ.T < ρ.N) ρ row fixed⟩, sp.sized, sp.rotation, ⟨un L, checks⟩, sp.covers,
    ⟨f, c₁, c₂, c₃, c₄, c₅, le_rfl⟩, cap, rfl⟩

namespace Engined
theorem total_split {Γ : Setting} {π : Coined} {D : Draws Γ.Δ Γ.R} {test C n Qr R R₀ cap} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)} (r : ℕ)
    (A : MoulinUnaided.EngineWire.Attacker (rest π D test C n Qr R R₀ cap).face Φ (Claimed π.toPrimitives Γ)) (m q : ℕ) (x : ℝ) : total r A m q x = advantages r A m q +
      (128 * #(MoulinUnaided.EngineWire.naming OnWire.limits (setup Γ C cap)).cover / 2 ^ 294 + Moulin.Engine.soundnessError r +
        Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ)) + MoulinUnaided.EngineWire.guesses Φ m q) + Moulin.Engine.factor r * x := by
  unfold total advantages; dsimp only; ring

attribute [local irreducible] unseeded₀ secretLoss reduce total forgery Law.Calls forging lattices bound advantages primitiveTerms client
theorem both_of (h₀ : OneSecret) (h₁ : ToCoins) (h₂ : Unforged) {Γ : Setting} {π : Coined} [Inhabited π.sig.Sig] {P : Routine Γ.Δ Γ.R} {e test C U n Qr R} [NeZero R] {R₀} (j) {cap}
    {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)} (r) {A : MoulinUnaided.EngineWire.Attacker (rest π P.draws test C n Qr R R₀ cap).face Φ _} {m q}
    (ready : Ready Γ test (keyed n).unnamed) (e0 : 0 ≤ e) (e1 : e ≤ 2⁻¹ ^ 42) (meets : P.Meets e) (sub : C ⊆ U.1)
    (hB : MoulinUnaided.EngineWire.Bounded A m q) (hA : Counted A) : let A' := unseeded₀ C (reduce r A); let B := forging C U n Qr R R₀ j A'
    let x := secretLoss n Γ.ρ.N + bound C n Qr R R₀ A' e (lattices U B)
    0 ≤ x ∧ forgery r A ≤ total r A m q x ∧ ∀ o a key, Law.Calls (fun _ => true) (B o a key) ((keyed n).unnamed.total + 2 ^ 22 * n.Qa) := by
  obtain ⟨a₁, c₁⟩ := h₁ Γ π _ test C n Qr R R₀ cap Φ r A m q ready.row.1 ready.sized (few ready.row.1 sub) hB hA
  obtain ⟨a₀, c₀⟩ := h₀ Γ π _ test C n Qr R R₀ _ c₁
  obtain ⟨a₂, c₂⟩ := h₂ Γ π.toPrimitives P e test C U n Qr R R₀ j _ ready e0 e1 meets sub c₀
  replace a₂ := a₀.trans ((add_le_add_left a₂ _).trans_eq (add_comm ..))
  refine ⟨le_trans ENNReal.toReal_nonneg a₂, a₁.trans ?_, c₂⟩
  rw [total_split, total_split]
  exact add_le_add_right (mul_le_mul_of_nonneg_left a₂ (Real.exp_pos _).le) _
theorem onMessages_of (h₀ : OneSecret) (h₁ : ToCoins) (h₂ : Unforged) : OnMessages :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ j _ _ r _ _ _ ready e0 e1 meets sub hB hA => (both_of h₀ h₁ h₂ j r ready e0 e1 meets sub hB hA).2
theorem noClause_of (h₀ : OneSecret) (h₁ : ToCoins) (h₂ : AllNames) (h₃ : Unforged) : NoClause := by
  intro Γ π _ P e test C U n Qr R R₀ _ j cap Φ r A m q a b c d f g h A'
  have t : 0 < Γ.ρ.T := (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ a.row.1
  have k : #C < Γ.ρ.T := by have := card_le_card f; have := U.2; omega
  have u : C ≠ univ := by rintro rfl; have := a.row.2; simp at k; omega
  obtain ⟨x, y⟩ := h₁ Γ π P.draws test C n Qr R R₀ cap Φ r A m q a.row.1 a.sized k g h
  obtain ⟨x₀, y₀⟩ := h₀ Γ π P.draws test C n Qr R R₀ _ y
  have z := (h₂ Γ π.toPrimitives P.draws test C n Qr R R₀ _ u).trans (h₃ Γ π.toPrimitives P e test C U n Qr R₀ R₀ j _ a b c d f y₀).1
  have w := x₀.trans ((add_le_add_left z _).trans_eq (add_comm ..))
  refine x.trans ?_
  have p : 0 ≤ Moulin.Engine.factor r := by unfold Moulin.Engine.factor; positivity
  simp only [total]
  gcongr

theorem last {a w f b p x R : ℝ} (small : w ≤ 1 / 2 ^ 66 + 1 / 2 ^ 148) (one : 1 ≤ R) (hf : f ≤ 1.0003 * b)
    (hb : b ≤ 1 / 2 ^ 100 + (p + R / 2 ^ 100 + (1 + 2⁻¹ ^ 53) * R * (1 / 2 ^ 256 + (0.72 / 2 ^ 63 + 1.4108 * 1 * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199))))) :
    a + w + f ≤ R / 2 ^ 63 + a + 1.0003 * (p + 2 ^ (0.5 : ℝ) * R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199)) := by
  have g := mul_le_mul_of_nonneg_right factor_le (mul_nonneg (zero_le_one.trans one) (le_max_of_le_left (by positivity) : 0 ≤ max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199)))
  rw [mul_assoc (2 ^ _)]
  generalize (2 : ℝ) ^ (0.5 : ℝ) * _ = u at g ⊢
  generalize max _ (x + _) = v at g hb
  norm_num at *
  linarith

variable (h₀ : OneSecret) (h₁ : ToCoins) (h₂ : Unforged) (hL : Centred.ListSound) (hW : Centred.WeightsServe) (hH : Heavy.Specifies) (hC : CodeMeets)
include h₀ h₁ h₂ hL hW hH hC
theorem closed_of : Closed := by
  intro reciprocal root start ρ row fixed L _ Qa Qs k qM n a s cap π _ C U Qr R _ R₀ j cap' Φ r A m q sub hB hA
  have ready : Ready (L.setting ρ.cut) ρ.passes (keyed n).unnamed := ready_of hL hW hH row fixed L a s cap
  exact (both_of (Γ := L.setting ρ.cut) h₀ h₁ h₂ j r ready (by positivity) (finer.trans (by norm_num)) (code_meets hC ready.sized start le_rfl) sub hB hA).2
theorem inNumbers_of (s₁ : OnEngine.Small) (s₂ : OnWire.Small) : InNumbers := by
  intro reciprocal root start ρ row fixed L _ Qa Qs k qM n a s tot π _ C U Qr R _ R₀ j cap Φ r A m q sub hB hA hR qr hr hm hq tag A'
  have ready : Ready (L.setting ρ.cut) ρ.passes (keyed n).unnamed := ready_of hL hW hH row fixed L a s (tot.trans (by norm_num))
  obtain ⟨pos, main, -⟩ := both_of (Γ := L.setting ρ.cut) h₀ h₁ h₂ j r ready (by positivity) (finer.trans (by norm_num))
    (code_meets hC ready.sized start le_rfl) sub hB hA
  have one : (1 : ℝ) ≤ R := by exact_mod_cast NeZero.one_le
  refine (main.trans_eq (total_split ..)).trans (last (s₂ _ Φ r m q hr hm hq tag) one (mul_le_mul_of_nonneg_right (s₁ r hr 0 (by norm_num)).1 pos) ?_)
  have N := (by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 25) _ row
  unfold bound
  refine add_le_add (secretLoss_le N tot) ?_
  exact add_le_add (add_le_add_right (generationLoss_le N one (by have : (R₀ : ℝ) ≤ 2 ^ 20 := mod_cast hR; linarith) tot) _) (mul_le_mul_of_nonneg_left
    (add_le_add (nameLoss_le tot) (redrawn_le (n := (keyed n).unnamed) _ (honest_le ready.row.1 C) tot a qr le_rfl rfl)) (by positivity))
end Engined

end Glaze.Game.Generated
