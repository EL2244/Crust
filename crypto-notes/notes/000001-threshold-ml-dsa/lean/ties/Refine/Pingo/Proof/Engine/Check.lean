import Refine.Pingo.Proof.Engine.Check.WideFold
import Refine.Pingo.Proof.Engine.Check.Nodes
/-! # The check -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
variable (τ : Tower)

theorem plan_spec (n : Usize) (h : 1 < n.val) (h' : n.val < 2 ^ 30) :
    check.plan n ⦃ r => nats r.val = (List.range (Engine.levels n.val)).map fun i => Engine.blocks n.val (i + 1) ⦄ := plan_ok n h h'
theorem batch_spec (lines : Slice check.Line) (rows : List (Row τ)) (n : Usize) (s f i) (last : ext.Ext) (hn : 0 < n.val) (hn' : n.val ≤ 2 ^ 16)
    (h : List.Forall₂ (IsLine τ ((n.val + 63) / 64) n.val) lines.val rows) (hp : (rows.map (·.1.length)).sum ≤ 2 ^ 10) (hs : Gives s f i) :
    check.Claim.batch lines n s last ⦃ r _ => ∃ c, r = .Ok c ∧ IsSmall c.y ∧ IsClaim τ c ((rows.map (·.1.length)).sum * n.val + 1)
      (batchOf τ n.val rows (fun p a => τ.get (read f (i + 32 * (p * n.val + a)) 32)) (extVal τ last)) ⦄ :=
  batch_ok τ lines rows n s f i last hn' h hp hs
variable {c : check.Claim} {n : ℕ} {t : Triple τ.E} (h : IsClaim τ c n t) (b size : Usize) (hb : 2 ≤ b.val ∧ b.val ≤ 8)
  (hs : size.val ≤ n ∧ n ≤ b.val * size.val ∧ n < 2 ^ 28 ∧ 0 < size.val) (hw : IsSmall c.y → 32 ∣ size.val)
include h hb hs hw
theorem values_spec : check.Claim.values c b size ⦃ r => r.val.map (extVal τ) =
    (List.range (2 * b.val - 2)).map fun m => t.psi τ.byte b.val size.val (τ.byte (m + 1)) ⦄ := by
  have _ := hw
  exact values_ok τ h b size hb ⟨hs.1, hs.2.2.1⟩
theorem fold_spec (shown : Slice ext.Ext) (s : ℕ → τ.E) (hl : shown.val.map (extVal τ) = (List.range (2 * b.val - 2)).map fun m => s (m + 1))
    (coin : ext.Ext) : check.Claim.fold c b size shown coin ⦃ r => ∃ d, r = .Ok d ∧ ¬ IsSmall d.y ∧
      IsClaim τ d size.val (t.next τ.byte b.val size.val s (extVal τ coin)) ⦄ :=
  fold_of τ h b size hb hs hw shown s hl coin
omit hb hs hw
theorem left_spec (hn : 0 < n) : check.Claim.left c ⦃ r => extVal τ r = t.X 0 ⦄ := vector_first_spec τ h.1 hn
theorem error_spec (hn : 0 < n) (hw : ¬ IsSmall c.y) (x γ : ext.Ext) :
    check.Claim.error c x γ ⦃ r => extVal τ r = t.delta (extVal τ x) (extVal τ γ) ⦄ :=
  error_of τ h hn hw x γ

end Refine.Pingo.Eng
