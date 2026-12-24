import Refine.RimeEarned.Proof.Pack
import Refine.RimeEarned.Proof.View.Pads
import Refine.RimeEarned.Proof.View.Sets
/-! # Pads, views and sets -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
theorem low_spec (C : Laws φ) (h : IsGroup gx g) (l : U16) (sd : Slice U8) (hs : sd.length = 48) : view.low gx l sd
    ⦃ r => Gives (fun u z => bytes u.cm.val = z.1 ∧ nats u.pads.val = z.2) r (must .nobody (g.low φ l.val (bytes sd.val))) ⦄ :=
  Seeds.low_spec C h l sd hs
theorem low_range {l sd z} (hρ : g.ρ ∈ rows) (h : g.low φ l sd = some z) :
    z.1.length = 64 ∧ z.2.length = g.ρ.nP * g.ρ.K ∧ ∀ p < g.ρ.nP * g.ρ.K, z.2[p]! < g.ρ.steps (p % g.ρ.nP) := Seeds.low_range hρ h
theorem high_spec (C : Laws φ) (h : IsGroup gx g) (l : U16) (sd : Slice U8) (hs : sd.length = 48) : view.high gx l sd
    ⦃ r => Gives (fun u z => bytes u.cm.val = z.1 ∧ u.top.length = g.ρ.nP / 2 * g.ρ.K ∧ unpacked 4 (bytes u.top.val) = z.2.1 ∧
      nats u.fine.val = z.2.2) r (must .nobody (g.high φ l.val (bytes sd.val))) ⦄ := Seeds.high_spec C h l sd hs
theorem high_range {l sd z} (hρ : g.ρ ∈ rows) (h : g.high φ l sd = some z) :
    z.1.length = 64 ∧ z.2.2.length = g.ρ.nR * g.ρ.K ∧ ∀ e ∈ z.2.2, e < g.ρ.L'' := Seeds.high_range hρ h
theorem unpadded_spec (C : Laws φ) (h : IsGroup gx g) (signers : Slice U16) (list seeds : Slice U8) (sums : Slice U16)
    (hn : signers.length = g.ρ.T) (hl : list.length = 128 * g.ρ.T) (hs : seeds.length = 48 * g.ρ.T)
    (hS : Coarse g.ρ (g.ρ.nP * g.ρ.K) (nats sums.val)) :
    view.unpadded gx signers list seeds sums ⦃ r => Gives (fun v z => nats v.val = z ∧ Coarse g.ρ (g.ρ.nP * g.ρ.K) z) r
      (g.unpadded φ (nats signers.val) (bytes list.val) (bytes seeds.val) (nats sums.val)) ⦄ := by
  unfold Group.unpadded
  rw [Seeds.mapM_zipIdx, nats_length, show signers.val.length = g.ρ.T from hn]
  exact Seeds.unpadded_first C h signers list seeds sums hn hl hs hS
theorem highs_spec (C : Laws φ) (h : IsGroup gx g) (signers : Slice U16) (list seeds : Slice U8) (hn : signers.length = g.ρ.T)
    (hl : list.length = 128 * g.ρ.T) (hs : seeds.length = 48 * g.ρ.T) : view.highs gx signers list seeds
      ⦃ (Gives (IsHighs g.ρ) · (g.highs φ (nats signers.val) (bytes list.val) (bytes seeds.val))) ⦄ := by
  unfold Group.highs
  rw [Seeds.mapM_zipIdx, nats_length, show signers.val.length = g.ρ.T from hn]
  exact Seeds.highs_first C h signers list seeds hn hl hs
theorem view_spec (C : Laws φ) (h : IsGroup gx g) (fd) (set : U64) (list sums : Slice U8) (hl : list.length + sums.length ≤ 2 ^ 30) :
    view.first gx fd set list sums ⦃ r => bytes r.val = g.view φ (bytes fd.val) set.val (bytes list.val) (bytes sums.val) ⦄ :=
  Views.view_spec C h fd set list sums hl
theorem view2_spec (C : Laws φ) (h : IsRow x g.ρ) (vw) (u v w : Slice U8) (hl : u.length + v.length + w.length ≤ 2 ^ 30) :
    view.second x vw u v w ⦃ r => bytes r.val = g.view₂ φ (bytes vw.val) (bytes u.val) (bytes v.val) (bytes w.val) ⦄ :=
  Views.view2_spec C h vw u v w hl
theorem view3_spec (C : Laws φ) (h : IsRow x g.ρ) (vw mu) (v w : Slice U8) (hl : v.length + w.length ≤ 2 ^ 30) :
    view.third x vw mu v w ⦃ r => bytes r.val = g.view₃ φ (bytes vw.val) (bytes mu.val) (bytes v.val) (bytes w.val) ⦄ :=
  Views.view3_spec C h vw mu v w hl
theorem members_spec (h : IsRow x ρ) (set : U64) : view.members x set ⦃ v => nats v.val = ρ.members set.val ⦄ := Views.members_spec h set
theorem quorum_spec (h : IsRow x ρ) (set : U64) : view.quorum x set ⦃ b => b = true ↔ ρ.Quorum set.val ⦄ := Views.quorum_spec h set
theorem mem_members {set i : ℕ} : i ∈ ρ.members set ↔ ρ.base ≤ i ∧ i - ρ.base < 64 ∧ set.testBit (i - ρ.base) := Views.mem_members
theorem members_rise (set : ℕ) : (ρ.members set).Pairwise (· < ·) := Views.members_rise set
theorem Row.Quorum.range {set i : ℕ} (h : ρ.Quorum set) (hi : i ∈ ρ.members set) : ρ.base ≤ i ∧ i < ρ.base + ρ.N :=
  Views.quorum_range h hi
end Refine.RimeEarned
