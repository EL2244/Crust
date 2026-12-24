import Refine.RimeEarned.Proof.Pieces.Shares.New
import Refine.RimeEarned.Proof.Pieces.Shares.Rest
/-! # Pieces, noises, keys, rests and answering shares: shares.rs -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {sx : shares.Shares} {i : ℕ} {s : Shares} {gid : Array U8 64#usize}

theorem piece_shape_spec (h : IsRow x ρ) : shares.piece_shape x ⦃ (IsPieceShape · ρ) ⦄ :=
  Sh.piece_shape_spec h
/-- The output is in range also where the draw fails. -/
theorem piece_spec (C : Computes φ) (h : IsRow x ρ) {o} (ho : IsPieceShape o ρ) (seed : Slice U8) (salt) (m : Usize) (out : Slice SignedPoly)
    (hz : out.val.length = ρ.l + ρ.k) : shares.piece x o seed salt m out ⦃ b w =>
      (b = true ↔ (piece φ ρ (bytes seed.val) (bytes salt.val) m.val).isSome) ∧
        Drew ρ w.val (1024 * units ρ) (piece φ ρ (bytes seed.val) (bytes salt.val) m.val) ⦄ :=
  Sh.piece_spec C h ho seed salt m out hz
theorem shares_spec (C : Computes φ) (h : IsRow gx.row ρ) (salt) (i : U16) (hi : 1 ≤ i.val ∧ i.val ≤ ρ.N) (seed) (seeds : Slice U8)
    (hs : seeds.length = 32 * (ρ.held i.val).length) : shares.Shares.new gx salt i seed seeds ⦃ (Gives (fun r s =>
      IsShares r.1 gx.row gx.gid ρ i.val s ∧ bytes r.2.val = s.drawn φ ρ i.val (bytes seed.val) (bytes gx.gid.val)) ·
      (shares φ ρ (bytes gx.gid.val) (bytes salt.val) i.val (bytes seeds.val))) ⦄ :=
  Sh.shares_spec C h salt i hi seed seeds hs
theorem sums_spec (hx : IsRow x ρ) (h : IsShares sx x gid ρ i s) {set S} (hs : IsSet set S) (hS : S ∈ ρ.sets ρ.T) (hi : i ∈ S) :
    shares.Shares.sums sx x set ⦃ f good => good = true ∧ Holds (ρ.l + ρ.k) f.rest.val (s.rest ρ i S) ∧
      Holds ρ.l f.answer.val (s.answer ρ i S) ∧ Within (256 * ρ.l) (2 ^ 20) (s.answer ρ i S) ∧
      Within (256 * (ρ.l + ρ.k)) (2 ^ 55) (s.rest ρ i S) ∧ (ρ.nc ≠ 0 → Within (256 * (ρ.l + ρ.k)) (2 ^ 27 * ρ.den) (s.rest ρ i S)) ⦄ :=
  Sh.sums_spec hx h hs hS hi
/-- The signer of a group and of shares under its row and name. -/
theorem signer_spec (hg : IsGroup gx g) (hk : g.ρ.kind = .pieces) (j : U16) (h : IsShares sx gx.row gx.gid g.ρ j.val s) :
    IsSigner ⟨gx, j, .Pieces sx⟩ (signer g j.val s) :=
  Sh.signer_spec hg hk j h
end Refine.RimeEarned.Pieces
