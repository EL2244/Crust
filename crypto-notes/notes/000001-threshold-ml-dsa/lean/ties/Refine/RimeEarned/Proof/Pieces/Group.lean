import Refine.RimeEarned.Proof.Pieces.Group.Load
/-! # Records, groups and Load: record.rs and load.rs -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {dx : describe.Description} {d : Description}

theorem record_len_spec (h : IsRow x d.ρ) : pieces.record.record_len x ⦃ n => n.val = d.recordLen ⦄ :=
  Rec.record_len_spec h
theorem record_spec (h : IsDescription φ dx d) (rho) (t : Slice Poly) (salt) (digests : Slice U8) (ht : AllRed t.val d.ρ.k)
    (hd : digests.length ≤ 2 ^ 20) : pieces.record.record dx rho t salt digests ⦃ r _ => let sum := vq t.val d.ρ.k
      r.length = d.saltAt + 128 + digests.length ∧
      Same r (d.bytes.take 68 ++ pkEncode d.ρ.P (bytes rho.val) (sum.map (·.map fun r => (power2Round r).1)) ++
        packed 13 d.ρ.k (fun p => 4096 - (power2Round (sum[p / 256]!)[p % 256]!).2) ++ bytes salt.val ++ d.did φ ++ bytes digests.val) ⦄ :=
  Rec.record_spec h rho t salt digests ht hd
theorem identifier_spec (C : Computes φ) (h : IsDescription φ dx d) (view₁) (record : Slice U8) (hr : 100 ≤ record.length) :
    pieces.record.identifier dx view₁ record ⦃ a => bytes a.val = d.kid φ (bytes view₁.val) (bytes record.val) ⦄ :=
  Rec.identifier_spec C h view₁ record hr
theorem read_record_spec (C : Computes φ) (h : IsDescription φ dx d) (record : Slice U8) (hr : record.length = d.recordLen) :
    pieces.record.read dx record ⦃ (Gives IsGroup · (d.group φ (bytes record.val))) ⦄ := Rec.read_spec C h record hr
theorem close_box_spec (C : Computes φ) (h : IsGroup gx g) (seed) (i : U16) (view₁) (seeds : Slice U8) (hs : seeds.length ≤ 2 ^ 20) :
    pieces.load.close_box seed i gx view₁ seeds ⦃ r => r.length = seeds.length + 64 ∧
      Same r (closeBox φ (bytes seed.val) i.val g (bytes view₁.val) (bytes seeds.val)) ⦄ :=
  Rec.close_box_spec C h seed i view₁ seeds hs
end Refine.RimeEarned.Pieces
