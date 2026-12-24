import Refine.RimeWider.Proof.Keygen.Lengths.Code
import Refine.RimeWider.Proof.Keygen.Lengths.Lists
/-! # Dealers, the lengths of entries, and lists of bodies -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

/-! ## Dealers and lengths -/
section
variable {φ : Fns} {ρ : Row}
theorem mem_dealt {i l m : ℕ} : m ∈ ρ.dealt φ i l ↔ m ∈ ρ.held φ l ∧ l ≠ i ∧ ρ.Deals φ i m :=
  Lengths.mem_dealt
theorem held_nodup (i : ℕ) : (ρ.held φ i).Nodup :=
  Lengths.held_nodup i
theorem sent_succ (j : ℕ) {l : ℕ} (h : 1 ≤ l) : ρ.sent φ j (l + 1) = ρ.sent φ j l + (ρ.dealt φ j l).length :=
  Lengths.sent_succ j h
theorem sent_mono (j : ℕ) {l l' : ℕ} (h : l ≤ l') : ρ.sent φ j l ≤ ρ.sent φ j l' :=
  Lengths.sent_mono j h
theorem entryAt_succ (r : ℕ) {j : ℕ} (h : 1 ≤ j) : ρ.entryAt φ r (j + 1) = ρ.entryAt φ r j + ρ.bodyLen φ r j + 4627 :=
  Lengths.entryAt_succ r h
theorem entryAt_mono (r : ℕ) {j j' : ℕ} (h : j ≤ j') : ρ.entryAt φ r j ≤ ρ.entryAt φ r j' :=
  Lengths.entryAt_mono r h
/-- A reply has fewer than 2^31 bytes. -/
theorem entryAt_lt (hρ : ρ ∈ rows) (r : ℕ) : ρ.entryAt φ r (ρ.N + 1) < 2 ^ 31 :=
  Lengths.entryAt_lt hρ r
theorem bodyLen_lt (hρ : ρ ∈ rows) (r : ℕ) {j : ℕ} (hj : j ∈ ρ.parties) : ρ.bodyLen φ r j + 4627 < 2 ^ 31 :=
  Lengths.bodyLen_lt hρ r hj
/-- The dealer of a piece holds it. The dealer of a piece of i is a party up to i, and no other party deals that piece. -/
theorem Row.Deals.held {i m : ℕ} (h : ρ.Deals φ i m) : m ∈ ρ.held φ i :=
  Lengths.deals_held h
theorem dealer_of (hF : Fills φ ρ) (hρ : ρ ∈ rows) {i m : ℕ} (h : m ∈ ρ.held φ i) : let j := (members (ρ.holders φ)[m]!).head!
    j ∈ ρ.parties ∧ j ≤ i ∧ ∀ l, ρ.Deals φ l m ↔ l = j :=
  Lengths.dealer_of hF hρ h
end

theorem least_spec (s : U64) (h : (setOf s.val).Nonempty) :
    keygen.least s ⦃ j => (members (setOf s.val)).head? = some j.val ⦄ :=
  Lengths.least_spec s h
section
variable {φ : Fns} {x : keygen.Setup} {d : Description} (h : IsSetup φ x d)
include h
/-- The test whether party i deals the piece at place m. -/
theorem deals_spec (m : Usize) (hm : m.val < (d.ρ.holders φ).length) :
    keygen.least x.holders.val[m.val]! ⦃ j => ∀ i, d.ρ.Deals φ i m.val ↔ j.val = i ⦄ :=
  Lengths.deals_spec h.toIsPlaced m hm
theorem setup_deal_spec (i l : U16) : keygen.Setup.deal x i l ⦃ v => nats v.val = d.ρ.dealt φ i.val l.val ⦄ :=
  Lengths.setup_deal_spec h.toIsPlaced i l
theorem dealt_below_spec (j stop : U16) (hj : j.val ∈ d.ρ.parties) (hs : 1 ≤ stop.val ∧ stop.val ≤ d.ρ.N + 1) :
    keygen.Setup.dealt_below x j stop ⦃ n => n.val = d.ρ.sent φ j.val stop.val ⦄ :=
  Lengths.dealt_below_spec h.toIsPlaced j stop hj hs
theorem body_len_spec (r : U8) (j : U16) (hj : j.val ∈ d.ρ.parties) :
    keygen.Setup.body_len x r j ⦃ n => n.val = d.ρ.bodyLen φ r.val j.val ⦄ :=
  Lengths.body_len_spec h r j hj
end
theorem setup_read_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) (b : Slice U8) (hF : Served φ (bytes b.val)) :
    keygen.Setup.read b ⦃ (Gives (IsSetup φ) · (Description.read φ (bytes b.val))) ⦄ :=
  Lengths.setup_read_spec hX b hF

/-! ## Lists of bodies -/
theorem digests_of_spec (v : Values) (h : ∀ b ∈ v.val, 64 ≤ b.val.length) :
    keygen.digests_of v ⦃ y => y.val.map (bytes ·.val) = (owned v.val).map (·.take 64) ⦄ :=
  Lengths.digests_of_spec v h
theorem tails_of_spec (v : Values) (h : ∀ b ∈ v.val, 64 ≤ b.val.length) :
    keygen.tails_of v ⦃ y => owned y.val = (owned v.val).map (·.drop 64) ⦄ :=
  Lengths.tails_of_spec v h
theorem joined_spec (v : Values) (h : (owned v.val).flatten.length < 2 ^ 31) :
    keygen.joined v ⦃ (Same · (owned v.val).flatten) ⦄ :=
  Lengths.joined_spec v h
theorem openings_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) (v : Values) (h : v.val.length ≤ 64) :
    keygen.openings v ⦃ (Same · ((owned v.val).flatMap (φ.H "opening" [·]))) ⦄ :=
  Lengths.openings_spec hX v h
end Refine.RimeWider
