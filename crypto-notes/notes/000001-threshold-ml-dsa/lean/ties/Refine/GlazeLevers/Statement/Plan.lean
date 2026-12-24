import Rust.GlazeLeversSession.Funs
import Refine.GlazeLevers.Statement.Layout
import Refine.GlazeLevers.Statement.Ring
import Refine.GlazeSamples.Statement.Beside
import Refine.GlazeSamples.Statement.Bytes
import Refine.MoulinUnaided.Statement.Reading
/-! # What a task fixes of a session, its lengths, and the coordinator's sums (section 4 of specs/glaze-lasting-levers.md) -/
noncomputable section
namespace Refine.GlazeLevers
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Classical
open Common (Bytes)
open Moulin (Fp)
open Glaze (Words64 text)
open GlazeLasting (productBits)
open GlazeLasting.Plan (field)
open MoulinUnaided.Wire (Field FieldsAre Form Holding Parties formOf pack unpack)

/-- The class, the samples, the pairs that Multiply takes, the first of the last samples, and the groups of Check. -/
structure Plan where
  cls : class.Class
  samples : ℕ
  products : List (ℕ × ℕ)
  (last groups : ℕ)
def planOf (p : session.Plan) : Plan := ⟨p.class, p.samples.val, twos p.products.val, p.last.val, p.groups.val⟩
/-- The steps that send a field of the channel. -/
inductive Move | listed | project | early
def moveOf : session.Step → Move | .Listed => .listed | .Project => .project | .Early => .early
/-- The bits qb of a quotient, yb of a carry and cb of a top of a product, among s signers. -/
def qb (s : ℕ) : ℕ := Nat.clog 2 s
def yb (s : ℕ) : ℕ := s.log2 + 1
def cb (s : ℕ) : ℕ := productBits s - 43
/-- The numbers below count that fall to a rank. -/
def ranked (count s rank : ℕ) : List ℕ := (List.range count).filter (· % s = rank)
/-- The elements of a list that fall to each rank, rising, in so many bits. -/
def byRank (v : List ℕ) (s bits : ℕ) : List Bytes := (List.range s).map fun r => pack bits ((ranked (v.length / 256) s r).flatMap fun e => (v.drop (256 * e)).take 256)

namespace Plan
variable (p : Plan)
def n : ℕ := 256 * p.samples
def rows : ℕ := (kind p.cls).rows
def sb : ℕ := 132 - (kind p.cls).cut
/-- The class holds all slots, the squares come first, the crosses rise and name two samples, and there are at most 2.5 products for each sample. -/
def Fits : Prop := 0 < p.samples ∧ p.n ≤ cap p.cls ∧ p.last ≤ p.samples ∧ p.groups ≤ 64 ∧ p.samples ≤ p.products.length ∧ 2 * p.products.length ≤ 5 * p.samples ∧
  p.products.take p.samples = (List.range p.samples).map (fun j => (j, j)) ∧ (∀ y ∈ p.products.drop p.samples, y.1 < y.2 ∧ y.2 < p.samples) ∧
  (p.products.drop p.samples).IsChain fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2
/-- The first place of a group toward one verifier, the handed places h, and the pads toward one member. -/
def first (group : ℕ) : ℕ := p.rows + 8 + 10 * group
def handed : ℕ := 8 + 10 * p.groups
def pads : ℕ := 6 + 10 * p.groups
def fields : Move → List Field
  | .listed => [field .listed (.bytes ((148 * p.rows + 7) / 8))]
  | .project => [field .summed ⟨p.rows, (kind p.cls).zBits, 0⟩]
  | .early => [field .handed (.bytes 179)]
/-- Bytes beside the channel. -/
def sentSamples : ℕ := 32 * p.samples * p.sb
def summed (s : ℕ) : ℕ := 32 * p.last * p.sb + 32 * (p.samples - p.last) * (p.sb + qb s)
def quotients (s rank : ℕ) : ℕ := 32 * (ranked p.last s rank).length * qb s
def sentBits (s : ℕ) : ℕ := 32 * p.products.length * cb s
def carries (s rank : ℕ) : ℕ := 32 * (ranked p.products.length s rank).length * yb s
end Plan

/-- Sums over the integers of lists of count values in so many bits. A list of another length is refused. -/
structure Adder where
  bits : ℕ
  sums : List ℕ
def Adder.take (a : Adder) (y : Bytes) : Option Adder :=
  if y.length = a.sums.length * a.bits / 8 then some ⟨a.bits, List.zipWith (· + ·) a.sums (unpack a.bits a.sums.length y)⟩ else none
/-- Upload: the sums modulo 2^sb before the last samples and whole from there on, and the quotients by rank. -/
def Plan.closeSums (p : Plan) (s : ℕ) (su : List ℕ) : Bytes × List Bytes := let low := su.take (256 * p.last)
  (pack p.sb (low.map (· % 2 ^ p.sb)) ++ pack (p.sb + qb s) (su.drop (256 * p.last)), byRank (low.map (· / 2 ^ p.sb)) s (qb s))
/-- Multiply: the slots of Q cy, and the carries by rank. -/
def closeCarries (s : ℕ) (c : List ℕ) : List Fp × List Bytes := let cy := c.map fun x => (2 * x + s + 2 ^ cb s) / 2 ^ (cb s + 1)
  (Ring.carried cy, byRank cy s (yb s))

/-- The sums of k lists of count values. -/
def AdderIs (x : session.Adder) (a : Adder) (count k : ℕ) : Prop :=
  formOf x.form = ⟨count, a.bits, 0⟩ ∧ nats x.sums.val = a.sums ∧ a.sums.length = count ∧ ∀ v ∈ a.sums, v ≤ k * (2 ^ a.bits - 1)
def SumsAre (x : session.Sums) (p : Plan) (s : ℕ) (a : Adder) (k : ℕ) : Prop := p.Fits ∧ (2 ≤ s ∧ s ≤ 32) ∧ AdderIs x.adder a p.n k ∧ a.bits = p.sb ∧ x.signers.val = s ∧
  x.forms.val.map formOf = [⟨256 * p.last, p.sb, 0⟩, ⟨256 * (p.samples - p.last), p.sb + qb s, 0⟩]
def CarriesAre (x : session.Carries) (p : Plan) (s : ℕ) (a : Adder) (k : ℕ) : Prop :=
  p.Fits ∧ (2 ≤ s ∧ s ≤ 32) ∧ AdderIs x.adder a (256 * p.products.length) k ∧ a.bits = cb s ∧ x.signers.val = s
/-- Both take the list, or both refuse it and nothing changes. -/
def Took {α : Type} (Is : α → Adder → ℕ → Prop) (x : α) (k : ℕ) (r : Bool × α) : Option Adder → Prop
  | some a => r.1 = true ∧ Is r.2 a (k + 1) | none => r = (false, x)

/-- **Plans, lengths and the coordinator's sums**, for 2 to 32 signers. A sum closes after s lists at most. -/
class Plan.Laws [Ext] : Prop where
  clone : ∀ p, session.Plan.Insts.CoreCloneClone.clone p = .ok p
  fits : ∀ p : session.Plan, p.samples.val < 2 ^ 32 → p.products.length < 2 ^ 32 → p.fits ⦃ b => b = true ↔ (planOf p).Fits ⦄
  first : ∀ p (g : Usize), g.val ≤ 65 → session.Plan.first p g ⦃ r => r.val = (planOf p).first g.val ⦄
  fields : ∀ m p (ps : Parties), session.fields m p ⦃ v => FieldsAre v.val ps ((planOf p).fields (moveOf m)) ⦄
  lengths : ∀ p (s rank : Usize), (planOf p).Fits → 2 ≤ s.val → s.val ≤ 32 → rank.val < s.val → let P := planOf p
    session.sent_samples p ⦃ r => r.val = P.sentSamples ⦄ ∧ session.summed p s ⦃ r => r.val = P.summed s.val ⦄ ∧
    session.quotients p s rank ⦃ r => r.val = P.quotients s.val rank.val ⦄ ∧ session.sent_bits p s ⦃ r => r.val = P.sentBits s.val ⦄ ∧
    session.carries p s rank ⦃ r => r.val = P.carries s.val rank.val ⦄
  sums : ∀ p (s : Usize), (planOf p).Fits → 2 ≤ s.val → s.val ≤ 32 →
    session.Sums.new p s ⦃ x => SumsAre x (planOf p) s.val ⟨(planOf p).sb, .replicate (planOf p).n 0⟩ 0 ⦄
  takeSamples : ∀ {x p s a k} (y : Slice U8), SumsAre x p s a k → k < 2 ^ 32 → x.take y ⦃ r => Took (SumsAre · p s) x k r (a.take (bytes y.val)) ⦄
  closeSums : ∀ {x p s a k}, SumsAre x p s a k → k ≤ s → x.close ⦃ r => (text r.1, r.2.val.map text) = p.closeSums s a.sums ⦄
  carries : ∀ p (s : Usize), (planOf p).Fits → 2 ≤ s.val → s.val ≤ 32 →
    session.Carries.new p s ⦃ x => CarriesAre x (planOf p) s.val ⟨cb s.val, .replicate (256 * (planOf p).products.length) 0⟩ 0 ⦄
  takeBits : ∀ {x p s a k} (y : Slice U8), CarriesAre x p s a k → k < 2 ^ 32 → x.take y ⦃ r => Took (CarriesAre · p s) x k r (a.take (bytes y.val)) ⦄
  closeCarries : ∀ {x p s a k}, CarriesAre x p s a k → k ≤ s →
    x.close ⦃ r => Holding r.1.val (closeCarries s a.sums).1 ∧ r.2.val.map text = (closeCarries s a.sums).2 ⦄
def Plan.Claim : Prop := ∀ [Ext], Words64 → ∀ [GlazeLasting.Arith.Laws] [Class.Laws] [Ring.Laws] [GlazeSamples.Wide.Laws] [GlazeSamples.Packed.Laws],
  GlazeSamples.Bits → Plan.Laws

end Refine.GlazeLevers
