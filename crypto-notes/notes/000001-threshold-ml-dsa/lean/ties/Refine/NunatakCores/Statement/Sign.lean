import Refine.NunatakCores.Statement.Pads
import Refine.NunatakCores.Statement.View
import Refine.NunatakCores.Statement.Keys
/-! # A signer's messages after the message is known

Section 4 of specs/nunatak-cores.md: layer keys, digests, the four steps and Check, with the MACs of approvers of section 8. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine nunatak_cores Refine.SeedEngine
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq ntt)
open Refine.Mldsa (read rq)

/-- The layer keys of a holder, with zeros at its own place. -/
def layerKeys (k : keys.Keys) (group : Bytes) : List Bytes := (List.range k.terms.n.val).map fun l =>
  if l = k.me.val then List.replicate 32 0 else read (tape k l "nunatak-cores/layer" group) 0 32
/-- The MAC of approver a toward signer j, on kid, the set-up, the last digest g of a batch and the digest h of the message. -/
def approval (key kid setup g h : Bytes) (a j : ℕ) : Bytes :=
  short key "nunatak-cores/approve" (kid ++ setup ++ g ++ h ++ le 1 a ++ le 1 j)
/-- d₀ of attempt k, and the digest after the common part of a reply. -/
def first (g : Bytes) (k : ℕ) (h : Bytes) : Bytes := digest "nunatak-cores/view" (g ++ le 1 k ++ h)
def next (d reply : Bytes) : Bytes := digest "nunatak-cores/reply" (d ++ reply)

/-- T holders sign, and j is one of them. -/
def Signs (p : Profile) (j S : ℕ) : Prop := (members S).card = T p ∧ S < 2 ^ p.n.val ∧ S.testBit j
/-- What holder j reads of an item in signing. -/
structure FitItem (p : Profile) (j : ℕ) (x : items.Item) : Prop where
  part : x.part.val ≤ p.stages.val
  points : x.points.val.length = (if x.part.val = 0 then 1280 else block p) ∧ Red x.points.val
  own : x.part.val = 0 → x.signers.val.testBit j → x.own.val.length = 1280
/-- What a signer reads of an attempt. The release modulo q needs small masks and the points of m₀. -/
structure FitAttempt (p : Profile) (a : items.Attempt) : Prop where
  difference : a.difference.val.length = 1536
  w : a.w.val.length = 4 ∧ ∀ v ∈ a.w.val, v.val.length = deg p * 24
  zeta : a.zeta.val.length = T p ∧ RedF a.zeta.val
  bitZeta : a.bit_zeta.val.length = T p
  shown : Red a.shown.1.val
  mask : a.mask.val.length = 1280
  joint : releaseBits p = none → (∀ m ∈ a.mask.val, 0 ≤ m.val ∧ m.val < 2 ^ 16) ∧ a.joint.val.length = 1280 ∧ Red a.joint.val

section
variable (sh : key.Share) (layer : List Bytes) (S : ℕ) (d : Bytes)
/-- The top. A place takes the weight at its slot. -/
def topMessage (a : items.Attempt) : Bytes :=
  let p := sh.group.profile
  (padsOf sh layer S d).bits "nunatak-cores/top" 0 768 (topBits (deg p)
    (fun l => weight (pointE (deg p)) (slotE p (slotOf p (block p) (l % block p))) S sh.me.val) a.w.val)
/-- The block of step i: L (ξ' - 16 c s₂) on its places. -/
def blockMessage (i : ℕ) (c : Rq) (x : items.Item) : Option Bytes :=
  (padsOf sh layer S d).residues "nunatak-cores/block" i
    (shifted x.points.val c (sh.s2.val.drop ((i - 1) * (block sh.group.profile / 256))) (-16) (weight pointQ 0 S sh.me.val))
/-- The nonce, L (ξ + 8 c s₁), then the terms of tags. It also gives the own terms. -/
def nonceMessage (c : Rq) (a : items.Attempt) (x : items.Item) : Option (Bytes × F × K) := do
  let p := sh.group.profile
  let L := weight pointQ 0 S sh.me.val
  let sums ← (padsOf sh layer S d).residues "nunatak-cores/nonce" (p.stages.val + 1) (shifted x.points.val c sh.s1.val 8 L)
  let tags ← tagged (padsOf sh layer S d) (tagTerms sh a c S L (weight (pointE (deg p)) 0 S sh.me.val)) (elF a.shown.1, elK a.shown.2)
  pure (sums ++ tags.1, tags.2)
/-- The release, 8 L m₀ + 8 m + u, modulo a power of two or modulo q. -/
def releaseMessage (a : items.Attempt) (u : Bytes) : Option Bytes :=
  let p := sh.group.profile
  match releaseBits p with
  | some w => some ((padsOf sh layer S d).values "nunatak-cores/release" (p.stages.val + 2) w (released a u))
  | none => (padsOf sh layer S d).residues "nunatak-cores/release" (p.stages.val + 2)
    (List.zipWith (fun (x : ℤ) (y : U32) => (x : Fq) + 8 * weight pointQ 0 S sh.me.val * res y) (released a u) a.joint.val)
end

/-- The elements of K that values at the four digits of all places fill, slot by slot. -/
def barred (p : Profile) (w : ℕ → K) : List K := (List.range p.slots.val).flatMap fun s =>
  bar ((List.range (4 * p.stages.val)).flatMap fun b => (inSlot p (block p) s).map (b * block p + ·)) w
/-- Check, on the own terms and the two private sums. -/
def Check (sh : key.Share) (s : Shown) (own sums : F × K) : Prop :=
  own.1 + sums.1 = dot (elsF sh.tag.val) ((List.range 256).map (slotF (s.psi.map ntt) (s.low.map ntt))) ∧
  own.2 + sums.2 = dot (elsK sh.bit_tag.val) (barred sh.group.profile fun i => (((number s.top).testBit i).toNat : K))

variable [X : nunatak_cores.Ext]
/-- **Layer keys, MACs and digests.** -/
def Digests : Prop :=
  (∀ k (group : Slice U8), Either k → sign.layer k group ⦃ r => keyBytes r.val = layerKeys k (bytes group.val) ⦄) ∧
  (∀ key (names : Array (Array U8 64#usize) 4#usize) (a j : Usize), sign.approval key names a j ⦃ r => bytes r.val =
    approval (bytes key.val) (bytes names.val[0]!.val) (bytes names.val[1]!.val) (bytes names.val[2]!.val) (bytes names.val[3]!.val) a.val j.val ⦄) ∧
  (∀ L g (k : Usize) h, sign.first L g k h ⦃ r => bytes r.val = first (bytes g.val) k.val (bytes h.val) ⦄) ∧
  ∀ L d (reply : Slice U8), sign.next L d reply ⦃ r => bytes r.val = next (bytes d.val) (bytes reply.val) ⦄

/-- **The four steps.** Each call appends the message of its step to out. -/
def Sends : Prop := Words64 → ∀ (sh : key.Share) (layer : Slice (Array U8 32#usize)) L t (st : sign.Step) (out : alloc.vec.Vec U8),
  let p := sh.group.profile
  let keys := keyBytes layer.val
  let S := st.signers.val
  let d := bytes st.d.val
  FitShare sh → IsLimits L p t → layer.val.length = p.n.val → Signs p sh.me.val S → out.val.length < 2 ^ 59 →
  (∀ a, FitAttempt p a → st.number.val = 0 →
    sign.Step.top st sh layer L a out ⦃ r => bytes r.val = bytes out.val ++ topMessage sh keys S d a ⦄) ∧
  (∀ v x b, FitView v → FitItem p sh.me.val x → x.part.val ≠ 0 → 1 ≤ st.number.val → st.number.val ≤ p.stages.val →
    blockMessage sh keys S d st.number.val (shown v).c x = some b →
    sign.Step.block st sh layer L v x out ⦃ r => bytes r.val = bytes out.val ++ b ⦄) ∧
  (∀ v a x b own, FitView v → FitAttempt p a → FitItem p sh.me.val x → x.part.val = 0 → st.number.val = p.stages.val + 1 →
    nonceMessage sh keys S d (shown v).c a x = some (b, own) →
    sign.Step.nonce st sh layer L v a x out ⦃ r o => IsPair r own ∧ bytes o.val = bytes out.val ++ b ⦄) ∧
  ∀ a (u : Slice U8) b, FitAttempt p a → u.val.length = 1280 → st.number.val = p.stages.val + 2 →
    releaseMessage sh keys S d a (bytes u.val) = some b →
    sign.Step.release st sh layer L a u out ⦃ r => bytes r.val = bytes out.val ++ b ⦄

/-- **Lengths.** Each message has the length that the coordinator expects. -/
def Lengths : Prop := ∀ (sh : key.Share) keys S d, let p := sh.group.profile
  Row p → Signs p sh.me.val S →
  (∀ a, (topMessage sh keys S d a).length = sentBytes p 0) ∧
  (∀ i c x, FitItem p sh.me.val x → x.part.val ≠ 0 → 1 ≤ i → i ≤ p.stages.val → ∀ b ∈ blockMessage sh keys S d i c x, b.length = sentBytes p i) ∧
  (∀ c a x, FitItem p sh.me.val x → x.part.val = 0 → ∀ b ∈ nonceMessage sh keys S d c a x, b.1.length = sentBytes p (p.stages.val + 1)) ∧
  ∀ a u, FitAttempt p a → u.length = 1280 → ∀ b ∈ releaseMessage sh keys S d a u, b.length = sentBytes p (p.stages.val + 2)

/-- **Check.** -/
def Checks : Prop := Words64 → ∀ (sh : key.Share) L t v (own sums : fq.F × k.K) x y, FitShare sh → IsLimits L sh.group.profile t →
  FitView v → IsPair own x → IsPair sums y → sign.check sh L v own sums ⦃ r => (r = true ↔ Check sh (shown v) x y) ⦄

end Refine.NunatakCores
