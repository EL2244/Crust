import Refine.FrazilRobust.Statement.Draw
import RobustTables.Statement.Coordinator
import Rust.FrazilRobust.Funs.Commit
/-! # Commit from keyed noise and pads, leaves and roots

The paragraph on roots in section 5 of specs/frazil-robust.md. Part 0 has the 1,280 places of y, and part 1 the 1,536 places of w.
A value is none if a stream of pads holds too few strings under q. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil_robust.commit (At)
open frazil.sources (Want)
open _root_.Moulin (Digits phase)

/-! ## An attempt -/
/-- What Commit reads of an attempt: the name of its batch, its index, its slot and both panels. -/
structure Site where
  rid : Bytes
  (index slot first members : ℕ)
def siteIn (a : At) : Site := ⟨bytes a.rid.val, a.index.val, a.slot.val, (nats a.panels.val)[0]!, (nats a.panels.val)[1]!⟩
def siteOf (p : Profile) (s : items.Source) (y : ℕ) : Site := ⟨bytes s.rid.val, y, slotOf s y, panelOf p s 0 y, panelOf p s 1 y⟩
/-- A value over all sets without its owners: its block, its slot and these owners. -/
abbrev Wish := ℕ × ℕ × ℕ
def wish (w : Want) : Wish := (w.block.val, w.slot.val, w.owner.val)
/-- The pairs of members of a list, in order. -/
def pairsOf : List ℕ → List (ℕ × ℕ)
  | [] => []
  | j :: l => l.map (j, ·) ++ pairsOf l

namespace Site
variable (p : Profile) (a : Site)
structure Fits : Prop where
  panels : card a.first = panelSize p 0 ∧ card a.members = panelSize p 1 ∧ a.members < 2 ^ p.n.val ∧ a.first &&& a.members = a.first
  numbers : a.rid.length = 64 ∧ a.index < 128 ∧ a.slot < p.slots.val
def panel (part : ℕ) : ℕ := if part = 0 then a.first else a.members
/-- The places of a part at which j sends, and the bytes of its Commit. -/
def sent (part j : ℕ) : ℕ := if (a.panel part).testBit j then places part else 0
def size (j : ℕ) : ℕ := (a.sent 0 j * 23 + 7) / 8 + (1536 * p.digits.val + 7) / 8
/-- The other members, the keys of member j, and all keys. -/
def others (j : ℕ) : List ℕ := (rising a.members).erase j
def noise (j : ℕ) : Wish := (noiseKey a.index j, 0, 2 ^ j)
def term (j l : ℕ) : Wish := (termKey a.index (min j l) (max j l), 0, 2 ^ j + 2 ^ l)
def keysOf (j : ℕ) : List Wish := a.noise j :: (a.others j).map (a.term j)
def keys : List Wish := (rising a.members).map a.noise ++ (pairsOf (rising a.members)).map fun e => a.term e.1 e.2
/-- pr(L_j k y) modulo 2^17 on count points y, and half of it in part 1. -/
def centres (part j count : ℕ) (y : ℕ → GR (deg p) 17) : List ℕ := (List.range count).map fun i =>
  prG (deg p) 17 (weight (pointG (deg p) 17) (inG (deg p) 17 (slotAt p a.slot)) (a.panel part) j * (scaleOf p part : GR (deg p) 17) * y i) / 2 ^ part
/-- The terms of a part before the pads, from centres u and points v of μ or A μ. -/
def terms (seed : Bytes) (part j : ℕ) (u v : List ℕ) : List ℕ := (List.range (a.sent part j)).map fun i =>
  ((rounding (17 - part) u[i]! (noiseAt p seed part i) : Fq) + (if part = 0 then -1 else 1) * weight pointQ 0 (a.panel part) j * v[i]!).val
/-- The pads of j with the other member l under the key k, first for part 0 if both send it. -/
def cover (j : ℕ) (x : List ℕ × List ℕ) (l : ℕ × K) : Option (List ℕ × List ℕ) := do
  let t := prf (kBytes l.2) "frazil-robust/commit" (a.rid ++ le 2 a.index ++ le 1 (min j l.1) ++ le 1 (max j l.1))
  let both := a.first.testBit l.1
  let u ← manyBelowQ t (if both then x.1.length else 0) 0
  let v ← manyBelowQ t 1536 u.2
  pure (if both then moved q (j < l.1) x.1 u.1 else x.1, moved q (j < l.1) x.2 v.1)
/-- The Commit of member j, from its centres, its points of μ at 0 and its keys. -/
def commit (g : Group) (j : ℕ) (first second μ : List ℕ) (keys : List K) : Option Bytes :=
  let p := g.profile
  let seed := digest "frazil-robust/seed" (kBytes keys[0]! ++ a.rid ++ le 2 a.index ++ le 1 j)
  let image := List.ofFn fun i => ((matrix g).app (asVec μ) i).val
  (((a.others j).zip keys.tail).foldlM (a.cover j) (a.terms p seed 0 j first μ, a.terms p seed 1 j second image)).map fun x =>
    pack 23 x.1 ++ pack p.digits.val (x.2.map fun d => 2 ^ p.digits.val * d / q)
def leaf (j : ℕ) (salt message : Bytes) : Bytes := digest "frazil-robust/leaf" (a.rid ++ le 2 a.index ++ le 1 j ++ salt ++ message)
/-- The terms of both parts in a Commit, unless it is malformed. -/
def read (j : ℕ) (b : Bytes) : Option (List ℕ × List ℕ) := let n := (a.sent 0 j * 23 + 7) / 8
  if b.length = a.size p j then (unpackQ (a.sent 0 j) (b.take n)).bind fun u => (unpack p.digits.val 1536 (b.drop n)).map (u, ·) else none
end Site
def rootOf (rid : Bytes) (j : ℕ) (leaves : List Bytes) : Bytes := digest "frazil-robust/root" (rid ++ le 1 j ++ leaves.flatten)
/-- Point i of a part among m planes of (x₁, 2 x₂). -/
def partAt (m : ℕ) (x : List U64) (part i : ℕ) : GR m 17 := laneG m 17 2816 x (1280 * part + i)
/-- e, and w* = rd(⌊q (2J + T₂) / 2^(r + 1)⌉ + A e), from the terms of all members. -/
def added (g : Group) (v : List (List ℕ × List ℕ)) : Vec 5 Fq × Digits :=
  let r := g.profile.digits.val
  let e : Vec 5 Fq := fun i => ((v.map (·.1.getD i.val 0)).sum : ℕ)
  (e, phase fun i => ((q * (2 * ((v.map (·.2[i.val]!)).sum % 2 ^ r) + panelSize g.profile 1) + 2 ^ r) / 2 ^ (r + 1) : ℕ) + (matrix g).app e i)
def bothIn (t : Array (alloc.vec.Vec U32) 2#usize) : List ℕ × List ℕ := (nats (t.val[0]!).val, nats (t.val[1]!).val)

/-! ## Claims -/
variable [X : Ext]
omit X in
/-- **Panels, sizes and keys of an attempt.** -/
def Sites : Prop := Words64 → ∀ g : Group, let p := g.profile; Robust p →
  (∀ s (y : Usize), IsSource g s → y.val < 128 → At.new p s y ⦃ a => siteIn a = siteOf p s y.val ⦄ ∧ (siteOf p s y.val).Fits p) ∧
  ∀ a, (siteIn a).Fits p → At.keys a ⦃ r => r.val.map wish = (siteIn a).keys ⦄ ∧ ∀ j : Usize, j.val < 32 →
    At.bytes a p j ⦃ r => r.val = (siteIn a).size p j.val ⦄ ∧ At.keys_of a j ⦃ r => r.val.map wish = (siteIn a).keysOf j.val ⦄ ∧
    ∀ part : Usize, part.val < 2 → At.sends a part j ⦃ r => (r = true ↔ ((siteIn a).panel part.val).testBit j.val) ⦄ ∧
      At.places a part j ⦃ r => r.val = (siteIn a).sent part.val j.val ⦄

omit X in
/-- **Centres,** from planes of any count of points, or from those of (x₁, 2 x₂). -/
def Centres : Prop := Words64 → ∀ p a (part j : Usize) (y : Slice U64), Robust p → (siteIn a).Fits p → part.val < 2 → j.val < p.n.val →
  (∀ count, y.val.length = deg p * count → ((siteIn a).panel part.val).testBit j.val →
    At.centres a p part j y ⦃ r => nats r.val.val = (siteIn a).centres p part.val j.val count (laneG (deg p) 17 count y.val) ⦄) ∧
  (y.val.length = deg p * 2816 → At.part a p part j y ⦃ r =>
    nats r.val.val = (siteIn a).centres p part.val j.val ((siteIn a).sent part.val j.val) (partAt (deg p) y.val part.val) ⦄)

/-- **A member's Commit,** its leaf and its root. -/
def Commits : Prop := ∀ aes, Sound aes →
  (∀ a (j : Usize) (salt message : Slice U8), At.leaf a j salt message ⦃ r => bytes r.val = (siteIn a).leaf j.val (bytes salt.val) (bytes message.val) ⦄) ∧
  (∀ (rid : Digest) (j : Usize) (l : Slice Digest), l.val.length < 2 ^ 32 →
    commit.root rid j l ⦃ r => bytes r.val = rootOf (bytes rid.val) j.val (l.val.map (bytes ·.val)) ⦄) ∧
  ∀ g a (j : Usize) (first second : Slice U64) (μ : Slice U32) (keys : Slice seed_engine.k.K) b, let p := g.profile; let x := siteIn a
    FirmGroup g → x.Fits p → x.members.testBit j.val → j.val < 32 → Sized (x.sent 0 j.val) (2 ^ 17) first.val → Sized 1536 (2 ^ 16) second.val →
    Sized 1280 q μ.val → keys.val.length = p.t.val → x.commit g j.val (nats first.val) (nats second.val) (nats μ.val) (elsK keys.val) = some b →
    At.form a g j (first, second, μ) keys ⦃ r => bytes r.val.val = b ∧ b.length = x.size p j.val ⦄

/-- **The coordinator reads Commits** on all bytes, and adds those of up to 32 members. -/
def Adds : Prop := ∀ aes, Sound aes → ∀ g, FirmGroup g → let p := g.profile
  (∀ a (j : Usize) (b : Slice U8), j.val < 32 →
    At.read a p j b ⦃ r => Matches (bothIn · = ·) r (orElse .Malformed ((siteIn a).read p j.val (bytes b.val))) ⦄) ∧
  ∀ v : Slice (Array (alloc.vec.Vec U32) 2#usize), v.val.length ≤ 32 →
    (∀ t ∈ v.val, (Sized 0 q (t.val[0]!).val ∨ Sized 1280 q (t.val[0]!).val) ∧ Sized 1536 (2 ^ p.digits.val) (t.val[1]!).val) →
    commit.add g v ⦃ e w => Below Common.q e.val (added g (v.val.map bothIn)).1 ∧ IsDigits w.val (added g (v.val.map bothIn)).2 ⦄

omit X in
open _root_.MoulinTables _root_.RobustTables in
/-- **These are the digits and the sums of the model,** for members listed once, of which those outside the first panel send nothing on y. -/
def CommitJoined : Prop := ∀ (π : MoulinTables.Profile) (Y : Firm π) (g : Group), Y.digits = g.profile.digits.val →
  (∀ u : Vec 5 Common.Fq × Vec 6 Common.Fq, List.ofFn (Y.cut u).2 = (List.ofFn fun i => (u.2 i).val).map fun d => 2 ^ g.profile.digits.val * d / q) ∧
  ∀ (a : MoulinTables.Name) (m : π.Party → Sent) (l : List π.Party), l.Nodup → l.toFinset = π.narrow a 0 → π.wide a 0 ⊆ π.narrow a 0 →
    π.T₂ = panelSize g.profile 1 → let x := Y.stocked (matrix g) a m
    (x.e, x.w) = added g (l.map fun j => (if j ∈ π.wide a 0 then asList (m j).1 else [], List.ofFn (m j).2))

end Refine.FrazilRobust
