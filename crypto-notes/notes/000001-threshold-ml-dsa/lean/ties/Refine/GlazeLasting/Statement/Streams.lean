import Refine.GlazeLasting.Statement.Sponges
import Refine.GlazeLasting.Statement.Group
import Refine.MoulinUnaided.Statement.EngineText
import Refine.MoulinUnaided.Statement.Forms
/-! # Members, keys of pairs, tags, pads and draws (sections 1 and 2 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Flow Runs Words64 draws stream digest cshake strs text)
open Glaze.Argument (sample)
open GlazeJoined (zeros)
open Refine.MoulinUnaided (Word)
open Refine.MoulinUnaided.Wire (Holding)
open Refine.MoulinUnaided.Ring (big)

/-! ## The text -/

/-- A party of a key: the name g, its number, T, and the pair keys by party with the own key at the own place. -/
structure Member where
  key : Bytes
  (party T : ℕ)
  pairs : List Bytes
namespace Member
variable (μ : Member)
def Sized : Prop := 2 ≤ μ.T ∧ μ.T ≤ μ.pairs.length ∧ 4 ≤ μ.pairs.length ∧ μ.pairs.length ≤ 32 ∧ μ.party < μ.pairs.length
/-- The member of a key that serves a group of threshold T, if its N keys are not zero and all differ. -/
def of (Γ : GlazeJoined.Setting) (κ : GlazeJoined.Key) : Except error.Abort Member := do
  let μ : Member := ⟨κ.group, κ.id, Γ.T, κ.pairs⟩
  need (κ.Serves Γ) .Task
  need μ.Sized .Task
  need (zeros 32 ∉ μ.pairs ∧ μ.pairs.Nodup) .Task
  pure μ
/-- The tests on the numbers and the keys alone. -/
def tested : Except error.Abort Member := do need μ.Sized .Task; need (zeros 32 ∉ μ.pairs ∧ μ.pairs.Nodup) .Task; pure μ
/-- The digest that a load keeps for the test at a start (section 4). It is never sent. -/
def digest : Bytes := read (stream cshake "glaze-lasting/member" [μ.key, le 1 μ.party ++ le 1 μ.T, μ.pairs.flatten]) 0 32
/-- One key of 32 bytes for each place of the set, under a label, with zeros at the own place. -/
def keysOn (l : String) (set : List ℕ) : List Bytes :=
  set.map fun j => if j = μ.party then zeros 32 else read (stream cshake l [μ.pairs[j]!]) 0 32
/-- A rising set of parties that holds the member. -/
def Among (set : List ℕ) : Prop := set.Pairwise (· < ·) ∧ (∀ j ∈ set, j < μ.pairs.length) ∧ μ.party ∈ set
end Member

/-- The first n draws modulo P of a stream. -/
def drawsP (f : Flow) (n : ℕ) : Option (List F) := (draws (sample f) n 0).map (·.1)

/-- The members of a run, the own place, and the second keys of the pairs by place. -/
structure Pairs where
  set : List ℕ
  place : ℕ
  keys : List Bytes
namespace Pairs
def of (μ : Member) (set : List ℕ) : Pairs := ⟨set, set.idxOf μ.party, μ.keysOn "glaze-lasting/pair" set⟩
variable (π : Pairs)
def party : ℕ := π.set[π.place]!
/-- K(label; a, b; parts) with the member at place other. At the own place the key is 32 zero bytes, so a stream or a tag there hides and proves nothing. -/
def stream (other : ℕ) (l : String) (a b : ℕ) (parts : List Bytes) : Flow := kmac π.keys[other]! l ((le 1 a ++ le 1 b) :: parts)
/-- v plus the share of zero: for each other member the draws from K(label; lower, higher; parts), added by the lower number. -/
def padded {α : Type} [Add α] [Sub α] (draw : Flow → ℕ → Option (List α)) (l : String) (parts : List Bytes) (v : List α) : Option (List α) :=
  ((List.range π.set.length).erase π.place).foldlM (fun v o =>
    (draw (π.stream o l (min π.party π.set[o]!) (max π.party π.set[o]!) parts) v.length).map fun x =>
      List.zipWith (fun a b => if π.place < o then a + b else a - b) v x) v
def padP : String → List Bytes → List F → Option (List F) := π.padded drawsP
def padQ : String → List Bytes → List ZQ → Option (List ZQ) := π.padded drawsQ
/-- The tag on a message between this party and the member at place other, from sender to receiver. -/
def tag (other : ℕ) (sends : Bool) (step : ℕ) (ctx m : Bytes) : Bytes :=
  read (if sends then π.stream other "glaze-lasting/tag" π.party π.set[other]! [le 1 step, ctx, m]
    else π.stream other "glaze-lasting/tag" π.set[other]! π.party [le 1 step, ctx, m]) 0 32
def hand (other step : ℕ) (ctx m : Bytes) : Bytes := m ++ π.tag other true step ctx m
/-- The message in b, if its tag holds. -/
def handed (other step : ℕ) (ctx b : Bytes) : Option Bytes := let m := b.take (b.length - 32)
  if 32 ≤ b.length ∧ b.drop (b.length - 32) = π.tag other false step ctx m then some m else none
/-- The members of one set by place, with equal keys at both ends of each pair. -/
def Joined (π : ℕ → Pairs) (set : List ℕ) : Prop :=
  ∀ i < set.length, (π i).set = set ∧ (π i).place = i ∧ ∀ j < set.length, j ≠ i → (π i).keys[j]! = (π j).keys[i]!
/-- If all members pad lists of n values, the sum at each place stays. -/
def Cancels {α : Type} [AddCommGroup α] (pad : Pairs → List α → Option (List α)) : Prop := ∀ π set n (v y : ℕ → List α), Joined π set →
  (∀ i < set.length, (v i).length = n ∧ pad (π i) (v i) = some (y i)) → ∀ t, ∑ i ∈ Finset.range set.length, (y i).getD t 0 = ∑ i ∈ Finset.range set.length, (v i).getD t 0
end Pairs
/-- **The two ends of a pair meet**, in the text: members with equal pair keys are joined, pads cancel, and handed takes what hand gives. -/
def Streams.Meaning : Prop := (∀ (μ : ℕ → Member) (set : List ℕ), set.Nodup → (∀ i < set.length, (μ i).party = set[i]! ∧
      ∀ j < set.length, (μ i).pairs[set[j]!]! = (μ j).pairs[set[i]!]!) → Pairs.Joined (fun i => .of (μ i) set) set) ∧
  (∀ l parts, Pairs.Cancels (·.padP l parts) ∧ Pairs.Cancels (·.padQ l parts)) ∧
  ∀ π set, Pairs.Joined π set → ∀ i < set.length, ∀ j < set.length, j ≠ i → ∀ step ctx m, (π j).handed i step ctx ((π i).hand j step ctx m) = some m

namespace Draws
def key (secret sid : Bytes) : Bytes := digest cshake "glaze-lasting/draw-key" [secret, sid]
def stream (key : Bytes) (title : String) (k : ℕ) : Flow := Glaze.stream cshake "glaze-lasting/draw" [key, Glaze.label title, le 4 k]
/-- count values of Chain(n; last). Value i reads SHAKE256, a field of Ext, on seed i mod 4, with one draw for each weight. -/
def chain [X : moulin_core.Ext] (key : Bytes) (title : String) (k n last count : ℕ) : List ℤ := (List.range count).map fun i =>
  let ws := Moulin.Sampler.weights n last
  ∑ t : Fin ws.length, ws[t] * MoulinUnaided.Engine.gauss 13.2 155 (X.shake256 (read (stream key title k) (64 * (i % 4)) 64)) (ws.length * (i / 4) + t)
/-- The integer nearest to x that is y modulo P. -/
def near (x : ℤ) (y : F) : ℤ := x + (y - x).valMinAbs
end Draws

/-! ## The calls -/

def IsMember (m : member.Member) (μ : Member) : Prop :=
  μ = ⟨bytes m.key.val, m.party.val, m.threshold.val, strs m.pairs.val.val⟩ ∧ μ.Sized
/-- The set rises below 32, and each place has a key. -/
def PairsIs (p : pairs.Pairs) (π : Pairs) : Prop := π = ⟨nats p.set.val, p.place.val, strs p.keys.val.val⟩ ∧
  π.set.Pairwise (· < ·) ∧ (∀ j ∈ π.set, j < 32) ∧ π.set.length ≤ 32 ∧ π.place < π.set.length ∧ π.keys.length = π.set.length
def DrawsIs (d : draws.Draws) (key : Bytes) : Prop := text d = key ∧ key.length = 64
def IsChain (c : params.Chain) (n last : ℕ) : Prop := c.draws.val = n ∧ big c.extra = last ∧ n ≤ 45 ∧ last < 2 ^ 128

/-- **Members, keys of pairs, tags, pads modulo P and uniform draws.** -/
class Streams.Laws [Ext] : Prop where
  of : ∀ {g A Φ} (K : glaze_joined.keys.Key) ν, Built g A Φ →
    member.Member.of g K ⦃ r => Alike IsMember r (Member.of (GlazeJoined.setting g A Φ) (GlazeJoined.keyWith K ν)) ⦄
  bare : ∀ g (K : glaze_joined.keys.Key) b, K.serves g = .ok b → ¬ Bare g.row.form → member.Member.of g K = .ok (.Err .Task)
  tested : ∀ key (i t : Usize) (p : Slice (Array U8 32#usize)),
    member.Member.tested key i t p ⦃ r => Alike IsMember r (Member.tested ⟨bytes key.val, i.val, t.val, strs p.val⟩) ⦄
  key : ∀ {m μ}, IsMember m μ → member.Member.impl.key m ⦃ r => bytes r.val = μ.key ⦄
  party : ∀ {m μ}, IsMember m μ → member.Member.impl.party m ⦃ r => r.val = μ.party ⦄
  threshold : ∀ {m μ}, IsMember m μ → member.Member.impl.threshold m ⦃ r => r.val = μ.T ⦄
  parties : ∀ {m μ}, IsMember m μ → m.parties ⦃ r => r.val = μ.pairs.length ⦄
  pair : ∀ {m μ} (j : Usize), IsMember m μ → j.val < μ.pairs.length → m.pair j ⦃ r => bytes r.val = μ.pairs[j.val]! ⦄
  digest : ∀ {m μ}, IsMember m μ → m.digest ⦃ r => bytes r.val.val = μ.digest ⦄
  new : ∀ {m μ} (set : Slice Usize), IsMember m μ → μ.Among (nats set.val) → pairs.Pairs.new m set ⦃ r => PairsIs r (.of μ (nats set.val)) ⦄
  channel_keys : ∀ {m μ} (set : Slice Usize), IsMember m μ → μ.Among (nats set.val) →
    pairs.Pairs.channel_keys m set ⦃ r => text r = (μ.keysOn "glaze-joined/engine-pair" (nats set.val)).flatten ⦄
  len : ∀ {p π}, PairsIs p π → p.len ⦃ r => r.val = π.set.length ⦄
  own : ∀ {p π}, PairsIs p π → p.party ⦃ r => r.val = π.party ⦄
  stream : ∀ {p π s l} (other : Usize) (ab : Array Usize 2#usize) (x : Slice (Slice U8)), PairsIs p π → Spells s l → Parts 40 x →
    other.val < π.set.length → p.stream other s ab x ⦃ r => Gives r (π.stream other.val l ab.val[0]!.val ab.val[1]!.val (parts x.val)) 0 ⦄
  tag : ∀ {p π} (other : Usize) sends (step : U8) (ctx m : Slice U8), PairsIs p π → other.val < π.set.length → ctx.length < 2 ^ 40 →
    m.length < 2 ^ 40 → p.tag other sends step ctx m ⦃ r => bytes r.val = π.tag other.val sends step.val (bytes ctx.val) (bytes m.val) ⦄
  hand : ∀ {p π} (other : Usize) (step : U8) (ctx m : Slice U8) (out : alloc.vec.Vec U8), PairsIs p π → other.val < π.set.length →
    ctx.length < 2 ^ 40 → m.length < 2 ^ 40 → out.length < 2 ^ 40 →
    p.hand other step ctx m out ⦃ r => text r = text out ++ π.hand other.val step.val (bytes ctx.val) (bytes m.val) ⦄
  handed : ∀ {p π} (other : Usize) (step : U8) (ctx b : Slice U8), PairsIs p π → other.val < π.set.length → ctx.length < 2 ^ 40 →
    b.length < 2 ^ 40 → p.handed other step ctx b ⦃ r => r.map (bytes ·.val) = π.handed other.val step.val (bytes ctx.val) (bytes b.val) ⦄
  draw_p : ∀ {f i} (s : mldsa.keccak.Stream), Gives s f i → Runs (pairs.draw_p s) (sample f i) fun r y => Word r.1 y.1 ∧ Gives r.2 f y.2
  add_zero_p : ∀ {p π s l v} (x : Slice (Slice U8)) (values : Slice U64), PairsIs p π → Spells s l → Parts 40 x → Holding values.val v →
    Runs (p.add_zero_p s x values) (π.padP l (parts x.val) v) fun r y => Holding r.val y ∧ y.length = v.length
  draws_new : ∀ secret sid, draws.Draws.new secret sid ⦃ r => DrawsIs r (Draws.key (bytes secret.val) (bytes sid.val)) ⦄
  uniform_p : ∀ {d key s l} (k count : Usize), DrawsIs d key → Spells s l →
    Runs (d.uniform_p s k count) (drawsP (Draws.stream key l k.val) count.val) fun r y => Holding r.val y ∧ y.length = count.val
  uniform_q : ∀ {d key s l} (k count : Usize), DrawsIs d key → Spells s l →
    Runs (d.uniform_q s k count) (drawsQ (Draws.stream key l k.val) count.val) fun r y => AreZ r.val y ∧ y.length = count.val
  bytes : ∀ {d key s l} (k : Usize) (out : Slice U8), DrawsIs d key → Spells s l →
    d.bytes s k out ⦃ r => r.length = out.length ∧ bytes r.val = read (Draws.stream key l k.val) 0 out.length ⦄
  mod_p : ∀ x, draws.mod_p x ⦃ r => Word r (big x : F) ⦄
  near : ∀ {y v} x, Word y v → |big x| < 2 ^ 190 → draws.near x y ⦃ r => big r = Draws.near (big x) v ⦄

/-- **Pads modulo Q, and chains.** A value of a chain is at most 155 times the sum of its weights in size. -/
class Streams.Wide [Ext] : Prop where
  add_zero_q : ∀ {p π s l v} (x : Slice (Slice U8)) (values : Slice zq.Zq), PairsIs p π → Spells s l → Parts 24 x → AreZ values.val v →
    v.length ≤ 2 ^ 24 → Runs (p.add_zero_q s x values) (π.padQ l (parts x.val) v) fun r y => AreZ r.val y ∧ y.length = v.length
  chain : ∀ {d key s l c n last} (k count : Usize), DrawsIs d key → Spells s l → IsChain c n last → count.val ≤ 2 ^ 24 →
    d.chain s k c count ⦃ r => r.val.map big = Draws.chain key l k.val n last count.val ∧
      ∀ x ∈ r.val, |big x| ≤ 155 * (Moulin.Sampler.weights n last).sum ⦄

def Streams.Claim : Prop := ∀ [Ext], Words64 → ∀ [Arith.Laws], Streams.Laws
def Streams.WideClaim : Prop := ∀ [Ext], Words64 → ∀ [Arith.Laws] [Many.Laws], Streams.Wide
end Refine.GlazeLasting
