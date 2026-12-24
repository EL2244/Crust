import Refine.Ogive.Statement.Values
import Refine.Rime.Proof.Fips
/-! # The memory of a keeper, as the proofs read it

These relations serve the proofs. They hold the fields of each state and the ranges that each step keeps. -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Result Rust ogive
open Common hiding fixed
open Refine.Mldsa (Poly SignedPoly AllUnder)
open AllLive.Tie (word)
open Rime.Tie (pz Chal)
variable [ogive.Ext] (τ : Terms)

/-- The number of own groups. -/
def Terms.own : ℕ := if τ.form = .three then 2 else 1
structure IsPick (x : group.Pick) (p : Pick) : Prop where
  offset : x.offset.val = p.offset.val
  w1 : x.w1.val.length = 6 ∧ AllUnder 16 x.w1.val 6 ∧ ∀ i : Fin (6 * 256), word x.w1.val i.val = (p.w1 i).val
  ctilde : bytes x.ctilde.val = p.ctilde
  c : pz x.c = p.c ∧ Chal 49 x.c
  filter : τ.form = .three → AllLive.Filter p.c
def IsNoise (x : Array I64 3#usize) (e : Noise) : Prop :=
  (x.val[0]!).val = e.g1 ∧ (x.val[1]!).val = e.g2 ∧ (IScalar.hcast .U64 x.val[2]!).val = e.k ∧ |e.g1| < 2 ^ 62 ∧ |e.g2| < 2 ^ 62
structure IsDrawn (x : keeper.Drawn) (d : Drawn) : Prop where
  y : IsVec (2 ^ 21) x.y d.y
  noise : IsNoise x.noise d.noise
  coins : ∀ j : Fin 64, (x.coins.val[j.val]!).val = Rime.le (d.coins j)
def AreDrawn (x : List keeper.Drawn) (d : List Drawn) : Prop := List.Forall₂ IsDrawn x d ∧ d.length = τ.own
structure IsAttempt (x : keeper.Attempt) (a : Attempt) : Prop where
  names : bytes x.pool.val = a.pool ∧ x.set.val = a.set ∧ x.j.val = a.j ∧ bytes x.ct.val = a.ct
  w : IsImage x.w.val a.w
  drawn : AreDrawn τ x.drawn.val a.drawn
structure IsBlock (x : block.Block) (b : Block) : Prop where
  names : bytes x.pool.val = b.pool ∧ x.first.val = b.first ∧ x.count.val = b.count ∧ bytes x.sd.val = b.sd ∧ bytes x.cm.val = b.cm
  count : 1 ≤ b.count ∧ b.count ≤ 64 ∧ b.first + b.count ≤ 4096
  drawn : List.Forall₂ (fun v d => AreDrawn τ v.val d) x.drawn.val b.drawn ∧ b.drawn.length = b.count
  opened : x.opened.map (fun y => (bytes y.1.val, nats y.2.1.val, bytes y.2.2.val)) = b.opened ∧
    ∀ y ∈ b.opened, y.1.length = 64 * τ.width ∧ y.2.1.length = 1536 * b.count ∧ ∀ v ∈ y.2.1, v < τ.row.m
structure IsStage (x : stage.Stage) (s : Stage) : Prop where
  names : bytes x.d.val = s.d ∧ bytes x.pb.val = s.pb ∧ bytes x.seal.val = s.sealed ∧ x.called.val = s.called
  places : nats x.places.val = s.places ∧ s.places.length ≤ 64
  picks : List.Forall₂ (IsPick τ) x.picks.val s.picks ∧ s.picks.length = s.places.length
  kits : List.Forall₂ IsKit x.kits.val s.kits ∧ s.kits.length = s.places.length
  o : x.o.val.map (nats ·.val) = s.o.map (fun y => [y.1, y.2]) ∧ s.o.length = s.places.length ∧ ∀ y ∈ s.o, y.1 < τ.row.G ∧ y.2 < τ.row.G
structure IsBody (x : chain.Place) (b : Body) : Prop where
  k : x.k.val = b.k
  pick : IsPick τ x.pick b.pick
  shown : bytes x.show.val = b.shown
  marks : nats x.marks.val = [b.flag.toNat, b.sent.toNat]
structure IsChain (x : chain.Chain) (c : Chain) : Prop where
  ch : bytes x.ch.val = c.ch
  far : x.far.val.map (bytes ·.val) = c.far
  places : List.Forall₂ (IsBody τ) x.places.val c.places
def last : list.Step → Last | .Listed => .listed | .Tested => .tested | .Released => .released
structure IsListing (x : list.List) (l : Listing) : Prop where
  names : bytes x.name.val = l.id ∧ bytes x.pool.val = l.pool ∧ bytes x.d1.val = l.d1 ∧ bytes x.mu.val = l.mu ∧
    Same x.coin l.coin ∧ bytes x.opened.val = l.opened ∧ last x.step = l.last
  slots : x.slots.val = l.slots ∧ l.slots ≤ 8
  attempts : List.Forall₂ (IsAttempt τ) x.attempts.val l.attempts ∧ l.attempts.length ≤ 64
  done : x.done.val = l.done ∧ l.done ≤ l.attempts.length
  stage : IsStage τ x.stage l.stage ∧ (∀ k ∈ l.stage.places, k < l.done) ∧ (l.last = .released → l.stage.called < l.attempts.length)
  chain : IsChain τ x.chain l.chain ∧ l.chain.places.length ≤ l.done ∧ ∀ b ∈ l.chain.places, b.k < l.done
  /-- Before the first test no link key is derived, and among two pairs both are derived after it. -/
  far : (l.last = .listed → l.chain.far = []) ∧ (τ.form ≠ .three → l.last ≠ .listed → l.chain.far.length = 2) ∧
    (τ.form = .three → l.chain.places = [])
structure IsKeeper (x : keeper.Keeper) (K : Keeper) : Prop where
  s : IsSigner x.s K.s
  pools : List.Forall₂ (IsPool K.s.g.τ) x.pools.val K.pools ∧ K.pools.length ≤ 16 ∧ ∀ a ∈ K.pools, a.i = K.s.i
  blocks : List.Forall₂ (IsBlock K.s.g.τ) x.blocks.val K.blocks ∧ K.blocks.length ≤ 16
  free : List.Forall₂ (IsAttempt K.s.g.τ) x.free.val K.free
  lists : List.Forall₂ (IsListing K.s.g.τ) x.lists.val K.lists ∧ K.lists.length ≤ 16
  named : x.named.val.map (bytes ·.val) = K.named ∧ K.named.length ≤ 2 ^ 16
  load : K.load ≤ 1024
end Refine.Ogive
