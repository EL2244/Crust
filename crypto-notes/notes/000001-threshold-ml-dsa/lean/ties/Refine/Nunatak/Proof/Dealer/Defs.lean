import Refine.Nunatak.Statement.Dealer
import Refine.Nunatak.Statement.Adder
import Nunatak.Engine.Statement.Adder
/-! # What the dealer holds between its steps -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt)

abbrev Arr (n : Usize) := Std.Array U8 n
abbrev Seeds := Sid → Seed gfField etaMac
abbrev Oracle := (z : Call gfField etaMac) → z.Reply
/-- The key gives these seeds, and the array names the batch s. -/
structure Keyed [nunatak.Ext] (k : Arr 32#usize) (sid : Arr 64#usize) (s : Sid) (seed : Seeds) : Prop where
  named : bytes sid.val = b64Bytes s
  seed : Seeded (bytes k.val) seed
/-- One side at the dealer, with the indices iA and iB, the local values L₁ and L₂ of the signers and the dealt halves H. -/
structure SideOk (side : nunatak.adder.Side) (words : ℕ) (iA iB : ℕ → ℕ) (L₁ L₂ : ℕ → Local (shape side).n)
    (H : ℕ → Slot (shape side).n → Bit) (d : nunatak.engine.Dealing) : Prop where
  kind : d.side = side
  index : Sliced d.ia (shape side).n words iA ∧ Sliced d.ib (shape side).n words iB
  shapes : DrawOk side words d.draw ∧ Shaped d.mask2 (shape side).b words ∧ DealtOk side words d.dealt
  halves : ∀ c < 64 * words, dealtAt d.dealt c = H c
  first : nunatak.engine.Dealing.first d ⦃ x => HoldsLocal side words L₁ x ⦄
  second : nunatak.engine.Dealing.second d ⦃ x => HoldsLocal side words L₂ x ⦄
  own : ∀ c < 64 * words, ∀ i < (shape side).n, bitAt d.ia i c = (L₁ c).own i ∧ bitAt d.draw.carry i c = carryAt (L₁ c).half i ∧
    bitAt d.ib i c = (L₂ c).own i ∧ bitAt d.dealt.carry i c = carryAt (L₂ c).half i
variable (A : Mat) (rq : Request) (s : Sid) (seedA seedB : Seeds)
/-- A function of item and coordinate, read by the number of the coordinate. -/
def flat {α : Type} (side : Side) (f : Fin cap → Fin side.coords → α) (c : ℕ) : α := f (split side c).1 (split side c).2
abbrev coords (side : Side) := flat side (dealerCoord A rq s seedA seedB side)
abbrev locals (j : Signer) (side : Side) := flat side (localAtDealer A rq s seedA seedB j side)
structure IsDeal [nunatak.Ext] (d : nunatak.engine.Deal) : Prop where
  plan : IsPlan d.plan rq.plan
  keys : Keyed d.ka d.sid s seedA ∧ Keyed d.kb d.sid s seedB
  nonce : (d.nonce.isSome ↔ 0 < rq.plan.fresh) ∧ ∀ e ∈ d.nonce, SideOk .Nonce (20 * rq.plan.fresh)
    (fun c => (coords A rq s seedA seedB .nonce c).1) (fun c => (coords A rq s seedA seedB .nonce c).2.1)
    (locals A rq s seedA seedB 0 .nonce) (locals A rq s seedA seedB 1 .nonce) (flat .nonce (dealtHalves A rq s seedA seedB .nonce)) e
  commit : SideOk .Commit (24 * rq.plan.attempts.length)
    (fun c => (coords A rq s seedA seedB .commit c).1) (fun c => (coords A rq s seedA seedB .commit c).2.1)
    (locals A rq s seedA seedB 0 .commit) (locals A rq s seedA seedB 1 .commit)
    (flat .commit (dealtHalves A rq s seedA seedB .commit)) d.commit
/-- The halves of one signer on both sides. -/
def HoldsBoth (L : (side : Side) → Fin cap → Fin side.coords → Local side.n) (n : Option nunatak.adder.Shares)
    (c : nunatak.adder.Shares) : Prop :=
  (n.isSome ↔ 0 < rq.plan.fresh) ∧ (∀ x ∈ n, HoldsLocal .Nonce (20 * rq.plan.fresh) (flat .nonce (L .nonce)) x) ∧
    HoldsLocal .Commit (24 * rq.plan.attempts.length) (flat .commit (L .commit)) c
def IsViews (v : nunatak.engine.Views) : Prop :=
  HoldsBoth rq (localAtDealer A rq s seedA seedB 0) v.n1 v.c1 ∧ HoldsBoth rq (localAtDealer A rq s seedA seedB 1) v.n2 v.c2
/-- The key tags and the tags of n attempts, from byte a. -/
def tagsOf (n : ℕ) (x : Bytes) (a : ℕ) : (Fin 256 → TagWords) × (Fin cap → AttemptWords etaMac) :=
  (fun k => wordsAt x (a + 27 * k.val),
    fun t => if t.val < n then let b := a + 6912 + 86 * t.val; (wordsAt x (b + 32), wordsAt x (b + 59), fieldAt x b) else 0)
/-- The weights that an answer gives, as the model reads them. -/
def weightsFrom (w : Weights gfField) : ℕ → GF := fun j => if h : j < relCap then w ⟨j, h⟩ else 0
/-- The tables of the dealer's proof, and of the first verifier of signer j's. -/
abbrev dealerTable (j : Signer) := batchTables rq fun side k i =>
  if j = 0 then Adder.dealerRel₁ side.shape (localAtDealer A rq s seedA seedB 0 side k i)
  else Adder.dealerRel₂ side.shape (localAtDealer A rq s seedA seedB 1 side k i)

end Refine.Nunatak.Engine
