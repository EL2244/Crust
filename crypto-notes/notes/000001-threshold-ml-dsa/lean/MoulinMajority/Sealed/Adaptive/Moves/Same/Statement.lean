import MoulinMajority.Sealed.OnBytes.Moves.Game
import MoulinMajority.Sealed.Adaptive.Moves.Game
import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Statement
/-! # A step of a machine of key runs on bytes under falls is the step of the static game on bytes

`Moves/Process` and `Moves/Game` copy the code of `Sealed/OnBytes/Moves` and of its KEM to new types with the same fields, but for one point. The name of a pair key holds the whole hash of the committee or of the task here.
In the static files it holds no byte of the hash of a committee and the last 62 bytes of the hash of a task, and the machine keeps a list of first bytes. So the translation of `OnBytes/Same/Statement` is extended by a
map ν that gives the whole hash for each static name. All other fields are kept.

The claim on steps holds at each table of the oracles and at each set C of corrupt parties on the static side. It asks that ν fits the hashes of the committees, the list of first bytes, and the task of each key run. One ν fits
a whole machine only while no two tasks between the same committees have different hashes with the same last 62 bytes. The spare tables of the static side are read off the tables of the copy.
This map of tables does not keep the law of the oracles, since spare halves repeat values of the PRF, so no claim on chances follows. The claim is on one step from a translated state. It does not say that ν fits the task of a process that the
step starts or copies, so it does not chain to whole runs.

The claims cover the steps of machines and the test of a signature. The set-up, the falls, the budget and the goals are new in the copy, and nothing is claimed of them here. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
open Classical Function Common Common.Threshold Moulin.Proof
open MoulinMajority.Adaptive.Sessions
open Moulin.Engine (nth)
variable {G : Setup} {C : Finset (Party G)} (ν : MoulinMajority.Sealed.OnBytes.Moves.Made → Dig)

/-! ## Names, points and calls -/
def upHandle (h : MoulinMajority.Sealed.OnBytes.Moves.Handle (G.static C)) : Handle G := (⟨ν h.1, h.1.old, h.1.new⟩, h.2)
def upRing (κ : MoulinMajority.Sealed.OnBytes.Moves.Ring (G.static C)) : Ring G := ⟨fun j => (κ.of j).map (upHandle ν), κ.new⟩
def _root_.MoulinMajority.Sealed.OnBytes.Moves.Keying.up : MoulinMajority.Sealed.OnBytes.Moves.Keying (G.static C) → Keying G
  | .run rid n => .run rid n | .echo n th e => .echo n th e | .mark l n v => .mark l.up n v
def _root_.MoulinMajority.Sealed.OnBytes.Moves.Spot.up : MoulinMajority.Sealed.OnBytes.Moves.Spot (G.static C) → Spot G
  | .hash x => .hash x.up | .keyed k u => .keyed k u.up | .draw h s => .draw h s | .nonce y i n => .nonce y i n | .secret y i n => .secret y i n
  | .seeds y th n => .seeds y th n | .streams k n => .streams k n | .bindKey k rid n => .bindKey k rid n | .bindSeed y u n c => .bindSeed y u n c
  | .dither y rid salt n c => .dither y rid salt n c | .markHash v a b y => .markHash v a b y | .cover l y v n => .cover l.up y v n | .audit rid y => .audit rid y
/-- The value at a point, back on the static side. -/
def downSpot : (x : MoulinMajority.Sealed.OnBytes.Moves.Spot (G.static C)) → x.up.Ans → x.Ans
  | .streams .., y => fun u => y u.up
  | .keyed _ (.run ..), y | .keyed _ (.echo ..), y | .keyed _ (.mark ..), y | .hash _, y | .draw .., y | .nonce .., y | .secret .., y | .seeds .., y
  | .bindKey .., y | .bindSeed .., y | .dither .., y | .markHash .., y | .cover .., y | .audit .., y => y
def _root_.MoulinMajority.Sealed.OnBytes.Moves.Deal.up (d : MoulinMajority.Sealed.OnBytes.Moves.Deal (G.static C)) : Deal G := ⟨d.t.up, d.parts⟩
/-- The table of the static side. A half of a pair key is the first 64 bytes of the PRF at the input that the whole name gives, and the hash of a task loses its first two bytes. -/
def downTable (o : (z : Making.Octet G) → Making.Octet.Ans G z) : (z : MoulinMajority.Sealed.OnBytes.Moves.Making.Octet (G.static C)) → MoulinMajority.Sealed.OnBytes.Moves.Making.Octet.Ans _ z
  | .inl z => o (.inl z)
  | .inr (.inl f) => o (.inr (.inl f))
  | .inr (.inr (.inl x)) => downSpot x (o (.inr (.inr (.inl x.up))))
  | .inr (.inr (.inr (.half k a b h))) => fun n => nth (o (.inr (.inl (.prf (List.ofFn k) (label "pair") ((upHandle ν h).input a b))))) n
  | .inr (.inr (.inr (.coins y d i j))) => o (.inr (.inr (.inr (.coins y d.up i j))))
  | .inr (.inr (.inr (.source y))) => o (.inr (.inr (.inr (.source y))))
  | .inr (.inr (.inr (.wide y))) => o (.inr (.inr (.inr (.wide y))))
  | .inr (.inr (.inr (.pad k rid n))) => o (.inr (.inr (.inr (.pad k rid n))))
  | .inr (.inr (.inr (.context parts ρ ρ'))) => fun n => nth (o (.inr (.inr (.inr (.context parts ρ ρ'))))) (n + 2)

/-! ## Processes and machines -/
def _root_.MoulinMajority.Sealed.OnBytes.Moves.Seat.up (a : MoulinMajority.Sealed.OnBytes.Moves.Seat (G.static C)) : Seat G := ⟨a.proc.up, upRing ν a.ring, a.share, a.sent⟩
def upRecord (y : MoulinMajority.Sealed.OnBytes.Moves.Record (G.static C)) : Record G := (y.1.up, y.2.1, upRing ν y.2.2)
def _root_.MoulinMajority.Sealed.OnBytes.Moves.Desk.up (d : MoulinMajority.Sealed.OnBytes.Moves.Desk (G.static C)) : Desk G :=
  ⟨d.armed.map upRequest, d.named.map fun y => (y.1, upRecord ν y.2), fun p => (d.procs p).map (·.up ν)⟩
def _root_.MoulinMajority.Sealed.OnBytes.Moves.Said.up (y : MoulinMajority.Sealed.OnBytes.Moves.Said (G.static C)) : Said G :=
  ⟨y.word.up, y.cts, y.mark.map fun z => (z.1.up, z.2), y.stored.map (·.up), y.name, y.trusts.map fun z => (z.1, z.2.up)⟩
def _root_.MoulinMajority.Sealed.OnBytes.Moves.Making.Bid.up : MoulinMajority.Sealed.OnBytes.Moves.Making.Bid → Making.Bid
  | .open p task period seed joins => .open p task period seed (joins.map (·.up)) | .copy p p' => .copy p p' | .feed p y => .feed p y.up
  | .file p k report y => .file p k report y
/-- A command or a bid. -/
def upBidden : Command (oldTypes C Unit) ⊕ MoulinMajority.Sealed.OnBytes.Moves.Making.Bid → Command (types G Unit) ⊕ Making.Bid := Sum.map upCommand (·.up)
def upPurse (b : MoulinMajority.Sealed.OnBytes.Moves.RealKem.Purse (G.static C)) : Purse G := ⟨b.seed, b.pk, b.made⟩
/-- The static description with the same free bytes. No step reads the further byte of a committee. -/
def _root_.MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Site.static (T : Making.Site) (index : ℕ → Fin 256) : MoulinMajority.Sealed.OnBytes.Moves.Making.Site := ⟨T.context, index⟩
variable {T : Making.Site} {index : ℕ → Fin 256} {K : MoulinMajority.Kem}
/-- The state of a machine, less the list of first bytes. -/
def upState (s : (MoulinMajority.Sealed.OnBytes.Moves.Making.onBytes (T.static index) K (G.static C)).State) : (Making.onBytes T K G).State := ((s.1.1.1, upPurse s.1.2), s.1.1.2.up ν)

/-! ## The claims -/
/-- ν gives the hashes cx of the committees, and puts the first bytes of the list l before the rest of a name. -/
def Fills (G : Setup) (cx : ℕ → Bytes) (l : MoulinMajority.Sealed.OnBytes.Moves.Making.Tops) : Prop :=
  (∀ ρ, (G.members ρ).Nonempty → List.ofFn (ν ⟨[], ρ, ρ⟩) = cx ρ) ∧ ∀ x ∈ l, List.ofFn (ν x.1) = x.2 ++ x.1.cx
/-- ν gives the hash that a key run on this task puts in its names, at the table o. -/
def Named (o : (z : Making.Octet G) → Making.Octet.Ans G z) (pk : Party G → Bytes) (cx : ℕ → Bytes) (parts : List Bytes) : MoulinMajority.Task (G.static C) → Prop
  | .keygen ρ => ν ⟨[], ρ, ρ⟩ = block 64 (parts.getD 3 []) 0
  | .reshare _ key ρ => ∃ u, fixed o (Making.valueMore pk cx (.context parts key.committee ρ)) = .pure u ∧ ν ⟨(List.ofFn u).drop 2, key.committee, ρ⟩ = u
  | .batch .. => True
/-- Commands, bids, words and purses are translated one to one. -/
def OneToOne : Prop := ∀ (G : Setup) (C : Finset (Party G)),
  Bijective (upBidden (C := C)) ∧ Bijective (MoulinMajority.Sealed.OnBytes.Moves.Said.up (C := C)) ∧ Bijective (upPurse (C := C)) ∧ Bijective (MoulinMajority.Sealed.OnBytes.Moves.Spot.up (C := C)) ∧ ∀ x, Bijective (downSpot (C := C) x)
/-- Where ν fits the machine, a step of the copy at a table is the static step, with no notes on either side, and ν fits the list of first bytes after it. Each process keeps its task. -/
def SameStep : Prop := ∀ (G : Setup) (C : Finset (Party G)) (T : Making.Site) index K ν o cx i n x bad bad' z z' (s : (MoulinMajority.Sealed.OnBytes.Moves.Making.onBytes (T.static index) K (G.static C)).State),
  fixed o (T.cohorts s.1.2.pk) = .pure cx → Fills ν G cx s.2 → (∀ p, ∀ a ∈ s.1.1.2.procs p, Named ν o s.1.2.pk cx a.proc.parts a.proc.t) →
  ∃ y s', fixed (downTable ν o) (((MoulinMajority.Sealed.OnBytes.Moves.Making.onBytes (T.static index) K (G.static C)).step i n x () s).serve ((MoulinMajority.Sealed.OnBytes.Moves.Making.onBytes (T.static index) K (G.static C)).link bad i) z) = .pure (((y, []), s'), z) ∧
    fixed o (((Making.onBytes T K G).step i n (upBidden x) () (upState ν s)).serve ((Making.onBytes T K G).link bad' i) z') = .pure (((y.up, []), upState ν s'), z') ∧
    s'.1.2.pk = s.1.2.pk ∧ Fills ν G cx s'.2 ∧
    ∀ p, ∀ a ∈ s.1.1.2.procs p, ∃ a' ∈ s'.1.1.2.procs p, a'.proc.t = a.proc.t ∧ a'.proc.parts = a.proc.parts
/-- The test of a signature is the static test. -/
def SameTest : Prop := ∀ (G : Setup) (C : Finset (Party G)) (T : Making.Site) index K ν o pub pub' k m σ,
  fixed o ((Making.onBytes T K G).verify pub' k m σ) = fixed (downTable ν o) ((MoulinMajority.Sealed.OnBytes.Moves.Making.onBytes (T.static index) K (G.static C)).verify pub k m σ)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
