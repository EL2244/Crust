import MoulinMajority.Sealed.Keys.RealKem.Layer
import MoulinMajority.Sealed.Adaptive.Keys.Layer
import MoulinMajority.Sealed.Adaptive.Same.Statement
/-! # The processes of key runs under falls are those of the static layer

`Sealed/Adaptive/Keys/Layer` copies the code of `Sealed/Keys/Layer` and the KEM of `Sealed/Keys/RealKem/Layer` to new types with the same fields. This file extends the
translation of `Sealed/Adaptive/Same/Statement` to names of keys, processes, inputs and words. Up is from the static side to the copy, and each map keeps all fields. The claims say that
a step of a machine in the copy is the static step, with each call translated up, each answer translated back and the result translated up. The answers to these calls are the static
answers, except that a half of a pair key is the first 64 bytes of a stream. The KEM runs alike on both sides. All this holds at each set C of corrupt parties on the static side.

The claims cover single steps of translated machines and the test of a signature, as code. No claim says that the map on the new points of the oracle is one to one or keeps the law of the
answers, so no chance carries over. Whole runs are not compared. The set-up, the falls, the budget and the goals are new in the copy, and nothing is claimed of them here. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys
open Classical Function Common Common.Threshold Moulin.Proof
open MoulinMajority.Adaptive.Sessions
open Moulin.Engine (nth)
variable {G : Setup} {C : Finset (Party G)}

/-! ## Names, calls and processes -/
def upHandle (h : MoulinMajority.Sealed.Keys.Handle (G.static C)) : Handle G := (h.1.up, h.2)
def upRing (κ : MoulinMajority.Sealed.Keys.Ring (G.static C)) : Ring G := fun j => (κ j).map upHandle
def _root_.MoulinMajority.Sealed.Keys.Wish.up : MoulinMajority.Sealed.Keys.Wish (G.static C) → Wish G
  | .old κ x => .old (upRing κ) x.up | .cts c => .cts c | .send s t j => .send s t.up j
  | .flow j h rid out => .flow j (h.map upHandle) rid out | .wide s th => .wide s th
/-- The answer to a process, back on the static side. -/
def downWish : (x : MoulinMajority.Sealed.Keys.Wish (G.static C)) → x.up.Ans → x.Ans
  | .old _ x, y => downWant x y | .flow .., y => fun u => y u.up | .cts _, y | .send .., y | .wide .., y => y
def _root_.MoulinMajority.Sealed.Keys.Seat.up (a : MoulinMajority.Sealed.Keys.Seat (G.static C)) : Seat G := ⟨a.proc.up, upRing a.ring, a.share, a.sent⟩
def upRecord (y : MoulinMajority.Sealed.Keys.Record (G.static C)) : Record G := (y.1.up, y.2.1, upRing y.2.2)
def _root_.MoulinMajority.Sealed.Keys.Given.up : MoulinMajority.Sealed.Keys.Given (G.static C) → Given G
  | .layer x => .layer x.up | .greet u c l => .greet u c l
def _root_.MoulinMajority.Sealed.Keys.Order.up : MoulinMajority.Sealed.Keys.Order (G.static C) → Order G
  | .start p t s => .start p t.up s | .copy p p' => .copy p p' | .give p x => .give p x.up
/-- A command or an order. -/
def upInput : Command (oldTypes C Unit) ⊕ MoulinMajority.Sealed.Keys.Order (G.static C) → Command (types G Unit) ⊕ Order G := Sum.map upCommand (·.up)
def _root_.MoulinMajority.Sealed.Keys.Said.up (y : MoulinMajority.Sealed.Keys.Said (G.static C)) : Said G :=
  ⟨y.word.up, y.cts, y.mark.map fun z => (z.1.up, z.2), y.stored.map (·.up)⟩
def _root_.MoulinMajority.Sealed.Keys.Desk.up (d : MoulinMajority.Sealed.Keys.Desk (G.static C)) : Desk G :=
  ⟨d.armed.map upRequest, d.records.map upRecord, fun p => (d.procs p).map (·.up)⟩

/-! ## Calls of the oracles and of the KEM -/
def _root_.MoulinMajority.Sealed.Keys.Kem.up : MoulinMajority.Sealed.Keys.Kem (G.static C) → Kem G | .encaps j m => .encaps j m | .secret j c => .secret j c
def downKem : (x : MoulinMajority.Sealed.Keys.Kem (G.static C)) → x.up.Ans → x.Ans | .encaps .., y | .secret .., y => y
def upPurse (b : MoulinMajority.Sealed.Keys.RealKem.Purse (G.static C)) : Purse G := ⟨b.seed, b.pk, b.made⟩
/-- A static call of an oracle, answered by one call of the copy. A half of a pair key is the first 64 bytes of the stream under the secret, at the input that names the task, the
two parties and the two ciphertexts. -/
def called (W : Gear G) : (z : MoulinMajority.Sealed.Keys.Oracle (G.static C)) → Prog (Oracle G) (Oracle.Ans G) (MoulinMajority.Sealed.Keys.Oracle.Ans _ z)
  | .inl z => .ask (.inl (upOracle z)) fun y => .ret (downOracle z y)
  | .inr (.half k a b h) => .ask (.inr (.half (List.ofFn k) (W.input a b (upHandle h)))) fun s => .ret fun n => nth s n
  | .inr (.cts c) => .ask (.inr (.cts c)) .ret
  | .inr (.coins y t i j) => .ask (.inr (.coins y t.up i j)) .ret
  | .inr (.wide y) => .ask (.inr (.wide y)) .ret
/-- The same for calls of an oracle or of the KEM. -/
def rendered (W : Gear G) : (z : MoulinMajority.Sealed.Keys.Oracle (G.static C) ⊕ MoulinMajority.Sealed.Keys.Kem (G.static C)) →
    Real G (Two (MoulinMajority.Sealed.Keys.Oracle.Ans _) MoulinMajority.Sealed.Keys.Kem.Ans z)
  | .inl z => (called W z).via fun y => .ask (.inl y) .ret
  | .inr x => downKem x <$> kem x.up

/-! ## The claims -/
/-- Calls of processes, their answers, inputs, words and purses are translated one to one, and each code of one side is a code of the other side. -/
def OneToOne : Prop := ∀ (G : Setup) (C : Finset (Party G)),
  Bijective (MoulinMajority.Sealed.Keys.Wish.up (C := C)) ∧ (∀ x, Bijective (downWish (C := C) x)) ∧ Bijective (upInput (C := C)) ∧
  Bijective (MoulinMajority.Sealed.Keys.Said.up (C := C)) ∧ Bijective (upPurse (C := C)) ∧
  (∀ W : Gear G, ∃ D, Matches (C := C) (MoulinMajority.Sealed.Keys.formOf D) (formOf W)) ∧
  ∀ D K head, Injective head → ∃ W : Gear G, W.K = K ∧ W.head = head ∧ Matches (C := C) (MoulinMajority.Sealed.Keys.formOf D) (formOf W)
/-- The empty machine is a translation. A step of the copy over the calls of processes is the static step. The answers to these calls are the static answers, with halves
read as above. The KEM gives the same answer and keeps the same secrets. So a step of the scheme is the static step, with no notes on either side. The test of a signature is the static test. -/
def SameSteps : Prop := ∀ (G : Setup) (C : Finset (Party G)) (D : MoulinMajority.Sealed.Wire (G.static C)) (W : Gear G),
  Matches (MoulinMajority.Sealed.Keys.formOf D) (formOf W) → ({} : MoulinMajority.Sealed.Keys.Desk (G.static C)).up = {} ∧
  (∀ i (d : MoulinMajority.Sealed.Keys.Desk (G.static C)) x,
    d.up.step W i (upInput x) = carried MoulinMajority.Sealed.Keys.Wish.up downWish (fun y => (y.1.up, y.2.up)) (d.step i D x)) ∧
  (∀ i spare hedge (x : MoulinMajority.Sealed.Keys.Wish (G.static C)), downWish x <$> x.up.real W i spare hedge = (x.real i spare hedge).via (rendered W)) ∧
  (∀ i (x : MoulinMajority.Sealed.Keys.Kem (G.static C)) b, ∃ y b', MoulinMajority.Sealed.Keys.RealKem.Purse.use W.K i (.inr x) b = pure (downKem x y, b') ∧
    Purse.use W i (.inr x.up) (upPurse b) = pure (y, upPurse b')) ∧
  (∀ i n x (s : (MoulinMajority.Sealed.Keys.RealKem.real W.K D).State), ∃ p : Prog _ _ (MoulinMajority.Sealed.Keys.Said _ × (MoulinMajority.Sealed.Keys.RealKem.real W.K D).State),
    (MoulinMajority.Sealed.Keys.RealKem.real W.K D).step i n x () s = onOracles ((fun y => ((y.1, []), y.2)) <$> p) ∧
    (layered W).step i n (upInput x) () ((s.1.1, upPurse s.2), s.1.2.up) = onOracles ((fun y => ((y.1.up, []), (y.2.1.1, upPurse y.2.2), y.2.1.2.up)) <$> p.via (called W))) ∧
  ∀ pub pub' k m σ, (layered W).verify pub' k m σ = ((MoulinMajority.Sealed.Keys.RealKem.real W.K D).verify pub k m σ).via (called W)
end MoulinMajority.Adaptive.Sealed.Keys
