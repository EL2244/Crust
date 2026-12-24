import Refine.GyreHelped.Statement.Runs
import Refine.GyreHelped.Statement.Game
/-! # A hand-off on the code adds nothing to the points of corrupt helpers

The translated senders, coordinator and signers run one honest hand-off. The adversary is the coordinator with at most `h` helpers
and with signers short of all. It sees each sender's message in full, and the streams of which a corrupt party is one end. `Hides`
says three things. This view and the shares that honest signers take have the law of a simulator, which runs that of
`Handoff.Private` once for each value of each named group and draws the MACs uniform. It reads no key, and of the batch it reads
the request, the void lanes, the points of corrupt helpers and, for the sum of the honest shares alone, the values of the lanes.
So two batches under one request that agree at the corrupt helpers give one law of the view. And for any values of the lanes and
any keys `Kᵢ` that agree with the corrupt signers' own, there is such a batch that holds them, in which each signer keeps its `Kᵢ`,
with the same public strings and the same values of the crate at corrupt senders and signers. This last part is where the bound `h` counts.

What is ideal or absent here:
- The streams and the MACs are uniform and independent, each at its own input of the oracle: the label `hand-off` or `mac`, the pair
  key, the sender, the signer, the label of the hand-off and, for a stream, the group. All other calls go to any fixed functions `O`.
  No adversary runs here, and nothing makes pair keys secret: the step from secret pair keys to such values is not proved here.
- There is one hand-off under one request, the corrupt sets are fixed, and corrupt parties take the steps as written. The new
  states are dropped, and the tests of MACs, nonces and spent groups always pass, so the claim does not rest on them. A second
  hand-off of a group, a coordinator that deviates, later corruption and pair keys read later lie outside. That honest signers
  take one label for a group is `Engine.OneLabel`, on the model and not on the code.
- By the rules of the hand-off in proofs/gyre-helped.md, and not by this claim, another list of values from a corrupt sender moves the coordinator's share alone. MACs with another sum make
  signers refuse.
- The points are any values of polynomials of the degrees in `Batch.Honest`, and the second batch is shown to exist, with no law.
  With constant polynomials one corrupt helper reads each lane. That the circuit's points are independent of the lanes, given
  what the circuit opens, is the matter of `Engine.Realizes` in the model. No claim joins these points to the translated circuit of
  `Refine.GyreHelpedBatch`. The second batch holds `Kᵢ` at the
  `k` lanes, and nothing ties the signers' shares of `σᵢ` to it.
- No bound on forgery rests on this claim. It is not joined with the ideal hand-off of `Layer.parties`; `Engine.Realizes` and `Engine.Bare.Reduces` make that step on the model.
- The coordinator's own share is not listed: `Collects` and `IsHandoff` say that it is `Handoff.coordShare` of the messages. The
  claim is stated for `Oracles.ext`, and its proof holds for all outside calls that play the same oracles. -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open List (ofFn)

variable (O : Oracles) {P : Setting} (B : Batch P)

/-- One entry for each value of each named group. -/
abbrev Batch.Values (α : Type) := Fin B.r.groups.length → Fin P.width → α
/-- One value for each helper and each place among the signers. -/
abbrev Batch.Stream := Fin P.m → Fin (B.r.S P).length → Fq
/-- One MAC for each helper and each place among the signers. -/
abbrev Batch.Macs := Fin P.m → Fin (B.r.S P).length → Fin 32 → Fin 256
/-- The label of the hand-off. -/
def Batch.digest : Dig := labelOf O P B.rid B.r B.shown
/-- The parts under which helper `a` and the `j`-th signer draw their stream for the `g`-th named group. -/
def Batch.input (x : Fin B.r.groups.length × Fin P.m × Fin (B.r.S P).length) : List Bytes :=
  [(B.signer (B.r.S P)[x.2.2]).key.helper x.2.1, le 4 x.2.1, le 4 (B.r.S P)[x.2.2], ofFn (B.digest O), le 4 B.r.groups[x.1].val]
/-- The parts under which helper `a` draws its MAC for the `j`-th signer. -/
def Batch.macInput (x : Fin P.m × Fin (B.r.S P).length) : List Bytes :=
  [(B.signer (B.r.S P)[x.2]).key.helper x.1, le 4 x.1, le 4 (B.r.S P)[x.2], ofFn (B.digest O)]
/-- The oracles with the streams `ρ` and the MACs `μ` at their inputs, and `O` elsewhere. -/
def Batch.placed (ρ : B.Values B.Stream) (μ : B.Macs) : Oracles :=
  { O with
    short := fun l p => match some? (B.macInput O · = p) with
      | some x => if l = label "mac" then μ x.1 x.2 else O.short l p
      | none => O.short l p
    values := fun l p c => match some? (B.input O · = p) with
      | some x => if h : l = label "hand-off" ∧ c < P.width then ρ x.1 ⟨c, h.2⟩ x.2.1 x.2.2 else O.values l p c
      | none => O.values l p c }

/-- The values of the crate on which the hand-off runs. -/
structure Code (P : Setting) where
  (p : key.Public) (sender : Fin P.m → hand_off.Sender) (key : Fin P.N → key.HolderKey)
  (nonces : Fin P.N → alloc.vec.Vec (Array U8 64#usize)) (request shown : Slice U8) (rid : Array U8 64#usize)
/-- They hold the setting, the senders, the signers' keys and nonces, and the public strings of the batch. -/
structure Code.Holds (C : Code P) : Prop where
  p : IsPublic C.p P
  sender : ∀ a ∈ B.r.A P, IsSender (C.sender a) (B.sender a)
  signer : ∀ j ∈ B.r.S P, IsHolderKey (C.key j) (B.signer j).key ∧ Strings (C.nonces j).val (B.signer j).nonces
  request : bytes C.request.val = B.r.bytes
  shown : bytes C.shown.val = B.shown
  rid : bytes C.rid.val = B.rid
/-- A share as a signer takes it: the group, the lane and the values. -/
abbrev Taken := ℕ × ℕ × List ℕ
/-- The translated calls: each sender writes its message, the coordinator collects them, and each signer accepts the message
that the coordinator wrote for it. It gives the senders' messages and the signers' shares, or nothing if a call fails or refuses. -/
def Code.run (C : Code P) (X : Ext) : Option (List Bytes × (Fin (B.r.S P).length → List Taken)) := do
  let sent ← (B.r.A P).mapM fun a => some? fun v => ∃ y, @hand_off.Sender.hand_off X (C.sender a) C.p C.request = ok (.Ok v, y)
  let replies ← some? fun s : Slice (alloc.vec.Vec U8) => s.val = sent
  let h ← some? fun h => @hand_off.collect X C.p C.rid C.shown C.request replies = ok (.Ok h)
  let got ← some? fun got : Fin (B.r.S P).length → alloc.vec.Vec hand_off.Share => ∀ j, ∃ t ∈ h.takes.val[j.val]?, ∃ n,
    @hand_off.accept X C.p (C.key (B.r.S P)[j]) (C.nonces (B.r.S P)[j]) t.deref = ok (.Ok (got j), n)
  pure (owned sent, fun j => (got j).val.map fun s => (s.group.val, s.lane.val, nats s.values.val))

variable (Hc : Finset (Fin P.m)) (Sc : Finset (Fin (B.r.S P).length))
/-- The senders' messages, the streams that corrupt parties know, and the shares of honest signers. -/
abbrev Batch.Seen := List Bytes × B.Values B.Stream × (Fin (B.r.S P).length → List Taken)
/-- What the run on the code gives under the streams `ρ` and the MACs `μ`, for corrupt helpers `Hc` and corrupt signers `Sc`. -/
def Code.seen (C : Code P) (ρ : B.Values B.Stream) (μ : B.Macs) : Option B.Seen := (C.run B (B.placed O ρ μ).ext).map fun x =>
  (x.1, fun g c a j => if a ∈ Hc ∨ j ∈ Sc then ρ g c a j else 0, fun j => if j ∈ Sc then [] else x.2 j)
/-- Its law under uniform streams and MACs. -/
def Code.law (C : Code P) : PMF (Option B.Seen) :=
  (unif (B.Values B.Stream)).bind fun ρ => (unif B.Macs).map (C.seen O B Hc Sc ρ)
/-- The adversary's part: the messages and the streams that it knows. -/
def Batch.view (x : Option B.Seen) : Option (List Bytes × B.Values B.Stream) := x.map fun x => (x.1, x.2.1)
/-- The point of helper `a` for one value of a named group. -/
def Batch.point : B.Values (Fin P.m → Fq) := fun g c a =>
  (((B.group B.r.groups[g] (P.points.helper a)).outputs fun i => evalAt (B.cK i) (P.points.helper a)).flat (B.r.S P)).getD c 0
/-- The same value in lane `s`: what the model's hand-off shares. -/
def Batch.lanes : B.Values (Fin P.k → Fq) := fun g c s =>
  let x := B.group B.r.groups[g] (P.points.lane s)
  (Share.flat (B.r.S P) (total B.K x.xi x.x x.e x.m)).getD c 0
/-- The model's simulator for each value, on the points of corrupt helpers and the values `L` of the lanes. -/
def Batch.simulator (L : B.Values (Fin P.k → Fq)) :
    PMF (B.Values (Handoff.View P.m (B.r.S P).length × (Fin (B.r.S P).length → Fin P.k → Fq))) :=
  each _ fun g => each _ fun c =>
    Handoff.ideal P.points (B.r.H' P) Hc Sc (fun a => if a ∈ Hc then B.point g c a else 0) (L g c)
/-- Its values as the crate writes them: the messages with the MACs `μ`, and the shares of the lanes that are not void. -/
def Batch.written (z : B.Values (Handoff.View P.m (B.r.S P).length × (Fin (B.r.S P).length → Fin P.k → Fq))) (μ : B.Macs) :
    B.Seen :=
  ((B.r.A P).map fun a => wire (ofFn fun g => ofFn fun c => (z g c).1.1 a).flatten ++ (ofFn fun j => ofFn (μ a j)).flatten,
    fun g c => (z g c).1.2,
    fun j => if j ∈ Sc then [] else (List.finRange _).flatMap fun g =>
      ((List.finRange P.k).filter fun s => !(B.lane B.r.groups[g] s).1).map fun s : Fin P.k =>
        (B.r.groups[g].val, s.val, ofFn fun c => ((z g c).2 j s).val))
/-- The law of the whole simulation. -/
def Batch.simulated (L : B.Values (Fin P.k → Fq)) : PMF (Option B.Seen) :=
  (B.simulator Hc Sc L).bind fun z => (unif B.Macs).map fun μ => some (B.written Sc z μ)
/-- The batch `D` under the request of `B`. -/
abbrev Batch.twin (D : Batch P) : Batch P := { D with r := B.r }

/-- **A hand-off on the code adds nothing to the points of corrupt helpers.** Under uniform streams and MACs no call fails, and the
view with the shares of honest signers has the simulator's law, jointly over all values of all named groups. Each honest batch
under the same request with the same points at corrupt helpers gives the same law of the view. For any keys `K` that corrupt
signers hold already and any values `V` of `(ξ, x, E)` and `m` in each lane of each named group, there is such a batch that holds them,
on the same points at corrupt helpers and the same values of the crate at corrupt senders and signers. At a corrupt helper that does not send, the claim binds
the values of `Batch.point` alone, and not its points of `Kᵢ` or of the unpacked `E` and `m`. -/
def Hides : Prop := ∀ (O : Oracles) (P : Setting) (B : Batch P) (C : Code P) (Hc : Finset (Fin P.m))
    (Sc : Finset (Fin (B.r.S P).length)), B.Honest → C.Holds B → Hc.card ≤ P.h → (∃ j, j ∉ Sc) →
  C.law O B Hc Sc = B.simulated Hc Sc B.lanes ∧
  (∀ (O' : Oracles) (D : Batch P) (C' : Code P), (B.twin D).Honest → C'.Holds (B.twin D) →
    (∀ g c, ∀ a ∈ Hc, (B.twin D).point g c a = B.point g c a) →
    (C'.law O' (B.twin D) Hc Sc).map B.view = (C.law O B Hc Sc).map B.view) ∧
  ∀ (K : Fin P.N → Fin 284 → F11) (V : Fq → Fin P.k → (Vec 5 Fq × Vec 6 Fq × Vec 6 Fq) × Vec 5 Fq),
    (∀ j ∈ Sc, K (B.r.S P)[j] = (B.signer (B.r.S P)[j]).key.K) →
    ∃ (D : Batch P) (sender : Fin P.m → hand_off.Sender) (key : Fin P.N → key.HolderKey),
      let C' : Code P := { C with sender := sender, key := key }
      (B.twin D).Honest ∧ C'.Holds (B.twin D) ∧ (∀ a ∈ Hc, sender a = C.sender a) ∧ (∀ j ∈ Sc, key (B.r.S P)[j] = C.key (B.r.S P)[j]) ∧
      (∀ g c, ∀ a ∈ Hc, (B.twin D).point g c a = B.point g c a) ∧
      D.lane = B.lane ∧ D.K = K ∧ (∀ j ∈ B.r.S P, (D.signer j).key.K = K j) ∧
      (∀ n s, (evalAt (D.c n) (P.points.lane s), evalAt (D.cm n) (P.points.lane s)) = V n s) ∧
      (C'.law O (B.twin D) Hc Sc).map B.view = (C.law O B Hc Sc).map B.view
end Refine.GyreHelped
