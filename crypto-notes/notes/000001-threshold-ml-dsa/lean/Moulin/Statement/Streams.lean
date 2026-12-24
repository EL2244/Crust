import Common.Oracle
import Moulin.Statement.Lift
import Moulin.Statement.Gate
/-! # Mask streams and the gate: a sealed sum of the commitment

In the three-round form of unaided Moulin no MAC checks the commitment `w`. Hash streams fix it instead.

* At loading, party `i` draws a seed `ws` of 64 bytes and reads `G(mask, ·, i, ws)` as a commitment `wc` of 64 bytes and a stream
  `str`. It lists `wc` and sends its rounded part `x_i` of `w` plus `str` into a sum. The coordinator returns the sum `dw` and the
  list of commitments.
* In round 1, on the digest of the request, it sends `ws` under the stream `G(gate, ·, i, gk)`. The gate key `gk` is the XOR of
  parts that the party shares with its guards (`Moulin.Gate`), and each party sends the parts of those that it guards.
* On the returned list of seeds it checks that each seed gives the listed commitment, and puts `w~ = dw - ∑ str`.

The theorem says that this realizes a *sealed sum*. The ideal resource holds the parts of the honest parties. A simulator
fixes the corrupt parties' total `rest` at loading. It learns the sum of the honest parts only once all honest parties have sent
round 1 on one digest, and by its code nothing else of them. `Hidden` states this for runs in which no attempt opens. An honest
party then outputs this sum plus `rest`, or refuses (`OneOutput`). So a false `w~` never passes, and but for a clash (below) `w` stays hidden under split digests.

The game has `n` attempts with up to `N` places each. The environment plays the coordinator and the corrupt parties, sees each
output, and has no bound on its running time. At the load of each attempt it names the size of the signer set, the honest
places and their parts `x_i`, so one bound covers all signer sets. Corruption is static: no seed or part of an honest party
opens later. All calls of `G` are classical, and no claim here covers quantum calls.

*Ideal here.* No bound of this file pays for these, but for the clash in the third item.
* `G` under the labels mask and gate is a pair of uniformly random functions.
* Honest seeds are uniform, and a part of an honest pair is a uniformly random function of the digest and the pair. In the
  protocol both come from a pseudorandom function, whose term is left out.
* The digest is any string that the environment names. The gate stream and the parts read it and no attempt, as in the protocol, so the
  claim pays for a *clash*, where honest parties of two attempts send on one digest. In the protocol the digest hashes the
  request, and a clash is a collision of the hash.
* Pads show only the sum of the honest fields at loading. Echoes give all honest parties one `dw` and one list, in which the
  entry of each honest party is its true commitment.
* The environment names the XOR of the parts from a party's corrupt guards when that party sends round 1.

*Differs from the specification.* A request holds one attempt, so two attempts under one gate key are not covered. Inputs
under mask and gate hold a party's place in the signer set, where the specification has its number, which the place and the
set give; the session and the digest fix the set. The
simulator finds a corrupt party's stream in its table of calls, where the proof in `proofs/moulin-unaided-three-rounds.md` makes it a private function of the
commitment, and a quantum proof cannot use such a table. The public part of `w` is left to the environment, which may add it to
`dw`. A party may check many lists of seeds, which only helps the environment. -/
noncomputable section
namespace Moulin.Streams
open Classical Common Finset Function

/-- Strings of `k` bits, added by XOR. -/
def Bits (k : ℕ) := Fin k → ZMod 2
instance (k : ℕ) : AddCommGroup (Bits k) := inferInstanceAs (AddCommGroup (Fin k → ZMod 2))
instance (k : ℕ) : Fintype (Bits k) := inferInstanceAs (Fintype (Fin k → ZMod 2))
/-- An input of `G` under the label mask: attempt, index and seed. -/
abbrev MaskIn (n N : ℕ) := Fin n × Fin N × Bits 512
/-- An input of `G` under the label gate: digest, index and gate key. -/
abbrev GateIn (N : ℕ) := Bits 512 × Fin N × Bits 256
/-- The name of a part: digest, guard and guarded place. -/
abbrev PartIn (N : ℕ) := Bits 512 × Fin N × Fin N
/-- A value of `G` under the label mask: the commitment and the stream. -/
abbrev Mask := Bits 512 × Digits

/-! ## Calls and the public record -/
/-- `load` names the size of the signer set, the honest places and their parts, `loaded` the returned sum and list, `send` the party, its digest and the XOR of the parts from
its corrupt guards, and `check` the party and the returned seeds. -/
inductive Call (n N : ℕ)
  | mask (x : MaskIn n N) | gate (y : GateIn N)
  | load (a : Fin n) (size : ℕ) (H : Finset (Fin N)) (x : Fin N → Digits)
  | loaded (a : Fin n) (dw : Digits) (list : Fin N → Bits 512)
  | send (a : Fin n) (i : Fin N) (d : Bits 512) (known : Bits 256) | check (a : Fin n) (i : Fin N) (seeds : Fin N → Bits 512)
variable {n N : ℕ}
/-- `load` shows the honest commitments and the sum of the honest fields, `send` the masked seed and the parts for the honest
places that the sender guards, and `check` the output `w~`. A call out of turn and a refusal give `none`. -/
abbrev Call.Reply : Call n N → Type
  | mask _ => Mask | gate _ => Bits 512
  | load .. => Option ((Fin N → Bits 512) × Digits) | loaded .. => Unit
  | send .. => Option (Bits 512 × (Fin N → Bits 256)) | check .. => Option Digits
def Call.isOracle : Call n N → Bool | mask _ | gate _ => true | _ => false
def Call.isCheck : Call n N → Bool | check .. => true | _ => false

/-- What all know of an attempt: the size of its signer set, the honest places, the reply of `load`, the returned sum and list, and each party's digest and known parts. -/
structure Record (N : ℕ) where
  (size : ℕ) (H : Finset (Fin N)) (first : Option ((Fin N → Bits 512) × Digits)) (loaded : Option (Digits × (Fin N → Bits 512)))
  (sent : Fin N → Option (Bits 512 × Bits 256))
def Record.empty : Record N := ⟨0, ∅, none, none, fun _ => none⟩
namespace Record
variable (p : Record N)
/-- The places of the signer set. -/
def places : Finset (Fin N) := {j | j.val < p.size}
/-- The honest guards of place `i`. -/
def guards (i : Fin N) : Finset (Fin N) := p.H.filter fun j => Gate.Guards p.size j i
/-- An attempt is loaded once, for a signer set with an honest party. -/
def Loads (size : ℕ) (H : Finset (Fin N)) : Prop := p.first = none ∧ size ≤ N ∧ H.Nonempty ∧ ∀ i ∈ H, i.val < size
/-- The echoes pass: loading began, and the list holds the true commitment of each honest party. -/
def Takes (list : Fin N → Bits 512) : Prop := p.loaded = none ∧ ∃ f ∈ p.first, ∀ i ∈ p.H, list i = f.1 i
/-- An honest party sends round 1 once, after loading. -/
def Sends (i : Fin N) : Prop := i ∈ p.H ∧ p.loaded.isSome ∧ p.sent i = none
def send (i : Fin N) (d : Bits 512) (known : Bits 256) : Record N := { p with sent := update p.sent i (some (d, known)) }
/-- Party `i` sent round 1 on the digest `d`. -/
def On (i : Fin N) (d : Bits 512) : Prop := ∃ known, p.sent i = some (d, known)
/-- The seed of `i` *shows*: `i` and all its honest guards sent round 1 on one digest. -/
def Shows (i : Fin N) : Prop := i ∈ p.H ∧ ∃ d, p.On i d ∧ ∀ j ∈ p.guards i, p.On j d
/-- All honest parties sent round 1 on one digest. -/
def Opened : Prop := p.H.Nonempty ∧ ∃ d, ∀ i ∈ p.H, p.On i d
end Record
/-- Honest parties of two attempts sent round 1 on one digest. -/
def Clash (p : Fin n → Record N) : Prop := ∃ a b i j d, a ≠ b ∧ (p a).On i d ∧ (p b).On j d

/-! ## The real game -/
/-- The honest seeds, `G` under both labels and the parts of honest pairs. All are uniform. -/
abbrev Coins (n N : ℕ) := (Fin n × Fin N → Bits 512) × (MaskIn n N → Mask) × (GateIn N → Bits 512) × (PartIn N → Bits 256)
/-- The honest parties' answers, which are functions of the coins. -/
def answer (ω : Coins n N) : (x : Call n N) → (Fin n → Record N) → x.Reply × (Fin n → Record N)
  | .mask x, p => (ω.2.1 x, p)
  | .gate y, p => (ω.2.2.1 y, p)
  | .load a size H x, p => if (p a).Loads size H then
      let g (i : Fin N) := ω.2.1 (a, i, ω.1 (a, i))
      let f := (fun i => if i ∈ H then (g i).1 else 0, ∑ i ∈ H, (x i + (g i).2))
      (some f, update p a { p a with size := size, H := H, first := some f })
    else (none, p)
  | .loaded a dw list, p => ((), if (p a).Takes list then update p a { p a with loaded := some (dw, list) } else p)
  | .send a i d known, p => if (p a).Sends i then
      let gk := known + ∑ j ∈ (p a).guards i, ω.2.2.2 (d, j, i)
      (some (ω.1 (a, i) + ω.2.2.1 (d, i, gk), fun k => if i ∈ (p a).guards k ∧ k ∈ (p a).H then ω.2.2.2 (d, i, k) else 0),
        update p a ((p a).send i d known))
    else (none, p)
  | .check a i seeds, p => (((p a).loaded.filter fun _ => ((p a).sent i).isSome).bind fun l =>
      let g (j : Fin N) := ω.2.1 (a, j, seeds j)
      if ∀ j ∈ (p a).places, (g j).1 = l.2 j then some (l.1 - ∑ j ∈ (p a).places, (g j).2) else none, p)
def real (n N : ℕ) : Env (Call n N) Call.Reply where
  σ := Coins n N × (Fin n → Record N)
  start := (unif (Coins n N)).map (·, fun _ => .empty)
  answer x s := .pure ((answer s.1 x s.2).1, s.1, (answer s.1 x s.2).2)

/-! ## The simulator -/
/-- Its tables of `G`, and for each attempt the seeds that have shown, the honest streams that were read, the parts and the
masked seeds that it sent. It holds no part `x_i`. -/
structure Sim (n N : ℕ) where
  (M : MaskIn n N → Option Mask) (T : GateIn N → Option (Bits 512)) (ws : Fin n × Fin N → Bits 512)
  (str : Fin n → Fin N → Option Digits) (part : Fin n × Fin N → Fin N → Bits 256) (c : Fin n × Fin N → Bits 512)
def Sim.empty : Sim n N := ⟨fun _ => none, fun _ => none, 0, fun _ _ => none, 0, 0⟩
/-- A random function that is drawn as it is read. -/
def lookup {X Y : Type} [DecidableEq X] [Fintype Y] [Nonempty Y] (T : X → Option Y) (x : X) : PMF (Y × (X → Option Y)) :=
  (T x).elim ((unif Y).map fun v => (v, update T x (some v))) fun v => .pure (v, T)
namespace Sim
variable (p : Record N) (s : Sim n N)
/-- `G` under the label mask. At an honest seed that has shown it gives the listed commitment and a uniform stream. The last
honest stream to be read makes the streams sum to the shown field less the opened `sum`. -/
def mask (sum : Option Digits) (x : MaskIn n N) : PMF (Mask × Sim n N) :=
  let f := p.first.getD 0; let a := x.1; let i := x.2.1
  if p.Shows i ∧ x.2.2 = s.ws (a, i) then
    ((s.str a i).elim (if ∀ j ∈ p.H.erase i, (s.str a j).isSome then
        .pure (f.2 - sum.getD 0 - ∑ j ∈ p.H.erase i, (s.str a j).getD 0) else unif Digits) .pure).map fun t =>
      ((f.1 i, t), { s with str := update s.str a (update (s.str a) i (some t)) })
  else (lookup s.M x).map fun r => (r.1, { s with M := r.2 })
/-- The gate key of `i`, from the parts that were sent. -/
def key (a : Fin n) (i : Fin N) : Bits 256 := ((p.sent i).getD 0).2 + ∑ j ∈ p.guards i, s.part (a, j) i
/-- `G` under the label gate. At the key of a seed that has shown it gives the stream that opens the masked seed. As written it tests all attempts. With no clash the attempt is unique, so a table by digest serves. -/
def gate (P : Fin n → Record N) (y : GateIn N) : PMF (Bits 512 × Sim n N) := let i := y.2.1
  if h : ∃ a, (P a).Shows i ∧ (P a).On i y.1 ∧ y.2.2 = s.key (P a) a i then .pure (s.c (h.choose, i) - s.ws (h.choose, i), s)
  else (lookup s.T y).map fun r => (r.1, { s with T := r.2 })
/-- Round 1 of party `i`. The parts are uniform, and each seed that shows at this step is drawn now. The masked seed is
uniform, unless the seed shows at once and its gate stream was read before. -/
def send (a : Fin n) (i : Fin N) (d : Bits 512) (known : Bits 256) : PMF ((Bits 512 × (Fin N → Bits 256)) × Sim n N) :=
  (unif ((Fin N → Bits 256) × (Fin N → Bits 512) × Bits 512)).map fun u =>
    let p' := p.send i d known
    let ws (z : Fin n × Fin N) := if z.1 = a ∧ ¬ p.Shows z.2 then u.2.1 z.2 else s.ws z
    let c := ((s.T (d, i, s.key p' a i)).filter fun _ => p'.Shows i).elim u.2.2 (ws (a, i) + ·)
    ((c, fun k => if i ∈ p.guards k ∧ k ∈ p.H then u.1 k else 0),
      { s with ws := ws, part := update s.part (a, i) u.1, c := update s.c (a, i) c })
/-- The stream under a commitment of a corrupt party, from the table of calls, or 0 if no call gave this commitment. -/
def under (a : Fin n) (j : Fin N) (wc : Bits 512) : Digits :=
  if h : ∃ z : Bits 512 × Digits, s.M (a, j, z.1) = some (wc, z.2) then h.choose.2 else 0
/-- The corrupt parties' total, fixed at loading. -/
def rest (a : Fin n) (dw : Digits) (list : Fin N → Bits 512) : Digits :=
  dw - (p.first.getD 0).2 - ∑ j ∈ p.places \ p.H, s.under a j (list j)
end Sim
/-- Reads `G` at the listed seeds of the places in a list. -/
def readAll (p : Record N) (sum : Option Digits) (a : Fin n) (seeds : Fin N → Bits 512) :
    List (Fin N) → Sim n N → PMF ((Fin N → Mask) × Sim n N)
  | [], s => .pure (0, s)
  | j :: l, s => (s.mask p sum (a, j, seeds j)).bind fun r =>
      (readAll p sum a seeds l r.2).map fun r' => (update r'.1 j r.1, r'.2)

/-! ## The ideal game -/
/-- The record, what the resource holds (the honest parts and `rest`) and the simulator's state. -/
structure Ideal (n N : ℕ) where
  (p : Fin n → Record N) (x : Fin n → Fin N → Digits) (rest : Fin n → Digits) (s : Sim n N)
/-- All that the resource tells the simulator: the sum of the honest parts, once all honest parties sent on one digest. -/
def Ideal.sum (t : Ideal n N) (a : Fin n) : Option Digits := if (t.p a).Opened then some (∑ i ∈ (t.p a).H, t.x a i) else none
/-- The resource with the simulator. Only `load` writes the parts, and only `Ideal.sum` reads them. -/
def simulate : (x : Call n N) → Ideal n N → PMF (x.Reply × Ideal n N)
  | .mask x, t => (t.s.mask (t.p x.1) (t.sum x.1) x).map fun r => (r.1, { t with s := r.2 })
  | .gate y, t => (t.s.gate t.p y).map fun r => (r.1, { t with s := r.2 })
  | .load a size H x, t => if (t.p a).Loads size H then
      (unif ((Fin N → Bits 512) × Digits)).map fun u =>
        let f := (fun i => if i ∈ H then u.1 i else 0, u.2)
        (some f, { t with p := update t.p a { t.p a with size := size, H := H, first := some f }, x := update t.x a x })
    else .pure (none, t)
  | .loaded a dw list, t => .pure ((), if (t.p a).Takes list then
      { t with p := update t.p a { t.p a with loaded := some (dw, list) }
               rest := update t.rest a (t.s.rest (t.p a) a dw list) } else t)
  | .send a i d known, t => if (t.p a).Sends i then
      (t.s.send (t.p a) a i d known).map fun r => (some r.1, { t with p := update t.p a ((t.p a).send i d known), s := r.2 })
    else .pure (none, t)
  | .check a i seeds, t => ((t.p a).loaded.filter fun _ => ((t.p a).sent i).isSome).elim (.pure (none, t)) fun l =>
      (readAll (t.p a) (t.sum a) a seeds (t.p a).places.toList t.s).map fun r =>
        (if ∀ j ∈ (t.p a).places, (r.1 j).1 = l.2 j then (t.sum a).map (· + t.rest a) else none, { t with s := r.2 })
def Ideal.start : Ideal n N := ⟨fun _ => .empty, 0, 0, .empty⟩
def ideal (n N : ℕ) : Env (Call n N) Call.Reply := ⟨Ideal n N, .pure .start, simulate⟩

/-! ## The claims -/
/-- The bound for `r` reads of `G`: a collision of commitments, a seed or a commitment that is met, and a gate key that is met. -/
def bound (r : ℕ) : ℝ := (r : ℝ) ^ 2 / 2 ^ 513 + 2 * r / 2 ^ 512 + r / 2 ^ 256
/-- The chance that a run of the ideal game ends in `E`, which reads the result and the record. -/
def ends (A : Prog (Call n N) Call.Reply Prop) (E : Prop → (Fin n → Record N) → Prop) : ℝ :=
  (((lawWith simulate A .start).map fun r => E r.1 r.2.p) True).toReal
/-- **The streams and the gate realize the sealed sum**, but for a clash in the ideal game. The environment calls `G` at most `q`
times and asks for at most `M` checks, each of which reads `G` at `N` inputs at most. Its calls are classical and corruption is static. -/
def Sealed : Prop := ∀ n N, 0 < N → ∀ (q M : ℕ) (A : Prog (Call n N) Call.Reply Prop),
  A.Calls Call.isOracle q → A.Calls Call.isCheck M → (real n N).Pr A ≤ ends A (· ∨ Clash ·) + bound (q + N * M) ∧
    (ideal n N).Pr A ≤ (real n N).Pr A + ends A (fun _ => Clash) + bound (q + N * M)
/-- **In numbers.** At `2^180` classical reads the bound is `2^-76` and a little more, all but `2^-152` of it for the gate key. It grows
with the reads and passes `2^-64` at `2^192`. -/
def Figure : Prop := ∀ r : ℕ, r ≤ 2 ^ 180 → bound r ≤ 1 / 2 ^ 76 + 1 / 2 ^ 152

/-! ## What the ideal game gives -/
/-- The ideal game with the parts `φ x` in the place of `x`, in which the message that would open an attempt is refused. -/
def shut (φ : (Fin N → Digits) → Fin N → Digits) : (x : Call n N) → Ideal n N → PMF (x.Reply × Ideal n N)
  | .send a i d known, t => if ((t.p a).send i d known).Opened then .pure (none, t) else simulate (.send a i d known) t
  | .load a size H x, t => simulate (.load a size H (φ x)) t
  | x, t => simulate x t
/-- **Hidden.** While no attempt opens, what the environment sees does not depend on the honest parts. -/
def Hidden : Prop := ∀ (n N : ℕ) (α : Type) (A : Prog (Call n N) Call.Reply α) φ ψ,
  (lawWith (shut φ) A .start).map Prod.fst = (lawWith (shut ψ) A .start).map Prod.fst
/-- The ideal game with a list of all outputs. -/
def logged : (x : Call n N) → Ideal n N × List (Fin n × Digits) → PMF (x.Reply × Ideal n N × List (Fin n × Digits))
  | .check a i seeds, t => (simulate (.check a i seeds) t.1).map fun r => (r.1, r.2, (r.1.map (a, ·)).toList ++ t.2)
  | x, t => (simulate x t.1).map fun r => (r.1, r.2, t.2)
/-- **One output.** Each output of an attempt is the sum of its honest parts plus `rest`, so an attempt has one output. -/
def OneOutput : Prop := ∀ (n N : ℕ) (α : Type) (A : Prog (Call n N) Call.Reply α), ∀ r ∈ (lawWith logged A (.start, [])).support,
  ∀ e ∈ r.2.2, e.2 = ∑ i ∈ (r.2.1.p e.1).H, r.2.1.x e.1 i + r.2.1.rest e.1
end Moulin.Streams
