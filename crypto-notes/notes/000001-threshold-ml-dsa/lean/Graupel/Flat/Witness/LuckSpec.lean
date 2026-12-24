import Graupel.Flat.Witness.RunSpec
/-! # Flat Graupel: attempts in an honest network

The coordinator of RunSpec runs the signers through all steps and combines their last messages. The file defines the chance that such a run ends with a valid
signature (delivery), the values of one attempt after R2 (Scene), and the goal that some attempt meets a given property (holds).

The run is the first batch and the first request on fresh states, the corrupt parties are silent, and the message is fixed
before the key. No claim bounds the chance of delivery, so no rate of signing follows. -/
noncomputable section
namespace Graupel.Flat.Witness
open Classical Finset Function Common Common.Threshold
open Graupel.Live (offset hint highPart)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- On some attempt all signers answer R3 with one mark, which names the true key and value of an accepted attempt, and the
candidate from these answers is a valid signature on the message. -/
def delivered (t : Task) (msg : Bytes) : Goal (scheme F T N) (Record × ByParty Output) := fun r g =>
  (fun ok => ∃ a, ok a) <$> each 56 fun a => (r.1.picks a).elim (pure False) fun c =>
    (· ∧ ∃ m : Mark, m.Holds g.shared ∧ ∀ j ∈ t.signers, ∃ y, r.2 j = some (.responseShares y) ∧ ∃ x ∈ y a, x.1 = m) <$>
      (scheme F T N).verify g.log.pub g.log.pub.pk msg (candidate g.log.pub t.signers c fun j => (responsesIn (r.2 j) a).getD 0)
/-- The chance that a run of the honest coordinator ends in this way. -/
def delivery (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes) : ℝ :=
  chance F T N (delivered F T N t msg) C fun y => signing F T N y.1 t I msg id id t.signers

/-! ## One attempt -/
/-- One attempt after R2: the keys and the table, the signers with their secrets and kept values, the streams, the views of
R1, R2 and R3, the coordinator's values, and the lock's matrices with the last stream. -/
structure Scene (E : Evaluator) where
  (κ : Keys) (table : Table) (S : Finset Party) (p : Party → Secrets) (kept : Party → Kept E) (α : Streams)
  (rid first second third : Digest) (a : Attempt) (W : Rounded) (report : Report) (offset : Fin 8192) (c : Challenge)
  (v' : Fin P4) (B : (Fin 4 → LockMatrix) × LastStream)
namespace Scene
variable (s : Scene E) (j : Party)
abbrev k : Fin 7 := s.a.position
abbrev block : E.Block := (s.kept j).1.block
/-- The vector on which the challenge is picked. -/
def w : Rounded := unmasked s.table.wMatrix s.W s.report.key
/-- The encryption of v and the eight products, in the build of party j. -/
def ctv : Ciphertext := E.value j s.table.toTable (s.block j) s.k s.c
def products : Fin 8 → Ciphertext := E.products s.table (s.block j) s.k j s.c s.report s.v'
/-- What party j forms from its share for each message. -/
def values : (m : Masked) → Fin m.size → ZQ
  | .w => nonceValues E s.table (s.block j) s.k s.S j (s.p j).share
  | .key => keyValues E (s.block j) s.k s.S j (s.p j).share
  | .value => valueValues s.S j (s.p j).share (s.ctv j)
  | .lock => lockValues E (s.block j) s.k s.S j (s.p j).share s.B.1 s.B.2 (s.products j)
  | .response => responseValues E s.table (s.block j) s.k s.S j (s.p j).share s.c
/-- Where party j draws the noise and the pad of each message. -/
def context : Masked → Context
  | .w => ⟨s.rid, s.a, 0⟩
  | .key => ⟨s.first, s.a, 0⟩
  | .value => ⟨s.second, s.a, F.hash (.ciphertext (s.ctv j))⟩
  | .lock => ⟨s.third, s.a, F.hash (.lock (F.hash (.ciphertext (s.ctv j))) fun n => F.hash (.half (s.products j n).2))⟩
  | .response => ⟨s.third, s.a, F.hash (.ciphertext (s.table.ctResponse s.c))⟩
def coins (m : Masked) : Fin m.size → NoiseBytes :=
  F.prf ((s.p j).keys j) (.coins j (s.kept j).1.string (.noise m) (s.context F j m))
/-- What party j holds when it forms these values. -/
def origin : Origin E.Block := ⟨s.table, s.block j, s.k, s.S, j, (s.p j).share⟩
/-- The noisy values of party j. -/
def sent (m : Masked) : Fin m.size → ℤ := noisy E (s.origin j) m (s.values j m) (s.coins F j m)
/-- The second part of signer j's share of the nonce, with its share of the mask. -/
def narrow : Vec 6 Fq := modq fun i => s.sent F j .w (i.natAdd _)
end Scene
/-- What a party holds of attempt a after R2. -/
def held (s : State E) (a : Attempt) : Option (Kept E × Report × Pick) :=
  match s.run 1 with | .told _ _ _ _ live => live a | _ => none
/-- Attempt a is live at all signers after R2, and its scene meets P. -/
def holdsAt (P : Scene E → Prop) (t : Task) (I : Finset Attempt) (msg : Bytes) (r : Record) (g : Config (scheme F T N))
    (a : Attempt) : Prog Oracle Oracle.Ans Prop :=
  match r.picks a, r.values a, t.signers.toList.head?.bind fun j => held (g.state j) a with
  | some (_, k, o), some v', some (x, report, _) => do
    let up (z : Inner) : Prog Oracle Oracle.Ans z.Ans := call (Sum.inl (Top.inner z))
    let μ ← digest (fun y => up (.inl (.H y))) g.log.pub.pk msg
    let B ← matrices up x.1.name x.1.id o.1 report v'
    let first := F.hash (.request (F.hash (.sums r.rid t r.sums)) I μ); let second := F.hash (.keys first r.reports)
    let s : Scene E := ⟨g.shared, g.log.pub, t.signers, fun j => (g.state j).secrets,
      fun j => ((held (g.state j) a).map (·.1)).getD x, x.1.streams, r.rid, first, second, F.hash (.values second r.values),
      a, r.sums a, report, k, o.2, v', B⟩
    pure ((∀ j ∈ t.signers, (held (g.state j) a).isSome) ∧ P s)
  | _, _, _ => pure False
/-- Some attempt meets P. -/
def holds (P : Scene E → Prop) (t : Task) (I : Finset Attempt) (msg : Bytes) : Goal (scheme F T N) Record := fun r g =>
  (fun ok => ∃ a, ok a) <$> each 56 (holdsAt F T N P t I msg r g)

/-! The file states no claim. -/
end Graupel.Flat.Witness
