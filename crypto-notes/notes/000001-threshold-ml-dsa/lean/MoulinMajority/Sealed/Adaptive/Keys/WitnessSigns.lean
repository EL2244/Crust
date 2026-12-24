import MoulinMajority.Sealed.Adaptive.Keys.Witness
import MoulinMajority.Sealed.Adaptive.Witness
/-! # A key that is made under the sealed layer signs, across falls

The network of `Keys/Witness` makes a key. Then the network of `Sealed/Adaptive/Witness` carries a batch, its load and an online phase on the stored shares, under the pair keys
that the stored names give. One host runs each fallen machine on what its fall showed, through both parts. The run ends within the budget with a valid signature on the approved message.

*Limits.* The witness chooses the oracles, so it bounds no chance from below, beyond 0. One committee holds all machines. The network is given the public part of the key. Fallen machines
keep to their code. The limits of both files on their runs hold here too: one plain batch of four attempts with one phase on one attempt, a key with two entries 1 and a diagonal matrix in the
proof, dithers and wide integers 0. The streams are the same under all run keys of the key generation, and under all run keys of other identifiers, whatever the pair keys are. So tags and seals
test the pair keys, and streams do not. Copies are made in the batch alone. The steps and falls of the network are counted, and its calls of oracles are not. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Adaptive.Sealed.Witness (Single Times Tested)
open Moulin.Proof.Box (Ora Finds)
open Shared.Games Moulin.Proof
variable {G : Setup} (W : Gear G)

/-- An order for a batch. Process p there is process p + 1 here. -/
def shifted : Sealed.Order G Unit → Order G
  | .start p t s => .start (p + 1) t s | .copy p p' => .copy (p + 1) (p' + 1) | .give p x => .give (p + 1) (.layer x)
/-- A move of the network for batches, made in this game. What a fall shows stays with the host. -/
def relayed : (z : Threshold.Move (Sealed.layered (formOf W))) → Net W z.Reply
  | .oracle z => look W (.inl z)
  | .step i run x => .ask (.step i run (x.map id shifted)) fun y => .ret (y.map fun y => ((y.1.word, y.1.mark), y.2))
  | .corrupt i => (fun _ => none) <$> fall W i
  | .ideal _ x => x.elim
/-- A key generation of N + 5 turns, and then a batch, its load and an online phase. Machine i falls before turn s.fall i, counted from the start. Copies and End follow s, counted from the
start of the batch. -/
def signing (N : ℕ) (c : Sealed.Witness.Course G Unit) (s : Times G) : Net W (Option Sig) := Prod.fst <$> (turns W c.dec N s.fall (N + 5) >>= fun _ =>
  (Sealed.Witness.turns (formOf W) c { s with fall := fun i => (s.fall i).map (· - (N + 5)) } (c.N + 10) >>= fun x =>
    Sealed.Witness.hashing (formOf W) (Sealed.Witness.finish c x)).via (relayed W)).serve (acting W) fun _ => none
/-- The table is chosen for the key generation. It has the streams T' under each run key of another identifier, and dithers 0, and it gives no batch the identifier 0. -/
def Suited (g : (z : Ora) → z.Ans) (T T' : Table G) (o : Tables G) : Prop := Chosen g T o ∧
  (∀ k rid p a b, rid ≠ 0 → o (.inl (.inr (.streams (o (.inl (.inr (.keyed k (.run rid p))))) a b))) = T' a b) ∧
  (∀ x y z i c, ditherAt i (o (.inl (.inr (.dither x y z i c)))) = 0) ∧ ∀ S key K u, o (.inl (.inr (.hash (.rid (.batch S key K) u)))) ≠ (0 : Dig)
/-- All machines are asked to sign msg under the stored key, on the first attempt. -/
def asked (dec : Bytes → Inner G) (key : KeyInfo) (N : ℕ) (msg : Bytes) (j : Party G) : Sealed.Witness.Course G Unit :=
  ⟨dec, key, N, ⟨holding G Unit (formOf W).level [key] key, univ, msg, .attempts [0]⟩, j⟩
variable {W}
/-- The run z ends within the budget and the caps with a signature on the approved message. Verify accepts it under the stored key, and this message alone is excused. The machines of the schedule
have fallen, and no others. A fall in the key generation showed a live process of it and no share. A later fall showed the share, and after the first reply a process inside the batch or the phase.
Each standing machine whose copy took End has sent a sealed disclosure, and its steps fork. -/
structure Signed (o : Tables G) (N : ℕ) (c : Sealed.Witness.Course G Unit) (s : Pair) (T : Times G) (σ : Sig) (z : Config (layered W)) : Prop where
  budget : Budget z.log ∧ Capped z.log ∧ Stored z.log c.key
  valid : fixed o ((layered W).verify z.log.pub (c.key.rho, high c.key.t) c.r.msg σ) = .pure True ∧ ∀ m, Excused z.log c.key m ↔ m = c.r.msg
  tested : Finds (o (.inl (.inl (.a c.key.rho)))) c.key.t s ∧ Tested (fun y => o (.inl (.inl y))) c.key c.r.msg s σ
  fell : ∀ i, (z.log.Corrupt i ↔ ∃ n ∈ T.fall i, n < N + 5 + (c.N + 10)) ∧ ∀ n ∈ T.fall i,
    (1 ≤ n → n < N + 5 → (z.state i).2.records = [] ∧ ∃ a ∈ (z.state i).2.procs 0, a.proc.t = born G ∧ a.proc.live ∧ a.proc.depth + 1 = n) ∧
    (N + 5 ≤ n → (∃ y ∈ (z.state i).2.records, y.1 = c.key) ∧
      (N + 7 ≤ n → n < N + 5 + (c.N + 10) → ∃ a ∈ (z.state i).2.procs 1, Sealed.Witness.Inside c.N (n - (N + 5)) a.proc))
  forked : ∀ i ∈ T.copied, T.fall i = none → ∀ n ∈ T.stop i, 2 ≤ n → n < c.N + 10 →
    ∃ y rid k, .step i 0 (.inr (.give 2 (.layer .stop))) { word := .sealed y, mark := some (c.t, rid, k) } [] ∈ z.log.events ∧ ¬ Good z.log i rid
/-- In each committee of 3 to 128 machines, on streams T that are moved from any streams B, the network makes a key and signs with it, whichever f machines fall and before whatever turns, beside copies of all other machines but one.
This holds for each KEM and code that decodes, for all seeds, hedges and spare keys, and at all suited tables under which no ciphertext fails. There are a suited table, and a code that decodes with a KEM that never fails. The network
makes at most 230 steps and falls for each machine, and starts one key run at each. -/
def SignsAcrossFalls : Prop := ∀ G, Single G → ∀ B, ∃ (g : _) (s : Pair) (T T' : Table G) (N N' : ℕ) (key : KeyInfo) (msg : Bytes), Moved B T ∧ s.1 ≠ 0 ∧ (∃ o, Suited g T T' o) ∧
  (∃ (W : Gear G) (dec : _), Undoes W dec ∧ ∀ o h x, Unfailing W o h x) ∧
  ∀ (W : Gear G) dec j, let c := asked W dec key N' msg j
    Undoes W dec → (∀ F, Paced (fun _ => signing W N c F) (230 * G.n) univ.offDiag 1) ∧
    ∀ o K h x (F : Times G) i, Suited g T T' o → Unfailing W o h x → G.Bears {i | (F.fall i).isSome} → F.fall i = none → i ∉ F.copied →
      ∃ σ z, (some σ, z) ∈ outcomes o (signing W N c F) (opening W K h x) ∧ Signed o N c s F σ z
end MoulinMajority.Adaptive.Sealed.Keys.Witness
