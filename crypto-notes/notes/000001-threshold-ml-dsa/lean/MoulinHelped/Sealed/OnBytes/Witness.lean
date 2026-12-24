import MoulinHelped.Sealed.OnBytes.Statement
/-! # Witnesses and controls for the sealed game of helped Moulin on bytes

The premises can be met where all signers but one are corrupt, and honest parties accept the bytes of a task. At each table of Hash, XOF and PRF a false sum of tags stops a
process, a false sum at the place of a verdict gives zeros and keeps the batch, and a reply of false form or a false tag in a phase erases it. The goal of the adversary can
be reached. One copy of the one honest signer breaks the budget, and a copy of the helper does not.

Limits. The witnesses choose the oracles, so they bound no chance from below, beyond 0. The forgery takes no step: at a constant hash H and the key 0 a signature needs
no signer, so it tests the goal and not the layer. The figures at 128 parties are met with no key. The claims on verdicts, complaints and
erasure start from a state of a process that they describe, and do not show that a run reaches it. No control shows a loss from a broken budget. The corrupt party of a witness gets no share and
takes no part. No top here opens six rounds or a packed batch in a run, and none feeds a copy within the budget beyond one reply at the helper. `OnBytes/WitnessRoles` reads roles and pads in single steps.
`OnBytes/WitnessRun` carries a batch, the deposit and four rounds on bytes to a signature. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold MoulinMajority
open MoulinHelped.Sessions (types holding pairOf)
open Shared.Games Moulin.Proof

/-- The premises hold with room for 2^59 steps, and the set-up can end with a protected key. All signers but one may be corrupt, and the committee has as many corrupt
parties as it bears. Some bytes name a batch of the whole committee under this key, pass the tests on both hashes, and each honest party admits the batch. -/
def Met : Prop := ∃ (G : Setup) (N : Setting G Unit) (n₀ M₀ S₀ : ℕ) (o : (z : Octet G) → Octet.Ans G z), Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ N.Apart ∧
  ∃ y ∈ (fixed o (onBytes N).setup).support, ∃ key ∈ y.1.1, ∃ K, let t : Task G := .batch (G.members N.home) key K
    (model N.form).Protects ⟨y.1, G.corrupt.toList.map .corrupt⟩ true (holding G Unit N.level y.1.1 key) ∧ 0 < G.f N.home ∧
    G.f N.home + 1 = G.threshold N.home ∧ #(G.members N.home ∩ G.corrupt) = G.f N.home ∧ (∀ j ∈ G.members N.home \ G.corrupt, Admits j (y.2.1 j).1.1 t) ∧
    ∃ task parts, N.task y.1.1 parts = some t ∧ fixed o (N.order y.1.1 (.open 0 task 0 0)) = .pure (.start 0 t (2 ^ 65, 0) parts)
/-- The sizes leave room for 2^56 steps among 128 parties, with a cap of 2^63 runs. The added term is then small, and the runs cost more. -/
def Roomy : Prop := ∃ (G : Setup) (N : Setting G Unit), #(G.members N.home) = 128 ∧ G.maxRuns = 2 ^ 63 ∧ Fits N.form 0 0 0 (2 ^ 128 + 4 * 2 ^ 56) (2 ^ 56) ∧ N.Apart ∧
  addedTerm (.counted (2 ^ 128 + 4 * 2 ^ 56)) G (own G (2 ^ 56)) 0 (2 ^ 56) + 1 / 2 ^ 2000 ≤ (1 / 2 ^ 125 : ℝ) ∧ loss G 0 ≤ 1 / 2 ^ 105
/-- Among 128 machines or more, each step costs at least 2^-162 in the loss, whatever the advantages are. This bounds a term of the bound from below and is no attack. -/
def RunsCost : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) n₀ M₀ S₀ n M (adv : ℕ → ℝ), Fits N.form n₀ M₀ S₀ n M → 128 ≤ G.n → (∀ κ, 0 ≤ adv κ) →
  M / 2 ^ 162 ≤ loss G adv
/-- At the same sizes, with 2^128 calls in superposition in 2^32 layers and 2^64 classical calls, the terms are small. -/
def RoomyQuantum : Prop := ∃ (G : Setup) (N : Setting G Unit), #(G.members N.home) = 128 ∧
  Fits N.form 0 0 0 (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 4 * 2 ^ 56) (2 ^ 56) ∧ N.Apart ∧
  let v := (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).under (· + 1) (4 * 2 ^ 56)
  rootTerm v G (own G (2 ^ 56)) (2 ^ 56) ≤ (1 / 2 ^ 98 : ℝ) ∧ addedTerm v G (own G (2 ^ 56)) 0 (2 ^ 56) + 1 / 2 ^ 2000 ≤ (1 / 2 ^ 125 : ℝ)
/-- From round 3 on, at each table, a reply drops the process unless the 48 bytes before its list of hashes are the sum of the first 48 bytes of
PRF under each pair key at the label view tag. The process then says nothing. -/
def NeedsSum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (o : (z : Octet G) → Octet.Ans G z) (a : Proc G) i keys hedge l armed (y : Bytes),
  let s := taggers a.t a.depth; a.live → a.waits → ¬ ready a.memory → 2 ≤ a.depth → i ∈ G.members N.home → s ⊆ G.members N.home →
  block 48 (y.drop (y.length - 64 * #s - 48)) 0 ≠
    total ((others s i).map fun j k => (o (.inr (.inl (prfIn (keys j) "view tag" [num j, num i, List.ofFn a.th]))) : Stream) ⟨k, k.2.trans (by norm_num)⟩) →
  fixed o (((a.reads i N.form l (.reply y) >>= a.take i N.form l armed).via (Want.real i keys hedge)).via N.oracle) =
    .pure (some (.nothing, { a with live := false }))
/-- What machine i does with the bytes y for phase k of process p. -/
def replied {G : Setup} {V : Type} (N : Setting G V) (o : (z : Octet G) → Octet.Ans G z) (d : Desk G V) (i : Party G) (keys : Party G → Dig) (hedge : Dig)
    (l : Sessions.Shares G) (p k : ℕ) (y : Bytes) : PMF (Said G × Desk G V) :=
  fixed o (((d.step i N.form l (.inr (.feed p (.online k y)))).via (Want.real i keys hedge)).via N.oracle)
/-- A signer waits for the reply to round 3, whose bytes read as the sum u. If u does not cancel the kept share at a place of its verdict, where the pad comes from PRF
under each pair key at the label pad, it sends 1,280 zeros for each attempt with a challenge, the phase ends, and the batch stays. -/
def NeedsVerdict : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) o (d : Desk G V) p (a : Proc G) i (keys : Party G → Dig) hedge l k b m x next s z v f next' place y u,
  d.procs p = some a → a.live → a.memory.phases (k + 1) = some b → a.quick k = some m → pool a.memory = some x → b.wait = some next → b.log.head? = some (s, z) →
  s.step = .accept v → (faceAt b).depth = 2 → 2 < b.transcript.past.length → (b.transcript.past.getD 2 {}).fast → i ∈ b.transcript.task.signers →
  i ∈ G.members N.home → a.t.signers ⊆ G.members N.home → N.wire.sum (faceAt b) i (unframe y).1 (unframe y).2 = some u →
  let n := sizeOf a.t (attemptsOf b) s.step
  let lane (j : Party G) : Lane := fun c => let w (h : Bool) : Stream := o (.inr (.inl (padIn (keys j) (a.phase k).2 (pairOf i j) h)))
    ((Stream.draw (w false) (modulus false) c : Moulin.Fp), (Stream.draw (w true) (modulus true) c : Fq))
  let pad : Vals := ((others a.t.signers i).map fun j => if i < j then Moulin.Engine.nth (lane j) else -Moulin.Engine.nth (lane j)).sum
  next { sum := cut n u } 0 = .send f next' → f.step matches .release _ → Owns a.t.signers n i place → (cut n u place).2 + ((m + pad) place).2 ≠ 0 →
  ∃ e d', replied N o d i keys hedge l p k y = .pure ((.octets (List.replicate (7040 * (List.range 32).countP (v · ≠ none)) 0), e), d') ∧
    ∃ a' ∈ d'.procs p, a'.live ∧ ∀ b' ∈ a'.memory.phases (k + 1), b'.wait = none
/-- A phase of either kind that waits for a reply gets bytes that do not have the forms of its round: the process says nothing and takes no further input.
In six rounds a complaint ends the process too. -/
def Erases : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) o (d : Desk G V) p (a : Proc G) i keys hedge l k y, d.procs p = some a →
  (∀ b, a.live → a.memory.phases (k + 1) = some b → b.wait.isSome → b.log ≠ [] →
    (if (a.quick k).isSome then ¬ (faceAt b).step matches .release _ else (faceAt b).echo ≠ ∅) → (linkOf (faceAt b) i).cut (unframe y).1 (unframe y).2 = none →
    ∃ e d', replied N o d i keys hedge l p k y = .pure ((.nothing, e), d') ∧ ∃ a' ∈ d'.procs p, ¬ a'.live) ∧
  (a.quick k = none → ∀ z ∈ (replied N o d i keys hedge l p k y).support, z.1.1 matches .complaint _ → ∀ a' ∈ z.2.procs p, ¬ a'.live)
/-- In six rounds, a reply has its forms and keeps the own entry, and the tag from some other sender j is not the first 32 bytes of PRF under the pair key at the label echo,
on the name of the echo and the bytes of the entry. The party complains. -/
def Complains : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) o (d : Desk G V) p (a : Proc G) i (keys : Party G → Dig) hedge l k y b s m x tags j,
  d.procs p = some a → a.live → a.quick k = none → a.memory.batch.isSome → a.memory.phases (k + 1) = some b → b.party = i → b.wait.isSome → b.log.head? = some (s, m) →
  N.wire.entries (faceAt b) i (m.entry i) (unframe y).1 (unframe y).2 = some (x, tags) → let e := only a.t.holders x
  (s.lists → e i = m.entry i ∧ (¬ s.spread → N.wire.unlisted b.transcript.task (faceAt b).depth (N.wire.listed (faceAt b) e) = e)) → j ∈ s.echo.erase i →
  ∀ name entry, N.wire.said (faceAt b) j (if s.spread ∨ s.lists then e j else 0) = .inl (name, entry) → N.Names [j, i] [name, entry] →
  tags j ≠ (fun c : Fin 32 => (o (.inr (.inl (prfIn (keys j) "echo" [name, part j, part i, List.ofFn (a.phase k).2, entry]))) : Stream) ⟨c, c.2.trans (by norm_num)⟩) →
  ∀ z ∈ (replied N o d i keys hedge l p k y).support, z.1.1 matches .complaint _ ∧ ∀ a' ∈ z.2.procs p, ¬ a'.live
/-- Under the premises and beside a corrupt party, an adversary with no call and no step has a chance of a forgery on bytes above 0 at each level. It guesses the
answers of H and ExpandA. -/
def Wins : Prop := ∃ (G : Setup) (N : Setting G Unit) (n₀ M₀ S₀ : ℕ) (a : Forgery (types G Unit)), Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ N.Apart ∧
  G.corrupt.Nonempty ∧ ∀ level, 0 < forgeryOnBytes N level fun _ => pure a
/-- Machine i opens a process on the task, copies it, and gives the bytes y to the processes of l. -/
def forking {G : Setup} (N : Setting G Unit) (i : Party G) (task y : Bytes) (l : List ℕ) : Prog (Threshold.Move (onBytes N)) Threshold.Move.Reply Unit :=
  (Bid.open 0 task 0 0 :: .copy 0 1 :: l.map (.feed · (.reply y))).forM fun x => .ask (.step i 0 (.inr x)) fun _ => .ret ()
/-- Under the premises, in a committee with f = T - 1, one reply to round 1 at an honest signer is a step under an identifier within the budget. The same reply at its copy breaks the budget. -/
def Forks : Prop := ∃ (G : Setup) (N : Setting G Unit) (n₀ M₀ S₀ : ℕ) (o : (z : Octet G) → Octet.Ans G z) (i : Party G) (task y : Bytes),
  Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ N.Apart ∧ G.f N.home + 1 = G.threshold N.home ∧
  let ends (l : List ℕ) := (fixed o ((Model.static fun c => c.T - 1 : Model (onBytes N)).play G.corrupt fun _ => forking N i task y l)).support
  (∃ z ∈ ends [0], Budget (asRead z.2).log ∧ ∃ rid, ages (asRead z.2).log i rid = [0]) ∧ ∃ z ∈ ends [0, 1], ¬ Budget (asRead z.2).log
/-- Beside T - 1 corrupt parties and one honest signer, a helper takes one reply at a process and at its copy, two steps from one state, and the budget holds. -/
def HelperForks : Prop := ∃ (G : Setup) (N : Setting G Unit) (n₀ M₀ S₀ : ℕ) (o : (z : Octet G) → Octet.Ans G z) (i : Party G) (task y : Bytes),
  Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ N.Apart ∧ G.f N.home + 1 = G.threshold N.home ∧ #(G.members N.home ∩ G.corrupt) = G.f N.home ∧
  ∃ z ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (onBytes N)).play G.corrupt fun _ => forking N i task y [0, 1])).support,
    Budget (asRead z.2).log ∧ ∃ t rid w, .step i 0 (.inr (.feed 1 (.reply y))) (w, some (t, rid, 0)) [] ∈ z.2.log.events ∧ i ∉ t.signers ∧ #(t.signers \ G.corrupt) = 1 ∧
      ages (asRead z.2).log i rid = [0, 0]
end MoulinHelped.Sealed.OnBytes
