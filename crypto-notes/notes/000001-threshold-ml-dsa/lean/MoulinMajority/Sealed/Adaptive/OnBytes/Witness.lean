import MoulinMajority.Sealed.Adaptive.OnBytes.Statement
import MoulinMajority.Sealed.OnBytes.WitnessRun
import MoulinMajority.Adaptive.Witness.Spec
/-! # Witnesses and controls for the sealed game on bytes with falls

A fall is an adaptive corruption, and a standing machine has not fallen. A table fixes all answers of the oracles, and a path is a run of the game at one table. A fall shows the store and all
processes of a machine. The premises can be met at 128 machines beside a protected key, and each goal can be reached within the budget. The controls show that f + 1 falls give the key, that a false
sum of tags stops a process, and that a false hash in a task starts none. A sealed word opens once each other party has sent its tag or has fallen, and one missing tag keeps it shut. A batch and an
online phase on bytes end in a valid signature across the fall of one of three machines.

*Limits of all claims.* The witnesses choose tables and paths, so they bound no chance from below, beyond 0.

*The premises.* `Met` bounds the error of the check and the terms of the layer and of the relay alone, which are no margin of the scheme (`Statement`). The 2^-110 for 2^23 keys lies above the error and the added terms, its root 2^-55 lies above the root term 2^-98,
and the absent terms for ML-KEM lead. The calls that form keys and streams of fallen machines again (`Game`) can reach 2^68 at this setting, above its 2^64 classical calls, and the quantum 2^-184 is then 2^-181 or more, by hand. Once calls are priced, the sum over the 2^23 keys of its
setup is void at both of its settings if the 2^128 calls go to XOF or PRF, and at the quantum setting for calls of any kind. The code as written takes over 2^166 steps, which voids both sums and one key at 164.3 bits (by hand, `Algorithm/Statement`).

*Only witnesses with no session meet the premises.* At 128 machines no process goes beyond its start, and a start carries no identifier. So in `Met`, `CanBeWon` and its quantum form the clause of the budget on sessions tests nothing. The runs with a session lie
outside the caps. So under the premises no witness has a fall inside a session or a fork beside a good signer. No packed batch is fit at either setup, since it needs 129 parties at f = 63 and five at f = 1. So no witness
shows that a packed batch runs on these formats. All sharings have one name, under which each task names the first kept key. The public value of the set-up is empty, so the falls in the set-up show shares of 0.

*The goals.* `CanBeWon` and its quantum form are guesses at a constant H and the matrix 0, with no step of a machine. They do not read what the falls show, and the call in superposition is idle, so they test the goals and not the layer.
`PastBound` does not say that f falls fail to give the key: the polynomials through the key may be constant. In the control `Tight` of `Sealed/Adaptive/Witness`, T - f copies and f later falls give the key.
`WitnessLate` plays its moves on bytes in the degenerate run below, where all keys are 0 and the words open with or without the fall, so it does not carry the control.

*Seals.* The second part of `OpensAtFall` takes words that are sealed on one hash among one set, and names no run in which they occur (`WitnessLate` has one). Its first part shows that steps say such words. `StaysShut` holds also with no other
party. `NeedsEachTag` speaks of the words on one hash alone, and neither claim says that the changed inputs are hard to find.

*The run* of `SignsAcrossFall` is that of `Sealed/OnBytes/WitnessRun`, carried over by `Same`. Its replies are fixed bytes, and the static formats write them and the expected words. In the proof the matrix, the key, the nonce modulo q and the
opened response are 0 and H is constant. So the signature needs no signer, and the claim rests on the condition in `finish` that each party has sent its responses. Hash, XOF and PRF answer 0 but for the streams under
run keys and the dithers, and pair keys and hedges are 0. So tags, sums, hashes and streams under seals are 0, and the network needs no shown key for them. The spare values at hashes and audits are 0 too. The nonce of
round 1 and the bytes for the coordinator alone are not read. The machine falls between two turns and keeps to its code. No packed batch, copy, handed tag, End or fall in the set-up occurs. The run has up to 81 steps where its
setup has room for one, so it lies outside the premises of the bounds. The calls of the network are not counted. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Adaptive.Witness (large)
open MoulinMajority.ByteMove.Run (Tri Sit zeros)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α : Type} (N : Setting G V)

/-- A choice of all answers of H, ExpandA, the hash of the tie weights, Hash, XOF, PRF and the spare table. -/
abbrev Tables (G : Setup) := (z : Octet G) → Octet.Ans G z
/-- The game of `reachIf`, up to the output of the adversary. -/
def play (A : Threshold.Adversary (onBytes N) α) : Octets G (α × Config (onBytes N)) := do
  let (pub, state, C) ← (onBytes N).setup
  (A (pub, fun i => if i ∈ C then some (state i) else none)).serve (modelOnBytes N).answer ⟨⟨pub, C.map .corrupt⟩, state, C⟩
/-- A program of the network. -/
abbrev Net := Prog (Threshold.Move (onBytes N)) Threshold.Move.Reply
/-- Machine i falls. -/
def fall (i : Party G) : Net N (Option (Store G × Desk G V)) := .ask (.corrupt i) .ret
/-- Machine i takes an input, and the network hears its word. -/
def tell (i : Party G) (run : ℕ) (x : Command (types G V) ⊕ Bid) : Net N (Word G) := .ask (.step i run x) fun y => .ret (y.elim .nothing (·.1.1))
/-- The results of the network p from the state z. -/
def outcomes {N : Setting G V} (o : Tables G) (p : Net N α) (z : Config (onBytes N)) : Set (α × Config (onBytes N)) :=
  (fixed o (p.serve (modelOnBytes N).answer z)).support
/-- The machines that have fallen. -/
def fallen {N : Setting G V} (z : Config (onBytes N)) : Finset (Party G) := {j | z.log.Corrupt j}
/-- The first 48 bytes of PRF under the pair key k, at the label of l, for a tag from a to b on the hash v. -/
def markIn (k : Dig) (l : Label) (a b : Party G) (v : Dig) : Octets G Mark :=
  (fun (y : Stream) (k : Fin 48) => nth y k) <$> fn (prfIn k l.tag [num a, num b, List.ofFn v])

/-! ## What a fall shows -/
/-- The step of the scheme for machine i in the state s, as a program over the oracles alone. -/
def machine (i : Party G) (s : Store G × Desk G V) (x : Command (types G V) ⊕ Bid) : Octets G (Said G × Store G × Desk G V) :=
  (fun y => (y.1.1, y.2)) <$> ((onBytes N).step i 0 x () s).via fun | .inl z => .ask z .ret | .inr e => e.elim
/-- The commands and bids that machine i took, oldest first. -/
def inputs {N : Setting G V} (z : Config (onBytes N)) (i : Party G) : List (Command (types G V) ⊕ Bid) :=
  z.log.events.reverse.filterMap fun | .step j _ x _ _ => if j = i then some x else none | _ => none
/-- The code of machine i on the inputs l, from the store s and no process. -/
def rerun (i : Party G) (s : Store G) (l : List (Command (types G V) ⊕ Bid)) : Octets G (Store G × Desk G V) :=
  l.foldlM (fun d x => Prod.snd <$> machine N i d x) (s, {})
/-- The answer to a call of a process of machine i with the store s. -/
def answer (i : Party G) (s : Store G) (x : Want G) : Octets G x.Ans := (x.real i s.2.1 s.2.2).via N.oracle
/-- By definition, each machine that stands can fall, the fall shows its store and all its processes, and it takes no step after that. On each path the pair keys
that a fall shows are those of the partners and give their run keys, the store and the recorded inputs give all processes again, and the place of a shown share wins nothing. -/
def FallShows : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V),
  (∀ g i, ¬ g.log.Corrupt i → (modelOnBytes N).answer (.corrupt i) g = pure (some (g.state i), { g with log := g.log.add (.corrupt i) })) ∧
  (∀ g i run x, g.log.Corrupt i → (modelOnBytes N).answer (.step i run x) g = pure (none, g)) ∧
  ∀ α o (A : Threshold.Adversary (onBytes N) α), ∀ y ∈ (fixed o (play N A)).support, ∀ i, let s := y.2.state i
    (∀ j, s.1.2.1 j = (y.2.state j).1.2.1 i ∧ ∀ rid, answer N i s.1 (.runKey j rid) = answer N j (y.2.state j).1 (.runKey i rid)) ∧
    fixed o (rerun N i s.1 (inputs y.2 i)) = .pure s ∧
    (y.2.log.Corrupt i → ∀ no P, (∃ z ∈ s.1.1[no]?, z.1 = i) → ¬ Holds (asRead y.2) no P)

/-! ## The premises, and the goals -/
/-- For some H and ExpandA, and at each table of Hash, XOF and PRF, the set-up can end within the budget after k falls, with a key that counts and is protected, and
of which a standing machine keeps a share. Fewer than 2^10 bytes name a batch of all machines under this key and pass the tests on both hashes. Each standing machine starts a process on them. -/
def Protected (k : ℕ) : Prop := ∃ g : (z : Ora) → z.Ans, ∀ o : Tables G, (∀ z, o (.inl z) = g z) →
  ∃ y ∈ (fixed o (play N fun _ => pure ())).support, ∃ key ∈ y.2.log.pub.1, let z := asRead y.2; let h := holding G V N.level z.log.pub.1 key
    Budget z.log ∧ #(fallen y.2) = k ∧ Given N.level z.log.pub h ∧ Stands z key.keyNo ∧ (model N.form).Protects z.log true h ∧
    ∃ task parts, task.length < 2 ^ 10 ∧ fixed o (N.order z.log.pub.1 (.open 0 task 0 0)) = .pure (.start 0 (.batch univ key 4) (2 ^ 65, 0) parts) ∧
      ∀ j ∉ fallen y.2, ∃ u y', (.nonce u, y') ∈ outcomes o (tell N j 0 (.inr (.open 0 task 0 0))) y.2 ∧ ∃ a ∈ (y'.state j).2.procs 0, a.t = .batch univ key 4
/-- At 128 parties, threshold 128 and f = 63 the premises hold with room for 2^56 steps and falls, beside a set-up that can end with a protected key after any
number of falls up to f. The error of the check and the terms of the layer and of the relay are then small, against 2^128 classical calls, and against 2^128
calls in superposition in 2^32 layers with 2^64 classical calls. -/
def Met : Prop := let n₀ := 2 ^ 13; let M := 2 ^ 56; let c := n₀ + own large M
  let v := (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).under (· + 1) (4 * M)
  (∀ k ≤ 63, ∃ N : Setting large Unit, N.Apart ∧ Fits N.form n₀ n₀ n₀ (2 ^ 128 + 4 * M) M ∧
    Fits N.form n₀ n₀ n₀ (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 4 * M) M ∧ Protected N k) ∧ fallError large ≤ 1 / 2 ^ 138 ∧
  addedTerm (.counted (2 ^ 128 + 4 * M)) large c M + 1 / 2 ^ 2000 ≤ 1 / 2 ^ 190 ∧ rootTerm v large c M ≤ 1 / 2 ^ 98 ∧ addedTerm v large c M + 1 / 2 ^ 2000 ≤ 1 / 2 ^ 184
/-- The adversary lets the machines of l fall, and outputs a. -/
def afterFalls (l : List (Party G)) (a : α) : Threshold.Adversary (onBytes N) α := fun _ => (fun _ => a) <$> l.mapM (fall N)
/-- k machines fall in the set-up and 63 - k after it, with no call of an oracle. Then a forgery, also at each level of the common game, the key,
and a share modulo P and modulo q are each right with a chance above 0. -/
def Won (N : Setting large Unit) (k : ℕ) : Prop := ∃ (l : List (Party large)) (f : _) (no : ℕ) (s : Pair) (x : _) (w : _), l.length = 63 - k ∧
  (∀ (α : Type) (a : α), (∀ i, Law.Calls Threshold.Move.isOracle (afterFalls N l a i) 0) ∧ Sends Threshold.Move.isOracle (afterFalls N l a) 63) ∧
  Leaves (fun y => y.2.shared.length = k ∧ #(fallen y.2) = 63) (play N (afterFalls N l ())) ∧ 0 < forgeryOnBytes N (afterFalls N l f) ∧
  (∀ level, 0 < reachIf N Budget (fun f g => do pure ((← (model N.form).unapproved level f g) ∧ Stands g f.origin.com.label)) (afterFalls N l f)) ∧
  ∀ a ∈ [Guess.key no s, .modP no x, .modQ no w], 0 < exposureOnBytes N (afterFalls N l a)
/-- The goals can be reached under the premises, for each number of falls in the set-up. -/
def CanBeWon : Prop := ∀ k ≤ 63, ∃ N : Setting large Unit, N.Apart ∧ Fits N.form (2 ^ 13) (2 ^ 13) (2 ^ 13) (2 ^ 128 + 4 * 2 ^ 56) (2 ^ 56) ∧ Won N k
/-- The same forgery after one call in superposition. -/
def CanBeWonQuantum : Prop := ∀ k ≤ 63, ∃ (N : Setting large Unit) (l : List (Party large)) (f : Forgery (types large Unit)) (z : Octet large)
  (A : Quantum.Attacker _ (Threshold.Move (onBytes N)) Threshold.Move.Reply _),
  N.Apart ∧ Fits N.form (2 ^ 13) (2 ^ 13) (2 ^ 13) (2 * (1 + 1 + 0) + 4 * 2 ^ 56) (2 ^ 56) ∧ l.length = 63 - k ∧
  A.Caps Threshold.Move.isOracle 1 1 1 0 ∧ Sends Threshold.Move.isOracle A.shadow 63 ∧
  (A.shadow = fun i => .ask (.oracle z) fun _ => afterFalls N l f i) ∧ 0 < forgeryOnBytes N A.shadow

/-! ## Controls -/
/-- One committee holds all machines, and the caps allow a key generation. -/
def Single (G : Setup) : Prop := G.Fit ∧ G.members 0 = univ ∧ 0 < G.n ∧ G.n ≤ G.maxRuns ∧ 0 < G.maxKeys
/-- The machines of F fall. The thief reads the shares of the key that these falls show, and takes their value at 0 as the secret. -/
def thief (key : KeyInfo) (F : Finset (Party G)) : Net N Pair := do
  let s ← each G.n fun i => if i ∈ F then fall N i else pure none
  pure (both fun k => (through G.point F (fun i => ((s i).bind fun y => share y.1.1 (.batch univ key 4) i).getD 0) 0 k).1.valMinAbs)
/-- The set-up can end with a key other than 0 and no fall. Then each f + 1 falls give the key while a holder stands, and the budget fails. -/
def Stolen (o : Tables G) : Prop := ∃ (key : KeyInfo) (s : Pair), s.1 ≠ 0 ∧ ∃ y ∈ (fixed o (play N fun _ => pure ())).support,
  fallen y.2 = ∅ ∧ Budget (asRead y.2).log ∧ ∀ F, #F = G.f 0 + 1 → ∃ z, (s, z) ∈ outcomes o (thief N key F) y.2 ∧ fallen z = F ∧ ¬ Budget (asRead z).log ∧
    ∃ no, fixed o ((found (.key no s) (asRead z)).via N.oracle) = .pure True
/-- By definition, one committee with more than f falls voids the budget. The bound is needed: in each single committee and at each table, the thief wins after a set-up
with at most 36 acts for each machine. -/
def PastBound : Prop := (∀ (G : Setup) (V : Type) (N : Setting G V) (z : Config (onBytes N)) ρ, G.f ρ < #(G.members ρ ∩ fallen z) → ¬ Budget (asRead z).log) ∧
  Single large ∧ ∀ G, Single G → ∀ o, ∃ N : Setting G Unit, N.Apart ∧ Law.Calls (fun _ => true) N.driver (36 * G.n) ∧ Law.Calls startsBatch N.driver 0 ∧ Stolen N o
/-- From round 3 on, at each table, a reply drops the process unless the 48 bytes before its list of hashes are the sum of the tags that PRF gives under the pair keys.
The process then says nothing. -/
def NeedsSum : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (o : Tables G) (a : Proc G) i (st : Store G) armed (y : Bytes) tags,
  let s := taggers a.t a.depth; a.live → a.waits → ¬ ready a.memory → 2 ≤ a.depth → i ∈ G.members N.home → s ⊆ G.members N.home →
  fixed o ((others s i).mapM fun j => markIn (st.2.1 j) .view j i a.th) = .pure tags → block 48 (y.drop (y.length - 64 * #s - 48)) 0 ≠ total tags →
  fixed o ((a.reads i N.form st.1 (.reply y) >>= a.take i N.form st.1 armed).via (answer N i st)) = .pure (some (.nothing, { a with live := false }))
/-- At each table, bytes with another hash of the committee or of the key start no process, and the machine says nothing. -/
def NeedsHashes : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (o : Tables G) i (s : Store G × Desk G V) p task period seed parts S key K,
  decodeParts task = some parts → N.task (s.1.1.map (·.2.1)) parts = some (.batch S key K) →
  parts.getD 3 [] ≠ List.ofFn (o (.inr (.inl (hashIn "cohort" [N.committee]))) : Dig) ∨ fixed o (keyHash key) ≠ .pure (parts.getD (parts.length - 2) []) →
  fixed o (machine N i s (.inr (.open p task period seed))) = .pure ((.nothing, none), s)

/-! ## Seals -/
/-- The word of machine i with the store st that seals the bytes m among the parties s on the hash v. -/
def sealing (i : Party G) (st : Store G) (l : Label) (v : Dig) (s : Finset (Party G)) (last : Bool) (m : Bytes) : Octets G (Word G) :=
  (fun y => printed i N.form {} (.sealed y)) <$> answer N i st (.close l v s last m)
/-- The last message of the batch or of the load. -/
def lastSent (m : Memory G) : Option (Message G) := match m.phases 0, m.batch with
  | some b, _ => b.log.head?.map (·.2) | none, some b => b.log.head?.map (·.2) | none, none => none
/-- The seeds and the run keys of process a at machine i. -/
def disclosed (a : Proc G) (i : Party G) : Steps G Bytes := do
  let seeds ← want (.seeds a.source a.first)
  pure (disclosure ((places a.t i).map seeds) (← (partners a.t i).mapM fun j => want (.runKey j a.rid)))
/-- The network takes the stream off the word w i. It reads the tag of each other party j in the word w j, or forms it by PRF under the pair key that the fall of j has shown. -/
def opening (l : Label) (v : Dig) (s : Finset (Party G)) (i : Party G) (last : Bool) (w : Party G → Bytes) (shown : Party G → Option (Store G)) : Octets G Bytes := do
  let tags ← (others s i).mapM fun j => (shown j).elim (pure (block 48 (w j) ((others s j).idxOf i))) fun st => markIn (st.2.1 i) l j i v
  (fun y : Stream => under y ((w i).drop ((if last then 112 else 48) * tags.length))) <$> fn (xofIn l.stream [List.ofFn (total tags), List.ofFn v, num i])
/-- At each table, the bytes that a process says to a reply of the batch from round 2 on seal its last message, with some seeds and tags, under the view tags on its new hash, and those that it says to End seal
its seeds and run keys under the tags on failed. On each path, once each party of the set has sealed on this hash or has fallen, the word of each standing party opens to 48 zero bytes and
what it sealed. -/
def OpensAtFall : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (o : Tables G),
  (∀ i s s' p a w mark, s.2.procs p = some a → 1 ≤ a.depth →
    (∀ y, fixed o (machine N i s (.inr (.feed p (.reply y)))) = .pure ((.octets w, mark), s') → ∃ b ∈ s'.2.procs p, ∃ z ∈ lastSent b.memory, ∃ seeds tags,
      fixed o (sealing N i s.1 .view b.th (taggers b.t b.depth) (!b.live) (b.bytes i N.form z seeds tags)) = .pure (.octets w)) ∧
    (fixed o (machine N i s (.inr (.feed p .stop))) = .pure ((.octets w, mark), s') →
      fixed o ((disclosed a i).via (answer N i s.1) >>= sealing N i s.1 .failed a.rid a.t.parties true) = .pure (.octets w))) ∧
  ∀ α (A : Threshold.Adversary (onBytes N) α), ∀ y ∈ (fixed o (play N A)).support, ∀ l v s (last : Party G → Bool) (m w : Party G → Bytes), s ⊆ G.members N.home →
    (∀ j ∈ s \ fallen y.2, fixed o (sealing N j (y.2.state j).1 l v s (last j) (m j)) = .pure (.octets (w j))) → ∀ i ∈ s \ fallen y.2,
      fixed o (opening l v s i (last i) w fun j => if j ∈ fallen y.2 then some (y.2.state j).1 else none) = .pure (List.replicate 48 0 ++ m i)
/-- What a party sends for the bytes m it also sends for any other bytes of this length, at a table that differs only in the value of XOF at the sum of the tags that it expects. -/
def StaysShut : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (o : Tables G) i (st : Store G) l v s last (m m' : Bytes) tags,
  i ∈ G.members N.home → s ⊆ G.members N.home → m.length = m'.length → 48 + m.length ≤ 2 ^ 25 →
  fixed o ((others s i).mapM fun j => markIn (st.2.1 j) l j i v) = .pure tags →
  ∃ y, fixed o (sealing N i st l v s last m) =
    fixed (update o (.inr (.inl (xofIn l.stream [List.ofFn (total tags), List.ofFn v, num i]))) y) (sealing N i st l v s last m')
/-- One missing tag keeps a word shut. Take any value u for the tag from j to i, and any bytes m' of the length of m i. Some table differs at three inputs alone: PRF under the pair key of
i and j for this tag, XOF at the sum with u, and the hash of u. At this table the tag is u, party i sends its word for m', and each other party but j sends its word as before. -/
def NeedsEachTag : Prop := ∀ (G : Setup) (V : Type) (N : Setting G V) (o : Tables G) (st : Party G → Store G) l v s (last : Party G → Bool) (m : Party G → Bytes) i j
  (u : Mark) (m' : Bytes), G.Fit → N.Apart → s ⊆ G.members N.home → i ∈ s → j ∈ s.erase i → (m i).length = m'.length → 48 + m'.length ≤ 2 ^ 25 →
  ∃ (o' : Tables G) (tags : _), fixed o' ((others s i).mapM fun k => markIn ((st i).2.1 k) l k i v) = .pure tags ∧ fixed o' (markIn ((st i).2.1 j) l j i v) = .pure u ∧
    (∀ z ∉ [prfIn ((st i).2.1 j) l.tag [num j, num i, List.ofFn v], xofIn l.stream [List.ofFn (total tags), List.ofFn v, num i],
      xofIn "sealed tag hash" [List.ofFn v, num j, num i, List.ofFn u]].map (.inr ∘ .inl), o' z = o z) ∧
    ∀ k ∈ s.erase j, fixed o' (sealing N k (st k) l v s (last k) (update m i m' k)) = fixed o (sealing N k (st k) l v s (last k) (m k))

/-! ## A run across a fall -/
/-- Three machines at threshold 3, so that f = 1, with the caps of the run in `Sealed/OnBytes/WitnessRun`. -/
abbrev three : Setup := ⟨3 * 1, 64, 1, 1, 1, 32, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 3, fun _ => .c32⟩
/-- The network keeps what each fall shows, and from then on runs the code of this machine itself. -/
def acting : (z : Threshold.Move (onBytes N)) → (Party G → Option (Store G × Desk G V)) → Net N (z.Reply × (Party G → Option (Store G × Desk G V)))
  | .corrupt i, d => (fun y => (y, if y.isSome then update d i y else d)) <$> fall N i
  | .step i run x, d => (d i).elim (.ask (.step i run x) fun y => .ret (y, d)) fun s =>
      (fun y => (some (y.1, []), update d i (some y.2))) <$> (machine N i s x).via fun z => .ask (.oracle z) .ret
  | z, d => .ask z fun y => .ret (y, d)
/-- The values of the run on the static types: the key, the bytes of the task, and the messages of the batch and of the phase. Beside them the request. -/
structure Course where (key : MoulinMajority.KeyInfo) (task : Bytes) (B W : ℕ → Sit → MoulinMajority.Message Tri) (r : Request (types three Unit))
variable (c : Course)
def Course.t : MoulinMajority.Task Tri := .batch univ c.key 4
/-- The input of machine j in turn n: the task, the nineteen replies of the batch with their sums and lists of hashes, the approval, the request for attempt 0, and the five replies of the phase. -/
def Course.input (n : ℕ) (j : Party three) : Command (types three Unit) ⊕ Bid :=
  if n = 0 then .inr (.open 0 c.task 0 0) else if n ≤ 19 then .inr (.feed 0 (.reply
    (MoulinMajority.Sealed.OnBytes.framed c.t (c.t.rounds.getD (n - 1) []) (c.B (n - 1)) j ++ zeros (if n ≤ 2 then 0 else 48) ++ zeros 192)))
  else if n = 20 then .inl (.sign c.r) else if n = 21 then .inr (.feed 0 (.sign 0 (encode [zeros 64, counted [0], c.r.msg])))
  else .inr (.feed 0 (.online 0 (MoulinMajority.Sealed.OnBytes.framed c.t ((MoulinMajority.onlineRounds c.t 1 1 1).getD (n - 22) []) (c.W (n - 22)) j)))
def said : Word G → Bytes | .octets m => m | _ => []
/-- The run has 27 turns, and machine i falls before turn n. It gives the words of each turn, and the signature from the words of rounds 2 and 6 of the phase. -/
def network (N : Setting three Unit) (i : Party three) (n : ℕ) : Net N (List (Party three → Word three) × Option Sig) := Prod.fst <$> (do
  let w ← (List.range 27).mapM fun k => do
    if k = n then discard (fall N i)
    each three.n fun j => tell N j 0 (c.input k j)
  let bytes (k : ℕ) (j : Sit) : MoulinMajority.Sealed.OnBytes.Word Tri := .octets (said (w.getD k (fun _ => .nothing) j))
  (w, ·) <$> (MoulinMajority.Sealed.OnBytes.finish c.t c.key c.r.msg (bytes 22) (bytes 26)).via fun z => .ask (.oracle (.inl z)) .ret : Net N _).serve (acting N) fun _ => none
/-- The tables agree on H, ExpandA, the tie weights, Hash, XOF and PRF. Their spare values agree at hashes, at audits and at the halves of streams that no input names. -/
def Alike (o o' : Tables G) : Prop := (∀ z, o' (.inl z) = o (.inl z)) ∧ (∀ f, o' (.inr (.inl f)) = o (.inr (.inl f))) ∧
  (∀ x, o' (.inr (.inr (.hash x))) = o (.inr (.inr (.hash x)))) ∧ (∀ r w, o' (.inr (.inr (.audit r w))) = o (.inr (.inr (.audit r w)))) ∧
  ∀ k a b u n, let z : Octet G := .inr (.inr (.streams k a b))
    (streamIn k a b u false = none → (o' z u n).1 = (o z u n).1) ∧ (streamIn k a b u true = none → (o' z u n).2 = (o z u n).2)
/-- Before turn n the process has sent its nonce, waits for a reply of the batch, holds a ready batch, or waits for a reply to an echo of the online phase. -/
def Inside (n : ℕ) (a : Proc G) : Prop := a.live ∧ (n ≤ 19 → a.depth + 1 = n ∧ (2 ≤ n → a.waits)) ∧ (20 ≤ n → n ≤ 21 → ready a.memory) ∧
  (22 ≤ n → ∃ b ∈ a.memory.phases 1, b.wait.isSome ∧ (faceAt b).echo ≠ ∅)
/-- Machine i falls before turn n, and the run ends so at the table o. This machine alone has fallen, after n steps, and from turn 1 on its fall showed a process inside the batch or the phase.
Each message of the batch after the nonce is the body of the values that the next reply carries, with some bytes u for the coordinator alone, and from round 3 on it follows two view tags and 48 zero bytes.
Each message of the phase is such a body too, but for the responses, which no reply follows. This holds also for the words that the network forms for the fallen machine. The signature on the approved message is valid under a key that counts, is protected
and has a standing holder, within the budget, and this message alone is excused. -/
def Signs (N : Setting three Unit) (o : Tables three) (i : Party three) (n : ℕ) : Prop :=
  ∃ y ∈ (fixed o (play N fun _ => network c N i n)).support, let z := asRead y.2; let w (k : ℕ) := y.1.1.getD k fun _ => .nothing
    fallen y.2 = {i} ∧ (∀ j, (inputs y.2 j).length = if j = i then n else 27) ∧ (1 ≤ n → ∃ a ∈ (y.2.state i).2.procs 0, Inside n a) ∧
    (∀ k < 18, ∀ j, ∃ u, w (k + 1) j =
      .octets (zeros (if k = 0 then 0 else 144) ++ MoulinMajority.Sealed.OnBytes.body (MoulinMajority.Sealed.OnBytes.linkAt c.t (k + 1) j) (c.B (k + 1) j) u 0)) ∧
    (∀ k < 6, ∀ j, w (k + 21) j = .octets (MoulinMajority.Sealed.OnBytes.body (MoulinMajority.Sealed.OnBytes.phaseAt c.t k j) (c.W k j) [] 0)) ∧
    Budget z.log ∧ (∃ key ∈ z.log.pub.1, c.r.share = holding three Unit N.level z.log.pub.1 key ∧ key.rho = c.key.rho ∧ key.t = c.key.t ∧ Stands z key.keyNo) ∧
    ∃ σ ∈ y.1.2, fixed o (((model N.form).valid z.log 4 ⟨c.r.share, c.r.msg, σ⟩).via N.oracle) = .pure True ∧ ∀ m, Excused z.log ⟨c.r.share, m, σ⟩ ↔ m = c.r.msg
/-- The run signs whichever machine falls, and before whichever turn. -/
def SignsAcrossFall : Prop := ∃ (N : Setting three Unit) (o : _) (c : Course), N.Apart ∧ Law.Calls startsBatch N.driver 0 ∧
  ∀ o', Alike o o' → ∀ i, ∀ n < 27, Signs c N o' i n
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness
