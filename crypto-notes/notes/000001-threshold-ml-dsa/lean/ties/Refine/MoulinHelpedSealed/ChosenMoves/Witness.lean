import Refine.MoulinHelpedSealed.ChosenMoves.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness
/-! # Helped Moulin: witnesses and controls for the sealed game on the code with chosen keys and resharing

The premises can be met by two committees with a corrupt member each, whose listed key is not that of its seed, and at full size. On the bytes of a fit resharing and of committees that the game takes, the code starts at each
honest new party, and at each honest old party for some share under the name in the task. A key that stands in both committees, or a key of a new member that fails the test, ends the first call of a new party, by the caller or the code. One start on a public part that nobody stored ends each goal.
Key generation starts on each committee that the game takes, on different bytes at two honest members, and beside stored shares. The code alone starts on bytes with false keys of honest members, which the caller refuses, and it
refuses a key of full length that fails the test.

A network that sends fixed strings of bytes takes three honest machines through key generation on the code and then through a resharing to three others, which pass the tag test and store records with the same public key, with a chance above 0.
The claim reads the public part beside each share and not its points. At the end of such a run the goal on secrets is met by naming the share of an honest new party. At chosen tables a new party then says the byte after confirm.

Limits. All runs send fixed bids on one description of each committee: none chooses after a read of the directory or stores on two descriptions. One run, at chosen tables and on a path that tests no pair key, moves a key to a
committee with a chosen key. Each whole move starts from all members of a committee with T = N = 2 f + 1 = 3 and no corrupt old party. A move from T parties with one honest party among them is shown to its first message alone (`Bare`), and no run moves between committees of other T, N or f.
All dealt values of each move are 0, so its coin is 0 and its tag test reads no block and no tag. Step 4 of an old party is its tag of round 6, and a step that drops would count there too, so no claim reaches the last message of an old party. The byte after confirm is not shown for key generation, and the control on the tag test of a move is on bytes alone.
No run shows key generation beside a chosen key, a move from such a committee, a later batch, a copied key or a forgery. `Refuses` covers new parties alone, and the chosen keys of `Met` are keys of other seeds. `Met` has committees of four, and
`AtFullSize` and `Roomy` name no bytes. No run of this file has a batch, an online phase or a signature, and the goal on forgery is not shown won. `ChosenMoves/WitnessRun` has a run to a signature on a key that has not moved, and `ChosenMoves/WitnessAfter` one on a moved key. The share in the proof of `Starts` has the points 0. The run of `Stores` has no corrupt machine, its set-up is too small to meet the premises on counts, and its tags and most of its hashes are 0 on the path
that the proof takes. The KEM of each witness has the right lengths and shows its secret or has one ciphertext, so no witness shows a bound below 1. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sessions (types)
open Refine.Helped (Tables Laid Formed part keyHashAt ShareIs upper slice)
variable {G : Setup}

/-- The premises hold with room for 2^54 steps, 2^23 keys and a move, for two committees with f = T - 1 and f corrupt members each. For seeds with different keys and bytes of both committees, in which no corrupt
member has the key of its seed, the resharing is fit and each party takes the bytes. -/
def Met : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem),
  Suits G K ∧ T.Codes G ∧ Fits G (4 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 5 * 2 ^ 54) (2 ^ 54 + G.n) ∧ G.maxKeys = 2 ^ 23 ∧ 0 < G.maxReshares ∧
  (∀ ρ ≤ 1, G.f ρ + 1 = G.threshold ρ ∧ #(G.members ρ ∩ G.corrupt) = G.f ρ) ∧ ∃ (seeds : Party G → Dig) (old new : Bytes), let pk j := (K.gen (seeds j)).1
    Injective pk ∧ (∀ j ∈ G.corrupt, keyAt (if G.committee j = 0 then old else new) j ≠ pk j) ∧ (∀ j, Lists pk new (G.committee j) → G.committee j = 1) ∧
    ∀ rho v, let t := MoulinHelped.Task.reshare (G := G) (G.members 0) ⟨0, 0, 0, rho, v⟩ 1; t.Ok ∧ ∀ i, Takes pk K i t (old, new)
/-- The task of a resharing from the committee with the bytes old to committee ρ with the bytes new. -/
def moveTask (X : Tables) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (named old new : Bytes) : Bytes :=
  encode (written (fun r => List.ofFn (X.hashOf "cohort" [if r = ρ then new else old])) named (keyHashAt X key) (.reshare S key ρ))
/-- At all tables, on bytes that the game takes, that have different hashes and of which the new ones list one committee alone, the code starts a fit resharing, at an old party for some share. -/
def Starts : Prop := ∀ (G : Setup) (X : Tables) (seeds : Party G → Dig) hedge S key ρ (named old new : Bytes) i period u, Suits G X.K → i ∉ G.corrupt →
  let pk j := (X.K.gen (seeds j)).1; let t := MoulinHelped.Task.reshare S key ρ; let task := moveTask X S key ρ named old new
  t.Ok → Takes pk X.K i t (old, new) → (∀ j, Lists pk new (G.committee j) → G.committee j = ρ) → X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new] → named.length = 64 →
  (i ∈ G.members ρ → ∃ y w s b n, step X pk i (seeds i) hedge {} (.inr (.open 0 task period u (some key) old new)) = some (y, w) ∧ y.word = .nonce n ∧
    y.trusts = some (named, key) ∧ w.procs 0 = some (.moving s t b none 0)) ∧
  (i ∈ S → ∃ x y w s b n, step X pk i (seeds i) hedge { shares := [(key, x)] } (.inr (.open 0 task period u none [] new)) = some (y, w) ∧ y.word = .nonce n ∧
    y.cts.length = #(G.members ρ) ∧ w.procs 0 = some (.moving s t b none 0))
/-- Control: where a key stands in both committees, or the key of another new member fails the test of the KEM, an honest new party answers its first call with nothing, by the caller or the code. -/
def Refuses : Prop := ∀ (G : Setup) (X : Tables) (seeds : Party G → Dig) hedge (key : KeyInfo) i task period u (old new : Bytes), Suits G X.K → i ∉ G.corrupt →
  let pk j := (X.K.gen (seeds j)).1; let R := G.members (G.committee i); Short (G := G) (.inr (.open 0 task period u (some key) old new)) →
  (∃ a ∈ G.members key.committee, ∃ b ∈ R, keyAt old a = keyAt new b) ∨ (∃ j ∈ R.erase i, ¬ X.K.key (keyAt new j)) →
  ∃ w, step X pk i (seeds i) hedge {} (.inr (.open 0 task period u (some key) old new)) = some ({}, w) ∧ w.procs 0 = none
/-- The premises of the quantum bounds hold for three committees of 128 members with threshold 64, f = 63 and 63 corrupt members each. -/
def AtFullSize : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem), Suits G K ∧ T.Codes G ∧ G.maxKeys = 2 ^ 23 ∧
  (∀ ρ < 3, #(G.members ρ) = 128 ∧ G.threshold ρ = 64 ∧ G.f ρ = 63 ∧ #(G.members ρ ∩ G.corrupt) = 63) ∧ Fits G (4 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 5 * 2 ^ 54) (2 ^ 54 + G.n)
/-- The task of key generation in committee ρ with the bytes y. -/
def keyTask (G : Setup) (X : Tables) (ρ : ℕ) (y : Bytes) : Bytes := encode (written (G := G) (fun _ => List.ofFn (X.hashOf "cohort" [y])) [] [] (.keygen ρ))
/-- At all tables, seeds and hedges, and at each state with a free process, the code of an honest member starts key generation on each committee that the game on bytes takes. -/
def StartsAll : Prop := ∀ (G : Setup) (X : Tables) (seeds : Party G → Dig) hedge i (y y' : Bytes) period u (d : Bench G) p, Suits G X.K → i ∉ G.corrupt → let pk j := (X.K.gen (seeds j)).1
  Takes pk X.K i (.keygen (G.committee i)) (y, y) → d.procs p = none → ∃ w n, step X pk i (seeds i) hedge d (.inr (.open p (keyTask G X (G.committee i) y) period u none y y')) = some w ∧ w.1.word = .nonce n
/-- Two honest members of one committee start key generation on different bytes, at all tables. -/
def TwoStarts : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (K : MoulinHelped.Kem) (seeds : Party G → Dig) (i j : Party G) (a b : Bytes), Suits G K ∧ i ∉ G.corrupt ∧ j ∉ G.corrupt ∧ i ≠ j ∧
  G.committee i = G.committee j ∧ a ≠ b ∧ ∀ r d hedge, let X := tablesOf K r d; let pk j := (K.gen (seeds j)).1
    ∀ x ∈ [(i, a), (j, b)], ∃ w n, step X pk x.1 (seeds x.1) hedge {} (.inr (.open 0 (keyTask G X (G.committee x.1) x.2) 0 0 none x.2 [])) = some w ∧ w.1.word = .nonce n
/-- A start of key generation does not read the stored shares, so a machine that holds shares starts on a further description as a new one does. -/
def Again : Prop := ∀ (G : Setup) (X : Tables) pk i seed hedge (d : Bench G) l p task period u old new, part task 1 = [1] →
  opens X pk i seed hedge { d with shares := l } p task period u none old new = (opens X pk i seed hedge d p task period u none old new).map fun z => (z.1, { z.2 with shares := l })
/-- Control: the translated calls start key generation and, at tables where the two committees have different hashes, a resharing at a new party, on bytes that list a false key for each other machine, honest ones
too. Only the caller refuses these bytes. -/
def Answers : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (K : MoulinHelped.Kem) (seeds : Party G → Dig) (i j : Party G) (old new : Bytes) (key : KeyInfo), Suits G K ∧ i ∉ G.corrupt ∧ j ∉ G.corrupt ∧
  old ≠ new ∧ G.committee i ≠ G.committee j ∧ let pk j := (K.gen (seeds j)).1; (∀ k ∉ ({i, j} : Finset _), keyAt (if G.committee k = G.committee i then old else new) k ≠ pk k) ∧ ¬ Approved pk old (G.committee i) ∧ ¬ Approved pk new (G.committee j) ∧
  ∀ r d hedge, let X := tablesOf K r d; letI := X.ext
    ∃ source c c', sealed.Source.new (arr _ (0 : Dig)) (arr _ hedge) ⟨BitVec.ofFin (0 : Fin (2 ^ 64))⟩ = .ok source ∧ moulin_helped.committee.read (slice old) = .ok (some c) ∧ moulin_helped.committee.read (slice new) = .ok (some c') ∧
      (∃ task s m, moulin_helped.sealed.KeyGen.start c (arr _ (seeds i)) (slice task) source = .ok (.Ok (s, m)) ∧ opens X pk i (seeds i) hedge {} 0 task 0 0 none old new = some ({}, {})) ∧
      (X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new] → ∃ task shared s m, shared.committee = c ∧ moulin_helped.sealed.Reshare.take shared c' (arr _ (seeds j)) (slice task) source = .ok (.Ok (s, m)) ∧
        opens X pk j (seeds j) hedge {} 0 task 0 0 (some key) old new = some ({}, {}))
/-- Control: with the same machine, seed, tables and bid, the code of a new party starts under one directory, and the caller refuses under another that differs at one honest place of the new committee. -/
def GuardIsCaller : Prop := ∀ (G : Setup) (X : Tables) (seeds : Party G → Dig) hedge S key ρ (named old new : Bytes) i period u, Suits G X.K → i ∉ G.corrupt →
  let pk j := (X.K.gen (seeds j)).1; let t := MoulinHelped.Task.reshare S key ρ; let x := .inr (.open 0 (moveTask X S key ρ named old new) period u (some key) old new)
  t.Ok → Takes pk X.K i t (old, new) → (∀ j, Lists pk new (G.committee j) → G.committee j = ρ) → X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new] → named.length = 64 → i ∈ G.members ρ →
  ∀ j ∈ G.members ρ \ G.corrupt, ∀ truth : Party G → Bytes, truth j ≠ pk j →
    (∃ y w n, step X pk i (seeds i) hedge {} x = some (y, w) ∧ y.word = .nonce n) ∧ step X truth i (seeds i) hedge {} x = some ({}, {})
/-- Control: the same at an old party, which makes a ciphertext for each new place under one directory, and which the caller silences under each directory that approves the new bytes for no committee. -/
def GuardIsCallerOld : Prop := ∀ (G : Setup) (X : Tables) (seeds : Party G → Dig) hedge S key ρ (named old new : Bytes) i period u, Suits G X.K → i ∉ G.corrupt →
  let pk j := (X.K.gen (seeds j)).1; let t := MoulinHelped.Task.reshare S key ρ; let x := .inr (.open 0 (moveTask X S key ρ named old new) period u none [] new)
  t.Ok → Takes pk X.K i t (old, new) → (∀ j, Lists pk new (G.committee j) → G.committee j = ρ) → X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new] → named.length = 64 → i ∈ S →
  ∀ truth : Party G → Bytes, (∀ j, ¬ Approved truth new (G.committee j)) → ∃ s, let d : Bench G := { shares := [(key, s)] }
    (∃ y w n, step X pk i (seeds i) hedge d x = some (y, w) ∧ y.word = .nonce n ∧ y.cts.length = #(G.members ρ)) ∧ step X truth i (seeds i) hedge d x = some ({}, d)
/-- Control: on approved bytes of the right form with different keys, of which one fails the test at full length, the code refuses each start of key generation. -/
def RefusedByCode : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (K : MoulinHelped.Kem) (seeds : Party G → Dig) (i : Party G) (y : Bytes), Suits G K ∧ i ∉ G.corrupt ∧ let pk j := (K.gen (seeds j)).1; let ρ := G.committee i
  Approved pk y ρ ∧ Formed (G.threshold ρ) #(G.members ρ) (G.f ρ) y ∧ (∃ j ∈ G.members ρ ∩ G.corrupt, (keyAt y j).length = 1568 ∧ ¬ K.key (keyAt y j)) ∧ ∀ r d hedge (task : Bytes) period u, task.length < 2 ^ 60 → part task 1 = [1] →
    ∃ w, opens (tablesOf K r d) pk i (seeds i) hedge {} 0 task period u none y [] = some ({}, w) ∧ w.procs 0 = none
/-- The world after the network has sent the bids l in order. -/
def ends (X : Tables) (l : List (Party G × Bid)) (seed hedge : Party G → Dig) : World X.K G :=
  l.foldl (fun w x => (World.move X (.step x.1 0 (.inr x.2)) w).2) ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩
/-- Each call has returned, the budget and the caps hold, and a resharing of the key to committee ρ has run. Each member of both committees keeps a share, written and read back, beside a record
with the public key, has taken steps 0 to 4 of the move (a step that drops would count), and no key generation has run at ρ. -/
def Handed {K : MoulinHelped.Kem} (w : World K G) (key : KeyInfo) (ρ no : ℕ) (rid : Dig) : Prop := let key' : KeyInfo := { key with runNo := no, committee := ρ }
  w.broke = false ∧ Budget w.log ∧ Capped w.log ∧ Stored w.log key ∧ Stored w.log key' ∧ Ran w.log (.reshare (G.members key.committee) key ρ) rid ∧
    (∀ i ∈ G.members key.committee, ∃ x ∈ (w.bench i).shares, x.1 = key) ∧ (∀ i ∈ G.members ρ, ∃ x ∈ (w.bench i).shares, x.1 = key') ∧ (∀ r, ¬ Ran w.log (.keygen ρ) r) ∧
    ∀ i ∈ G.members key.committee ∪ G.members ρ, ∀ k < 5, ∃ run x y l, .step i run x y l ∈ w.log.events ∧ y.mark = some (.reshare (G.members key.committee) key ρ, rid, k)
/-- The premises on the code hold, and fixed bids end so with a chance above 0 over the tables, the hedges and the seeds. -/
def Stores : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem) (l : List (Party G × Bid)) (key : KeyInfo) (ρ no : ℕ) (rid : Dig),
  Suits G K ∧ T.Codes G ∧ no = code rid ∧ ρ ≠ key.committee ∧ (G.members key.committee).Nonempty ∧ (G.members ρ).Nonempty ∧ ∀ r, 0 < upper fun d =>
    ((unif (Party G → Dig)).bind fun hedge => (unif (Party G → Dig)).map fun seed => Handed (ends (tablesOf K r d) l seed hedge) key ρ no rid) True
/-- At chosen tables, fixed bids make a key and move it to a committee with a corrupt member whose listed key no seed gives. Each call returns, the budget, the caps and the trust hold, and each honest member of both
committees of three takes steps 0 to 4 of the move (a step that drops would count) and keeps a share. -/
def StoresBeside : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (X : Tables) (l : List (Party G × Bid)) (key : KeyInfo) (ρ no : ℕ) (rid : Dig) (seed hedge : Party G → Dig) (y : Bytes) (j : Party G),
  Suits G X.K ∧ ρ ≠ key.committee ∧ j ∈ G.members ρ ∧ G.corrupt = {j} ∧ (∀ u, keyAt y j ≠ (X.K.gen u).1) ∧ (∀ x ∈ l, ∀ p t n s k old new, x.2 = .open p t n s k old new → new = y) ∧
  let w := ends X l seed hedge; let key' : KeyInfo := { key with runNo := no, committee := ρ }
  w.broke = false ∧ Budget w.log ∧ Capped w.log ∧ Stored w.log key ∧ Stored w.log key' ∧ Ran w.log (.reshare (G.members key.committee) key ρ) rid ∧
    (∀ i ∈ G.members key.committee, ∃ x ∈ (w.bench i).shares, x.1 = key) ∧ (∀ i ∈ (G.members ρ).erase j, ∃ x ∈ (w.bench i).shares, x.1 = key') ∧
    #(G.members key.committee) = 3 ∧ #(G.members ρ) = 3 ∧ no = code rid ∧ ∀ i ≠ j, ∀ k < 5, ∃ run x y l, .step i run x y l ∈ w.log.events ∧ y.mark = some (.reshare (G.members key.committee) key ρ, rid, k)
/-- At the end of a run as in `Stores` the goal on secrets is met by naming the share of an honest new party. -/
def Exposed : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (w : World K G) key ρ no rid, Handed w key ρ no rid → ∀ i ∈ G.members ρ, ¬ w.log.Corrupt i → 
  ∃ y, RealKem.exposed (wire K G) (.modQ i { key with runNo := no, committee := ρ } y) w.read = pure True
/-- A move from exactly T parties with no honest majority, one of them honest, is fit and its bytes are taken. Some tables give the two committees different hashes, and at all such tables the code of the honest party starts on some share. -/
def Bare : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (K : MoulinHelped.Kem) (S : Finset (Party G)) (seeds : Party G → Dig) (old new : Bytes) (i : Party G), Suits G K ∧ #S = G.threshold 0 ∧ S \ G.corrupt = {i} ∧
  #S < 2 * G.f 0 + 1 ∧ (∀ rho v, let t := MoulinHelped.Task.reshare S ⟨0, 0, 0, rho, v⟩ 1; t.Ok ∧ Takes (fun j => (K.gen (seeds j)).1) K i t (old, new)) ∧
  (∃ X : Tables, X.K = K ∧ X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new]) ∧
  ∀ (X : Tables) hedge rho v period u, X.K = K → X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new] → let key : KeyInfo := ⟨0, 0, 0, rho, v⟩; let pk j := (X.K.gen (seeds j)).1
    ∃ x y w n, step X pk i (seeds i) hedge { shares := [(key, x)] }
      (.inr (.open 0 (moveTask X S key 1 (List.replicate 64 0) old new) period u none [] new)) = some (y, w) ∧ y.word = .nonce n
/-- At chosen tables, each party takes steps 0 to 4 of a move (a step that drops would count), confirm passes at a new party, and the caller says the byte. -/
def Confirms : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (X : Tables) (l : List (Party G × Bid)) (key : KeyInfo) (ρ : ℕ) (rid : Dig) (seed hedge : Party G → Dig),
  Suits G X.K ∧ ρ ≠ key.committee ∧ let w := ends X l seed hedge
  w.broke = false ∧ Stored w.log key ∧ Budget w.log ∧ Capped w.log ∧ ∃ i ∈ G.members ρ, ∃ x said,
    .step i 0 x said [] ∈ w.log.events ∧ said.word = .octets [1] ∧ said.mark = some (.reshare (G.members key.committee) key ρ, rid, 8) ∧
    ∀ j, ∀ k < 5, ∃ run x z n, .step j run x z n ∈ w.log.events ∧ z.mark = some (.reshare (G.members key.committee) key ρ, rid, k)
/-- The premises hold for two committees with threshold 128 and 63 corrupt members each, 2^23 keys, 2^59 steps and 2^160 calls, with a KEM that never fails, whose spread is at most 2^-256 and whose keys differ. -/
def Roomy : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinHelped.Kem), Suits G K ∧ T.Codes G ∧ K.fail = 0 ∧ RealKem.spread K ≤ 1 / 2 ^ 256 ∧ Injective (fun x => (K.gen x).1) ∧
  (∀ ρ ≤ 1, #(G.members ρ) = 128 ∧ G.threshold ρ = 128 ∧ #(G.members ρ ∩ G.corrupt) = 63) ∧ G.maxKeys = 2 ^ 23 ∧
  Fits G (4 * (2 ^ 160 + 2 ^ 64 + 2 ^ 160) + 5 * (2 ^ 59 - 256)) (2 ^ 59 - 256 + G.n)
/-- Control: at all tables, a first call at an honest new party on a public part that the network makes up returns, and each later record misses the caps, so each goal. -/
def Voids : Prop := ∀ (G : Setup) (X : Tables) (seeds hedge : Party G → Dig) S key ρ (named old new : Bytes) i period u, Suits G X.K →
  let pk j := (X.K.gen (seeds j)).1; let t := MoulinHelped.Task.reshare (G := G) S key ρ
  t.Ok → Takes pk X.K i t (old, new) → (∀ j, Lists pk new (G.committee j) → G.committee j = ρ) → X.hashOf "cohort" [old] ≠ X.hashOf "cohort" [new] → named.length = 64 →
  i ∈ G.members ρ → i ∉ G.corrupt → let w := ends X [(i, .open 0 (moveTask X S key ρ named old new) period u (some key) old new)] seeds hedge
  w.broke = false ∧ ∀ (v : Log (layered (wire X.K G))) l, v.events = l ++ w.log.events → ¬ Capped v
end Refine.MoulinHelpedSealed.ChosenMoves
