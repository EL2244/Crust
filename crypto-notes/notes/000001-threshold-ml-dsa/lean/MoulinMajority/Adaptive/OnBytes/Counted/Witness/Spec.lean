import MoulinMajority.Adaptive.Counted.Witness.Spec
import MoulinMajority.Adaptive.OnBytes.Counted.Kem
import MoulinMajority.Adaptive.OnBytes.Witness.Spec
/-! # Witnesses and controls for the counted claims on bytes under corruption during the game

These claims serve MoulinMajority/Adaptive/OnBytes/Counted/Statement and Kem, and they use the terms of these files. They show that the premises can be met at
real sizes, that the codes keep values apart, that the written calls lose nothing of the game on bytes, and that the game can be won through them. The
last claims are controls on the count of steps, on Follows and on Solves. The file Row in this folder reads the controls at the proved numbers.

Limits.
- The sampler that meets the premises is an exact cut Gaussian with no program, the solver of linear inequalities is picked by choice, and the KEM is a
toy whose ciphertext holds its secret. So nothing is shown on short texts or on prices. The adversary at 128 hosts only lets hosts fall.
- The twin asks for all chunks of each stream, and its steps are not counted. That it may leave out the chunks that it does not read is by hand.
- Taken covers the replies that a party answers. A longer reply is refused and still ends the run, and the short reply that stands in for it is by hand. No
claim bounds the other moves of honest use.
- The win has three hosts, it is a chance above 0 with no rate, and the adversary reads no reply. No witness runs a batch, a signing session or a
resharing through the calls, or has a right side under 1.
- The short programs in the controls on the count simulate nothing. The controls count earlier moves, falls or logged queries, and none tests a pass over
links or sessions. No control tests the prices of the other queries in Solves, or shows that the bounds on the length of replies can fail.
- The controls on Follows cover the forgers and the solver of MLWE. None covers the signer, the forger against the stock signer or the solver of
SelfTargetMSIS. Of the reply to a fall they test the seed alone, and no coins, keys, points or shares.
- No witness gives a solver against ML-KEM an advantage above 0 through the calls. So no control shows that the last clause of Solves binds, or that the log
is used. -/
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Counted (Prices Caps)
open MoulinMajority.Adaptive.Counted (Instance Signed Family outputs)
open MoulinMajority.Adaptive.Counted.Witness (Inj trios least)
open MoulinMajority.Adaptive.OnBytes.Witness (twice twiceKit fallAll Γ St St.steps Reached Answers)
open scoped ENNReal MoulinMajority.Adaptive.Counted
variable {G : Setup} {α : Type}

/-! ## The premises -/
/-- The adversary that makes the calls xs, whatever the replies, and outputs o. -/
def script (o : α) : List (Call G) → Prog (Call G) Call.Reply α
  | [] => .ret o
  | x :: xs => .ask x fun _ => script o xs
/-- At 128 hosts with two places each, one sampler meets the premises up to 2^72 moves, at ε = 2^-1000. A solver of linear inequalities exists. An
adversary that lets hosts fall in turn is brief, and it is the adversary of MoulinMajority/Adaptive/OnBytes/Witness, where 63 falls are served. -/
def Met : Prop := Nonempty LowBits.Solver ∧ width twiceKit = 2 ∧ (∃ D, ∀ M ≤ 2 ^ 72, ∀ B ≤ 2 ^ 200, ∀ pre : Bytes, pre.length ≤ 257 →
    Given twiceKit ⟨M, B, 1 / 2 ^ 1000⟩ D pre ∧ Sized twice (moves twiceKit M)) ∧
  ∀ (l : List (Party twice)) (o : Win) (x : Caps), l.length ≤ x.M → 16 ≤ x.B → (code o).size ≤ x.B →
    let A : Adversary twice Win := fun _ => script o (l.map .fall)
    Brief x A ∧ onWire A = fun _ => (fun _ => o) <$> fallAll l
/-- 2^16 committees of 128 places at threshold 128, with a cap of 2^72 on starts. -/
def wide : Setup := ⟨2 ^ 23, 2 ^ 72, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, fun j => j.val / 128, fun j => j.val % 128 + 1, fun _ => 128, fun _ => .c32⟩
/-- 128 hosts, each with one place in each committee, all ordered pairs of hosts, and 2^73 ciphertexts for a pair. -/
def wideKit : Kit wide := ⟨MoulinMajority.ByteMove.Wit.plainKem, fun j => ⟨j.val % 128, (Nat.mod_lt _ (by decide)).trans (by decide)⟩, {p | p.1.val < 128 ∧ p.2.val < 128}, 2 ^ 73⟩
/-- At 128 hosts with 2^16 places each, the premises and the sizes of the bounds hold at 2^72 moves of 2^33 bits. The sizes fail at 3 · 2^71 moves. -/
def MetWide : Prop := width wideKit = 2 ^ 16 ∧ (∃ D, Given wideKit ⟨2 ^ 72, 2 ^ 33, 1 / 2 ^ 1000⟩ D []) ∧
  Sized wide (moves wideKit (2 ^ 72)) ∧ ¬ Sized wide (moves wideKit (3 * 2 ^ 71))

/-! ## Codes and sizes -/
/-- Each code is one to one: host keys, calls and replies, the values of the kit and of ML-KEM in the library, the values of the game on ML-KEM, and
those of MoulinMajority/Adaptive/Counted. The reply to a fall is a tree, which is its own code. -/
def Apart : Prop := (∀ G : Setup, (Inj (Party G → Bytes) ∧ Inj (Call G) ∧ ∀ z : Call G, Inj z.Reply) ∧
    Inj (Party G) ∧ Inj (List (Party G)) ∧ Inj (Party G × Party G)) ∧
  (Inj Dig ∧ Inj (Bytes × Bytes) ∧ Inj (Bytes × MoulinMajority.Coins) ∧ Inj MoulinMajority.Coins) ∧
  (Inj (Unit → Bytes) ∧ Inj (ManyKeys.Ask Unit) ∧ (∀ z, Inj (Kem.Asked z)) ∧ Inj Bool) ∧ Adaptive.Counted.Witness.Apart
/-- Host keys of at most 4,096 bytes take at most 32,771 bits for each party. Answers to queries, the key and the replies of the game on ML-KEM, and the
values of MoulinMajority/Adaptive/Counted fit the bounds of the count. -/
def Sizes : Prop := (∀ G : Setup, (∀ pk : Party G → Bytes, (∀ h, (pk h).length ≤ 4096) → (code pk).size ≤ 32771 * G.n + 1) ∧
    ∀ z : Call G, z.isOra → ∀ r : z.Reply, (code r).size ≤ 2 ^ 18) ∧
  (∀ i : Unit → Bytes, (i ()).length ≤ 4096 → (code i).size ≤ 2 ^ 16) ∧
  (∀ (ct : Bytes) (key : MoulinMajority.Coins), ct.length = 1568 → (code (some (ct, key))).size ≤ 2 ^ 14) ∧ (∀ r : Option MoulinMajority.Coins, (code r).size ≤ 2 ^ 14) ∧
  Adaptive.Counted.Witness.Sizes
/-- A party parses no reply of more than 2^29 bytes, in a run on a task that it takes and in a signing session on at most 256 attempts, of which at most
32 have a challenge and at most 32 are accepted. -/
def Parsed : Prop := ∀ (G : Setup) (l : Link G) u v, G.Fit → l.task.Ok → l.attempts ≤ 256 → l.live ≤ 32 → l.taken ≤ 32 → (l.cut u v).isSome →
  u.length + v.length ≤ 2 ^ 29
/-- In each state that the game reaches, a reply that a party answers fits a bound B of 2^33 bits. So this bound cuts no reply of a whole batch.
A longer reply is refused and still ends the run. -/
def Taken : Prop := ∀ (G : Setup) (k : Kit G) g pk s c u v y s', G.Fit → Reached k g pk s → Answers k g s (.reply c u v) (some y) s' → c < 2 ^ 256 →
  (code (Call.reply (G := G) c u v)).size ≤ 2 ^ 33

/-! ## Each adversary of the game has a twin -/
/-- The stream that the chunks u make. -/
def joined (u : Fin (2 ^ 14) → Chunk) : Stream := fun p => u ⟨p / 2048, by omega⟩ ⟨p % 2048, by omega⟩
/-- The chunks of a stream give the whole stream. -/
def Chunks : Prop := ∀ s : Stream, joined (fun i => chunk i s) = s
/-- The vector that a table holds. -/
def unvec (t : Val) : Vals := fun n => if n < 2 ^ 22 then Cost.decode (t.get (num n).path) else 0
/-- What the adversary reads from the reply to a fall. -/
def unexposed (v : Val) : Exposed G :=
  let y : (Dig × List (Bytes × Bytes × ℕ) × List Bytes × List Bytes) × List (Party G × List (ℕ × List Val) × List (KeyInfo × Val)) := Cost.decode v
  (⟨y.1.1, y.1.2.1, y.1.2.2.1, y.1.2.2.2⟩, y.2.map fun x =>
    (x.1, x.2.1.map fun a => (a.1, fun o => ((outputs.zip a.2).lookup o).elim 0 unvec), x.2.2.map fun a => (a.1, unvec a.2)))
/-- The first 2^22 values of x, and then 0. -/
def head (x : Vals) : Vals := fun n => if n < 2 ^ 22 then x n else 0
/-- The reply to a fall gives the secrets of the host in full, and the first 2^22 values of each share and of each point with a listed name. The list
holds each name whose attempt lies below 32. A control: two unequal values have one reply. In the proof they differ only past the first 2^22 values. -/
def Shows : Prop := (∀ (G : Setup) (y : Exposed G), unexposed (exposed y) = (y.1, y.2.map fun x =>
    (x.1, x.2.1.map fun a => (a.1, fun o => if o ∈ outputs then head (a.2 o) else 0), x.2.2.map fun a => (a.1, head a.2)))) ∧
  (∀ o : Output, (∀ τ, o ∈ [.nonce τ, .cross τ, .noise τ] → τ < 32) → o ∈ outputs) ∧ ∃ y y' : Exposed twice, y ≠ y' ∧ exposed y = exposed y'
/-- In each state that the game reaches, by moves of any length, the reply to a fall gives all that the fall shows. -/
def Whole : Prop := ∀ (G : Setup) (k : Kit G) g pk s h y s', G.Fit → Reached k g pk s → Answers k g s (.fall h) (some y) s' → unexposed (exposed y) = y
/-- The calls that stand for a move of the game: all chunks for a stream, the first chunk of G for each of the 21 rows of tie weights, and one
call for each other move. -/
def written : (x : ByteMove G) → Prog (Call G) Call.Reply x.Reply
  | .ora (.h y) => call (Call.h y) | .ora (.a rho) => call (Call.a rho) | .fn (.hash y) => call (Call.hash y)
  | .ora (.tie sid ω) => each 21 fun i => (fun (u : Chunk) n => u (n.castLE (by decide))) <$>
      call (Call.g (label "tie") (encode [List.ofFn sid, pack [(false, 12)] (ofP (nth ω)), le 2 i]) 0)
  | .fn (.g w y) => joined <$> each _ fun i => call (Call.g w y i) | .fn (.prf key w y) => joined <$> each _ fun i => call (Call.prf key w y i)
  | .committee ρ d => call (Call.committee ρ d) | .outside h ct y i j u v => call (Call.outside h ct y i j u v) | .start j d => call (Call.start j d)
  | .reply c u v => call (Call.reply c u v) | .abort c => call (Call.abort c) | .sign c d => call (Call.sign c d)
  | .hedge y n => call (Call.hedge y n) | .refused c o => call (Call.refused c o)
  | .fall h => (fun v : Val => (Cost.decode v : Option Val).map unexposed) <$> call (Call.fall h)
/-- The adversary that makes these calls for the moves of A. -/
def twin (A : ByteAdversary G α) : Adversary G α := fun pk => (A pk).via written
/-- The move x is written by a call of more than B bits. -/
def Long (B : ℕ) (x : ByteMove G) : Prop := ¬ Law.Calls (fun z => !z.isOra ∧ B < (code z).size) (written x) 0
/-- The twin wins with the same chance under each verdict. It keeps each bound on the number of moves and makes at most 2^14 times as many queries. It
is brief if no move and no output of the adversary is long. -/
def Twin : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (A : ByteAdversary G α),
  (G.Fit → ∀ last, (onBytes k last).chance (onWire (twin A)) = (onBytes k last).chance A) ∧
  ∀ n M, OnBytes.Counted A n M → (∀ i, Law.Calls Call.isOra (twin A i) (2 ^ 14 * n)) ∧ Sends Call.isOra (twin A) M ∧ ∀ [Data α] (x : Caps), M ≤ x.M →
    (∀ i, Law.Calls (Long x.B ·) (A i) 0 ∧ Law.Spends (fun _ => false) (A i) 0 fun a _ => (code a).size ≤ x.B) → Brief x (twin A)

/-! ## The game can be won through the calls -/
/-- An adversary that makes no query, and whose last move is a fall, meets all premises. It forges with a chance above 0 under both verdicts, also
where the verdict asks that the fall was served. In the proof three hosts make a key at a table where H is constant, one falls, nothing signs,
and the forgery is a guess. -/
def Wins : Prop := ∃ (G : Setup) (k : Kit G) (D : _) (xs : List (Call G)) (h : Party G) (no : ℕ) (m : Bytes) (σ : Sig),
  let A : Adversary G Win := fun _ => script (.forged no m σ) (xs ++ [.fall h])
  (∀ M ∈ Icc (2 ^ 7) (2 ^ 72), ∀ B ∈ Icc (2 ^ 30) (2 ^ 200), let x : Caps := ⟨M, B, 1 / 2 ^ 1000⟩
    Given k x D [] ∧ Sized G (moves k M) ∧ Brief x A) ∧ (∀ i, Law.Calls Call.isOra (A i) 0) ∧
  ∀ all, 0 < (onBytes k (stock all false)).chance (onWire A) ∧
    0 < (onBytes k fun o z => (· && decide (h ∈ z.fallen)) <$> stock all false o z).chance (onWire A)

/-! ## Controls on the count -/
section
variable {I' Q' : Type} (R' : Q' → Type) [Data I'] [Data Q'] [∀ z, Data (R' z)] (E : Library) (ρ : ℕ) (M : Reduction)
/-- From the state s, the reduction M answers the moves xs, and P holds of its state before each move and after the last, beside the number of
moves so far and the moves that are left. -/
def Along (P : ℕ → List (Call G) → Val → Prop) : ℕ → List (Call G) → Val → Prop
  | n, [], s => P n [] s
  | n, x :: xs, s => P n (x :: xs) s ∧ Cost.Ends R' E ρ (fun r _ => Along P (n + 1) xs r.1.snd) (run E M.host (pair (code x) s)) 0
/-- The same from the first state on the input i. -/
def From (i : I') (xs : List (Call G)) (P : ℕ → List (Call G) → Val → Prop) : Prop :=
  Cost.Ends R' E ρ (fun r _ => Along R' E ρ M P 0 xs r.1.snd) (run E M.first (code i)) 0
/-- The answer to the query z takes a step for each move before it. -/
def Scans (i : I') (xs : List (Call G)) (z : Call G) : Prop :=
  From R' E ρ M i xs fun n _ s => Cost.Ends R' E ρ (fun r _ => n ≤ r.2) (run E M.ans (pair (code z) s)) 0
/-- The answer to each call of the list takes a step for each call before it. -/
def Walks (i : I') (xs : List (Call G)) : Prop :=
  From R' E ρ M i xs fun n l s => ∀ x ∈ l.head?, Cost.Ends R' E ρ (fun r _ => n ≤ r.2) (run E M.host (pair (code x) s)) 0
end
/-- A program that passes over all earlier moves at a query fails each table of numbers whose price for this query lies under the number of moves.
A short program scans, and its own steps stay within a constant for each move beside the bits of the moves. -/
def ScanFails : Prop := ∀ (G : Setup) (k : Kit G) (x : Caps) (xs : List (Call G)) (o : Win) (z : Call G), G.n < 2 ^ 256 → xs.length ≤ x.M →
  (∀ u ∈ xs, ¬ u.isOra ∧ (code u).size ≤ x.B) → (code o).size ≤ x.B → z.isOra → let A : Adversary G Win := fun _ => script o xs
  Brief x A ∧ (∀ y η E c M (i : Instance) (Q' : Type) (R' : Q' → Type) (α' : Type) [Data Q'] [∀ z, Data (R' z)] [Data α'] ρ, (∀ z, ∃ r : R' z, (code r).size ≤ ρ) →
    Scans R' E ρ M i xs z → MoulinMajority.Counted.Forgery.steps y c z.kind (code z).size < xs.length → ¬ Timed k x y η E c A M Instance R' α' ρ) ∧
  ∃ M : Reduction, M.size ≤ 2 ^ 9 ∧ ∀ E b, 3 * G.n < b → (∀ i : Instance, Scans Hash E (2 ^ 14) M i xs z) ∧
    M.Costs Instance Prop Hash E Call.isOra (2 ^ 14) b A (2 ^ 20) (2 ^ 21 + 2 ^ 10 * G.n + (x.M + 1) * (x.B + 2 ^ 5)) fun _ => True
/-- m committees of three hosts with one place each. -/
def triosKit (m : ℕ) : Kit (trios m) := ⟨MoulinMajority.ByteMove.Wit.plainKem, id, univ, 1⟩
/-- One host of each committee falls. -/
def sweeping (m : ℕ) : List (Call (trios m)) := (List.finRange m).map fun ρ => .fall (least ρ)
/-- With very many hosts, a program that passes over all earlier falls at each fall does not fit the count. The adversary meets the premises of
Costed up to 2^200 committees and those of Bounds up to 2^72, and the game serves all its falls. A reduction that walks pays m (m - 1) / 2 steps,
so it fails each table of numbers that allows fewer. A short program walks, within about 2^12 m² steps. -/
def WalkFails : Prop := ∃ D, ∀ m ≤ 2 ^ 200, ∀ B ∈ Icc (2 ^ 16) (2 ^ 200), let x : Caps := ⟨m, B, 1 / 2 ^ 1000⟩; let k := triosKit m
  let A : Adversary (trios m) Win := fun _ => script (.shareModQ 0 0) (sweeping m)
  (Given k x D [] ∧ (m ≤ 2 ^ 72 → Sized (trios m) (moves k m)) ∧ Brief x A ∧ ∀ g pk s, (pk, s) ∈ (fixed g (Hop.raise ((Γ k).first ()))).support →
    Leaves (fun r => #(St.steps r.2).fallen = m) ((onWire A pk).serve (Γ k).host s)) ∧
  (∀ y η E c M (i : Instance) (Q' : Type) (R' : Q' → Type) (α' : Type) [Data Q'] [∀ z, Data (R' z)] [Data α'] ρ, (∀ z, ∃ r : R' z, (code r).size ≤ ρ) →
    Walks R' E ρ M i (sweeping m) → spent k x y η c < m * (m - 1) / 2 → ¬ Timed k x y η E c A M Instance R' α' ρ) ∧
  ∃ M : Reduction, M.size ≤ 2 ^ 9 ∧ ∀ E b, 9 * m < b → (∀ i : Instance, Walks Hash E (2 ^ 14) M i (sweeping m)) ∧
    M.Costs Instance Prop Hash E Call.isOra (2 ^ 14) b A (2 ^ 20) (2 ^ 21 + 2 ^ 12 * (m + 1) ^ 2) fun _ => True
/-- A solver against ML-KEM that passes over its log at each of n logged queries pays n (n - 1) / 2 steps, so it fails each bound T under this
number. The adversary is brief, with no move. A short program walks in this way. -/
def LogFails : Prop := ∀ (G : Setup) (k : Kit G) (x : Caps) (o : Win), ∀ n < 2 ^ 256, (code o).size ≤ x.B →
  let xs : List (Call G) := .replicate n (.prf [] (label "pair") [] 0); let A : Adversary G Win := fun _ => script o xs
  (Brief x A ∧ Kem.Logs A n (2 ^ 8)) ∧ (∀ y E c T M p (i : Unit → Bytes), (i ()).length ≤ 4096 → Walks Kem.Asked E (2 ^ 14) M i xs →
    T < n * (n - 1) / 2 → ¬ Kem.Solves k x y E c A T M p) ∧ ∃ M : Reduction, M.size ≤ 2 ^ 9 ∧ ∀ E (i : Unit → Bytes), Walks Kem.Asked E (2 ^ 14) M i xs

/-! ## Controls on Follows and Solves -/
/-- The solver M of MLWE makes no call of H around the adversary A on the instance i. -/
def Idle (E : Library) (A : Adversary G Win) (M : Reduction) (i : Instance) : Prop := Law.Calls (fun _ => true) (runs E A M Instance Hash Prop i) 0
/-- A family fails Follows if one of its solvers of MLWE makes no call of H, as long as ε times the steps that the numbers allow lies under 1. Around an
adversary that outputs at once, one short program makes no call. -/
def IdleFails : Prop :=
  (∀ (G : Setup) (k : Kit G) x y η E c (F : Family) (A : Adversary G Win) pre S, ∀ κ < G.maxKeys, ∀ i, Idle E A (F.mlwe κ) i →
    (x.ε : ℝ≥0∞) * spent k x y η (c 3) < 1 → ¬ Follows k x y η E c F A pre S) ∧
  ∃ M : Reduction, M.size ≤ 2 ^ 4 ∧ ∀ (G : Setup) E o i, Idle (G := G) E (fun _ => .ret o) M i
/-- Host h falls. The adversary calls H at u if the seed that it reads gives the key of h, and else at u'. -/
def checker (k : Kit G) (h : Party G) (u u' : Bytes) : Adversary G Win := fun pk => .ask (.fall h) fun v =>
  .ask (.h (if ∃ y ∈ (Cost.decode v : Option Val), (k.K.gen (unexposed (G := G) y).1.seed).1 = pk h then u else u')) fun _ => .ret (.shareModQ 0 0)
/-- The chance that p calls H at u, where H answers 0. -/
def asks {β : Type} (u : Bytes) (p : Prog Bytes Hash β) : ℝ≥0∞ :=
  (lawWith (fun z s => .pure (0, s || decide (z = u))) p false).toOuterMeasure {r | r.2 = true}
/-- Follows sees the host keys and the seed in the reply to a fall. Around this adversary, which is brief, each forger of a family that meets Follows calls H
at u, but for a chance of ε times its own steps. One short program passes the call of H on and refuses the fall, so it calls H at u' and never at u. -/
def Relays : Prop := let forging (G : Setup) (k : Kit G) E h u u' M i := runs E (checker k h u u') M Instance Hash (Bytes × Sig) i
  (∀ (G : Setup) (k : Kit G) h u u' (x : Caps), k.places h = {h} → G.Bears {h} → (G.n < 2 ^ 256 → 1 ≤ x.M → 2 ^ 12 ≤ x.B → Brief x (checker k h u u')) ∧
    ∀ y η E c F pre S, Follows k x y η E c F (checker k h u u') pre S → ∀ κ < G.maxKeys, ∀ all i,
      1 ≤ asks u (forging G k E h u u' (F.forger all κ) i) + x.ε * spent k x y η (c 0)) ∧
  ∃ M : Reduction, M.size ≤ 2 ^ 5 ∧ ∀ G k E h u u' i, u ≠ u' → asks u' (forging G k E h u u' M i) = 1 ∧ asks u (forging G k E h u u' M i) = 0
/-- The program that a reduction makes of an adversary is the same at all prices. So Follows and Bounds hold with the term for the sampler read at any
prices, once they hold at these. -/
def Unpriced : Prop := ∀ (G : Setup) (k : Kit G) D S y η y' η', let E := library k D S y η; let E' := library k D S y' η'
  @runs G E = @runs G E' ∧ @Kem.runs G E = @Kem.runs G E' ∧ ∀ x c F (A : Adversary G Win) pre,
    Follows k x y' η' E' c F A pre S ∧ Bounds k x y' η' E' c F A → Follows k x y' η' E c F A pre S ∧ Bounds k x y' η' E c F A
/-- Once ε times the steps that the numbers allow reaches 1 for all four lists of numbers, each family meets Follows at these prices. By Unpriced the
claims lose this clause only where this holds at prices 0. -/
def AllFollow : Prop := ∀ (G : Setup) (k : Kit G) x y η E c (F : Family) (A : Adversary G Win) pre S,
  (∀ j < 4, 1 ≤ (x.ε : ℝ≥0∞) * spent k x y η (c j)) → Follows k x y η E c F A pre S
/-- Around some adversary that meets the premises, a program that asks for no challenge is no solver against ML-KEM, and one short program asks for
none. In the proof one of three hosts falls, and another starts a key generation. -/
def KemIdleFails : Prop := ∃ (G : Setup) (k : Kit G) (D : _) (A : Adversary G Win), ∃ p ∈ k.pairs,
  (∀ M ∈ Icc (2 ^ 8) (2 ^ 72), ∀ B ∈ Icc (2 ^ 20) (2 ^ 200), let x : Caps := ⟨M, B, 1 / 2 ^ 1000⟩; Given k x D [] ∧ Brief x A) ∧ Kem.Logs A 0 0 ∧
  let Silent (E M) := ∀ i, Law.Calls (· matches .enc _) (Kem.runs E A M i) 0
  (∀ x y E c T M, Silent E M → ¬ Kem.Solves k x y E c A T M p) ∧ ∃ M : Reduction, M.size ≤ 2 ^ 4 ∧ ∀ E, Silent E M
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
