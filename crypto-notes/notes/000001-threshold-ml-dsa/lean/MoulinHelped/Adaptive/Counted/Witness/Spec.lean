import Cost.Statement.Terms
import MoulinHelped.Adaptive.Counted.Front
import MoulinHelped.Adaptive.Counted.Statement
import MoulinHelped.Adaptive.Witness.Rounds
import MoulinHelped.Counted.Witness.Forgery
/-! # Witnesses and controls for the counted claims under corruption during the game

These claims show that the premises of Adaptive/Counted/Statement can be met at real sizes, that the codes keep values apart, which
replies tidy moves can write, and that the game behind the front can be played and won. The last claims are controls on the count of steps
and on Follows.

In the proofs the sampler that meets the premises is an exact Gaussian that is cut, with no program, and the solver is picked by choice. So
nothing is shown on short texts or on prices. No claim names an honest coordinator. That tidy moves write its replies is shown on the runs
below alone, and rows of the audit that are not empty are matched on 40 · 2^17 bits alone. The win is a chance above 0 and states no rate. In
the proof's run the matrix and the key are 0 and H is constant, nothing signs, the forgery is a guess, and the adversary reads no reply. The
thief reads replies, and its win is shown past the bound on falls alone. The proof's run that signs in four rounds is that of
Adaptive/Witness/Rounds, with its limits. It is a path at chosen oracle answers and draws, so it bounds no chance, and no adversary forms its
moves from coded replies.

No witness runs a packed batch, six rounds of signing or a resharing through the front, or has a right side under 1. Witness/Outside has a
control on Laid, which tests its clause on draws alone. No control shows that Kept can fail. A form with no table meets it, and only Wired
ties the form to the tables that queries read. No control covers a program whose falls pass over all transcripts of rounds of four. It would
need a run with very many ready batches beside very many committees, and the runs here have one batch at most. -/
noncomputable section
open MoulinMajority
set_option exponentiation.threshold 1100
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost Cost.Val Cost.Circuit
open Cost.Data (code)
open MoulinHelped.Counted (Prices Caps)
open MoulinHelped.Adaptive.Witness (large loose Holds HoldsBut Path Session coordinatorTerm opened)
open MoulinHelped.Correct (Tables Accepted Refused offset Picked)
open Front (Short)
variable {G : Setup}

/-! ## The premises -/
/-- m committees of 128 parties with T = 64 and f = 63, with the cap R on runs and the largest other caps of the claims. -/
def many (m R : ℕ) : Setup :=
  ⟨128 * m, R, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, fun j => j.val / 128, fun j => j.val % 128 + 1, fun _ => 64, fun _ => .c32, fun _ => 63⟩
/-- One sampler meets the premises at one committee of 128 parties, and at up to 2^200 such committees, with up to 2^90 moves and
ε = 2^-1000. A solver exists. -/
def Met : Prop := Nonempty LowBits.Solver ∧ ∃ D, ∀ M ≤ 2 ^ 90, ∀ B ≤ 2 ^ 200, ∀ pre : Bytes, pre.length ≤ 257 →
  let met (G : Setup) := Given G D ⟨M, B, 1 / 2 ^ 1000⟩ pre ∧ Sized G M
  met large ∧ ∀ m ≤ 2 ^ 200, ∀ R ≤ 2 ^ 200, met (many m R)
abbrev Quantum (G : Setup) := Quantum.Attacker Unit (Call G) Call.Reply Win
/-- A quantum adversary whose one layer needs a query slot meets the premises. In the proof it makes no move and ignores the answer. -/
def Slot : Prop := ∀ (G : Setup) (o : Win) (x : Caps), (code o).size ≤ x.B → ∃ Q : Quantum G,
  Q.Caps Call.isOra 1 1 1 0 ∧ ¬ Q.Caps Call.isOra 1 0 1 0 ∧ Brief x Q.shadow ∧ ¬ Law.Calls Call.isOra (Q.shadow ()) 0

/-! ## Codes and shapes -/
abbrev Inj (α : Type) [Data α] : Prop := Injective (code : α → Val)
/-- Each code is one to one: calls, answers of oracles and outputs, the values below the reductions, and those of the library. The reply to
a move is a tree, which is its own code. The step from the game's reply to this tree is not one to one (Adaptive/Counted/Front). -/
def Apart : Prop := ∀ G : Setup, (Inj (Call G) ∧ (∀ z : Call G, Inj z.Reply) ∧ Inj Win ∧ Inj Unit) ∧
  (Inj Instance ∧ Inj Bytes ∧ Inj Out ∧ Inj (Bytes ⊕ Bytes) ∧ (∀ z, Inj (Signed z)) ∧ Inj (Bytes × Sig) ∧ Inj Prop ∧ Inj World.Target) ∧
  (Inj Mat ∧ Inj ℤ ∧ Inj (Fin 135 × ℤ)) ∧ (Inj (Party G) ∧ Inj (ℕ × ℕ × Unit)) ∧ (Inj ℕ ∧ Inj (ℕ × Moulin.Proof.Class × List (Party G))) ∧
  Inj (List LowBits.Row) ∧ Inj (Vec 6 Fq)
/-- Inputs and replies from below fit the bounds of the count. An output fits 2^18 bits, beside the bits of its message. -/
def Sizes : Prop := (∀ i : Instance, (code i).size ≤ 2 ^ 20) ∧ (∀ o : Out, (code o).size = 2050) ∧
  (∀ L a s m, Leaves (fun σ => (code σ).size ≤ 2 ^ 16) (Stock.sign World.rom.hash 55 L a s m)) ∧ ∀ no < 2 ^ 256,
    (∀ m σ, σ.ct.length = 48 → (code (Win.forged no m σ)).size ≤ (code m).size + 2 ^ 18) ∧ (∀ s, InRange s → (code (Win.key no s)).size ≤ 2 ^ 18) ∧
    (∀ v, (code (Win.shareModP no v)).size ≤ 2 ^ 18) ∧ ∀ v, (code (Win.shareModQ no v)).size ≤ 2 ^ 18
/-- Each query lies in each register of its kind that holds its string. A string of n bytes is a number of 8 n + 1 bits. -/
def Sites : Prop := ∀ (G : Setup) u, let lies (z : Call G) := (site z.kind u).Holds (code z)
  (∀ y : Bytes, 8 * y.length + 1 ≤ u → lies (.h y)) ∧ (∀ r, 257 ≤ u → lies (.a r)) ∧ ∀ sid ω i, lies (.tie sid ω i)
/-- The shapes by which permutations are counted hold each reply of an oracle. -/
def Answers : Prop := ∃ shape : ℕ → Shape, (∀ j d, perms j d = squeezed (if j = 1 then 1 else 0) (shape j) d) ∧
  ∀ (G : Setup) (z : Call G), z.isOra → ∀ r : z.Reply, (shape z.kind).Holds (code r)
/-- The count gives shapes of wires to the library's draws and to the answers of the hash H that the programs call. These shapes hold the
values, so the shape that the layout of a circuit gives holds each result. -/
def Lends : Prop := ∀ (G : Setup) D S y, let E := library G D S y; let L := MoulinHelped.Counted.Forgery.lends true
  L.Fits Hash E (2 ^ 14) ∧ ∀ a g c t v, ∀ z ∈ lay L a g c t, t.Holds v →
    Cost.Ends Hash E (2 ^ 14) (fun _ _ => True) (run E c v) 0 → Cost.Ends Hash E (2 ^ 14) (fun r _ => z.out.Holds r.1) (run E c v) 0
/-- These shapes exist for matrices, strings of bits and answers of H. They are those of the static count. -/
def Gives : Prop := MoulinHelped.Counted.Forgery.Witness.Gives

/-! ## What tidy moves can write -/
/-- Vectors for the parties of S alone. -/
def Among (S : Finset (Party G)) (v : Party G → Vals) : Prop := ∀ j, Short (v j) ∧ (j ∉ S → v j = 0)
/-- A tidy move writes a broadcast part if its vectors are short, its entries and nonces concern one set of at most 256 parties, its nonces lie
under 2^256 or 2^512, its audited candidates under 64 and its at most 32 attempts under 32, and its message and aux are strings of bytes of at
most B bits. Of the rows of the audit it writes the first 2^17 bits of the first 40, and all rows if they are empty. It writes each private
part whose vectors are short and whose vectors, named streams and spoiled parties concern such a set, whatever the values of these streams.
It writes each short vector as the named pad in a round of four. -/
def Writes : Prop := ∀ (G : Setup) (S : Finset (Party G)), #S ≤ 256 →
  (∀ B (r : Broadcast G) (aux : Bytes), Short r.sum → Short r.word → Among S r.list →
    (∀ j, (j ∉ S → r.nonces j = .inr 0) ∧ (r.nonces j).elim (· < 2 ^ 256) (· < 2 ^ 512)) → r.audited ⊆ range 64 →
    (r.request.1.length ≤ 32 ∧ ∀ τ ∈ r.request.1, τ < 32) → (code r.request.2).size ≤ B → r.aux = aux.map (·.val) → (code aux).size ≤ B →
    ∃ c : Cast G, c.Tidy B ∧ c.read = { r with rows := c.read.rows } ∧ (∀ g < 40, ∀ n < 2 ^ 17, c.read.rows g n = r.rows g n) ∧
      ((∀ g n, r.rows g n = false) → c.read = r)) ∧
  (∀ p : Private G, (∀ j ∉ S, p.named j = none) → (∀ b, Among S (p.received b)) → p.spoiled ⊆ S → ∃ o : Direct G, o.Tidy ∧ o.read = p) ∧
  ∀ v, Short v → ∃ l : List Twin, l.length ≤ 2 ^ 22 ∧ vector l = v
/-- The audit reads no other bits of the rows. That no other step reads the rows is read from the steps by hand. -/
def AuditReads : Prop := ∀ (G : Setup) (t : Task G) (P : Plan) i o (r : Broadcast G) rows, t.Ok →
  (∀ g < 40, ∀ n < 2 ^ 17, rows g n = r.rows g n) → P.audit t i o { r with rows := rows } = P.audit t i o r
/-- Each task that a party takes is narrow, if the numbers of its key lie under 2^256. -/
def Tasks : Prop := ∀ G D x pre, Given G D x pre → ∀ t : Task G, t.Ok → (match t with
  | .keygen _ => True | .batch _ key _ | .reshare _ key _ => key.runNo < 2 ^ 256 ∧ key.keyNo < 2 ^ 256) → Narrow t

/-! ## The game behind the front can be won -/
/-- The adversary that makes the calls xs, whatever the replies, and outputs o. -/
def script (o : Win) : List (Call G) → Prog (Call G) Call.Reply Win
  | [] => .ret o
  | x :: xs => .ask x fun _ => script o xs
/-- The states in which the game ends. -/
def EndsIn (A : Adversary G Win) (P : Stand G → Prop) : Prop := Leaves (fun r => P r.2) (((front G Win).run A ()).serve Stand.answer .init)
/-- The adversary is brief from 2^13 moves and 2^16 bits on, ends with 63 falls, and wins with a chance above 0. -/
def Winner (A : Adversary large Win) : Prop :=
  (∀ x : Caps, 2 ^ 13 ≤ x.M → 2 ^ 16 ≤ x.B → Brief x A) ∧ EndsIn A (fun z => #z.fallen = 63) ∧ ∀ all, 0 < win A all
/-- At 128 parties, with T = 64, f = 63 and a cap of 2^64 runs, an adversary makes tidy moves, then lets 63 parties fall, and forges. A win needs
a stored key, so it was made before the falls. A quantum adversary with at most one query in superposition, whose answer the proof ignores,
is also brief, ends with 63 falls and wins. No order of its moves is claimed. The proof's run has no round of four and no helper. -/
def Wins : Prop := (∃ (xs : List (Call large)) (l : List (Party large)) (m : Bytes) (σ : Sig), (∀ x ∈ xs, ¬ x.isOra ∧ ∀ j, x ≠ .fall j) ∧
    Winner fun _ => script (.forged 0 m σ) (xs ++ l.map .fall)) ∧
  ∃ Q : Quantum large, Q.Caps Call.isOra 1 1 1 0 ∧ Winner Q.shadow
/-- The thief lets the parties of l fall, reads their shares of the key from the replies, interpolates at 0 and names the result at the place no. -/
def thief (l : List (Party G)) (no : ℕ) (key : KeyInfo) : Adversary G Win := fun _ => do
  let shown ← l.mapM fun j => (call (Call.fall j) : Prog (Call G) Call.Reply Val)
  let share (j : Party G) : Vals := fun n => ((l.zip shown).lookup j).elim 0 fun v =>
    ((Cost.decode v.snd.snd.snd.snd.fst : List (KeyInfo × Val)).lookup key).elim 0 fun t => Cost.decode (t.get (num n).path)
  pure (.key no (both fun i => (through G.point l.toFinset share 0 i).1.valMinAbs))
/-- No party has fallen, all members hold shares of the key, l lists f + 1 of them, another member has the place no, and the caps hold at l. -/
def Ripe (g : Tables) (z : Stand G) (key : KeyInfo) (s : Pair) (l : List (Party G)) (no : ℕ) : Prop :=
  z.falls = [] ∧ (∃ c, Holds g z key s c) ∧ l.Nodup ∧ l.length = G.f key.committee + 1 ∧ l.toFinset ⊆ G.members key.committee ∧
  (∃ y ∈ z.s.stored[no]?, y.1 ∉ l ∧ y.2.1 = key) ∧ Stand.Capped { z with falls := l }
/-- The replies carry what an attack needs. The thief is brief. From each ripe state it finds the key for sure and wins when f + 1 falls
pass, and the game itself refuses its last fall. In one setup, tidy moves reach a ripe state, at chosen draws, for each key that passes the
test of key generation. The thief starts there with an empty list of begun runs, so no single adversary is shown from the start. Nothing says
that the thief loses within the bound. The proof has three parties, and its polynomials may be constant, where one fall would do. -/
def ThiefReads : Prop :=
  (∀ (G : Setup) (l : List (Party G)) no key (x : Caps), l.length ≤ x.M → 2 ^ 18 ≤ x.B → no < 2 ^ 256 → Brief x (thief l no key)) ∧
  (∀ (G : Setup) g (z : Stand G) key s l no, G.Fit → Ripe g z key s l no → let p := (front G Win).run (thief l no key) ()
    (∃ y, p.serve loose z = pure (.key no s, y) ∧ y.falls = l ∧ ∀ onMu, fixed g (stock true onMu (.key no s) y) = .pure true) ∧
    ∃ o y, p.serve Stand.answer z = pure (o, y) ∧ y.falls = l.dropLast) ∧
  ∃ G : Setup, G.Fit ∧ ∀ g s, InRange s → bits Class.c32.row s = (true, true) →
    ∃ (xs : List (Call G)) (z : Stand G) (key : _) (l : _) (no : _), (∀ x ∈ xs, x.Tidy 2) ∧ Path g .init (xs.map Call.act) z ∧ Ripe g z key s l no
/-- Among three parties with f = 1, tidy moves make shares of a key other than 0 and a batch with two signers and one helper. No session is open.
Under any streams π, tidy moves then run a session of four rounds on true sums, and any party j falls between any two messages, as in
SignsAcrossRound. The last sum with the public part of the nonce and the offset is the response of a valid signature σ, and Verify refuses it
without this sum. The challenge c and the offset are those that the protocol picks from the image of the whole nonce, and the response is
y + c s1 plus the public part and the offset, where y is the value at 0 of the parties' points of the nonce. The output names the share of a
party that never fell, and the caps hold. It does not win, and it wins with the record of sessions emptied. The reply to the fall of a signer
holds its streams for each round that a signer has reached, among them a round that closes at the fall, and each message that it padded. -/
def SignsInFour : Prop := ∃ (G : Setup) (g : Tables) (xs : List (Call G)) (z₀ : Stand G) (S : Finset (Party G)) (key : KeyInfo) (s : Pair) (K : Size)
  (τ : ℕ) (msg : Bytes) (D : Transcript G) (o : Party G → OutputShares) (x : ℕ → Moulin.Fp) (p : Pick) (σ : Sig),
  let t : Task G := .batch S key K; let T := t.signers; let pk := key.pk (g (Box.Ora.a key.rho)); let tidy (l : List (Call G)) := ∀ y ∈ l, y.Tidy (2 ^ 16)
  let nonce := through G.point S (o · (.nonce τ)) 0; let y : Vec 5 Fq := fun i => (nonce i).2
  let pub (i : ℕ) := Adaptive.Witness.told z₀.w D (2816 * candidateOf t (D.reply 3) τ + i) + (flat (rounded t x 0) i : ℤ)
  let rest : Vec 5 Fq := fun i => pub i + offset p.k i
  (G.Fit ∧ G.n = 3 ∧ S = univ ∧ #T = 2 ∧ t.f = 1) ∧ tidy xs ∧ Path g .init (xs.map Call.act) z₀ ∧ z₀.falls = [] ∧ z₀.s.sessions = [] ∧
  (∃ c, HoldsBut g z₀ ∅ key s c) ∧ s.1 ≠ 0 ∧ D.task = t ∧ t.holders = S ∧ (∀ i ∈ S, ∃ a ∈ z₀.w.peerRun D i, ∃ κ ∈ a.result, κ.revealed τ = some x) ∧
  Picked g t.row pk msg (enc' 14 (imageOf pk.A fun i => (nonce i).2 + pub i)) p ∧ σ.ct = p.ct ∧ σ.z = y + scale p.c (modq s.1) + rest ∧
  Accepted g pk msg σ ∧ Refused g pk msg σ.ct rest ∧
  ∀ j ∈ S, ∀ n < 4, ∀ B ⊆ T, ∀ π, ∃ (b : Session G) (z₁ z : Stand G) (f : _) (m : _) (ys zs : List (Call G)),
    b.batch = D ∧ b.τ = τ ∧ b.msg = msg ∧ b.Across true g z₀ o j n B π z₁ z f m ∧ tidy ys ∧ tidy zs ∧ Path g z₀ (ys.map Call.act) z₁ ∧
    Path g (z₁.without j) (zs.map Call.act) z ∧ σ.z = opened (∑ i ∈ T, m 3 i + coordinatorTerm t o (f 3)) + rest ∧
    (∃ no, (∃ e ∈ z.s.stored[no]?, e.2.1 = key) ∧ z.Counts (.forged no msg σ) ∧ let verdict (y : Stand G) := fixed g (stock false false (.forged no msg σ) y)
      verdict z = .pure false ∧ verdict { z with s.sessions := [] } = .pure true) ∧
    let v := (Call.fall j).shown (Front.begun z₁) (some (z₁.history j))
    j ∈ T → ∀ k, (k < n ∨ k = n ∧ B.Nonempty → Front.HasPads v j (b.round k) (π k)) ∧
      (k < n ∨ k = n ∧ j ∈ B → ∃ u, Front.HasFormed v (b.round k) u ∧ m k j = (f k).shown u)

/-! ## A control on the count -/
/-- m committees of three parties, with T = 3 and f = 1. -/
def trios (m : ℕ) : Setup := ⟨3 * m, m, 2 ^ 23, 2 ^ 64, 2 ^ 64, 2 ^ 64, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
/-- The second party of a committee. -/
def second {m : ℕ} (ρ : Fin m) : Party (trios m) := ⟨3 * ρ + 1, by have := ρ.2; show _ < 3 * m; omega⟩
/-- The second party of each committee starts a key generation, and then these parties fall. -/
def sweeping (m : ℕ) : List (Call (trios m)) :=
  (List.finRange m).map (fun ρ => .start (second ρ) (.keygen ρ) []) ++ (List.finRange m).map fun ρ => .fall (second ρ)
def sweep (m : ℕ) : Adversary (trios m) Win := fun _ => script (.shareModQ 0 0) (sweeping m)
section
variable {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ z, Data (R' z)] (E : Library) (ρ : ℕ) (M : Reduction)
/-- From the state s, after k starts, the reduction M answers a list of starts and falls. Each fall takes a step for each start before it. -/
def Visits : ℕ → List (Call G) → Val → Prop
  | _, [], _ => True
  | k, x :: xs, s => Cost.Ends R' E ρ (fun r _ => match x with
      | .fall _ => k ≤ r.2 ∧ Visits k xs r.1.snd | _ => Visits (k + 1) xs r.1.snd) (run E M.host (pair (code x) s)) 0
/-- On the instance i and the moves of sweep, each fall takes a step for each start before it. Nothing is asked on other moves or states. -/
def Walks (m : ℕ) (i : Instance) : Prop := Cost.Ends R' E ρ (fun r _ => Visits R' E ρ M 0 (sweeping m) r.1.snd) (run E M.first (code i)) 0
end
/-- A program that visits all runs at each fall does not fit a count under m². The adversary sweep meets the premises up to 2^89 committees,
from strings of 2^16 bits on. The game takes all its moves, so each of its starts begins a run, and the caps hold at the end, since no run
is at a least holder. A reduction that walks pays m² steps on it, so it fails each table of numbers that allows fewer. A short program
walks, and its own steps stay within 2^20 + 2^12 (m + 1)². With one committee the control says nothing, since at most 63 parties fall. At
the proved numbers it says nothing up to 2^58 committees (computed), and WalkRow starts at 2^62. -/
def WalkFails : Prop := ∃ D, ∀ m ≤ 2 ^ 89, ∀ B ∈ Set.Icc (2 ^ 16) (2 ^ 200), let x : Caps := ⟨2 * m, B, 1 / 2 ^ 1000⟩
  (Given (trios m) D x [] ∧ Sized (trios m) x.M ∧ Brief x (sweep m) ∧ EndsIn (sweep m) fun z => z.w.runs.length = m ∧ #z.fallen = m ∧ z.Capped) ∧
  (∀ y E c M i (Q' : Type) (R' : Q' → Type) (α' : Type) [Data Q'] [∀ z, Data (R' z)] [Data α'] ρ ok, (∀ z, ∃ r : R' z, (code r).size ≤ ρ) →
    Walks R' E ρ M m i → spent x y c (trios m) < m ^ 2 → ¬ Takes x y E c (sweep m) M Instance R' α' ρ ok) ∧
  ∃ M, M.size ≤ 2 ^ 7 ∧ ∀ E, (∀ i, Walks Hash E (2 ^ 14) M m i) ∧
    M.Costs Instance Prop Hash E Call.isOra (2 ^ 14) 1 (sweep m) (2 ^ 20) (2 ^ 20 + 2 ^ 12 * (m + 1) ^ 2) fun _ => True

/-! ## Controls on Follows -/
/-- The solver M of MLWE makes no call of H around the adversary A on the instance i. -/
def Idle (E : Library) (A : Adversary G Win) (M : Reduction) (i : Instance) : Prop := Law.Calls (fun _ => true) (runs E A M Instance Hash Prop i) 0
/-- A family fails Follows if one of its solvers of MLWE makes no call of H, as long as ε times the steps that the numbers allow it (spent) lies
under 1. Around an adversary that makes no move, one short program makes no call. -/
def IdleFails : Prop :=
  (∀ (G : Setup) x y E c (F : Family) (A : Adversary G Win) pre S, ∀ κ < G.maxKeys, ∀ i, Idle E A (F.mlwe κ) i →
    (x.ε : ENNReal) * spent x y (c 3) G < 1 → ¬ Follows x y E c F A pre S) ∧
  ∃ M : Reduction, M.size ≤ 2 ^ 4 ∧ ∀ (G : Setup) E o i, Idle (G := G) E (fun _ => .ret o) M i
/-- Before any run begins, this adversary peeks at run 0. It calls H at u if the reply is that of the game, and else at u'. -/
def peeker (r : Cast G) (u u' : Bytes) : Adversary G Win := fun _ => .ask (.peek 0 r) fun v =>
  .ask (.h (if v = stepped .other then u else u')) fun _ => .ret (.shareModQ 0 0)
/-- The chance that p calls H at u, where H answers 0. -/
def asks {β : Type} (u : Bytes) (p : Prog Bytes Hash β) : ENNReal :=
  (lawWith (fun z s => .pure (0, s || decide (z = u))) p false).toOuterMeasure {r | r.2 = true}
/-- Follows sees the reply to a move. The adversary peeker is brief, and the game shows it no step. Around it, each forger of a family that meets
Follows calls H at u, but for a chance of ε times the steps that the numbers allow it. One short program passes the call of H on and gives a
false reply, so it calls H at u' and never at u. The game's reply is a constant here, and no control has one that depends on its state. -/
def Relays : Prop := let forging (G : Setup) E (r : Cast G) u u' M i := runs E (peeker r u u') M Instance Hash (Bytes × Sig) i
  (∀ (G : Setup) (r : Cast G) u u' (x : Caps), (1 ≤ x.M → 2 ^ 12 ≤ x.B → r.Tidy x.B → Brief x (peeker r u u')) ∧
    Stand.init.answer (Call.peek 0 r).act = pure (.other, .init) ∧ ∀ y E c F pre S, Follows x y E c F (peeker r u u') pre S → ∀ κ < G.maxKeys, ∀ all i,
      1 ≤ asks u (forging G E r u u' (F.forger all κ) i) + x.ε * spent x y (c 0) G) ∧
  ∃ M : Reduction, M.size ≤ 2 ^ 5 ∧ ∀ G E r u u' i, u ≠ u' → asks u' (forging G E r u u' M i) = 1 ∧ asks u (forging G E r u u' M i) = 0
/-- Once ε times the allowed steps reaches 1 for all four lists of numbers, each family meets Follows. -/
def AllFollow : Prop := ∀ (G : Setup) x y E c (F : Family) (A : Adversary G Win) pre S,
  (∀ j < 4, 1 ≤ (x.ε : ENNReal) * spent x y (c j) G) → Follows x y E c F A pre S
end MoulinHelped.Adaptive.Counted.Witness
