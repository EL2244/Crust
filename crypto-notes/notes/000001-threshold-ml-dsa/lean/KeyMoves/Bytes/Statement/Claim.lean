import KeyMoves.Bytes.Statement.Worlds

/-! # Moves of a key on bytes: the games, the solvers and the claim

`realChance` runs code on the KEM and the signatures of the suite. `idealChance` runs it on uniform secrets and strict signatures. The bound of `RealizesWith` has
one side, and the environment with the negated result gives the other side. Below, `S = 2 n² cap` is the number of slots and `Q = calls + held`.

| Term | Pays for |
|-|-|
| one advantage of `opener` and two failures for each slot | the KEM between honest places |
| one advantage of `forger` for each place | forged signatures |
| `n²` times `twice` | equal public keys |
| `4 (made + S) (Q + S) γ` | repeated and guessed ciphertexts |
| `16 Q² / 2^bits` and `4 Q / 2^256` | collisions and guesses of strings, and guesses of secrets of the KEM |
| `q₁ 128² e₁ + q₂ e₂ + q₃ e₃` | the checks on rings, as in the table game |

**The cap.** Each invitation, request, answer and salt moves the count of a place, also a request that nobody has signed. Past `cap` the place refuses each new
encapsulation and the game goes on, where the game of proofs/key-moves-by-rows.md ends. So `cap` must pass all these acts at one place. At `cap = 2^20` two committees of 25 have `2^32.3`
slots, and a new committee of 25 on each day of a century gives `2^60.6`, far more than the `n_pl r_ct` of that file. The adversary moves `made` too. For coins
of 32 bytes the term on ciphertexts is at least `16 n⁴ cap² / 2^256`. This is `2^-84`
at `n = 2^10` and `cap = 2^64`, and 1 at `n² cap = 2^126`.

**One size.** No value of `bits` is the protocol of that file. At 256 bits the term on strings is `2^-124` at `Q = 2^64`, `2^-52` at `2^100` and 1 at `2^126`, and one call of
the hash by the adversary adds 5 or more to `Q`. At 512 bits it is `2^-252` at `Q = 2^128`, for a variant with keys, tags and pads of 64 bytes.

**The suite.** `Suite.Spread` is no standard game. It is a premise on fixed functions under each number as a key, malformed keys too, and it forces `γ ≥ 2^-256` for
coins of 32 bytes. `enc`, `dec` and `verify` are total on all numbers, so a real scheme needs an extension to malformed input. One fixed secret serves for `dec`, but one fixed
ciphertext under a malformed key forces `γ = 1`. No `γ` for ML-KEM-1024 is given. Signing never gives up. The oracles are independent of the hashes inside the suite. No suite for ML-KEM-1024 or ML-DSA-87 is built.

**The solvers.** Each runs the environment and all honest code once, with the sets `C`. Running time is not counted. As written, `opener` makes the encapsulations
of all slots first and scans all slots at each call of the KEM, and `forger` draws the coins of all slots. Messages hold functions, which `Wire` tests at all
numbers, `rising` walks up to the largest number in a set, and the event of `lostCode` ranges over all settings, lists and sets. A solver decides these for finite
tables only. `Counted` is a premise on the environment and honest code together, and on the simulator. `Statement.Solvers` bounds the queries of the solvers by `calls`,
which counts each call of a hash too, so it gives no count near `2^64` under one key.

**No loss.** `NotLostWith` says that `f + 1` sound places hold some point under one name and key number. It does not say that the points are true. The chain and
`publish` are trusted acts with no bytes, and two blocks, of which the first names voters of another setting, void the premise at any time.

**No join.** No theorem joins the ideal world on bytes with the theorems on the signer or on the engine. -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open GyreHelped.Links (eachOf Nil)
open GyreHelped.Links.Kem (Ask Client opener)
variable {T : Sorts} (F : Frame T)

/-- The random oracles: values, strings and coins. -/
abbrev Table := Pos (On T) ⊕ Ora T ⊕ Place × Com (On T) × ℕ × ℕ
abbrev Table.Val : @Table T → Type := Two (fun _ => KeyMoves.Val (On T)) (Two (fun _ => Fin (2 ^ F.bits)) fun _ => F.suite.Coins)
def Table.law : (z : @Table T) → PMF (Table.Val F z) | .inl _ | .inr (.inl _) | .inr (.inr _) => unif _
def Frame.Slot.host {F : Frame T} (x : F.Slot) : Fin F.n := x.2.2.2
def spread (x : Fin F.n → ℕ) (p : Place) : ℕ := if h : p < F.n then x ⟨p, h⟩ else 0
variable {F} {Q : Type} {R : Q → Type}
/-- The answers to honest code. `kem` and `sign` reach the KEM and the signers, and `opens` gives coins. The state holds what honest places have signed, and the
valid signatures under their keys on other digests. With `strict` these do not count. -/
def serve (P : Public) (strict : Bool) (opens : F.Slot → Option F.suite.Coins) (kem : (a : Ask F.suite.capsule (Fin F.n) F.Slot) → Prog Q R a.Reply)
    (sign : List (Place × ℕ × ℕ) → Place → ℕ → Prog Q R ℕ) : (c : Call F) → List (Place × ℕ) × List (Place × ℕ × ℕ) →
    Prog (Q ⊕ @Table T) (Two R (Table.Val F)) (c.Ans × List (Place × ℕ) × List (Place × ℕ × ℕ)) :=
  let ask := call (R := Two R (Table.Val F)); let out {α : Type} (x : Prog Q R α) := x.via fun z => ask (.inl z)
  fun
  | .val z, s => (·, s) <$> ask (.inr (.inl z)) | .str o, s => (·, s) <$> ask (.inr (.inr (.inl o)))
  | .coins p K j n, s => (·, s) <$> ask (.inr (.inr (.inr (p, K, j, n))))
  | .kem a, s => (·, s) <$> out (kem a) | .opens x, s => pure (opens x, s)
  | .sign p d, s => (·, (p, d) :: s.1, s.2) <$> out (sign s.2 p d)
  | .check vk d σ, s => let ok := F.suite.verify vk (F.suite.message d) σ
    let forged := ((List.range F.n).filter fun p => ok ∧ P.vk p = vk ∧ (p, d) ∉ s.1).map (·, d, σ)
    pure (ok && (!strict || forged.isEmpty), s.1, s.2 ++ forged)
/-- The whole game but for the KEM. -/
def client (code : Public → Prog (Call F) Call.Ans Prop) (strict : Bool) (opens : F.Slot → Option F.suite.Coins) : Client F.suite.capsule (Fin F.n) F.Slot :=
  fun ek => do
    let links ← sample (eachOf fun _ : Fin F.n => F.suite.linkgen); let P : Public := ⟨spread F ek, spread F fun p => (links p).1⟩
    aside (Table.law F) (Prod.fst <$> (code P).serve (serve P strict opens call fun _ p d =>
      if h : p < F.n then sample (F.suite.sign (links ⟨p, h⟩).2 (F.suite.message d)) else pure 0) ([], []))
/-- The KEM on these keys and coins. -/
def trueKem (keys : Fin F.n → ℕ × F.suite.DK) (coins : F.Slot → F.suite.Coins) : (a : Ask F.suite.capsule (Fin F.n) F.Slot) → Prog Q R a.Reply
  | .link x => pure (F.suite.enc (keys x.host).1 (coins x))
  | .open p c => pure (F.suite.dec (keys p).2 c)
variable (code : Public → Prog (Call F) Call.Ans Prop)
/-- **The real KEM and real signatures.** -/
def realChance : ℝ := Env.closed.Pr do
  let keys ← sample (eachOf fun _ : Fin F.n => F.suite.keygen); let coins ← sample (unif (F.Slot → F.suite.Coins))
  (client code false (some <| coins ·) fun p => (keys p).1).via (trueKem keys coins)
/-- **Uniform secrets and strict signatures.** -/
def idealChance : ℝ := GyreHelped.Links.Kem.chance Frame.Slot.host true (client code true fun _ => none)
/-- The forger against the link key of place `p`. It runs the real world once, and gives the first valid signature under this key on a digest that `p` has not signed so far.
From then on it asks the signer nothing. -/
def forger (p : Fin F.n) : F.suite.scheme.Forger (Common.Bytes × ℕ) := fun vk => do
  let keys ← sample (eachOf fun _ : Fin F.n => F.suite.keygen); let coins ← sample (unif (F.Slot → F.suite.Coins))
  let links ← sample (eachOf fun _ : Fin F.n => F.suite.linkgen)
  let P : Public := ⟨spread F fun q => (keys q).1, spread F (update (fun q => (links q).1) p vk)⟩
  let (_, s) ← aside (Table.law F) ((code P).serve (serve P false (some <| coins ·) (trueKem keys coins) fun found q d =>
    if ∃ y ∈ found, y.1 = p.val then pure 0 else if q = p.val then (·.getD 0) <$> call (R := Two Nil fun _ => Option ℕ) (.inr (F.suite.message d))
    else if h : q < F.n then sample (F.suite.sign (links ⟨q, h⟩).2 (F.suite.message d)) else pure 0) ([], []))
  pure (((s.2.find? (·.1 = p.val)).map fun y => (F.suite.message y.2.1, y.2.2)).getD ([], 0))

/-- The sets of the proof, for the lines of `C` under these public keys. -/
structure PicksOk (F : Frame T) (P : Public) (C : Picks (On T)) : Prop where
  plus : ∀ K, Admissible P F K → bad P F K ⊆ C.plus K ∧ C.plus K ⊆ K.all ∧ #(C.plus K) = K.f
  own : ∀ K L, Admissible P F K → (F.design.forest K .own L).Fits F.design L K .own → C.own K L ∈ (F.design.forest K .own L).family ∧ bad P F K ∩ L ⊆ C.own K L
/-- On each path the weights of the calls sum to at most `n`. -/
def Weighs {α : Type} (w : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, n => ∀ b, Weighs w (k b) n
  | .ask x k, n => w x ≤ n ∧ ∀ r, Weighs w (k r) (n - w x)
def Call.isOracle : Call F → Bool | .val _ | .str _ | .coins .. | .kem _ => true | _ => false
/-- The chance that two key pairs have one public key. -/
def twice {X : Type} (p : PMF (ℕ × X)) : ℝ := ((do pure ((← p).1 = (← p).1) : PMF Prop) True).toReal
/-- Under each public key a ciphertext takes each value with a chance of at most `γ`. -/
def Suite.Spread (S : Suite) (γ : ℝ) : Prop := ∀ ek c, share S.Coins (fun x => (S.enc ek x).1 = c) ≤ γ
def Move.marks (o : Act (On T) → Bool) : @Move T → Bool | .act x _ => o x | _ => false
def Move.weighs : @Move T → Bool | .act x _ => x.weighs | .weights _ => true | _ => false
def Call.encaps : Call F → Bool | .coins .. | .kem (.link _) => true | _ => false
/-- The terms for the step from bytes to tables: one of IND-CCA security and two failures for each slot, one of EUF-CMA security for each honest place, equal
public keys, collisions and guesses of ciphertexts and of strings, and guesses of secrets of the KEM. `calls` counts the calls of oracles and of the KEM by the
adversary and by honest code, `made` the calls for encapsulations among them, and `held` the strings in all moves. -/
def terms (γ : ℝ) (calls made held : ℕ) : ℝ :=
  ∑ x, F.suite.capsule.kem.cca Env.closed (opener Frame.Slot.host (client code true fun _ => none) x) + 2 * Fintype.card F.Slot * F.suite.capsule.failure +
    ∑ p, F.suite.scheme.euf Env.closed (forger code p) + F.n ^ 2 * (twice F.suite.keygen + twice F.suite.linkgen) + 
    4 * (made + Fintype.card F.Slot) * (calls + held + Fintype.card F.Slot) * γ +
    16 * (calls + held : ℝ) ^ 2 / 2 ^ F.bits + 4 * (calls + held) / 2 ^ 256
def Counted (calls made : ℕ) : Prop := ∀ P, (code P).Calls Call.isOracle calls ∧ (code P).Calls Call.encaps made
/-- **Lemmas 1 (b), 2 (b) and 4 on bytes.** -/
def RealizesWith (weight : ∀ {T : Sorts}, @Move T → ℕ) : Prop := ∀ (T : Sorts) (F : Frame T) (C : Public → Picks (On T)) (A : @Network T Prop) (e₁ e₂ e₃ γ : ℝ)
  (calls made held q₁ q₂ q₃ : ℕ), Countable T.Prof → F.suite.Spread γ → (∀ π, (F.rings π).Ok e₁ e₂ e₃) → (∀ P, PicksOk F P (C P)) →
  Counted (realCode (F := F) C A) calls made → Counted (idealCode (F := F) C A) calls made →
  (∀ P, Weighs weight (A P) held ∧ (A P).Calls (Move.marks Act.opensCoin) q₁ ∧ (A P).Calls Move.weighs q₂ ∧ (A P).Calls (Move.marks Act.tests) q₃) →
  realChance (realCode (F := F) C A) ≤ idealChance (idealCode (F := F) C A) + terms (realCode (F := F) C A) γ calls made held +
    (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃)
/-- **Theorem 6 on bytes, without truth.** Some point under one name and key number stays at `f + 1` sound places. -/
def NotLostWith (weight : ∀ {T : Sorts}, @Move T → ℕ) : Prop := ∀ (T : Sorts) (F : Frame T) (C : Public → Picks (On T)) (A : @Network T Unit) (γ : ℝ)
  (calls made held : ℕ), Countable T.Prof → F.suite.Spread γ → Counted (lostCode (F := F) C A) calls made → (∀ P, Weighs weight (A P) held) →
  realChance (lostCode (F := F) C A) ≤ terms (lostCode (F := F) C A) γ calls made held
/-- Sets as the proof picks them exist for all public keys. -/
def PicksOnBytes : Prop := ∀ (T : Sorts) (F : Frame T) (P : Public), ∃ C, PicksOk F P C

end KeyMoves.Bytes
