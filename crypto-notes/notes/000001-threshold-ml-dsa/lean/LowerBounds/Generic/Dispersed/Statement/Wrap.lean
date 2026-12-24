import LowerBounds.Generic.Dispersed.Statement.Keys
import Common.Tools.GaussReject
/-! # The dispersed signer: tokens and the wrap

The circuit outputs the signature under a stream, with the data that lead from the tokens of approvers to the key of the
stream. This file holds that output, the game of an adversary that sees it in the clear for each request, and the
reductions of games G4 and G5 and of Lemmas 3 and 4 of proofs/generic-dispersed.md, which bound its chance to win (claim `Opens`). -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact

/-- A string of 32 bytes. A byte is an element of a field `F` with 256 elements. Under the usual numbering of the bytes the
sum is the exclusive or, and the claims hold for each numbering that gives the zero the number 0. -/
abbrev Key (F : Type) := Fin 32 → F
/-- The three uses of `K'`: the coins `rnd`, the named wrap key, and the token key of a party. -/
inductive Use (F : Type) (N : ℕ) | rnd (mu : Bytes) | wrap (mu : Bytes) | key (eta : Key F) (i : Fin N)

/-- The values of the wrap: `N` approvers, the threshold `T`, the form, the number of each byte, the signer's coins and
output as bytes, the format of messages, and the pseudorandom functions, one for each use. -/
structure Wrap (S : Signer) (F : Type) where
  (N T : ℕ) (named : Bool)
  byte : F ≃ Fin 256
  coins : Key F ≃ S.Coins
  encode : Option S.Γ.Sig → Fin 3309 → F
  formed : Bytes → Prop
  master : Key F → Use F N → Key F
  token : Key F → Bytes × Finset (Fin N) → Key F
  stream : Key F → Bytes × Fin 25 → Fin 136 → F

namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F)

/-- The sizes: `T ≤ N ≤ 255`, and the byte 0 is the zero of the field. -/
def Sized : Prop := ω.T ≤ ω.N ∧ ω.N ≤ 255 ∧ ω.byte 0 = 0
/-- The number of strings of 32 bytes after the wrapped signature: `N - T` corrections, or `y_S`. -/
def extra : ℕ := if ω.named then 1 else ω.N - ω.T
/-- The output of the circuit, and its length `L'` in bits. -/
abbrev Output := (Fin 3309 → F) × (Fin ω.extra → Key F)
def bits : ℕ := 26472 + 256 * ω.extra
/-- Test A2. A request names a set of `T` or more parties in the named form. In the form for any `T` it names none, and the
empty set stands in that place. -/
def Names (A : Finset (Fin ω.N)) : Prop := if ω.named then ω.T ≤ #A else A = ∅

/-- The point of party `i`, counted from 0, is the byte `i + 1`. -/
def point (i : ℕ) : F := ω.byte.symm (Fin.ofNat 256 (i + 1))
/-- `Φ(x)`, byte by byte, for the polynomial through the tokens of the first `T` parties. -/
def phi (tk : Fin ω.N → Key F) (x : F) : Key F := fun b =>
  (Lagrange.interpolate {i : Fin ω.N | i.val < ω.T} (fun i => ω.point i) fun i => tk i b).eval x
/-- The wrap key, from `w = PRF(K', (1, μ))` in the named form and from the tokens in the other. -/
def wrapKey (w : Key F) (tk : Fin ω.N → Key F) : Key F := if ω.named then w else ω.phi tk 0
/-- The data that lead from tokens to the wrap key: `y_S`, or the corrections. -/
def helper (w : Key F) (tk : Fin ω.N → Key F) (A : Finset (Fin ω.N)) (e : Fin ω.extra) : Key F :=
  if ω.named then w + ∑ i ∈ A, tk i else ∑ i : Fin ω.N with i.val = ω.T + e.val, (ω.phi tk (ω.point i) + tk i)
/-- The first 3,309 bytes of 25 blocks of 136 bytes. -/
def pad (block : Fin 25 → Fin 136 → F) (u : Fin 3309) : F := block ⟨u / 136, by omega⟩ ⟨u % 136, by omega⟩
/-- `sig_μ`, where `none` says that a loop passed its bound. -/
def sigAt (x : S.Γ.SK × Key F) (mu : Bytes) : Option S.Γ.Sig := S.signMu x.1 (ω.coins (ω.master x.2 (.rnd mu))) mu
/-- The circuit, on the signing key and `K'`. -/
def circuit (x : S.Γ.SK × Key F) (eta : Key F) (mu : Bytes) (A : Finset (Fin ω.N)) : ω.Output :=
  let w := ω.master x.2 (.wrap mu)
  let tk := fun i => ω.token (ω.master x.2 (.key eta i)) (mu, A)
  (ω.encode (ω.sigAt x mu) + pad fun t => ω.stream (ω.wrapKey w tk) (mu, t), ω.helper w tk A)

/-! ## Tokens, and what counts as signed -/

/-- A request for a token: party, message and set. In the games, to ask an honest party for a token is to have it approve. -/
abbrev Ask := Fin ω.N × Bytes × Finset (Fin ω.N)
/-- Test T1, at an honest party. -/
def Gives (C : Finset (Fin ω.N)) (x : ω.Ask) : Prop :=
  x.1 ∉ C ∧ ω.formed x.2.1 ∧ ω.Names x.2.2 ∧ (ω.named → x.1 ∈ x.2.2)
/-- Some set of `T` or more parties has all its tokens among the known ones. -/
def Covers (known : Fin ω.N → Finset (Fin ω.N) → Prop) : Prop :=
  ∃ A : Finset (Fin ω.N), ω.T ≤ #A ∧ ∀ i ∈ A, known i (if ω.named then A else ∅)
/-- A message counts as signed once each honest party of some set of `T` or more has given its token on it, and on this
set in the named form (TS-UF-4). In the form for any `T` this says that `T - |C|` honest parties have (TS-UF-1). -/
def Signed (C : Finset (Fin ω.N)) (given : List ω.Ask) (msg : Bytes) : Prop :=
  ω.Covers fun i A => i ∈ C ∨ (i, msg, A) ∈ given
/-- The adversary wins with a pair that the verifier accepts and that is not given, where `sg` is `sig_μ`. -/
def wins (pk : S.Γ.PK) (C : Finset (Fin ω.N)) (given : List ω.Ask) (out : Bytes × S.Γ.Sig) (sg : Option S.Γ.Sig) : Game Prop :=
  (· ∧ ¬ (ω.Signed C given out.1 ∧ sg = some out.2)) <$> (only S ω.formed).verify pk out.1 out.2
/-- An honest approver's reply, under the token keys `ks`, with the list of tokens given. -/
def approve (pk : S.Γ.PK) (C : Finset (Fin ω.N)) (ks : Fin ω.N → Key F) (x : ω.Ask) (given : List ω.Ask) :
    Option (Key F) × List ω.Ask :=
  if ω.Gives C x then (some (ω.token (ks x.1) (S.rep pk x.2.1, x.2.2)), x :: given) else (none, given)

/-! ## The game on outputs in the clear -/

/-- A call for the circuit's output on a message and a set, or for a token. -/
abbrev Call := (Bytes × Finset (Fin ω.N)) ⊕ ω.Ask
abbrev Reply : ω.Call → Type := Two (fun _ => Option ω.Output) fun _ => Option (Key F)
/-- An opener names its corrupt parties first. It sees the public key, `η₀` and the token keys of its parties. -/
structure Opener where
  corrupt : Finset (Fin ω.N)
  run : S.Γ.PK × Key F × (Fin ω.N → Option (Key F)) → Prog ω.Call ω.Reply (Bytes × S.Γ.Sig)
/-- What the corrupt parties hold of a list of secrets. -/
def held {α : Type} (C : Finset (Fin ω.N)) (s : Fin ω.N → α) (i : Fin ω.N) : Option α := if i ∈ C then some (s i) else none
/-- The run on given keys. An output needs no approval, and tests A1 and A2 alone. -/
def opened (A : ω.Opener) (k : S.Γ.PK × S.Γ.SK) (key eta : Key F) : Game Prop := do
  let ks := fun i => ω.master key (.key eta i)
  let (out, given) ← (A.run (k.1, eta, ω.held A.corrupt ks)).serve (Q' := Empty) (fun
    | .inl (msg, B), given =>
      pure (if ω.formed msg ∧ ω.Names B then some (ω.circuit (k.2, key) eta (S.rep k.1 msg) B) else none, given)
    | .inr x, given => pure (ω.approve k.1 A.corrupt ks x given)) []
  ω.wins k.1 A.corrupt given out (ω.sigAt (k.2, key) (S.rep k.1 out.1))
/-- The game, as it stands after G3. -/
def game (A : ω.Opener) : Game Prop := do
  let k ← S.Γ.keygen
  ω.opened A k (← sample (unif (Key F))) (← sample (unif (Key F)))
/-- The value `μ` of a call for an output that is answered. -/
def valueOf (pk : S.Γ.PK) : ω.Call → Option Bytes
  | .inl (msg, B) => if ω.formed msg ∧ ω.Names B then some (S.rep pk msg) else none
  | .inr _ => none
/-- The opener gets outputs on at most `Qm` values of `μ`. -/
def Values (A : ω.Opener) (Qm : ℕ) : Prop := ∀ v, Spans (ω.valueOf v.1) Qm (A.run v) ∅

/-! ## The run that all reductions share -/

/-- A value that an ideal game draws at its first use: `w`, a token, or a string of the data at the hidden value. -/
inductive Cell | wrap (mu : Bytes) | token (i : Fin ω.N) (x : Bytes × Finset (Fin ω.N)) | helper (A : Finset (Fin ω.N)) (e : Fin ω.extra)
/-- What the run asks of the layer below: a signature, a block of the hidden stream, or a cell. -/
inductive Low | sign (msg : Bytes) | block (x : Bytes × Fin 25) | cell (c : ω.Cell)
abbrev Low.Ans {ω : Wrap S F} : ω.Low → Type | sign _ => Option S.Γ.Sig | block _ => Fin 136 → F | cell _ => Key F
/-- What is kept for a value `μ`: its number, its first message, the signature and the wrapped signature. -/
structure Entry (S : Signer) (F : Type) where (number : ℕ) (msg : Bytes) (sig : Option S.Γ.Sig) (wrapped : Fin 3309 → F)
/-- The count of numbered values, their entries, the messages of the run and the tokens given. -/
structure Book where (count : ℕ) (kept : Bytes → Option (Entry S F)) (seen : List Bytes) (given : List ω.Ask)

/-- The replies. The values of `μ` are numbered from 0 as outputs are asked, and each is signed once. At the number `hide`
the data are cells of their own, no token is read for them, and the stream comes from below. Only `toStream` hides a
number, so in all other reductions these calls never occur, and their branches give 0. -/
def replies (hide : Option ℕ) (pk : S.Γ.PK) (C : Finset (Fin ω.N)) : (x : ω.Call) → ω.Book → Prog ω.Low Low.Ans (ω.Reply x × ω.Book)
  | .inl (msg, B), bk => if ω.formed msg ∧ ω.Names B then do
      let mu := S.rep pk msg
      let hidden := hide = some ((bk.kept mu).elim bk.count (·.number))
      let (wk, y) ← if hidden then (0, ·) <$> each ω.extra fun e => call (R := Low.Ans) (.cell (.helper B e)) else do
        let w ← call (R := Low.Ans) (.cell (.wrap mu))
        let tk ← each ω.N fun i => call (R := Low.Ans) (.cell (.token i (mu, B)))
        pure (ω.wrapKey w tk, ω.helper w tk B)
      match bk.kept mu with
      | some e => pure (some (e.wrapped, y), { bk with seen := msg :: bk.seen })
      | none => do
        let sg ← call (R := Low.Ans) (.sign msg)
        let block ← each 25 fun t => if hidden then call (R := Low.Ans) (.block (mu, t)) else pure (ω.stream wk (mu, t))
        let x := ω.encode sg + pad block
        pure (some (x, y), ⟨bk.count + 1, update bk.kept mu (some ⟨bk.count, msg, sg, x⟩), msg :: bk.seen, bk.given⟩)
    else pure (none, bk)
  | .inr x, bk => if ω.Gives C x then do
      let t ← call (R := Low.Ans) (.cell (.token x.1 (S.rep pk x.2.1, x.2.2)))
      pure (some t, { bk with seen := x.2.1 :: bk.seen, given := x :: bk.given })
    else pure (none, bk)
/-- The run of the opener, with its final pair and the book. -/
def played (hide : Option ℕ) (A : ω.Opener) (pk : S.Γ.PK) (eta : Key F) (ks : Fin ω.N → Key F) :
    Prog ω.Low Low.Ans ((Bytes × S.Γ.Sig) × ω.Book) :=
  (A.run (pk, eta, ω.held A.corrupt ks)).serve (ω.replies hide pk A.corrupt) ⟨0, fun _ => none, [], []⟩
/-- The run with its verdict. It signs the last `μ` if this has no entry. -/
def judged (A : ω.Opener) (pk : S.Γ.PK) (eta : Key F) (ks : Fin ω.N → Key F) : Prog ω.Low Low.Ans Prop := do
  let (out, bk) ← ω.played none A pk eta ks
  let sg ← (bk.kept (S.rep pk out.1)).elim (call (R := Low.Ans) (.sign out.1)) fun e => pure e.sig
  (ω.wins pk A.corrupt bk.given out sg).via (·.elim)

/-! ## The reductions -/

/-- G4: each use of `K'` is a call of the challenge. -/
def toMaster (A : ω.Opener) : Prog (Use F ω.N) (fun _ => Key F) Prop := do
  let k ← S.Γ.keygen.via (·.elim)
  let eta ← sample (unif (Key F))
  let ks ← each ω.N fun i => call (.key eta i)
  (ω.judged A k.1 eta ks).via fun
    | .sign msg => (fun c => S.signMu k.2 (ω.coins c) (S.rep k.1 msg)) <$> call (.rnd (S.rep k.1 msg))
    | .cell (.wrap mu) => call (.wrap mu)
    | .cell (.token i x) => pure (ω.token (ks i) x)
    | .cell (.helper ..) | .block _ => pure 0
/-- The game after G4, with each token as a call: the coins are fresh and `w` is drawn at its first use. G5 runs it under
`toOne`. -/
def withTokens (A : ω.Opener) (ks : Fin ω.N → Key F) : Prog (Fin ω.N × Bytes × Finset (Fin ω.N)) (fun _ => Key F) Prop := do
  let k ← S.Γ.keygen.via (·.elim)
  let eta ← sample (unif (Key F))
  aside (fun _ : Bytes => unif (Key F)) ((ω.judged A k.1 eta ks).via fun
    | .sign msg => (S.Γ.sign k.2 msg).via (·.elim)
    | .cell (.wrap mu) => call (R := Two (fun _ => Key F) fun _ => Key F) (.inr mu)
    | .cell (.token i x) => call (R := Two (fun _ => Key F) fun _ => Key F) (.inl (i, x))
    | .cell (.helper ..) | .block _ => pure 0)
/-- The run in G5, on a given signer and a given source of blocks. Cells are drawn at their first use, but for the tokens
of corrupt parties. -/
def ideal {Q : Type} {R : Q → Type} (sign : Bytes → Prog Q R (Option S.Γ.Sig)) (block : Bytes × Fin 25 → Prog Q R (Fin 136 → F))
    (hide : Option ℕ) (A : ω.Opener) (pk : S.Γ.PK) : Prog Q R ((Bytes × S.Γ.Sig) × ω.Book) := do
  let eta ← sample (unif (Key F))
  let ks ← sample (unif (Fin ω.N → Key F))
  aside (fun _ : ω.Cell => unif (Key F)) ((ω.played hide A pk eta ks).via fun
    | .sign msg => (sign msg).via fun y => call (R := Two R fun _ => Key F) (.inl y)
    | .block x => (block x).via fun y => call (R := Two R fun _ => Key F) (.inl y)
    | .cell (.token i x) => if i ∈ A.corrupt then pure (ω.token (ks i) x) else call (R := Two R fun _ => Key F) (.inr (.token i x))
    | .cell c => call (R := Two R fun _ => Key F) (.inr c))
/-- The final pair has the message of an entry with this number. -/
def Book.Holds {ω : Wrap S F} (bk : ω.Book) (pk : S.Γ.PK) (msg : Bytes) (j : ℕ) (sg : Option S.Γ.Sig) : Prop :=
  ∃ x, bk.kept (S.rep pk msg) = some ⟨j, msg, sg, x⟩
/-- The forger `ℬ` of the strong game. It outputs the final pair, or, if this is a pair from its signer and the run has
another message with the same `μ`, that message with the same signature. -/
def toSigner (A : ω.Opener) : (only S ω.formed).Forger (Bytes × S.Γ.Sig) := fun pk => do
  let (out, bk) ← ω.ideal (fun msg => call (R := Two (fun _ : Empty => Unit) fun _ => Option S.Γ.Sig) (.inr msg))
    (fun _ => pure 0) none A pk
  let other := bk.seen.find? fun m => m ≠ out.1 ∧ S.rep pk m = S.rep pk out.1
  pure (if ∃ j, bk.Holds pk out.1 j (some out.2) then (other.getD out.1, out.2) else out)
/-- The search for a collision. It runs G5 with its own key, and then lists the inputs of two more runs of the signer. -/
def toClash (Λ : Stock S) (A : ω.Opener) : Game (Bytes × Bytes) := do
  let k ← S.Γ.keygen
  let (out, _) ← ω.ideal (S.Γ.sign k.2) (fun _ => pure 0) none A k.1
  let mu := S.rep k.1 out.1
  pure (clash Λ.hash (Λ.points k.2 (← sample (unif S.Coins)) mu ++ Λ.points k.2 (← sample (unif S.Coins)) mu))
/-- `c_ε`. -/
def factor (ε : ℝ) : ℝ := (1 + ε) ^ 2 / (4 * ε)
/-- The distinguisher for the stream. It draws the number `j`, takes the 25 blocks there from the challenge, computes `Z_j`,
and accepts with a chance that is `Z_j` moved and scaled into `[0, 1]`. -/
def toStream (Λ : Stock S) (A : ω.Opener) (ε : ℝ) (Qm : ℕ) [NeZero Qm] : Prog (Bytes × Fin 25) (fun _ => Fin 136 → F) Prop := do
  let j ← sample (unif (Fin Qm))
  let k ← S.Γ.keygen.via (·.elim)
  let (out, bk) ← ω.ideal (fun msg => (S.Γ.sign k.2 msg).via (·.elim)) call (some j) A k.1
  let mu := S.rep k.1 out.1
  let twice := S.signMu k.2 (← sample (unif S.Coins)) mu = some out.2 ∧ S.signMu k.2 (← sample (unif S.Coins)) mu = some out.2
  let event := Λ.valid k.1 mu out.2 ∧ (∃ sg, bk.Holds k.1 out.1 j sg) ∧ (∀ m ∈ bk.seen, S.rep k.1 m = mu → m = out.1) ∧
    ¬ ω.Signed A.corrupt bk.given out.1
  let z : ℝ := if event then (if bk.Holds k.1 out.1 j (some out.2) then 1 else -ε) - (if twice then factor ε else 0) else 0
  (· = true) <$> sample (biased (.ofReal ((z + ε + factor ε) / (1 + ε + factor ε))))

/-- The terms of Lemma 4, with one more strong forgery for the wins outside all events `Same_j`. -/
def core (Λ : Stock S) (A : ω.Opener) (ε : ℝ) (Qm : ℕ) [NeZero Qm] : ℝ :=
  (1 + ε) * (only S ω.formed).suf .closed (ω.toSigner A) +
    factor ε * (collision .closed (fun x => pure (Λ.hash x)) (ω.toClash Λ A) + 1 / 2 ^ 256) +
    (1 + ε + factor ε) * Qm * keyed ω.stream (ω.toStream Λ A ε Qm)
/-- The terms of G4 and G5: one for `K'`, and one for each honest token key. -/
def hops (A : ω.Opener) : ℝ :=
  keyed ω.master (ω.toMaster A) + ∑ i ∈ A.corruptᶜ, keyed ω.token (toOne ω.token A.corrupt (ω.withTokens A) i)
end Wrap

/-- **The test `Signed` is cheap**: a count in the form for any `T`, and a scan of the tokens given in the named form. -/
def SignedTests : Prop := ∀ (S : Signer) (F : Type) (ω : Wrap S F) (C : Finset (Fin ω.N)) (given : List ω.Ask) (msg : Bytes),
  ω.Signed C given msg ↔ if ω.named then ω.T ≤ #C ∨ ∃ x ∈ given, ω.T ≤ #x.2.2 ∧ ∀ i ∈ x.2.2, i ∈ C ∨ (i, msg, x.2.2) ∈ given
    else ω.T ≤ #{i | i ∈ C ∨ (i, msg, ∅) ∈ given}
/-- **Lemma 3, for one set of known tokens.** Fix the tokens at the known places, which cover no signing set, and draw
`w` and all other tokens of one `μ`. Then the wrap key and the data of all sets that pass A2 are uniform and independent.
The order of requests is a part of `Opens`. -/
def Hidden : Prop := ∀ (S : Signer) (F : Type) [Field F] [Fintype F] (ω : Wrap S F), ω.Sized →
  ∀ (known : Fin ω.N → Finset (Fin ω.N) → Prop) (fixed : Fin ω.N → Finset (Fin ω.N) → Key F), ¬ ω.Covers known →
    (unif (Key F × (Fin ω.N → Finset (Fin ω.N) → Key F))).map (fun (w, t) =>
      let tk := fun A i => if known i A then fixed i A else t i A
      (ω.wrapKey w (tk ∅), fun A : {A // ω.Names A} => ω.helper w (tk A) A)) = unif _
/-- **G4, G5 and Lemmas 3 and 4.** An opener that gets outputs on at most `Qm` values of `μ` wins with chance at most the
sum of these terms, for each `ε > 0`. Lemma 4 is stated through this bound alone. -/
def Opens : Prop := ∀ (S : Signer) (Λ : Stock S) (F : Type) [Field F] [Fintype F] (ω : Wrap S F) (A : ω.Opener) (ε : ℝ)
    (Qm : ℕ) [NeZero Qm], Λ.Fits → ω.Sized → 0 < ε → ω.Values A Qm →
  Env.closed.Pr (ω.game A) ≤ ω.core Λ A ε Qm + ω.hops A

end LowerBounds.Generic.Dispersed
