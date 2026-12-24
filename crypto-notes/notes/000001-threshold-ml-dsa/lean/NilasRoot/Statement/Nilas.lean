import NilasRoot.Statement.Roots
import NilasRoot.Statement.Quantum
import Nilas.Statement.Bound
/-! # Nilas under a root key

Nilas's game is a scheme of short-lived keys in the sense of `NilasRoot.Statement`. The hash `H` of FIPS 204 is shared with the
root, and the labelled hashes are Nilas's own. The root signs the committee's hash, the key and its terms under a context
string of their own. The approver runs the part of Nilas's verifier that reads the list, and the verifier under the root
runs the rest. -/
noncomputable section
namespace NilasRoot
open Classical Function Common
open Nilas (Params Point Committee Terms Vouch State Certificate G hashH onH vouchContext)
variable {α : Type}

/-! ## Oracles -/
abbrev sharedH : Oracles := ⟨Bytes, fun _ => Out, fun _ => unif Out⟩
abbrev labelled (IK : Type) (b : ℕ) : Oracles := ⟨{x : Point IK b // ∀ y, x ≠ .h y}, fun x => x.1.Ans, fun x => x.1.law⟩
variable {IK : Type} {b : ℕ}
def ownCall (x : (labelled IK b).Z) : (sharedH.sum (labelled IK b)).Code x.1.Ans := call (Sum.inr x)
/-- A point of Nilas's game, as a call of `H` or of a labelled hash. -/
def place : (x : Point IK b) → (sharedH.sum (labelled IK b)).Code x.Ans
  | .h y => call (Sum.inl y)
  | .list L => ownCall ⟨.list L, nofun⟩
  | .share h i o => ownCall ⟨.share h i o, nofun⟩
  | .key h S d s τ => ownCall ⟨.key h S d s τ, nofun⟩
  | .turn k => ownCall ⟨.turn k, nofun⟩
  | .nonce k i o => ownCall ⟨.nonce k i o, nofun⟩
  | .spin k m s d => ownCall ⟨.spin k m s d, nofun⟩

/-! ## Certificates and fields -/
variable (P : Params) (I : SigScheme Bytes fun _ => Out)
/-- What an approver is shown: a committee, the signers, the key, its terms and the vouches. -/
structure Vouched where
  (L : Committee I.PK) (S : List ℕ) (rho : Rho) (t1 : Vec 6 (Fin 1024)) (terms : Terms) (vouches : List I.Sig)
/-- What the root certifies: the committee's hash, the key and its terms. -/
structure Fields where
  (h : Dig) (rho : Rho) (t1 : Vec 6 (Fin 1024)) (terms : Terms)
  (fit : terms.notBefore ≤ terms.notAfter ∧ terms.notAfter < 2 ^ 64 ∧ terms.free.length ≤ 255)
def Fields.bytes (f : Fields) : Bytes := List.ofFn f.h ++ PK.encode ⟨f.rho, 0, f.t1⟩ ++ f.terms.bytes
/-- The verifier's time, a message with its context, and signatures. Under a seed other than Nilas's the adversary names
the matrix, as in Nilas's game. -/
structure Signed where (A : Mat) (now : ℕ) (ctx M : Bytes) (sigs : List Sig)
def Fields.key (f : Fields) (a : Rho × Mat) (s : Signed) : PK := ⟨f.rho, if f.rho = a.1 then a.2 else s.A, f.t1⟩
/-- The approver's test of the list, the signer set, the dates and the `T` vouches. -/
def testVouches (c : Vouched I) : Nilas.Code I.PK P.b (Option Fields) :=
  if h : (c.L.Ok ∧ c.L.t = P.T ∧ c.S.length = P.T ∧ c.S.Pairwise (· < ·) ∧ (∀ j ∈ c.S, 1 ≤ j ∧ j ≤ c.L.n) ∧
      c.vouches.length = P.T) ∧ c.terms.notBefore ≤ c.terms.notAfter ∧ c.terms.notAfter ≤ c.L.last ∧
      c.terms.free.length ≤ 255 then do
    let d ← G (.list c.L)
    let v : Vouch := ⟨d, c.S, ⟨c.rho, 0, c.t1⟩, c.terms⟩
    let vs ← (c.S.zip c.vouches).mapM fun x => match c.L.key x.1 with
      | some k => onH P I (I.verify k (Nilas.formatted vouchContext v.bytes) x.2)
      | none => pure False
    pure (if ∀ x ∈ vs, x then some ⟨d, c.rho, c.t1, c.terms, h.2.1, h.2.2.1.trans_lt h.1.1.2.2.2.1, h.2.2.2⟩ else none)
  else pure none
/-- The verifier's test of the dates and of distinct stock signatures. -/
def testSigned (a : Rho × Mat) (f : Fields) (s : Signed) : Nilas.Code I.PK P.b Prop := do
  let ss ← s.sigs.mapM (accepts hashH 55 (f.key a s) (Nilas.formatted s.ctx s.M))
  pure (f.terms.notBefore ≤ s.now ∧ s.now ≤ f.terms.notAfter ∧ s.ctx.length ≤ 255 ∧ s.sigs.Nodup ∧ ∀ x ∈ ss, x)

/-! ## Nilas's game as a leaf -/
/-- The seed and matrix, the identity keys, and the state of Nilas's game. -/
abbrev Held := ((Rho × Mat) × List (I.PK × I.SK)) × State P I
/-- The first step of Nilas's game, for `n` parties. -/
def start (n : ℕ) : Nilas.Code I.PK P.b (((Rho × Mat) × List I.PK) × Held P I) := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  pure ((a, keys.map (·.1)), (a, keys), ⟨keys, [], fun _ => none, 0, []⟩)
abbrev nilasLeaf (n : ℕ) : Leaf (sharedH.sum (labelled I.PK P.b)) where
  I := (Rho × Mat) × List I.PK
  Q := {x : Nilas.Move P I // ¬ x.isOracle}
  σ := Held P I
  R x := x.1.Reply
  first := (start P I n).via place
  host x s := (fun r => (r.1, s.1, r.2)) <$> ((Nilas.host P I s.1.1 x.1 s.2).via (Nilas.signing P I s.1.2)).via place
  Cert := Vouched I
  Fields := Fields
  Signed := Signed
  check c := (testVouches P I c).via place
  passes f s g := (testSigned P I g.1.1 f s).via place
  unapproved c f s g := ∃ j ∈ c.S, ∃ p k, g.2.keys[p]? = some k ∧ p ∉ g.2.corrupt ∧ c.L.key j = some k.1 ∧
    g.2.approvals p ⟨f.h, c.S, f.key g.1.1 s, f.terms⟩ (Nilas.formatted s.ctx s.M) < s.sigs.length
/-- The same adversary, in the vocabulary of Nilas's game. -/
def asNilas {n : ℕ} (B : (nilasLeaf P I n).Adversary (Vouched I × Signed)) : Nilas.Adversary P I := fun i =>
  (fun (c, s) => ⟨c.L, ⟨c.S, c.rho, s.A, c.t1, c.terms, c.vouches⟩, s.now, s.ctx, s.M, s.sigs⟩) <$> (B i).via fun
    | .inl (.inl y) => call (R := Nilas.Move.Reply) (.point (.h y))
    | .inl (.inr x) => call (R := Nilas.Move.Reply) (.point x.1)
    | .inr x => call (R := Nilas.Move.Reply) x.1
/-- The context string of a certificate. -/
def certContext : Bytes := "nilas-root/certificate".toList.map fun ch => Fin.ofNat 256 ch.toNat
/-- Nilas under any root that shares `H` with it. -/
abbrev nilasUnder (n : ℕ) (Z₀ : Oracles) (root : Root (sharedH.sum Z₀))
    (holds : root.I × (nilasLeaf P I n).I → root.Q → Vouched I → Prop) : Join :=
  .plain sharedH Z₀ (labelled I.PK P.b) root (nilasLeaf P I n) holds certContext Fields.bytes

/-! ## The claims -/
/-- A forgery against the leaf is a win in Nilas's game. A step of the game calls `H` at most `(n + 1) qI + 2` times, and all
oracles at most `T + 3` times more. If fewer than `T` places of a list lack the key of a never-corrupted party, then each
set of `T` places holds such a key. -/
def NilasLeaf : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) n,
  (∀ B, (nilasLeaf P I n).forge B ≤ Nilas.chance P I n (asNilas P I B)) ∧
  (∀ qI, Nilas.Bounded I qI → (nilasLeaf P I n).Works true Sum.isLeft ((n + 1) * qI + 2) ∧
    (nilasLeaf P I n).Works true (fun _ => true) ((n + 1) * qI + P.T + 5)) ∧
  ∀ (c : Vouched I) (g : State P I), let Sound j := ∃ p k, g.keys[p]? = some k ∧ p ∉ g.corrupt ∧ c.L.key j = some k.1
    c.S.length = P.T → c.S.Pairwise (· < ·) → (∀ j ∈ c.S, 1 ≤ j ∧ j ≤ c.L.n) →
    ((Finset.Icc 1 c.L.n).filter (¬ Sound ·)).card < P.T → ∃ j ∈ c.S, Sound j
/-- **Nilas under a root.** Let identity signatures verify with no coins. The chance that a verifier accepts a certificate
string without enough passes, or accepts `m` signatures under a passed certificate of which a never-corrupted signer
passed fewer than `m` Reveals, is at most the root's advantage plus the chance in Nilas's own game. The second
reduction meets the premises of `Nilas.Bound` and `Nilas.BoundRules`, with the same number `U` of Offers. The root's honest
calls of `H` and the approvers' tests add to the adversary's calls. With the root's costs the join meets `Join.Costs`, so
`Counts`, `Passes`, `Reductions` and `Lifts` apply to it. -/
def UnderRoot : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) n Z₀ root holds,
  (∀ pk m s, NoDraw (I.verify pk m s)) → let Y := nilasUnder P I n Z₀ root holds
  Y.Ok ∧ (∀ all own w₀ qI, Nilas.Bounded I qI → root.toChallenger.Works all (own || ·.isLeft) w₀ →
    Y.Costs all w₀ ((n + 1) * qI + P.T + 5) (1 + P.T * qI) own) ∧
  ∀ A : Y.game.Adversary (Output Y × Vouched I), let B := asNilas P I ((toLeaf Y Prod.fst fun o _ => o.2).run A)
    Y.broken A ≤ Y.rootTerm A + Nilas.chance P I n B ∧
    ∀ N U w w₀ qI, Nilas.Bounded I qI → root.toChallenger.Works true Sum.isLeft w₀ →
      (∀ i, (A i).Calls Sum.isRight N ∧ (A i).Calls (Move.toLeaf (Y := Y) (·.1.isOffer)) U ∧
        Leaves (·.1.signed.sigs.length ≤ w) (A i)) →
      Nilas.Moves P I B N U w ∧
      (∀ q, (∀ i, (A i).Calls Sum.isLeft q) → Nilas.Counted P I B (q + (w₀ + (1 + P.T * qI)) * (N + 1)) N U w) ∧
      ∀ v : Rules, v.Bounds Sum.isLeft A →
        (v.under (max · 1) ((w₀ + (1 + P.T * qI)) * (N + 2))).Bounds Nilas.Move.isOracle B
end NilasRoot
