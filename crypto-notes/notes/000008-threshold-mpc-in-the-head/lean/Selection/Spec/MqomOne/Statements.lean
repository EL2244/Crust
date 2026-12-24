import Selection.Spec.Mqom.Statements
import Selection.Spec.MqomOne.Scheme
/-! # What is proved of MQOM with one tree, for every choice of the cipher and the hash functions -/
namespace Selection.MqomOne
open Faest Selection.Mqom
open Faest.Prog hiding pure bind

/-- The tree has `τN` leaves, and the table releases the opened nodes of any tree. -/
def TableReleases : Prop := ∀ P, (shape P).size = P.tau * 2 ^ P.ell ∧
  ∀ (tree : Heap K (shape P)) (ch : (scheme P).Ch), (scheme P).phi (some ch) (table tree) = (mask ch.2).opened tree

/-- A path has exactly `T_open` nodes. -/
def PathLength : Prop := ∀ P f salt (i : Indices P) z p spare, (mask i).cover ≤ tOpen P →
  Yields (P := P) f (path salt (mask i) z (tOpen P - (mask i).cover)) (p, spare) → p.length = tOpen P

/-! ## Correctness -/

def Correct : Prop := ∀ P F μ, let S := scheme P
  S.probWith F (do
    let (pk, w) ← S.others S.gen
    let p ← S.others (S.pre pk w)
    let (_, ch) ← S.challenge p.1 p.2.1 μ
    pure (ch.isNone || (← S.check pk μ (← S.fin p μ)))) = 1

/-- A simulated triple gives a valid signature if and only if the last hash has the value of the row. -/
def SimulatedVerifies : Prop := ∀ P F pk μ R, let S := scheme P
  S.probWith F (do
    let ch ← S.others (S.sel R)
    let (pub, a, z) ← S.others (sim pk ch)
    let R' ← S.row (← S.inp pub a) μ
    let ok ← S.check pk μ (← S.others (S.enc pub a μ R z))
    pure (ch.isNone || ok == (R'[0]? == R[0]?))) = 1

/-! ## Min-entropy (`simulators:kappa`) -/

def MinEntropy : Prop := ∀ P f, (scheme P).Unpredictable f sim (1 / 2 ^ 256)

/-- No better bound holds for all functions. -/
def MinEntropyTight : Prop := ∀ P, ∃ f, ∀ p : Rat, p < 1 / 2 ^ 256 → ¬(scheme P).Unpredictable f sim p

/-! ## `Rec` and the bijection (`simulators:bij`, form (T)) -/

/-- `Pre` is `preWith` at the values that the opened nodes and the hidden leaves have. -/
def PreIsPreWith : Prop := ∀ P f pk w salt root (i : Indices P) tree (hidden : Fin P.tau → Leaf),
  Yields f (expand salt (shape P) root) tree →
  let seed (e : Fin P.tau) := tree.toList.getD (P.tau * i[e].toNat + e) 0
  (∀ e : Fin P.tau, Yields f (leaf salt e (seed e)) (hidden e)) →
  run f (preFrom pk w salt root) =
    run f (preWith pk w salt i ((mask i).opened tree) (.ofFn seed) (.ofFn fun e => (hidden e).com)
      (.ofFn fun e => (hidden e).w) (.ofFn fun e => (hidden e).v))

/-- Part (a): `Rec` returns `(pub, a)` of the signer. -/
def RecOfSigner : Prop := ∀ P f pk w salt (i : Indices P) z β c θw θv pub a x, KeyPair f pk w →
  Yields f (preWith pk w salt i z β c θw θv) (pub, a, x) →
  Yields f (recompute pk salt i z c pub.aux (slopes pub a)) (pub, a)

/-- Part (a): `Rec` computes `pub` without the last two free coefficients, and copies its inputs. -/
def RecCopies : Prop := ∀ P f pk salt (i : Indices P) z c aux α₁ α₁' pub a pub' a',
  Yields f (recompute pk salt i z c aux α₁) (pub, a) → Yields f (recompute pk salt i z c aux α₁') (pub', a') →
  pub.aux = aux ∧ slopes pub a = α₁ ∧ ((∀ e : Fin P.tau, e + 2 < P.tau → α₁[e] = α₁'[e]) → pub = pub')

/-- Part (b): the streams of the hidden leaves are in bijection with the masked values, free coefficients and dropped
bits. An entry of `y` holds a masked value in its first `128 + tail` bits and the dropped bits after them. -/
def StreamsBijective : Prop := ∀ P f pk w salt (i : Indices P) z β c (y : Vector (K × K) P.tau) α₁,
  let Gives (θ : Vector (K × K) P.tau × Vector K P.tau) :=
    ∃ pub a x, Yields f (preWith pk w salt i z β c θ.1 θ.2) (pub, a, x) ∧
      pub.aux = y.map (fun a => (a.1, cut P a.2)) ∧ slopes pub a = α₁ ∧
      θ.2.map (fun v => v + cut P v) = y.map fun a => a.2 + cut P a.2
  ∃ θ, Gives θ ∧ ∀ θ', Gives θ' → θ' = θ

/-- With uniform values at the opened nodes and hidden leaves, the real triple has the law of the simulator's. -/
def UniformIsSimulated : Prop := ∀ P f pk w ch, KeyPair f pk w → SameLaw f (uniformTriple pk w ch) (sim (P := P) pk ch)

end Selection.MqomOne
