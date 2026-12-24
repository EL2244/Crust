import LowerBounds.Generic.Dispersed.Statement.Keys
import Graupel.Outside.Statement.Vouchers
/-! # The whole signer under threshold FHE, with outside evaluators

The evaluation of the signer reads public data and `μ` alone, so a light signer may take its output from the coordinator.
It takes these vectors only on vouchers of `n₁` members of a list `E₁` and `n₂` members of a list `E₂`, on the string
`(D, μ, h)` that it forms itself. This file states bounds on forgery and on false verdicts for the form that `LowerBounds.Generic` (the base) states: no masks
and no proofs on answers, fresh flooding noise in each answer, an ideal dealer, static
corruption, classical adversaries, and TS-UF-0. `Lifting` carries a forger to the game of the base, less the chance `ε` that untrue vectors pass. `TrueBytes`,
`Tags` and the claim on signatures in
`Graupel.Outside` bound its `ε`. `WithSignatures` and `WithTags` join them to the bound of the base, and with `Names` they give
the verdict on an evaluator.

**The model.** Any fixed set of signers is light, and the others evaluate. All honest parties run one faultless evaluation.
An honest evaluator answers as often as asked, on any `μ` and on the data of other keys, but only under the same evaluation,
parameters and hash. It uses its one record for all of them. `Hash` is a fixed function on three kinds of input, each under a
tag of its own. The claims hold for all sets of corrupt holders and corrupt evaluators, among them the case that each member of `E₂` stands in both sets or in
none. They ask no condition on lists and counts beside (V). The forger has no call of
the oracle `G` that the type of vouchers allows, so `Lifting` and `TrueBytes` are meant for deals that call no oracle, as those
of signatures and of `tags` do.

**What the types give for free.** Signers and judges hold the true data, ciphertext, lists and counts. Vectors are parsed
values of the right count, length and range, a request holds at most one voucher of each member, and honest keys are drawn
apart. So tests on the hash of a build, on `P` and `Bsm`, on keys that stand twice, and on a ciphertext that a
signer or judge fetches, with its collision, are not modelled. The field `rest` is a free string that only `D` reads. At the standard the type of public keys has a slot for `t0`, which is 0 on dealt keys and has no bytes; `Hash` reads data with another value there under a spare tag.

**Sizes and terms.** There are at most 128 parties and 256 numbers for evaluators. The bound has one term for each
honest evaluator or honest pair. Signatures are any scheme with a deterministic
signer (`At87` names ML-DSA-87). The base reads no name. With tags the game has a verdict too: it convinces only the receiver of the tag, and adds `Qj 2^-256`
to both bounds. `Qe` counts requests
with repeats, and no claim caps it.

**Limits from the base.** The encryption is abstract, with a prime modulus above `N` and noise a multiple of `(N!)^2` under a bound that
never fails. Its CPA term, the PRFs and `Hash` have no named instance, and circular security can hide in the first. No
encryption that hides is shown to meet the premises. `Within` asks no margin for decoding, so it also holds for an
encryption that decodes nothing, and it describes a signer only together with `Signs` of lean/LowerBounds/Generic/Statement.lean. At the standard the
first term is for the internal functions on raw strings.

**Costs.** Time is not modelled. Each reduction runs the forger once, and evaluates on data and `μ` of the forger's choice,
which the premise on the encryption does not read. So the terms have content only if the evaluation is cheap on all values
of its types. The lifted forger evaluates once for each request to an evaluator and each accusation. Each forger of
vouchers and the search for a collision play the whole game, so they also evaluate for each answer of a signer that
evaluates. With signatures all run the function `listed`, whose time is the adversary's. A reply of an evaluator holds no vectors, so a
coordinator that gets them pays `Qe` more evaluations as a forger here. The search as written evaluates these requests again
and tests all pairs, `2^132` of them at `Q' = Qe = 2^64`, where a cache and a sort serve.

**What is left out.** The masked forms, the formats with short answers, proofs on answers with their light judges,
the strong notion, the dealer's wait for reports, loads and stores, faults, a second build, key generation
with no dealer, resharing, adaptive corruption and quantum calls. Progress is not claimed: a form under which no light
signer passes its test, such as `n₁` above the size of `E₁` or a context of more than 255 bytes, can meet all premises.
`Witness/` has a run that passes, with tags and one server. -/
noncomputable section
namespace LowerBounds.Generic.Outside
open Classical Finset Function Common LowerBounds.Exact
open Graupel (Party Key)
open Graupel.Outside (Vouchers Member member G signed toEuf TagInput)
open Dispersed (keyed toOne)

variable {S : Signer} {K : Type} (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)

/-! ## Data, strings and forms -/

/-- The output of the evaluation: one vector for each output bit. -/
abbrev Vectors := Fin ρ.m → Fin E.n → ZMod E.P
/-- The string under a voucher: `D`, `μ` and `h`. -/
abbrev Vouched := Bytes × Bytes × Bytes
/-- The fixed data of a key, with its ciphertext: the public keys, the public entries for vouchers, and all other fields
(lists, counts, threshold, the hash of the evaluator) as one string. -/
structure Data (X : Type) where (pk : S.Γ.PK) (pub : E.Pub) (ct : E.Ct) (entries : X) (rest : Bytes)
/-- The inputs of `Hash`: a ciphertext, fixed data with the digest of their ciphertext, or vectors. -/
inductive Hashed (X : Type)
  | ct (c : E.Ct) | data (pk : S.Γ.PK) (pub : E.Pub) (entries : X) (rest digest : Bytes) | vectors (v : Vectors ρ E)
/-- Two inputs lie apart if they differ, and fixed data only if they differ outside the entries. `D` reads the keys of listed evaluators alone, so data that
differ at an unlisted number have one name. -/
def Hashed.Apart {X : Type} : Hashed ρ E X → Hashed ρ E X → Prop
  | .data pk pub _ rest digest, .data pk' pub' _ rest' digest' => (pk, pub, rest, digest) ≠ (pk', pub', rest', digest')
  | x, y => x ≠ y
/-- A form: the kind of voucher, the hash, the two lists with their counts, the signers that are light, and the
other fields of the fixed data. -/
structure Form where
  small : ρ.N ≤ 128
  W : Vouchers Vouched
  hash : Hashed ρ E W.Entries → Bytes
  (outside inside : Finset Member) (n₁ n₂ : ℕ) (light : Finset (Fin ρ.N)) (rest : Bytes)

/-- A partial signature on given vectors. On the true ones it is that of the base (claim `SameAnswer`). -/
def partialOn (v : Vectors ρ E) (share : Fin E.n → ZMod E.P) : Game (Fin ρ.m → ZMod E.P) := do
  let e ← sample (unif (Fin ρ.m → Fin (2 * ρ.Bsm + 1)))
  pure fun ν => E.dot (v ν) share + (((ρ.N.factorial : ℤ) * ((e ν).val - ρ.Bsm : ℤ) : ℤ) : ZMod E.P)

namespace Form
variable {ρ E} (Λ : Form ρ E)
def members : Finset Member := Λ.outside ∪ Λ.inside
def party (i : Fin ρ.N) : Party := i.castLE Λ.small
abbrev Fixed := Data ρ E Λ.W.Entries
/-- The input of `Hash` for `D`, in which the ciphertext stands by its digest. -/
def named (d : Λ.Fixed) : Hashed ρ E Λ.W.Entries := .data d.pk d.pub d.entries d.rest (Λ.hash (.ct d.ct))
/-- The true vectors for these data and `μ`. -/
def truth (d : Λ.Fixed) (mu : Bytes) : Vectors ρ E := E.eval d.pk mu d.pub d.ct
/-- The string `(D, μ, h)` for the vectors `v`. -/
def string (d : Λ.Fixed) (mu : Bytes) (v : Vectors ρ E) : Vouched := (Λ.hash (Λ.named d), mu, Λ.hash (.vectors v))

/-! ## The game -/

/-- The vouchers of an evaluator on a string, or the test of a receiver on one voucher. -/
inductive Check | vouch (e : Member) (s : Vouched) | test (e : Member) (i : Party) (s : Vouched) (w : Λ.W.Word)
abbrev Check.Ans {Λ : Form ρ E} : Λ.Check → Type | vouch .. => Party → Option Λ.W.Word | test .. => Prop
/-- The deal for vouchers, and the answers from its records. -/
def dealt : PMF Λ.W.Dealt := (Env.random G.dist).law Λ.W.deal
def plain (k : Λ.W.Dealt) : (c : Λ.Check) → c.Ans
  | .vouch e s => Λ.W.vouch (k.2.1 e) e s
  | .test e i s w => Λ.W.test k.1 (k.2.2 i) e i s w

/-- A request to a signer, with vectors and at most one voucher of each evaluator; a request to an evaluator; or an
accusation against an evaluator, before a judge `j` that holds the true data and evaluates. -/
inductive Request
  | sign (i : Fin ρ.N) (msg : Bytes) (v : Vectors ρ E) (words : Member → Option Λ.W.Word)
  | evaluate (e : Member) (d : Λ.Fixed) (mu : Bytes)
  | accuse (j : Party) (e : Member) (mu h : Bytes) (w : Λ.W.Word)
abbrev Request.Ans {Λ : Form ρ E} : Λ.Request → Type
  | sign .. => Option (Fin ρ.m → ZMod E.P) | evaluate .. => Party → Option Λ.W.Word | accuse .. => Prop
/-- The messages answered, the vectors that light signers took, the requests that evaluators served, and those named. -/
structure Notes where (signed : List Bytes) (took : List (Bytes × Vectors ρ E)) (asked : List (Λ.Fixed × Bytes)) (named : List Member)
/-- A forger names its corrupt holders and evaluators first. It sees what a forger of the base sees, the entries for
vouchers, and the records of its parties. -/
structure Forger where
  corrupt : Finset (Fin ρ.N)
  bad : Finset Member
  run : (S.Γ.PK × E.Pub × E.Ct × (Fin ρ.N → Option (Fin E.n → ZMod E.P))) × Λ.W.Shown →
    Prog Λ.Request Request.Ans (Bytes × S.Γ.Sig)
variable {Λ} in
/-- The corrupt holders as receivers of vouchers. -/
def Forger.held (A : Λ.Forger) : Finset Party := A.corrupt.image Λ.party
variable (A : Λ.Forger)
def shown (k : Λ.W.Dealt) : Λ.W.Shown := Λ.W.shown (· ∈ A.bad) (· ∈ A.held) k

section Replies
variable {Q : Type} {R : Q → Type} (box : (c : Λ.Check) → Prog Q R c.Ans)
/-- The test of a light signer: vouchers of `n₁` and `n₂` distinct members pass on its own string. -/
def passes (i : Party) (s : Vouched) (words : Member → Option Λ.W.Word) : Prog Q R Prop := do
  let ok ← each 256 fun e => if e ∈ Λ.members then (words e).elim (pure False) fun w => box (.test e i s w) else pure False
  pure (Λ.n₁ ≤ #{e ∈ Λ.outside | ok e} ∧ Λ.n₂ ≤ #{e ∈ Λ.inside | ok e})
/-- The replies of honest parties on the data `d`, where `part` forms a partial signature. A refusal changes nothing. -/
def replies (part : Fin ρ.N → Bytes → Vectors ρ E → Prog Q R (Fin ρ.m → ZMod E.P)) (d : Λ.Fixed) :
    (x : Λ.Request) → Λ.Notes → Prog Q R (x.Ans × Λ.Notes)
  | .sign i msg v words, n =>
    let mu := S.rep d.pk msg
    if i ∈ A.corrupt then pure (none, n) else if i ∈ Λ.light then do
      if ← Λ.passes box (Λ.party i) (Λ.string d mu v) words then
        (fun p => (some p, { n with signed := msg :: n.signed, took := (mu, v) :: n.took })) <$> part i msg v
      else pure (none, n)
    else (fun p => (some p, { n with signed := msg :: n.signed })) <$> part i msg (Λ.truth d mu)
  | .evaluate e d' mu, n => if e ∈ Λ.members \ A.bad then
      (·, { n with asked := (d', mu) :: n.asked }) <$> box (.vouch e (Λ.string d' mu (Λ.truth d' mu)))
    else pure (fun _ => none, n)
  | .accuse j e mu h w, n => if j ∉ A.held ∧ e ∈ Λ.members then do
      let guilty := (← box (.test e j (Λ.hash (Λ.named d), mu, h) w)) ∧ h ≠ Λ.hash (.vectors (Λ.truth d mu))
      pure (guilty, if guilty then { n with named := e :: n.named } else n)
    else pure (False, n)
end Replies

/-- The end of a run: whether the forger won, the data of the key, and the notes. -/
structure Outcome where (won : Prop) (data : Λ.Fixed) (notes : Λ.Notes)
variable [Fintype K] [Nonempty K]
/-- The game of the base with the replies above, where vouchers are made and tested by calls. -/
def played (seen : Λ.W.Shown) : Prog Λ.Check Check.Ans Λ.Outcome := do
  let k ← S.Γ.keygen.via (·.elim)
  let key ← sample (unif K)
  let (pub, dk) ← sample E.keygen
  let ct ← sample (E.enc pub (k.2, key))
  let sh ← sample (deal ρ E.n E.P dk)
  let d : Λ.Fixed := ⟨k.1, pub, ct, seen.1, Λ.rest⟩
  let ((msg, σ), n) ← (A.run ((k.1, pub, ct, fun j => if j ∈ A.corrupt then some (sh j) else none), seen)).serve
    (Λ.replies A call (fun i _ v => (partialOn ρ E v (sh i)).via (·.elim)) d) ⟨[], [], [], []⟩
  pure ⟨(← (S.Γ.verify k.1 msg σ).via (·.elim)) ∧ msg ∉ n.signed, d, n⟩
/-- **The game**, and the chance of an event at its end. -/
def run : Game Λ.Outcome := do
  let k ← sample Λ.dealt
  (Λ.played A (Λ.shown A k)).via fun c => pure (Λ.plain k c)
def chance (event : Λ.Outcome → Prop) : ℝ := Env.closed.Pr (event <$> Λ.run A)
/-- An honest light signer took vectors that are not the true ones. -/
def Untrue (r : Λ.Outcome) : Prop := ∃ x ∈ r.notes.took, x.2 ≠ Λ.truth r.data x.1
/-- An honest judge named an honest evaluator. -/
def Misnamed (r : Λ.Outcome) : Prop := ∃ e ∈ r.notes.named, e ∉ A.bad
/-- Premise (V): fewer than `n₁` members of `E₁` are corrupt, or fewer than `n₂` members of `E₂`. -/
def Premise : Prop := #(Λ.outside ∩ A.bad) < Λ.n₁ ∨ #(Λ.inside ∩ A.bad) < Λ.n₂

/-! ## The reductions -/

/-- The forger of the base. It deals the records for vouchers, plays the evaluators and the judges, makes the tests of
light signers itself, and hands on each request that passes, without vectors and vouchers. -/
def lift : Generic.Forger ρ E where
  corrupt := A.corrupt
  run v := do
    let k ← sample Λ.dealt
    Prod.fst <$> (A.run (v, Λ.shown A k)).serve (Λ.replies A (fun c => pure (Λ.plain k c))
      (fun i msg _ => call (R := fun _ => Fin ρ.m → ZMod E.P) (i, msg)) ⟨v.1, v.2.1, v.2.2.1, k.1, Λ.rest⟩) ⟨[], [], [], []⟩
/-- The forger of vouchers plays the game, and has all vouchers made and tested below it. -/
def toVouchers : Λ.W.Forger := fun seen => (fun _ => ()) <$> (Λ.played A seen).via fun
  | .vouch e s => call (R := Vouchers.Use.Ans) (.vouch e s)
  | .test e i s w => call (R := Vouchers.Use.Ans) (.test e i s w)
/-- The search for a collision plays the game, and looks among the inputs of `Hash` at honest parties. A request names its data, so
the search returns only inputs that lie apart. -/
def toCollision : Game (Hashed ρ E Λ.W.Entries × Hashed ρ E Λ.W.Entries) := do
  let r ← Λ.run A
  let l := .ct r.data.ct :: Λ.named r.data :: r.notes.took.map (.vectors ·.2) ++
    r.notes.asked.flatMap fun x => [.ct x.1.ct, Λ.named x.1, .vectors (Λ.truth x.1 x.2)]
  pure (((l ×ˢ l).find? fun p => p.1.Apart ρ E p.2 ∧ Λ.hash p.1 = Λ.hash p.2).getD (.ct r.data.ct, .ct r.data.ct))
/-- `Adv_cr`. -/
def clash : ℝ := collision .closed (fun x => pure (Λ.hash x)) (Λ.toCollision A)

/-- The marks for requests to signers, for those to honest light signers, to evaluators, and for accusations. -/
def isSign : Λ.Request → Bool | .sign .. => true | _ => false
def isTested : Λ.Request → Bool | .sign i .. => i ∉ A.corrupt ∧ i ∈ Λ.light | _ => false
def isEvaluate : Λ.Request → Bool | .evaluate .. => true | _ => false
def isAccuse : Λ.Request → Bool | .accuse .. => true | _ => false
/-- At most `Q'` requests to honest light signers, refused ones included, `Qe` to evaluators and `Qj` accusations. -/
def Bounded (Q' Qe Qj : ℕ) : Prop := ∀ v, (A.run v).Calls (Λ.isTested A) Q' ∧ (A.run v).Calls Λ.isEvaluate Qe ∧
  (A.run v).Calls Λ.isAccuse Qj
/-- The two bounds with `εV`. A forgery: the bound of the base at the lifted forger, padded by any parties `more` to `T - 1`
corrupt ones, under (V) and the premises of the base. There `Q` bounds the answers on each path of the padded forger, and
refused requests are free. A false verdict: `εV` alone. -/
def Within (εV : ℝ) : Prop :=
  (∀ (B' Q : ℕ) (more : Finset (Fin ρ.N)), let B := pad ρ E (Λ.lift A) more
    S.Hedged → Premises ρ E B' Q B → Λ.Premise A →
    Λ.chance A (·.won) ≤ S.Γ.euf .closed (toSigner ρ E B) + loss ρ E B' Q B + εV) ∧
  Λ.chance A (Λ.Misnamed A) ≤ εV
end Form

/-! ## Tags under dealt keys -/
section Tags
variable {T : Type} (tag : Key → TagInput T → Key) (pair : Member → Party → Prop)
/-- The pairs of an evaluator and a receiver, numbered. -/
abbrev Pairs := Fin (256 * 128)
def number (e : Member) (i : Party) : Pairs := finProdFinEquiv (e, i)
/-- The dealer draws a key of 32 bytes for each pair and gives it to both ends. A tag has 32 bytes. -/
abbrev tags : Vouchers T where
  Entries := Unit
  Own := Party → Key
  Held := Member → Key
  Word := Key
  deal := (fun k => ((), fun e i => k (number e i), fun i e => k (number e i))) <$> sample (unif (Pairs → Key))
  vouch own e s i := if pair e i then some (tag (own i) (e, i, s)) else none
  test _ held e i s w := pair e i ∧ w = tag (held e) (e, i, s)
variable (bad : Finset Member) (C : Finset Party)
/-- The pairs whose key is in use and hidden: both ends are honest. -/
def hidden : Finset Pairs := {n | ∃ e i, n = number e i ∧ pair e i ∧ e ∉ bad ∧ i ∉ C}
/-- The game on false vouchers, with each tag as a call under the number of its pair. -/
def withTags (X : (tags tag pair).Forger) (ks : Pairs → Key) : Prog (Pairs × TagInput T) (fun _ => Key) Prop :=
  let W := tags tag pair
  let value (e i s) := call (R := Two (fun _ : Pairs × TagInput T => Key) G.Ans) (.inl (number e i, e, i, s))
  let known (e i) := if number e i ∈ hidden pair bad C then 0 else ks (number e i)
  aside G.dist do
    let r ← (X (W.shown (· ∈ bad) (· ∈ C) ((), known, fun i e => known e i))).serve (W.noting fun c => match c with
      | .label z => call (Sum.inr z)
      | .vouch e s => each 128 fun i => if pair e i then some <$> value e i s else pure none
      | .test e i s w => if pair e i then (w = ·) <$> value e i s else pure False) ([], [])
    pure (r.2.False bad C)
/-- The sum of the advantages against the function for tags, one for each hidden pair. -/
def tagTerms (X : (tags tag pair).Forger) : ℝ :=
  ∑ n ∈ hidden pair bad C, keyed tag (toOne tag (hidden pair bad C)ᶜ (withTags tag pair bad C X) n)
end Tags

/-- The deterministic variant of ML-DSA-87, under a context string. -/
def deterministic87 (X : Fips204.Xof) (b : Fips204.Bound) (ctx : Bytes) : Graupel.Outside.Signing where
  VK := Bytes
  SK := Bytes
  Sig := Bytes
  keygen := (unif (Fin 32 → Fin 256)).map fun xi => (Fips204.keyGen Fips204.ml87 X b (List.ofFn xi)).getD ([], [])
  sign sk M := (Fips204.sign Fips204.ml87 X b sk M ctx (List.replicate 32 0)).join
  verify pk M σ := Fips204.verify Fips204.ml87 X b pk M σ ctx = some (some true)

/-! ## The claims -/

/-- On the true vectors a light signer runs the code of the base. -/
def SameAnswer : Prop := ∀ (S : Signer) (K : Type) (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) pk pub ct share mu,
  partialOn ρ E (E.eval pk mu pub ct) share = partialSig ρ E pk pub ct share mu
/-- **The lifting.** The lifted forger wins the base with at least the chance of `A`, less the chance that untrue vectors pass. It
has the same corrupt holders, and asks at most once for each request to a signer. No premise is read. -/
def Lifting : Prop := ∀ (S : Signer) (K : Type) [Fintype K] [Nonempty K] (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)
    (Λ : Form ρ E) (A : Λ.Forger),
  Λ.chance A (·.won) ≤ (law (game ρ E (Λ.lift A)) True).toReal + Λ.chance A Λ.Untrue ∧
    ∀ Q, (∀ v, (A.run v).Calls Λ.isSign Q) → Asks ρ E (Λ.lift A) Q
/-- **From vouchers to true bytes.** Under (V) untrue vectors pass only with a collision or a false voucher of an honest
evaluator. An honest evaluator is named only so, with or without (V). The forger of vouchers asks for at most `Qe` vouchers and
makes at most `n_E Q' + Qj` tests. -/
def TrueBytes : Prop := ∀ (S : Signer) (K : Type) [Fintype K] [Nonempty K] (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m)
    (Λ : Form ρ E) (A : Λ.Forger),
  let ε := Λ.clash A + Λ.W.forged A.bad A.held (Λ.toVouchers A)
  (Λ.Premise A → Λ.chance A Λ.Untrue ≤ ε) ∧ Λ.chance A (Λ.Misnamed A) ≤ ε ∧
  ∀ Q' Qe Qj x, Λ.Bounded A Q' Qe Qj → let X := Λ.toVouchers A x
    X.Calls Vouchers.Use.isLabel 0 ∧ X.Calls Vouchers.Use.isVouch Qe ∧ X.Calls Vouchers.Use.isTest (#Λ.members * Q' + Qj)
/-- **Tags.** A false tag of an honest evaluator passes at an honest receiver with chance at most one advantage for each
hidden pair, and `2^-256` for each of `t` tests. Each reduction makes at most one call for each request and test. -/
def Tags : Prop := ∀ (T : Type) (tag : Key → TagInput T → Key) (pair : Member → Party → Prop) (bad : Finset Member)
    (C : Finset Party) (X : (tags tag pair).Forger) (t : ℕ), (∀ x, (X x).Calls Vouchers.Use.isTest t) →
  (tags tag pair).forged bad C X ≤ tagTerms tag pair bad C X + t / 2 ^ 256 ∧
  ∀ n, (∀ x, (X x).Calls Vouchers.Use.isVouch n) → ∀ p,
    (toOne tag (hidden pair bad C)ᶜ (withTags tag pair bad C X) p).Calls (fun _ => true) (n + t)
/-- **The two bounds, with signatures.** `εV` is the chance of a collision and one forgery for each honest evaluator, whose forger
asks for at most `Qe` signatures. The keys of corrupt evaluators are any function of the drawn keys. -/
def WithSignatures : Prop := ∀ (S : Signer) (K : Type) [Fintype K] [Nonempty K] (ρ : Params S K)
    (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) (Γ : Graupel.Outside.Signing) (encode : Vouched → Bytes) listed small
    (outside inside : Finset Member) hash n₁ n₂ light rest,
  let Λ : Form ρ E := ⟨small, signed Γ (outside ∪ inside) encode listed, hash, outside, inside, n₁, n₂, light, rest⟩
  ∀ A : Λ.Forger, Injective encode → (∀ pk, ∀ e ∉ A.bad, listed pk e = pk e) →
    let B e := toEuf Γ (outside ∪ inside) encode listed A.bad A.held e (Λ.toVouchers A)
    Λ.Within A (Λ.clash A + ∑ e ∈ (outside ∪ inside) \ A.bad, Γ.euf (B e)) ∧
      ∀ Q' Qe Qj e pk, Λ.Bounded A Q' Qe Qj → Law.Calls Sum.isRight (B e pk) Qe
/-- **The two bounds, with tags**, for each member `e` and each party `i ≠ e`. `εV` is the chance of a collision, at most `n_E N`
advantages, each with at most `Qe + n_E Q' + Qj` calls, and `(n_E Q' + Qj) 2^-256`. The verdict is the receiver's own. -/
def WithTags : Prop := ∀ (S : Signer) (K : Type) [Fintype K] [Nonempty K] (ρ : Params S K)
    (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) (tag : Key → TagInput Vouched → Key) small (outside inside : Finset Member),
  let pair (e : Member) (i : Party) := e ∈ outside ∪ inside ∧ i.val < ρ.N ∧ e ≠ member i
  ∀ hash n₁ n₂ light rest,
  let Λ : Form ρ E := ⟨small, tags tag pair, hash, outside, inside, n₁, n₂, light, rest⟩
  ∀ (A : Λ.Forger) Q' Qe Qj, Λ.Bounded A Q' Qe Qj →
    Λ.Within A (Λ.clash A + tagTerms tag pair A.bad A.held (Λ.toVouchers A) + (#Λ.members * Q' + Qj) / 2 ^ 256) ∧
      #(hidden pair A.bad A.held) ≤ #Λ.members * ρ.N ∧ ∀ p,
      (toOne tag (hidden pair A.bad A.held)ᶜ (withTags tag pair A.bad A.held (Λ.toVouchers A)) p).Calls (fun _ => true)
        (Qe + (#Λ.members * Q' + Qj))
/-- **At the standard.** The internal functions of ML-DSA-65 in FIPS 204 meet the premise on the signer, for all fixed hash
functions and loop bounds, and the first term of `Within` is then the chance of a forgery against them. -/
def AtStandard : Prop := ∀ (X : Fips204.Xof) (b : Fips204.Bound), (standard X b).Hedged ∧
  ∀ B, (standard X b).Γ.euf .closed B = Fips204.Fixed.chance X b false false B
/-- **At named schemes**: ML-DSA-65 as above, with vouchers by the deterministic variant of ML-DSA-87. -/
def At87 : Prop := ∀ (X : Fips204.Xof) (b b' : Fips204.Bound) (ctx : Bytes) (K : Type) [Fintype K] [Nonempty K]
    (ρ : Params (standard X b) K) (E : FHE ((standard X b).Γ.SK × K) (standard X b).Γ.PK ρ.m) (encode : Vouched → Bytes)
    listed small (outside inside : Finset Member) hash n₁ n₂ light rest,
  let Γ := deterministic87 X b' ctx
  let Λ : Form ρ E := ⟨small, signed Γ (outside ∪ inside) encode listed, hash, outside, inside, n₁, n₂, light, rest⟩
  ∀ (A : Λ.Forger) B' Q more, let B := pad ρ E (Λ.lift A) more
    Injective encode → (∀ pk, ∀ e ∉ A.bad, listed pk e = pk e) → Premises ρ E B' Q B → Λ.Premise A →
    Λ.chance A (·.won) ≤ Fips204.Fixed.chance X b false false (toSigner ρ E B) + loss ρ E B' Q B + (Λ.clash A +
      ∑ e ∈ (outside ∪ inside) \ A.bad, Γ.euf (toEuf Γ (outside ∪ inside) encode listed A.bad A.held e (Λ.toVouchers A)))
/-- **A false voucher names its evaluator.** If a voucher of a member passes the test of an honest judge, on the judge's own `D`
and a false `h`, this judge names the member. This is a check on the judge's code, and a tag passes only at its receiver. -/
def Names : Prop := ∀ (S : Signer) (K : Type) (ρ : Params S K) (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) (Λ : Form ρ E) (A : Λ.Forger)
    (k : Λ.W.Dealt) part (d : Λ.Fixed) (n : Λ.Notes) j e mu h w,
  j ∉ A.held → e ∈ Λ.members → Λ.W.test k.1 (k.2.2 j) e j (Λ.hash (Λ.named d), mu, h) w →
  h ≠ Λ.hash (.vectors (Λ.truth d mu)) →
  Λ.replies (Q := Empty) (R := fun _ => Unit) A (fun c => pure (Λ.plain k c)) part d (.accuse j e mu h w) n =
    pure (True, { n with named := e :: n.named })

end LowerBounds.Generic.Outside
