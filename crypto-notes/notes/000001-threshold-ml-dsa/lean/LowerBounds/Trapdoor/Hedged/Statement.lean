import LowerBounds.Trapdoor.Retrieval.Statement
/-! # From the hedged signer to the signer on uniform nonces

The premises of `LowerBounds.Trapdoor.Statement` at ML-DSA-65 are read for the signer with a uniform nonce in each attempt.
FIPS 204's default signer is hedged: it derives the nonces of a call from a stored seed `K`, 32 fresh bytes `rnd` and the
digest of the message. This file carries the premises from the hedged signer to the signer on uniform nonces.

Any signer whose answer is a function of key, message and nonces drawn uniformly is `Nonced`, the stock signer among them
(`ExactClaim`). Its hedged form draws `rnd` and takes the nonces `F K (rnd, digest)`, for any function `F`, such as
ExpandMask after SHAKE256. A `Game` asks a signer for signatures, and the forging and extraction games are games.

* `SwapClaim`. With `K` secret, the hedged signer and the signer on uniform nonces give values that differ by the
  advantage of one written distinguisher against `F` as a pseudorandom function keyed by `K`, up to `q² / |rnd|` for `q`
  requests, the chance of a repeated `rnd`.
* `KnownClaim`, an identity that no other claim uses. With `K` known to the game, they differ by the sum over requests of the advantages of written
  distinguishers against `F` keyed by `rnd` alone.
* `TransferClaim`. So the premises of part (i), read for the hedged signer with attackers that do not read the seeds,
  give the premises for the signer on uniform nonces, with the extraction and forging errors each larger by the terms
  of `SwapClaim`.
  The extractor for uniform nonces draws the other signers' seeds itself. `HidesClaim` carries hiding, for set-ups that
  ask the signer nothing.
* `Mldsa65Claim`. Part (i) at ML-DSA-65 then holds for extraction and strong unforgeability read for the hedged signer, with
  completeness read for uniform nonces.

FIPS 204 derives `K` with the key from one seed. Here `K` is drawn apart; `Fips204.Main.fixedForward` treats that
derivation for the forging game alone, so extraction and hiding stay read for drawn keys. The statements hold for any `F`,
and an advantage is small only as an assumption on `F` and the written program. No claim shows that the standard's signer
is `hedged (stock ..) F` for a written `F`. For it `a` joins two assumptions, SHAKE256 keyed by `K` and ExpandMask as a
generator, on an answer of `L` blocks of 3,200 bytes.

What is left out: the deterministic signer, for which `rnd` has one value and `SwapClaim` says nothing (`Witness/Toys.lean`),
a hedged form of part (ii) (part (iii) is in `Hidden/Statement.lean`), set-ups that ask the signer in part (i), running time and quantum programs.
`Witness/Mldsa.lean` meets all premises of `Mldsa65Claim` for every `F`, a constant one too, in a class whose only forgers are the two written ones, so `a` need not constrain `F` if the
extractor only copies a signature. -/
noncomputable section
namespace LowerBounds.Trapdoor.Hedged
open Classical Function Common

/-- The signer's answer as a function of key, message and nonces `N`, and the digest `D` that the hedged signer hashes. -/
structure Nonced (Γ : Scheme) (N D : Type) where
  digest : Γ.SK → Bytes → D
  answer : Γ.SK → Bytes → N → Option Γ.Sig
/-- The signer draws its nonces uniformly and answers by `answer`. -/
def Nonced.Exact {Γ : Scheme} {N D : Type} [Fintype N] [Nonempty N] (ν : Nonced Γ N D) : Prop :=
  ∀ sk m, distr (Γ.sign sk m) = (unif N).map (ν.answer sk m)

variable {Γ : Scheme} {N D K Rnd : Type} [Fintype N] [Nonempty N] [Fintype K] [Nonempty K] [Fintype Rnd] [Nonempty Rnd]
/-- The hedged signer: a seed `K` joins the secret key, and a call draws `rnd` and takes the nonces `F K (rnd, digest)`. -/
abbrev hedged (ν : Nonced Γ N D) (F : K → Rnd × D → N) : Scheme where
  PK := Γ.PK
  SK := Γ.SK × K
  Sig := Γ.Sig
  keygen := do
    let k ← Γ.keygen
    pure (k.1, k.2, ← sample (unif K))
  sign sk m := do
    let r ← sample (unif Rnd)
    pure (ν.answer sk.1 m (F sk.2 (r, ν.digest sk.1 m)))
  verify := Γ.verify

/-- The signing oracle's log. -/
abbrev Log (Γ : Scheme) := List (Bytes × Option Γ.Sig)
/-- A game that asks one signer for signatures: it draws a setting, runs a program beside the signer of one key, and
judges the result with the log. -/
structure Game (Γ : Scheme) where
  Z : Type
  first : PMF Z
  key : Z → Γ.SK
  A : Type
  play : Z → Asks Γ A
  judge : Z → A × Log Γ → PMF Prop
namespace Game
variable (G : Game Γ)
/-- The value beside the signer on uniform nonces. -/
def uniform : ℝ := ((G.first.bind fun z => (distr ((G.play z).serve (Γ.oracle (G.key z)) [])).bind (G.judge z)) True).toReal
/-- The value beside the hedged signer with a seed that the game does not see. -/
def hidden (ν : Nonced Γ N D) (F : K → Rnd × D → N) : ℝ := (((unif K).bind fun κ => G.first.bind fun z =>
  (distr ((G.play z).serve ((hedged ν F).oracle (G.key z, κ)) [])).bind (G.judge z)) True).toReal
/-- The value beside the hedged signer with the seed `seed z`, which the game may read. -/
def known (ν : Nonced Γ N D) (F : K → Rnd × D → N) (seed : G.Z → K) : ℝ := ((G.first.bind fun z =>
  (distr ((G.play z).serve ((hedged ν F).oracle (G.key z, seed z)) [])).bind (G.judge z)) True).toReal
end Game

/-! ## The distinguishers -/

/-- The signing oracle that takes the nonces of request number `i` on the digest `d` from `src i d`. -/
def sourced {Q : Type} {R : Q → Type} (ν : Nonced Γ N D) (src : ℕ → D → Prog Q R N) (sk : Γ.SK) :
    (x : Empty ⊕ Bytes) → Log Γ → Prog Q R (Two (fun _ => Unit) (fun _ => Option Γ.Sig) x × Log Γ)
  | .inl e, _ => e.elim
  | .inr m, log => (fun y => (ν.answer sk m y, (m, ν.answer sk m y) :: log)) <$> src log.length (ν.digest sk m)
/-- The game with its nonces from a source. -/
def Game.withSource {Q : Type} {R : Q → Type} (G : Game Γ) (ν : Nonced Γ N D) (src : G.Z → ℕ → D → Prog Q R N) :
    Prog Q R Prop := do
  let z ← sample G.first
  let r ← (G.play z).serve (sourced ν (src z) (G.key z)) []
  sample (G.judge z r)
/-- Programs that call a function from `X` to nonces. -/
abbrev Asked (X N : Type) := Prog (Empty ⊕ X) (Two (fun _ => Unit) fun _ => N)
namespace Game
variable (G : Game Γ) (ν : Nonced Γ N D) (F : K → Rnd × D → N)
/-- The distinguisher for `F` keyed by `K`: it plays the game, and takes each request's nonces from the oracle at a fresh
`rnd` and the digest. -/
def byKey : Asked (Rnd × D) N Prop := G.withSource ν fun _ _ d => do
  let r ← sample (unif Rnd)
  (call (Sum.inr (r, d)) : Asked (Rnd × D) N N)
/-- Its advantage. -/
def advantage : ℝ := prf Env.closed (fun κ x => (pure (F κ x) : Prog Empty (fun _ => Unit) N)) (G.byKey ν)
/-- The distinguisher for `F` keyed by `rnd` at request `j`: earlier requests get uniform nonces, request `j` asks the oracle
at the seed and the digest, and later requests are hedged. -/
def byRnd (seed : G.Z → K) (j : ℕ) : Asked (K × D) N Prop := G.withSource ν fun z i d =>
  if i < j then sample (unif N) else if i = j then (call (Sum.inr (seed z, d)) : Asked (K × D) N N)
    else (fun r => F (seed z) (r, d)) <$> sample (unif Rnd)
/-- Its advantage. -/
def advantageRnd (seed : G.Z → K) (j : ℕ) : ℝ :=
  prf Env.closed (fun r (x : K × D) => (pure (F x.1 (r, x.2)) : Prog Empty (fun _ => Unit) N)) (G.byRnd ν F seed j)
end Game

/-! ## The games of the premises -/

/-- Strong forgery as a game. -/
def forgery (B : Γ.Forger (Bytes × Γ.Sig)) : Game Γ where
  Z := Γ.PK × Γ.SK
  first := distr Γ.keygen
  key := Prod.snd
  A := Bytes × Γ.Sig
  play k := B k.1
  judge k r := distr do
    let v ← Γ.verify k.1 r.1.1 r.1.2
    pure (v ∧ (r.1.1, some r.1.2) ∉ r.2)

variable {u : ℕ}
/-- A merge of signatures of the hedged signer: everything but the signer is as in `S`. -/
abbrev lift (S : Merge Γ u) (ν : Nonced Γ N D) (F : K → Rnd × D → N) : Merge (hedged ν F) u :=
  ⟨S.msg, S.X, S.A, S.oracle, S.PP, S.setup, S.Y, S.inner, S.Out, S.outer, S.verify⟩
section Lifted
variable {S : Merge Γ u} {ν : Nonced Γ N D} {F : K → Rnd × D → N}
/-- An attacker that does not read the seeds. -/
def blind (B : S.Attacker) : (lift S ν F).Attacker := fun w => B (fun i => ((w.1 i).1, (w.1 i).2.1), w.2)
/-- The extractor for uniform nonces: it draws the other signers' seeds itself and runs `E`. -/
def plain {j : Fin u} (E : Extractor (lift S ν F) j) : Extractor S j where
  St := E.St
  start pks sks := do
    let κ ← sample (each u fun _ => unif K)
    E.start pks fun i h => (sks i h, κ i)
  answer := E.answer
  finish := E.finish
/-- The extraction game beside the attacker `B`, with the keys and all seeds as the setting. -/
def extraction {j : Fin u} (E : Extractor (lift S ν F) j) (B : S.Attacker) : Game Γ where
  Z := (Fin u → Γ.PK × Γ.SK) × (Fin u → K)
  first := (keys Γ u).bind fun k => (each u fun _ => unif K).map fun κ => (k, κ)
  key z := (z.1 j).2
  A := Γ.Sig
  play z := (E.start (fun i => (z.1 i).1) fun i _ => ((z.1 i).2, z.2 i)).bind fun a =>
    ((B (z.1, a.1)).serve E.answer a.2).bind fun o => E.finish o.2 o.1
  judge z r := distr do
    let v ← Γ.verify (z.1 j).1 (S.msg j) r.1
    pure (v ∧ S.msg j ∉ r.2.map Prod.fst)
end Lifted

/-! ## The claims -/

/-- **A seed that the game does not see.** -/
def SwapClaim : Prop :=
  ∀ {Γ : Scheme} {N D K Rnd : Type} [Fintype N] [Nonempty N] [Fintype K] [Nonempty K] [Fintype Rnd] [Nonempty Rnd]
    (G : Game Γ) (ν : Nonced Γ N D) (F : K → Rnd × D → N) (q : ℕ), ν.Exact → (∀ z, (G.play z).Calls Sum.isRight q) →
    |G.hidden ν F - G.uniform - G.advantage ν F| ≤ q ^ 2 / Fintype.card Rnd
/-- **A seed that the game may read.** -/
def KnownClaim : Prop :=
  ∀ {Γ : Scheme} {N D K Rnd : Type} [Fintype N] [Nonempty N] [Fintype K] [Nonempty K] [Fintype Rnd] [Nonempty Rnd]
    (G : Game Γ) (ν : Nonced Γ N D) (F : K → Rnd × D → N) (seed : G.Z → K) (q : ℕ), ν.Exact →
    (∀ z, (G.play z).Calls Sum.isRight q) →
    G.known ν F seed - G.uniform = ∑ j ∈ Finset.range q, G.advantageRnd ν F seed j
/-- **The premises carry over.** Read extraction and strong unforgeability for the hedged signer, and completeness for
the signer on uniform nonces. If the written distinguishers have advantage at most `a`, the extractors that draw the
other seeds themselves meet the premises for the signer on uniform nonces. -/
def TransferClaim : Prop :=
  ∀ {Γ : Scheme} {N D K Rnd : Type} [Fintype N] [Nonempty N] [Fintype K] [Nonempty K] [Fintype Rnd] [Nonempty Rnd]
    {u : ℕ} (S : Merge Γ u) (ν : Nonced Γ N D) (F : K → Rnd × D → N) (C : Efficient S)
    (E : (j : Fin u) → Extractor (lift S ν F) j) (q : ℕ) (δ δ' φ a : ℝ), ν.Exact → C.Closed →
    (∀ j, C.extractor (plain (E j))) → 1 - δ ≤ S.accept S.honest →
    (∀ j B, C.attacker B → (lift S ν F).accept (blind B) - δ' ≤ (E j).extract (blind B)) →
    (∀ B, C.forger B → (hedged ν F).suf Env.closed B ≤ φ) →
    (∀ j B, C.attacker B → (∀ z, ((extraction (E j) B).play z).Calls Sum.isRight q) ∧
      |(extraction (E j) B).advantage ν F| ≤ a) →
    (∀ B, C.forger B → (∀ pk, (B pk).Calls Sum.isRight q) ∧ |(forgery B).advantage ν F| ≤ a) →
    Premises C (fun j => plain (E j)) δ (δ' + a + q ^ 2 / Fintype.card Rnd) (φ + a + q ^ 2 / Fintype.card Rnd)
/-- **Hiding carries over**, for set-ups that ask the signer nothing. -/
def HidesClaim : Prop :=
  ∀ {Γ : Scheme} {N D K Rnd : Type} [Fintype N] [Nonempty N] [Fintype K] [Nonempty K] [Fintype Rnd] [Nonempty Rnd]
    {u : ℕ} (S : Merge Γ u) (ν : Nonced Γ N D) (F : K → Rnd × D → N) (E : (j : Fin u) → Extractor (lift S ν F) j) (ε : ℝ),
    (∀ j pks sks, ((E j).start pks sks).Calls Sum.isRight 0) → Hides E ε → Hides (fun j => plain (E j)) ε

/-! ## ML-DSA-65 -/

/-- The stock signer of `LowerBounds.Trapdoor.mldsa` with its nonces for all `L` passes as one value: the first pass that is
accepted on the nonces, and the digest `μ`. -/
def stock (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) :
    Nonced (mldsa H expandA full L) (Fin L → Retrieval.Block) Bytes where
  digest sk m := take 64 (H (take 64 (H (PK.of sk.1 (image sk.1.2 sk.2)).encode) ++ m))
  answer sk m pad := (Retrieval.firstPass (fun b => Retrieval.attemptOn H sk m (Retrieval.nonce b)) 0 L pad).map Prod.fst
/-- **The stock signer is nonced.** -/
def ExactClaim : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ), (stock H expandA full L).Exact
/-- **Part (i) at ML-DSA-65 for the hedged signer.** Let the signer give up after at most 1,024 attempts, let extraction and strong unforgeability be read for the hedged
signer with 32 bytes `rnd`, and completeness for uniform nonces,
with `a` bounding the advantages of the written distinguishers, and let all errors, with `2 (a + q² / 2^256)` for `q` requests, sum to at most `2^-19`. If the set-ups
hide the signer and ask the signer nothing, the inner proof carries 25,589.95 bits for each private signer. -/
def Mldsa65Claim : Prop :=
  ∀ {u : ℕ} {K : Type} [Fintype K] [Nonempty K] (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ)
    (F : K → (Fin 32 → Fin 256) × Bytes → Fin L → Retrieval.Block) (S : Merge (mldsa H expandA full L) u) [Fintype S.Y]
    [Nonempty S.Y] (C : Efficient S) (E : (j : Fin u) → Extractor (lift S (stock H expandA full L) F) j) (q : ℕ)
    (δ δ' φ a ε : ℝ), L ≤ 1024 → C.Closed → (∀ j, C.extractor (plain (E j))) → 1 - δ ≤ S.accept S.honest →
    (∀ j B, C.attacker B → (lift S (stock H expandA full L) F).accept (blind (ν := stock H expandA full L) (F := F) B) - δ' ≤
      (E j).extract (blind (ν := stock H expandA full L) (F := F) B)) →
    (∀ B, C.forger B → (hedged (stock H expandA full L) F).suf Env.closed B ≤ φ) →
    (∀ j B, C.attacker B → (∀ z, ((extraction (E j) B).play z).Calls Sum.isRight q) ∧
      |(extraction (E j) B).advantage (stock H expandA full L) F| ≤ a) →
    (∀ B, C.forger B → (∀ pk, (B pk).Calls Sum.isRight q) ∧ |(forgery B).advantage (stock H expandA full L) F| ≤ a) →
    (∀ j pks sks, ((E j).start pks sks).Calls Sum.isRight 0) → Hides E ε →
    δ + δ' + φ + 2 * (a + q ^ 2 / 2 ^ 256) + ε ≤ 1 / 2 ^ 19 → 25589.95 * u ≤ Real.logb 2 (Fintype.card S.Y)

end LowerBounds.Trapdoor.Hedged
