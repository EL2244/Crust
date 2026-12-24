import Stateless.Statement.Listed
/-! # Sessions show true values alone

This file states Lemma 5 for the part of a session that follows its rounding (steps 6 to 9), for the tags and for the rule
on lists and facts, and composes it with `Statement.Listed` into Theorem 1.

**What is ideal, and so outside the claim.**
* Key generation, and the pseudorandom function under the seed that the corrupt party `J` lacks, which is a random
  function here. Cookies and directed MACs: nobody forges one. So the terms of the bound of proofs/stateless-four.md for the PRF, for the
  second hash and for the proofs do not appear.
* Steps 1 to 5 of a session (the adder on masks for each view, and the distributed proofs). A session gives its honest
  evaluators the true `g` or `w₁`, or nothing. `J` learns from these steps only `g` or `w₁` and its own item tags, and it
  learns nothing from a session that does not pass step 5. The game has no request to a single party in these steps.
  So the threshold (two honest parties answer before a message is approved), runs that one honest party answers alone,
  and copies, resets and false views of these steps are assumed safe here, and not shown safe.
* Links between honest parties, which the design encrypts and authenticates. They are authentic: the receiver hears what
  the sender would send in that session, or nothing. They are secret in steps 1 to 5 and in key generation. In particular `J` never sees the item tags that a
  dealer gives an honest prover, or the key tags that an honest prover stores, for the verifier `J`. These must stay
  secret: `J` holds their keys, so each such tag would show it nine linear values of the piece that it lacks.
* False tags from a corrupt dealer make an honest evaluator stop, which the adversary also gets by dropping a message, so
  an honest prover's tag is the right one here. A fact on `g` carries no value here, and honest parties read the true `g`
  of a nonce. So a false `g` from a party outside the session, and the coordinator's rule that takes a fact's value from
  the session's own reports, are outside the claim too.

**No state, in steps 6 to 9.** Every value that an honest party reads is a function of the seeds and of the labels `μ`, `ν`
and `a`, and each step below is a function of its request. The adversary may repeat a request, change it, and run sessions
in any roles and order. The game's state only stands for what a request can prove: the sessions that passed step 5, and
the cookies.

**Where the adversary gets more than in the design.** It names its three pieces of the key and of every item, and the tag
keys that it shares, after it sees `ρ` and `t`. It sees all messages of steps 6 to 9 in the clear, in every role. It may ask
an honest verifier to check any list of claims, and learns how many pass in order (`check`), where the design shows only
the reason of a refusal and not which tag failed. Lists have no cap on their length.

**Refusals.** A refused step shows no reason here. A request of the design that shows its reason takes a check and a step,
so the count `n` of the claims is up to twice the design's count of requests. At step 9 the tests of divisibility, of
UseHint and of Verify read the dither and the mask of the piece that `J` lacks. A reason is safe there only because the
design tests (T3) before them, so they run only on an attempt whose release is due. The order of these tests is outside
the claim (`Sound9` is one conjunction).

**Approval.** A message is approved once a session on it passes step 5. A session has three distinct members, so two or
more are honest, and by the ideal steps all of them answer before step 5 passes. The design approves `μ` once two honest
parties have answered on it, which under this premise comes no later. Approval is by the formatted message.

**The cap.** The loss grows with the count of attempts that a run settles (`settledCount`). `Unique` bounds the chance of a
win in a run whose count is at most `N`. `UniqueTail` removes this condition at the price of the chance that the count passes
`N`. No claim bounds that chance for a small `N`: the design's mean of about 89 attempts a message needs its caps on lists and
a random hash. `UniqueAll` takes the cap that holds in every run, `2^20` for each request that starts a session for attempts.

**The cost of the simulator.** It runs the forger once. For each request it reads the list (1024 nonces with intervals of up
to 1024 attempts), asks the game of listed values for each nonce and attempt that it has not yet been shown, and draws 396
elements of `ℤ/q` for each item whose masks a session reads for the first time. An answered ask is made once. An ask that
the game refuses, as in a run past the cap, repeats at later requests and does not call the signer; a request makes at most
`2^20` asks for attempts. The values that the forger names are functions on labels; the game and the
reductions evaluate them only at the labels of requests, and this work is the forger's own. -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

/-- An index of a nonce or of an attempt, below 1024. -/
abbrev Index := Fin 1024
/-- An attempt `(ν, a)`. -/
abbrev Item := Index × Index
/-- `μ` as a label of 64 bytes. -/
def label (mu : Bytes) : Dig := fun i => mu.getD i 0
/-- The four pieces of every nonce and attempt of every label. -/
abbrev Pieces := Dig → Index → (Party → NoncePiece) × (Index → Party → AttemptPiece)
/-- The eleven polynomials of `(ψ, ψ')`. -/
abbrev Poly := Fin 5 ⊕ Fin 6
/-- A value of `(ψ, ψ')`, or of a key piece, by polynomials. -/
abbrev Polys := Poly → Fin 256 → Fq
/-- A pair of vectors, by polynomials. -/
def polys (x : Vec 5 Fq) (y : Vec 6 Fq) : Polys
  | .inl p => fun k => x (finProdFinEquiv (p, k))
  | .inr p => fun k => y (finProdFinEquiv (p, k))
/-- The part `ψ` of a value. -/
def Polys.resp (v : Polys) : Vec 5 Fq := fun i => v (.inl i.divNat) i.modNat
/-- The part `ψ'` of a value. -/
def Polys.low (v : Polys) : Vec 6 Fq := fun k => v (.inr k.divNat) k.modNat
/-- The five polynomials of `ψ` and the six of `ψ'`. -/
def respPolys : Finset Poly := {p | p.isLeft}
def lowPolys : Finset Poly := {p | p.isRight}

/-! ## Tags -/

/-- A tag: nine elements of `ℤ/q`. -/
abbrev Tag := Fin 9 → Fq
/-- The keys under which one prover proves to one verifier, from the seed that the prover lacks: `χ_p` and `K_{p,k}` for each
polynomial `p`, and a mask for each label, item and polynomial. -/
abbrev TagKey := (Poly → Fin 9 → Fin 256 → Fq) × (Poly → Fin 256 → Tag) × (Dig → Item → Poly → Tag)
/-- `χ_p v`. -/
def applyChi (κ : TagKey) (p : Poly) (v : Fin 256 → Fq) : Tag := fun r => ∑ k, κ.1 p r k * v k
/-- A claimed value on a set of polynomials of one item, with one tag for the set. -/
structure Claim where (ps : Finset Poly) (val : Polys) (tag : Tag)
/-- The item whose mask a tag on polynomial `p` of item `i` reads: attempt 0 of its nonce for a polynomial of `ψ`, so that
all attempts of a nonce share one tag on `ξ`, and the item itself for a polynomial of `ψ'`. -/
def maskAt (i : Item) (p : Poly) : Item := if p.isLeft then (i.1, 0) else i
/-- The tag that the verifier expects: `Σ_p (χ_p v_p + K_{maskAt i p, p} + Σ_k c_k K_{p,k})`. -/
def expectedTag (κ : TagKey) (l : Dig) (i : Item) (c : Fin 256 → ℤ) (ps : Finset Poly) (v : Polys) : Tag :=
  ∑ p ∈ ps, (applyChi κ p (v p) + κ.2.2 l (maskAt i p) p + ∑ k, (c k : Fq) • κ.2.1 p k)
/-- A key piece modulo `q`. -/
abbrev KeyPiece := Vec 5 Fq × Vec 6 Fq
/-- `(8 c s_{1,W}, -16 c s_{2,W})` for a key piece. -/
def keyPart (c : Fin 256 → ℤ) (s : KeyPiece) : Polys := polys (8 • scale c s.1) (-(16 • scale c s.2))
/-- `(ξ_W, ξ'_W) = (X_W, X'_W) mod q` for the pieces of an item. -/
def itemPart (A : Mat) (x : NoncePiece) (p : AttemptPiece) : Polys :=
  polys (fun i => ((x i).val : Fq)) fun k => ((x'Of A x (maskImage A p) p.2.2 k).val : Fq)
/-- The key tags `U_{p,k} = χ_p (8 X^k s_{1,W} or -16 X^k s_{2,W})_p + K_{p,k}` that a prover stores for the verifier `W`. -/
def keyTags (κ : TagKey) (s : KeyPiece) : Poly → Fin 256 → Tag :=
  fun p k => applyChi κ p (keyPart (Pi.single k 1) s p) + κ.2.1 p k
/-- The item tags `χ_p ξ_p + K_{maskAt i p, p}` that the dealer gives a prover: on a polynomial of `ξ` one for each nonce,
and on one of `ξ'` one for each attempt. -/
def itemTags (κ : TagKey) (l : Dig) (i : Item) (ξ : Polys) : Poly → Tag :=
  fun p => applyChi κ p (ξ p) + κ.2.2 l (maskAt i p) p

/-! ## Sessions and facts -/

/-- A session for attempts: its formatted message, its roles, and one interval `[lo, hi)` of attempts for each listed nonce.
A session for nonces reads the listed nonces alone. -/
structure Session where (msg : Bytes) (D E₁ E₂ : Party) (items : Index → Option (ℕ × ℕ))
/-- The roles are three distinct parties. -/
def Session.Distinct (S : Session) : Prop := S.D ≠ S.E₁ ∧ S.D ≠ S.E₂ ∧ S.E₁ ≠ S.E₂
/-- The attempt is listed. -/
def Session.Lists (S : Session) (i : Item) : Prop := ∃ r ∈ S.items i.1, r.1 ≤ i.2 ∧ (i.2 : ℕ) < r.2
/-- The facts on which cookies are given: `g` of `ν` is known (the fact holds no value); `(ν, a)` failed (T1) or (T2); `ν` failed,
on (T3) or in its last attempt. -/
inductive Fact | rounded (ν : Index) | failedAttempt (i : Item) | failedNonce (ν : Index)
/-- The cookies that honest parties gave, each with its giver and label. -/
abbrev Cookies := Set (Party × Dig × Fact)
section Facts
variable (J : Party) (C : Cookies) (l : Dig) (S : Session) (e : Party)
/-- The evaluator `e` takes a fact on its own cookie, or on directed MACs of both other members of the session. An honest
member vouches for its own cookies alone, and `J` vouches for anything. -/
def Takes (f : Fact) : Prop := (e, l, f) ∈ C ∨ ∀ o ∈ ({S.D, S.E₁, S.E₂} : Finset Party), o ≠ e → o = J ∨ (o, l, f) ∈ C
/-- The rule on lists: `g` of each listed nonce, the failure of all attempts below its interval, and the failure of each
unlisted nonce below a listed one. -/
def FactsHold : Prop := ∀ ν : Index,
  (∀ r ∈ S.items ν, Takes J C l S e (.rounded ν) ∧ ∀ a : Index, (a : ℕ) < r.1 → Takes J C l S e (.failedAttempt (ν, a))) ∧
  (S.items ν = none → (∃ ν' > ν, (S.items ν').isSome) → Takes J C l S e (.failedNonce ν))
end Facts

/-! ## Steps 6 to 9 -/

/-- All that honest evaluators read on one label. The game fills it with true values, and the simulator with listed ones. -/
structure Values where
  /-- `g` of a nonce, and `w₁` of an attempt. -/
  (g : Index → Vec 5 (ZMod 8)) (w1 : Item → Vec 6 (ZMod 16))
  /-- `(ψ, ψ')` of an attempt, and the summand `(ψ_W, ψ'_W)` that party `W` lacks. -/
  (total : Item → Polys) (part : Party → Item → Polys)
  /-- The dither `u_W` and the mask `m_W` of piece `W`. -/
  (opens : Party → Item → Vec 5 (ZMod 8) × Vec 5 ℤ)
  /-- The tag that an honest prover `P` sends to `W` on a set of polynomials, and the check that an honest `W` makes. -/
  (tag : Party → Party → Item → Finset Poly → Tag) (ok : Party → Party → Item → Claim → Prop)
/-- A message of step 6 or 7: a claim for some items. -/
abbrev Claims := Item → Option Claim
/-- A message of step 8: a claim on `ψ`, with a dither and a mask on a final pass. These two carry no tag. -/
abbrev Finals := Item → Option (Claim × Option (Vec 5 (ZMod 8) × Vec 5 ℤ))
/-- The first polynomial of `ψ'` in which (T1) fails. -/
def firstLow (v : Vec 6 Fq) : Option (Fin 6) :=
  (List.finRange 6).find? fun p => decide (∃ k : Fin 256, ¬ InLowWindow (v (finProdFinEquiv (p, k))))
/-- The first polynomial of `ψ` in which (T3) fails. -/
def firstResp (v : Vec 5 Fq) : Option (Fin 5) :=
  (List.finRange 5).find? fun p => decide (∃ k : Fin 256, ¬ InResponseWindow (v (finProdFinEquiv (p, k))))
/-- The other evaluator of a session. -/
def Session.other (S : Session) (W : Party) : Party := if W = S.E₁ then S.E₂ else S.E₁
/-- The count of leading claims of a list that are on listed attempts and whose tags the verifier `W` takes from the other
evaluator. -/
def okCount (V : Values) (S : Session) (W : Party) (l : List (Item × Claim)) : ℕ :=
  (l.takeWhile fun x => decide (S.Lists x.1 ∧ V.ok (S.other W) W x.1 x.2)).length

section Steps
variable (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (V : Values) (S : Session)
/-- The challenge of an attempt. -/
def chal (i : Item) : Fin 256 → ℤ := cOf H (muOf H pk S.msg) (V.w1 i)
/-- The true claim of the prover `P` on the summand that `W` lacks. -/
def claimOf (P W : Party) (i : Item) (ps : Finset Poly) : Claim :=
  ⟨ps, fun p => if p ∈ ps then V.part W i p else 0, V.tag P W i ps⟩
/-- The value of `(ψ, ψ')` that `W` finds when it adds a claimed summand to those that it holds. -/
def seen (W : Party) (i : Item) (cl : Claim) : Polys := fun p => V.total i p - V.part W i p + cl.val p
/-- Step 6: `E₂` sends `ψ'_{E₁}` with its tag for each listed attempt. -/
def send6 : Claims := fun i => if S.Lists i then some (claimOf V S.E₂ S.E₁ i lowPolys) else none
/-- `E₁` takes a message of step 6 if each listed attempt has a claim on `ψ'` whose tag holds. -/
def Takes6 (m6 : Claims) : Prop := ∀ i, S.Lists i → ∃ cl ∈ m6 i, cl.ps = lowPolys ∧ V.ok S.E₂ S.E₁ i cl
/-- `ψ'` as `E₁` finds it. -/
def low6 (m6 : Claims) (i : Item) : Vec 6 Fq := (m6 i).elim 0 fun cl => (seen V S.E₁ i cl).low
/-- The attempt passes (T1) and (T2) as `E₁` finds it. -/
def Pass7 (m6 : Claims) (i : Item) : Prop := PassesLow t (chal H pk V S i) (V.w1 i) (low6 V S m6 i)
/-- The attempt is listed, and no listed attempt before it on its nonce has the property `O`. -/
def UpTo (O : Item → Prop) (i : Item) : Prop := S.Lists i ∧ ∀ a < i.2, S.Lists (i.1, a) → ¬ O (i.1, a)
/-- Step 7: for each nonce `E₁` sends, for each failing attempt, `ψ'_{E₂}` on the first polynomial in which (T1) fails, or
on all six if only (T2) fails; `ψ'_{E₂}` and `ψ_{E₂}` of the first passing attempt; and nothing for later ones. A pass carries
one tag on all eleven polynomials, the sum of the design's two tags (one on `ψ'` and one on `ψ`). Nothing is lost: the
adversary names the keys of honest provers, so it forms both of their tags from the values shown, and `check` tests the two
tags of `J` apart. -/
def send7 (m6 : Claims) : Claims := fun i => if UpTo S (Pass7 H pk t V S m6) i then
  some (claimOf V S.E₁ S.E₂ i (if Pass7 H pk t V S m6 i then univ else
    (firstLow (low6 V S m6 i)).elim lowPolys fun p => {.inr p})) else none
/-- The facts on which `E₁` gives cookies at step 7: the failure of each failing attempt, and of its nonce if it is the
last attempt. -/
def facts7 (m6 : Claims) : Set Fact :=
  {f | ∃ i, UpTo S (Pass7 H pk t V S m6) i ∧ ¬ Pass7 H pk t V S m6 i ∧
    (f = .failedAttempt i ∨ (f = .failedNonce i.1 ∧ (i.2 : ℕ) = 1023))}
/-- The message of step 7 opens the attempt: its claim covers all eleven polynomials. -/
def Opens (m7 : Claims) (i : Item) : Prop := ∃ cl ∈ m7 i, cl.ps = univ
/-- `E₂` takes a message of step 7 if each listed attempt up to the first that opens has a claim whose tag holds, and which
shows a pass of (T1) and (T2) if it opens, and else a failure: of (T1) in a claimed polynomial, or of (T2) on all six. -/
def Takes7 (m7 : Claims) : Prop := ∀ i, UpTo S (Opens m7) i → ∃ cl ∈ m7 i, V.ok S.E₁ S.E₂ i cl ∧
  let v := (seen V S.E₂ i cl).low
  if cl.ps = univ then PassesLow t (chal H pk V S i) (V.w1 i) v
  else (∃ k : Fin (6 * 256), Sum.inr k.divNat ∈ cl.ps ∧ ¬ InLowWindow (v k)) ∨
    (lowPolys ⊆ cl.ps ∧ ¬ FewHints t (chal H pk V S i) (V.w1 i) v)
/-- The attempt fails (T3) as `E₂` finds it. -/
def Fails8 (m7 : Claims) (i : Item) : Prop := ∃ cl ∈ m7 i, ∃ k, ¬ InResponseWindow ((seen V S.E₂ i cl).resp k)
/-- Each listed nonce below `ν` has failed in this session: its opened attempt fails (T3), or none opened and its interval
reaches the last attempt. The unlisted ones have failed by the rule on lists. -/
def LowerFailed (O F : Item → Prop) (ν : Index) : Prop := ∀ ν' < ν, ∀ r ∈ S.items ν',
  (∃ a, UpTo S O (ν', a) ∧ O (ν', a) ∧ F (ν', a)) ∨ ((∀ a, S.Lists (ν', a) → ¬ O (ν', a)) ∧ 1024 ≤ r.2)
/-- `ψ` as `E₂` finds it from the message of step 7. -/
def resp8 (m7 : Claims) (i : Item) : Vec 5 Fq := (m7 i).elim 0 fun cl => (seen V S.E₂ i cl).resp
/-- Step 8: for an opened attempt `E₂` sends `ψ_{E₁}` on the first polynomial in which (T3) fails, if one does; all of `ψ_{E₁}`,
`u_{E₁}` and `m_{E₁}` if (T3) passes and all lower nonces have failed; and else nothing, since the pass waits. -/
def send8 (m7 : Claims) : Finals := fun i =>
  if UpTo S (Opens m7) i ∧ Opens m7 i then
    if Fails8 V S m7 i then
      some (claimOf V S.E₂ S.E₁ i ((firstResp (resp8 V S m7 i)).elim respPolys fun p => {.inl p}), none)
    else if LowerFailed S (Opens m7) (Fails8 V S m7) i.1 then some (claimOf V S.E₂ S.E₁ i respPolys, some (V.opens S.E₁ i))
    else none
  else none
/-- The facts on which `E₂` gives cookies at step 8: the failure of each attempt that did not open, and of its nonce if it
is the last attempt, and the failure of the nonce of an opened attempt that fails (T3). -/
def facts8 (m7 : Claims) : Set Fact := {f | ∃ i, UpTo S (Opens m7) i ∧
  ((¬ Opens m7 i ∧ (f = .failedAttempt i ∨ (f = .failedNonce i.1 ∧ (i.2 : ℕ) = 1023))) ∨
    (f = .failedNonce i.1 ∧ Opens m7 i ∧ Fails8 V S m7 i))}
/-- The attempt fails (T3) in a polynomial that the message of step 8 claims, as `E₁` finds it. -/
def Fails9 (m8 : Finals) (i : Item) : Prop :=
  ∃ e ∈ m8 i, ∃ k : Fin (5 * 256), Sum.inl k.divNat ∈ e.1.ps ∧ ¬ InResponseWindow ((seen V S.E₁ i e.1).resp k)
/-- `E₁` takes a message of step 8 if each entry on an opened attempt has a tag that holds and shows a failure of (T3) or is a
final claim on all of `ψ`, and no entry is missing for an opened attempt whose lower nonces have all failed. -/
def Takes8 (m6 : Claims) (m8 : Finals) : Prop := ∀ i, UpTo S (Pass7 H pk t V S m6) i → Pass7 H pk t V S m6 i →
  (∀ e ∈ m8 i, V.ok S.E₂ S.E₁ i e.1 ∧ (Fails9 V S m8 i ∨ (e.1.ps = respPolys ∧ e.2.isSome))) ∧
    (LowerFailed S (Pass7 H pk t V S m6) (Fails9 V S m8) i.1 → (m8 i).isSome)
/-- Step 9: on a final pass `E₁` forms `z` and the hints, and outputs the triple if Verify accepts. -/
def send9 (m6 : Claims) (m8 : Finals) : Item → Option Sig := fun i =>
  match m8 i with
  | some (cl, some (u, m)) =>
    let σ := signature A t (ctOf H (muOf H pk S.msg) (V.w1 i)) (chal H pk V S i) (V.g i.1)
      (V.w1 i, low6 V S m6 i, (seen V S.E₁ i cl).resp) (ditherSum (update (fun j => (V.opens j i).1) S.E₁ u))
      (fun k => ∑ j, update (fun j => (V.opens j i).2) S.E₁ m j k)
    if UpTo S (Pass7 H pk t V S m6) i ∧ Pass7 H pk t V S m6 i ∧ cl.ps = respPolys ∧ ¬ Fails9 V S m8 i ∧
      LowerFailed S (Pass7 H pk t V S m6) (Fails9 V S m8) i.1 ∧
      LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash H) 55 pk S.msg σ) True = 1 then some σ else none
  | _ => none
/-- The signature that `E₁` forms at step 9 from a final claim `cl` on `ψ_{E₁}` with the dither `u` and the mask `m`. -/
def sig9 (m6 : Claims) (i : Item) (cl : Claim) (u : Vec 5 (ZMod 8)) (m : Vec 5 ℤ) : Sig :=
  signature A t (ctOf H (muOf H pk S.msg) (V.w1 i)) (chal H pk V S i) (V.g i.1)
    (V.w1 i, low6 V S m6 i, (seen V S.E₁ i cl).resp) (ditherSum (update (fun j => (V.opens j i).1) S.E₁ u))
    (fun k => ∑ j, update (fun j => (V.opens j i).2) S.E₁ m j k)
/-- The checks that `E₁` makes at step 9 on a final claim whose tag holds and whose lower nonces have failed: the mask lies in
`[-126, 125]`, `ψ` passes (T3), `ψ + g - U` is divisible by 8, UseHint on `A z - c t₁ 2^d` gives `w₁`, and the stock verifier
accepts the signature. A final claim that fails one of them refuses the whole step, with no reason shown. The last three
tests read the piece that `J` lacks, so a party that shows reasons must test (T3) first. -/
def Sound9 (m6 : Claims) (m8 : Finals) : Prop := ∀ i cl u m, m8 i = some (cl, some (u, m)) →
  UpTo S (Pass7 H pk t V S m6) i → Pass7 H pk t V S m6 i → V.ok S.E₂ S.E₁ i cl → cl.ps = respPolys →
  LowerFailed S (Pass7 H pk t V S m6) (Fails9 V S m8) i.1 →
  let ψ := (seen V S.E₁ i cl).resp
  let σ := sig9 H A pk t V S m6 i cl u m
  (∀ k, -126 ≤ m k ∧ m k ≤ 125) ∧ (∀ k, InResponseWindow (ψ k)) ∧
  (∀ k, (8 : ℤ) ∣ ((ψ k).val : ℤ) + ((V.g i.1 k).val : ℤ) - ditherSum (update (fun j => (V.opens j i).1) S.E₁ u) k) ∧
  (∀ k, useHint (σ.h k) ((A.app σ.z - scale (chal H pk V S i) (scaleUp (high t))) k) = V.w1 i k) ∧
  LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash H) 55 pk S.msg σ) True = 1
/-- The facts on which `E₁` gives cookies at step 9. -/
def facts9 (m6 : Claims) (m8 : Finals) : Set Fact :=
  {f | ∃ i, f = .failedNonce i.1 ∧ UpTo S (Pass7 H pk t V S m6) i ∧ Pass7 H pk t V S m6 i ∧ Fails9 V S m8 i}
end Steps

/-! ## The game -/

/-- What the adversary asks of the honest parties. -/
inductive Ask
  /-- Steps 1 to 5 of a session for nonces. It is shown `g` of the listed nonces. -/
  | nonces (S : Session)
  /-- Steps 1 to 5 of a session for attempts. It is shown `w₁` of the listed attempts and, if `J` is an evaluator, the item
  tags that the dealer gives it. -/
  | attempts (S : Session)
  /-- Steps 6 to 9, each a request to the honest evaluator that speaks, with the messages that it is said to have got. -/
  | step6 (S : Session)
  | step7 (S : Session) (m6 : Claims)
  | step8 (S : Session) (m7 : Claims)
  | step9 (S : Session) (m6 : Claims) (m8 : Finals)
  /-- A check of tags alone: the honest evaluator `W` checks claims of the other evaluator in order, and answers how many come
  before the first that is not on a listed attempt or whose tag fails. So the adversary learns which tag failed. This is
  more than the design shows, which is the reason of the refusal alone. -/
  | check (S : Session) (W : Party) (l : List (Item × Claim))
/-- The answer to each ask, or `none` if the party stops. -/
abbrev Ask.Reply : Ask → Type
  | .nonces _ => Option (Index → Option (Vec 5 (ZMod 8)))
  | .attempts _ => Option (Item → Option (Vec 6 (ZMod 16) × (Poly → Tag)))
  | .step6 _ => Option Claims
  | .step7 .. => Option Claims
  | .step8 .. => Option Finals
  | .step9 .. => Option (Item → Option Sig)
  | .check .. => Option ℕ
/-- The requests on which an honest evaluator checks tags. -/
def Ask.checks : Ask → Bool
  | .step7 .. | .step8 .. | .step9 .. | .check .. => true
  | _ => false
/-- The requests for sessions for attempts. -/
def Ask.isAttempts : Ask → Bool
  | .attempts _ => true
  | _ => false
/-- What requests can prove: the sessions for attempts that passed step 5, the approved messages and the cookies. -/
structure Book where (passed : Set Session) (approved : Set Bytes) (cookies : Cookies)

section Respond
variable (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (J : Party)
/-- The label of a session. -/
def Session.label (S : Session) : Dig := Sessions.label (muOf H pk S.msg)
/-- A session for attempts starts if its roles are distinct and each honest evaluator holds the facts that its list needs. -/
def Starts (b : Book) (S : Session) : Prop :=
  S.Distinct ∧ ∀ e ∈ ({S.E₁, S.E₂} : Finset Party), e ≠ J → FactsHold J b.cookies (S.label H pk) S e
/-- Adds the cookies of party `e` on a set of facts. -/
def Book.give (b : Book) (e : Party) (l : Dig) (fs : Set Fact) : Book :=
  { b with cookies := b.cookies ∪ {x | x.1 = e ∧ x.2.1 = l ∧ x.2.2 ∈ fs} }
/-- The honest parties, on the values `V μ` of each `μ` and the item tags `held μ W` that `J` gets for proving to `W`. A message
whose sender is honest is the one that this sender sends in the session, whatever the request says. -/
def respond (V : Bytes → Values) (held : Bytes → Party → Item → Poly → Tag) : (x : Ask) → Book → x.Reply × Book
  | .nonces S, b =>
    if S.Distinct then
      (some fun ν => (S.items ν).map fun _ => (V (muOf H pk S.msg)).g ν,
        { b with
          approved := insert S.msg b.approved
          cookies := b.cookies ∪ {x | (x.1 = S.E₁ ∨ x.1 = S.E₂) ∧ x.1 ≠ J ∧ x.2.1 = S.label H pk ∧
            ∃ ν, x.2.2 = .rounded ν ∧ (S.items ν).isSome} })
    else (none, b)
  | .attempts S, b =>
    let mu := muOf H pk S.msg
    if Starts H pk J b S then
      (some fun i => if S.Lists i then some ((V mu).w1 i,
          if J = S.E₁ then held mu S.E₂ i else if J = S.E₂ then held mu S.E₁ i else 0) else none,
        { b with passed := insert S b.passed, approved := insert S.msg b.approved })
    else (none, b)
  | .step6 S, b => (if S ∈ b.passed ∧ S.E₂ ≠ J then some (send6 (V (muOf H pk S.msg)) S) else none, b)
  | .step7 S m6, b =>
    let v := V (muOf H pk S.msg)
    let m6 := if S.E₂ = J then m6 else send6 v S
    if S ∈ b.passed ∧ S.E₁ ≠ J ∧ Takes6 v S m6 then
      (some (send7 H pk t v S m6), b.give S.E₁ (S.label H pk) (facts7 H pk t v S m6))
    else (none, b)
  | .step8 S m7, b =>
    let v := V (muOf H pk S.msg)
    let m7 := if S.E₁ = J then m7 else send7 H pk t v S (send6 v S)
    if S ∈ b.passed ∧ S.E₂ ≠ J ∧ Takes7 H pk t v S m7 then
      (some (send8 v S m7), b.give S.E₂ (S.label H pk) (facts8 v S m7))
    else (none, b)
  | .step9 S m6 m8, b =>
    let v := V (muOf H pk S.msg)
    let m6 := if S.E₂ = J then m6 else send6 v S
    let m8 := if S.E₂ = J then m8 else send8 v S (send7 H pk t v S m6)
    if S ∈ b.passed ∧ S.E₁ ≠ J ∧ Takes6 v S m6 ∧ Takes8 H pk t v S m6 m8 ∧ Sound9 H A pk t v S m6 m8 then
      (some (send9 H A pk t v S m6 m8), b.give S.E₁ (S.label H pk) (facts9 H pk t v S m6 m8))
    else (none, b)
  | .check S W l, b =>
    (if S ∈ b.passed ∧ (W = S.E₁ ∨ W = S.E₂) ∧ W ≠ J then some (okCount (V (muOf H pk S.msg)) S W l) else none, b)
end Respond

/-- What the adversary names: pieces of the key and of all items, and the tag keys of each prover and verifier. The entries
of piece `J` and of the prover `J` are not read. -/
structure Named where (key : Party → KeyPiece) (pieces : Pieces) (tagKey : Party → Party → TagKey)
/-- A forger. Its first stage names its values. Its second gets the key tags that `J` stores for each verifier, and runs sessions. -/
structure Forger where
  (σ : Type) (first : (Rho × Mat) × Vec 6 Fq → PMF (Named × σ))
  (rest : σ → (Party → Poly → Fin 256 → Tag) → Prog Ask Ask.Reply (Bytes × Sig))
/-- The forger makes at most `n` requests on which tags are checked. -/
def Forger.Requests (B : Forger) (n : ℕ) : Prop := ∀ x U, (B.rest x U).Calls Ask.checks n
/-- The forger makes at most `m` requests for sessions for attempts. -/
def Forger.Lists (B : Forger) (m : ℕ) : Prop := ∀ x U, (B.rest x U).Calls Ask.isAttempts m

section True
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (key : Party → KeyPiece) (F : Pieces)
  (κ : Party → Party → TagKey) (mu : Bytes)
/-- The true view of an attempt. -/
def trueView (i : Item) : View :=
  let x := F (label mu) i.1
  viewOf H A s x.1 (fun j => maskImage A (x.2 i.2 j)) (fun j => (x.2 i.2 j).2.2) mu
/-- The summand `(ψ_W, ψ'_W)` of piece `W` under the challenge `c`. -/
def partOf (c : Fin 256 → ℤ) (W : Party) (i : Item) : Polys :=
  itemPart A ((F (label mu) i.1).1 W) ((F (label mu) i.1).2 i.2 W) + keyPart c (key W)
/-- The true values on `μ`. A tag holds if it is the expected one. -/
def trueValues : Values :=
  let c (i : Item) := cOf H mu (trueView H A s F mu i).1
  { g := fun ν => gOf (F (label mu) ν).1
    w1 := fun i => (trueView H A s F mu i).1
    total := fun i => polys (trueView H A s F mu i).2.2 (trueView H A s F mu i).2.1
    part := fun W i => partOf A key F mu (c i) W i
    opens := fun W i => (dither ((F (label mu) i.1).1 W), maskOf ((F (label mu) i.1).2 i.2 W))
    tag := fun P W i ps => expectedTag (κ P W) (label mu) i (c i) ps (partOf A key F mu (c i) W i)
    ok := fun P W i cl => cl.tag = expectedTag (κ P W) (label mu) i (c i) cl.ps cl.val }
/-- No attempt before this one on its nonce passes (T1) and (T2): it does not come after `a*(ν)`. -/
def NoneBefore (i : Item) : Prop := ∀ a < i.2,
  let v := trueView H A s F mu (i.1, a); ¬ PassesLow (image A s) (cOf H mu v.1) v.1 v.2.1
/-- The attempt is `a*(ν)` and passes (T3). -/
def Signs (i : Item) : Prop :=
  NoneBefore H A s F mu i ∧ Passes (image A s) (cOf H mu (trueView H A s F mu i).1) (trueView H A s F mu i)
/-- `σ` is the signature of `μ`: that of the attempt `a*(ν*)`, for the first nonce `ν*` that does not fail. -/
def IsSignature (σ : Sig) : Prop := ∃ i, Signs H A s F mu i ∧ (∀ ν < i.1, ∀ a, ¬ Signs H A s F mu (ν, a)) ∧
  (settle H A s J (F (label mu) i.1).1 ((F (label mu) i.1).2 i.2) mu).2 = some σ
end True

/-- The count `Q_a`: for each label, the attempts `(ν, a)` with `ν` below a listed nonce and `a` at most `a*(ν)`, or below the
end of an interval that is listed for `ν`. -/
def settledCount (H : Bytes → Out) (A : Mat) (pk : PK) (s : Pair) (F : Pieces) (b : Book) : ℕ :=
  Set.ncard {x : Dig × Item | ∃ S ∈ b.passed, S.label H pk = x.1 ∧
    (((∃ ν > x.2.1, (S.items ν).isSome) ∧ NoneBefore H A s F (muOf H pk S.msg) x.2) ∨ ∃ r ∈ S.items x.2.1, (x.2.2 : ℕ) < r.2)}
set_option synthInstance.maxSize 2048 in
/-- A run with party `J` corrupt. Piece `J` of the key is the key less the named pieces. Piece `J` of every item, and the tag
keys under which `J` proves, are uniform. The result is `event` of three values: whether the stock verifier accepts the
forger's output, whether that output is new (on a message that is not approved, or other than the signature of its `μ`),
and the count `Q_a` of the run. -/
def gameOn (event : Prop → Prop → ℕ → Prop) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Forger) :
    (World.plain H expandA).Prog Prop := do
  let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
  let t := image a.2 s; let pk := PK.of a t
  let (n, x) ← sample (B.first (a, t))
  let key := update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j)
  let own ← sample (unif (Dig → Index → NoncePiece × (Index → AttemptPiece)))
  let F : Pieces := fun l ν =>
    (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i))
  let κ := update n.tagKey J (← sample (unif (Party → TagKey)))
  let held (mu : Bytes) (W : Party) (i : Item) :=
    itemTags (κ J W) (label mu) i (itemPart a.2 ((F (label mu) i.1).1 W) ((F (label mu) i.1).2 i.2 W))
  let ((m, σ), b) ← (B.rest x fun W => keyTags (κ J W) (key W)).serve
    (fun y b => pure (respond H a.2 pk t J (trueValues H a.2 s key F κ) held y b)) ⟨∅, ∅, ∅⟩
  pure (event (← accepts (World.plain H expandA).hash 55 pk m σ)
    (m ∉ b.approved ∨ ¬ IsSignature H a.2 s J F (muOf H pk m) σ) (settledCount H a.2 pk s F b))
/-- The game with a cap: the forger wins with a valid and new signature, in a run whose count is at most `N`. -/
def game (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger) : (World.plain H expandA).Prog Prop :=
  gameOn (fun valid new count => valid ∧ new ∧ count ≤ N) H expandA J B
/-- The game with no cap: the forger wins with a valid and new signature. -/
def uncapped (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (B : Forger) : (World.plain H expandA).Prog Prop :=
  gameOn (fun valid new _ => valid ∧ new) H expandA J B
/-- The event that the count of a run passes `N`. -/
def overCap (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger) : (World.plain H expandA).Prog Prop :=
  gameOn (fun _ _ count => N < count) H expandA J B

/-! ## The simulator -/

/-- The session reads the masks of item `i`: a tag on some polynomial of a listed attempt reads them. -/
def Session.Reads (S : Session) (i : Item) : Prop := ∃ j p, S.Lists j ∧ maskAt j p = i
/-- The simulator's state: the book, the values that the game of listed values has shown, and the item tags that it gave `J`,
by the item whose masks they read. -/
structure SimState where
  (book : Book) (g : Dig → Index → Option (Vec 5 (ZMod 8))) (shown : Dig → Item → Option Listed.Shown)
  (held : Dig → Item → Option (Party → Poly → Tag))

section Simulator
variable (H : Bytes → Out) (A : Mat) (pk : PK) (t : Vec 6 Fq) (J : Party) (n : Named) (U : Party → Poly → Fin 256 → Tag)
/-- The values on `μ`, from the listed ones (0 where none was shown) and from what the adversary named. The summand that `J`
lacks is the total less the shift and the other summands. A claim of `J` holds only if its values are the true ones and
its tag is the one that `J` forms from the tags that it holds. -/
def listedValues (st : SimState) (mu : Bytes) : Values :=
  let l := label mu
  let g (ν : Index) := (st.g l ν).getD 0
  let w1 (i : Item) : Vec 6 (ZMod 16) := (st.shown l i).elim 0 fun y => y.1.1
  let c (i : Item) := cOf H mu (w1 i)
  let total (i : Item) : Polys := (st.shown l i).elim 0 fun y => polys (y.2.1.getD 0) y.1.2
  let known (W : Party) (i : Item) := partOf A n.key n.pieces mu (c i) W i
  let part (W : Party) (i : Item) : Polys := if W = J then
    total i - polys 0 (fun k => ((shiftOf A (g i.1) k).val : Fq)) - ∑ j ∈ univ.erase J, known j i else known W i
  { g, w1, total, part
    opens := fun W i => if W = J then ((st.shown l i).bind fun y => y.2.2).elim 0 fun r => (r.1, maskOf r.2)
      else (dither ((n.pieces l i.1).1 W), maskOf ((n.pieces l i.1).2 i.2 W))
    tag := fun P W i ps => expectedTag (n.tagKey P W) l i (c i) ps (part W i)
    ok := fun P W i cl => if P = J then (∀ p ∈ cl.ps, cl.val p = part W i p) ∧
        cl.tag = ∑ p ∈ cl.ps, ((st.held l (maskAt i p)).getD 0 W p + ∑ k, (c i k : Fq) • U W p k)
      else cl.tag = expectedTag (n.tagKey P W) l i (c i) cl.ps cl.val }
/-- Asks for nonce `ν` of the message, if it was not yet shown. -/
def needNonce (msg : Bytes) (st : SimState) (ν : Index) : Prog Listed.Ask Listed.Ask.Reply SimState :=
  let l := label (muOf H pk msg)
  if (st.g l ν).isSome then pure st else do
    let g ← call (Listed.Ask.nonce msg ν (n.pieces l ν).1)
    pure { st with g := update st.g l (update (st.g l) ν g) }
/-- Settles the attempts of nonce `ν` in order: those below the end of its interval, and, if a higher nonce is listed, those
up to `a*(ν)`. -/
def needAttempts (S : Session) (st : SimState) (ν : Index) : Prog Listed.Ask Listed.Ask.Reply SimState :=
  let l := S.label H pk
  if ∃ ν' ≥ ν, (S.items ν').isSome then do
    (List.finRange 1024).foldlM (fun st a =>
      if st.shown l (ν, a) = none ∧ ((∃ r ∈ S.items ν, (a : ℕ) < r.2) ∨
          ((∃ ν' > ν, (S.items ν').isSome) ∧ ∀ a' < a, ∀ y ∈ st.shown l (ν, a'), y.2.1 = none)) then do
        let y ← call (Listed.Ask.attempt S.msg ν ((n.pieces l ν).2 a))
        pure { st with shown := update st.shown l (update (st.shown l) (ν, a) y) }
      else pure st) (← needNonce H pk n S.msg st ν)
  else pure st
set_option synthInstance.maxSize 2048 in
/-- On a session that passes step 5, asks for the values that it lists, and draws uniform item tags for `J` on each item whose
masks it reads for the first time. -/
def needValues : Ask → SimState → Prog Listed.Ask Listed.Ask.Reply SimState
  | .nonces S, st =>
    if S.Distinct then
      (List.finRange 1024).foldlM (fun st ν => if (S.items ν).isSome then needNonce H pk n S.msg st ν else pure st) st
    else pure st
  | .attempts S, st =>
    if Starts H pk J st.book S then do
      let st ← (List.finRange 1024).foldlM (needAttempts H pk n S) st
      let l := S.label H pk
      let fresh ← sample (unif ({i // S.Reads i ∧ st.held l i = none} → Party → Poly → Tag))
      pure { st with held := update st.held l fun i =>
        if h : S.Reads i ∧ st.held l i = none then some (fresh ⟨i, h⟩) else st.held l i }
    else pure st
  | _, st => pure st
/-- The simulator's host: it gets the values that the ask needs, and answers as the honest parties do, on the listed values. -/
def simulator (x : Ask) (st : SimState) : Prog Listed.Ask Listed.Ask.Reply (x.Reply × SimState) := do
  let st ← needValues H pk J n x st
  let r := respond H A pk t J (listedValues H A J n U st) (fun mu W i p => (st.held (label mu) (maskAt i p)).getD 0 W p) x
    st.book
  pure (r.1, { st with book := r.2 })
end Simulator

set_option synthInstance.maxSize 2048 in
/-- The forger of the game of listed values. It runs the forger once, gives it uniform key tags, and knows no key. -/
def toListed (H : Bytes → Out) (J : Party) (B : Forger) : Listed.Forger := fun k => do
  let (n, x) ← sample (B.first k)
  let U ← sample (unif (Party → Poly → Fin 256 → Tag))
  Prod.fst <$> (B.rest x U).serve (simulator H k.1.2 (PK.of k.1 k.2) k.2 J n U)
    ⟨⟨∅, ∅, ∅⟩, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩

/-! ## The claims -/

/-- **Sessions show true values alone** (Lemma 5, for steps 6 to 9, tags and facts). A forger of the game of sessions gives a
forger of the game of listed values with the same cap `N`, up to `q^-9` for each of its `n` requests on which tags are checked.
The simulator refuses each false value, so its run does not read the keys under which `J` proves, and a request with a false
value passes only if one tag on a nonzero error holds. -/
def ShowsListed : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N n : ℕ) (B : Forger), B.Requests n →
  (World.plain H expandA).Pr (game H expandA J N B) ≤
    (World.plain H expandA).Pr (Listed.game H expandA J N (toListed H J B)) + n / (q : ℝ) ^ 9
/-- **Unforgeable and unique** (Theorem 1, in the model of this file). For every function in place of the hash and of ExpandA,
the chance of a valid signature on a message that is not approved, or other than the signature of its `μ`, *in a run whose
count of attempts is at most `N`*, is at most the advantage in the strong game of the stock signer with `t` given, four MLWE terms at the masks' distribution and the terms
of the simulation for each of `N` attempts (`Listed.bound`), and `q^-9` for each request on which tags are checked. -/
def Unique : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N n L : ℕ) (B : Forger), B.Requests n → 6 ≤ L →
  (World.plain H expandA).Pr (game H expandA J N B) ≤ Listed.bound H expandA J N (toListed H J B) L + n / (q : ℝ) ^ 9
/-- **The same with no cap, and a tail.** For every `N`, the chance of a valid and new signature is at most the bound of `Unique`
plus the chance that the count of the run passes `N`. -/
def UniqueTail : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N n L : ℕ) (B : Forger), B.Requests n → 6 ≤ L →
  (World.plain H expandA).Pr (uncapped H expandA J B) ≤ Listed.bound H expandA J N (toListed H J B) L + n / (q : ℝ) ^ 9 +
    (World.plain H expandA).Pr (overCap H expandA J N B)
/-- **The same with no cap and no tail.** A session for attempts counts at most `2^20` attempts. So for a forger that makes `m`
requests for such sessions, the bound holds at `N = 2^20 m` with no condition on the run. The cap is paid for each request,
and not for each label. So this claim proves `2^22` MLWE terms a request, against the design's `4 · 128` a message, and by
`Listed.Asks` a stock signer that is secure for `2^64` signatures covers `2^44` requests. -/
def UniqueAll : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (m n L : ℕ) (B : Forger), B.Requests n →
  B.Lists m → 6 ≤ L →
  (World.plain H expandA).Pr (uncapped H expandA J B) ≤
    Listed.bound H expandA J (2 ^ 20 * m) (toListed H J B) L + n / (q : ℝ) ^ 9
/-- **Theorem 1 on ML-DSA-65's own MLWE instance.** `Unique`, with each mask term a term of the key's own problem
(`Listed.bound65`). It has the same condition on the count of the run. -/
def Unique65 : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N n L : ℕ) (B : Forger), B.Requests n → 6 ≤ L →
  (World.plain H expandA).Pr (game H expandA J N B) ≤ Listed.bound65 H expandA J N (toListed H J B) L + n / (q : ℝ) ^ 9
/-- `UniqueTail` on ML-DSA-65's own MLWE instance. -/
def UniqueTail65 : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N n L : ℕ) (B : Forger), B.Requests n →
  6 ≤ L →
  (World.plain H expandA).Pr (uncapped H expandA J B) ≤ Listed.bound65 H expandA J N (toListed H J B) L + n / (q : ℝ) ^ 9 +
    (World.plain H expandA).Pr (overCap H expandA J N B)
/-- `UniqueAll` on ML-DSA-65's own MLWE instance, with no condition on the run. -/
def UniqueAll65 : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (m n L : ℕ) (B : Forger), B.Requests n →
  B.Lists m → 6 ≤ L →
  (World.plain H expandA).Pr (uncapped H expandA J B) ≤
    Listed.bound65 H expandA J (2 ^ 20 * m) (toListed H J B) L + n / (q : ℝ) ^ 9
end Stateless.Sessions
