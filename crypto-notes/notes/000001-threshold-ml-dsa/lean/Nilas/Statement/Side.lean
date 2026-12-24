import Nilas.Statement.Bound
import Consensus.Statement.Standard
/-! # Nilas's vouch in the format of a signer beside the chain

A vote key of the chain's committee can serve as a party's identity key. It then signs a vouch in the chain's own
format (specs/side-signer.md, sections 1 and 2): under the empty context, the chain's prefix, a domain of 48 bytes, the
party's index in the committee (Nilas's place less one, so below 128), the kind byte 8 and the first 48 bytes of
cSHAKE256 under `side-signer/vouch` of Nilas's statement `v.bytes`. The domain is the first 48 bytes of the note that the
terms carry.

`sideScheme` is that key seen as an identity scheme of Nilas. An identity scheme is not told its place, so on Nilas's
vouch string it signs the chain's string under each of the 128 indices, and a vouch passes if the chain's string passes
under one of them. The vouch of the real signer is one part of what `sideScheme` shows, and a vouch that the chain's verifier
takes at any index passes here (`SideReads`), also at a place that copies an honest key. So an adversary against signers
that sign at their own index alone gives one here that wins as often: it keeps that part of each vouch and repeats each
vouch that it outputs at all indices. Lean proves the two facts for each call, and this last step is Proposition 4 of proofs/short-keys-steps.md, for a vote key
that signs nothing under the context of Nilas's vouches. No claim proves it, since no
game with signing by place is defined. On any other string the scheme is the key itself, except that it refuses every string of the chain's
prefix with the kind byte 8. Nilas's claims hold for every identity scheme, so they hold for this one, and its
unforgeability is that of the vote key with its other uses, up to one collision of the cut hash (`SideEuf`). The forger
of the vote key asks for 128 signatures for each vouch, where the real signer makes one.

Three limits. The vote key runs on fixed functions (`Consensus.Suite`, SHAKE256 itself at `Consensus.standard`), while Nilas's
`H` stays an independent random oracle, though in a deployment both are SHAKE256. Range keys' vouches are also of kind 8, so
a vote key that `sideScheme` models signs no vouch of range keys: that is safe where one kind of signer stands beside the
chain, as the operators set alike. And the collision term stands once for each identity key: read generically at `2^128` evaluations
of the hash it is about `2^-129` each, so about `2^-122` for 128 keys, above the small terms of `Nilas.atRows`. -/
noncomputable section
namespace Nilas
open Common Classical Finset

/-! ## The string -/
/-- The note that the terms of `v` carry, read from `v.bytes`: what follows the list's hash, the signer set, the key and
the two dates with the note's length. -/
def noteOf (M : Bytes) : Bytes := M.drop (64 + 1 + (M.getD 64 0).val + 1952 + 17)
/-- The domain of a vouch: the first 48 bytes of its note, padded with zeros. -/
def domainOf (M : Bytes) : Consensus.Digest := ⟨((noteOf M) ++ List.replicate 48 0).take 48, by simp⟩
/-- The chain's string for a vouch on `M = v.bytes` by the party of index `j` under the domain. -/
def chainVouch (S : Consensus.Suite) (domain : Consensus.Digest) (j : ℕ) (M : Bytes) : Bytes :=
  0 :: 0 :: Consensus.plain domain j (8 :: (S.hash (Consensus.ascii "side-signer/vouch") M).1)
/-- A string of the chain's prefix whose kind byte is 8. -/
def KindEight (m : Bytes) : Prop := m.take 15 = 0 :: 0 :: Consensus.ascii "simplex-lists" ∧ m[67]? = some 8
/-- Nilas's vouch string, read back: the bytes of the statement if `m` is formatted under the context of vouches. -/
def vouchOf (m : Bytes) : Option Bytes :=
  if (formatted vouchContext (m.drop (2 + vouchContext.length))) = m then some (m.drop (2 + vouchContext.length)) else none

/-! ## The scheme -/
variable (S : Consensus.Suite)
/-- The chain's strings of a vouch under every index, signed one after the other by a signing oracle of the vote key. An
index at which the signer gives up gets the empty string. -/
def signAll (d : Consensus.Digest) (M : Bytes) : Prog Bytes (fun _ => Option Bytes) (Fin 128 → Bytes) :=
  (fun t j => (t j).getD []) <$> each 128 fun j => call (chainVouch S d j M)
/-- The vote key as an identity key of Nilas. A signature holds one signature of the key for each index. -/
def sideScheme : SigScheme Bytes fun _ => Out where
  PK := Bytes
  SK := Bytes
  Sig := Fin 128 → Bytes
  keygen := sample S.keygen
  sign k m := match vouchOf m with
    | some M => some <$> (signAll S (domainOf M) M).via fun x => sample (S.sign k x)
    | none => if KindEight m then pure none else (Option.map fun s _ => s) <$> sample (S.sign k m)
  verify pk m sig := pure (match vouchOf m with
    | some M => ∃ j : Fin 128, S.verify pk (chainVouch S (domainOf M) j M) (sig j) = true
    | none => ¬ KindEight m ∧ S.verify pk m (sig 0) = true)
instance : Inhabited (sideScheme S).Sig := ⟨fun _ => ([] : Bytes)⟩
/-- **The real signer and verifier lie inside the scheme.** Part `j` of the scheme's vouch is distributed as the vouch of
the party of index `j` (the empty string if it gives up), and a vouch that passes at index `j` passes the scheme's test. -/
def SideReads : Prop := ∀ (S : Consensus.Suite) (M : Bytes) (j : Fin 128),
  (∀ (sk : Bytes) (H : Bytes → Out), (fixed H ((sideScheme S).sign sk (formatted vouchContext M))).map (Option.map (· j)) =
    (S.sign sk (chainVouch S (domainOf M) j M)).map fun σ => some (σ.getD [])) ∧
  ∀ pk sig : Bytes, S.verify pk (chainVouch S (domainOf M) j M) sig = true →
    (sideScheme S).verify pk (formatted vouchContext M) (fun _ => sig) = pure True

/-! ## The reductions -/
/-- The oracles of a forger against `sideScheme`, inside a forger against the vote key: `H` is a random oracle of its
own, a vouch asks the vote key for the chain's string under every index, a string of kind 8 (`KindEight`) is refused, and another request is passed on. -/
def sideCalls : (x : Bytes ⊕ Bytes) →
    Prog ((Empty ⊕ Bytes) ⊕ Bytes) (Two (Two (fun _ => Unit) fun _ => Option Bytes) fun _ => Out)
      (Two (fun _ => Out) (fun _ => Option (sideScheme S).Sig) x)
  | .inl y => call (R := Two (Two (fun _ => Unit) fun _ => Option Bytes) fun _ => Out) (.inr y)
  | .inr m => match vouchOf m with
    | some M => some <$> (signAll S (domainOf M) M).via fun x =>
        call (R := Two (Two (fun _ => Unit) fun _ => Option Bytes) fun _ => Out) (.inl (.inr x))
    | none => if KindEight m then pure none else (Option.map fun s _ => s) <$>
        call (R := Two (Two (fun _ => Unit) fun _ => Option Bytes) fun _ => Out) (.inl (.inr m))
/-- The first index at which the chain's string passes, or 0. -/
def placeOf (pk M : Bytes) (sig : (sideScheme S).Sig) : Fin 128 :=
  ((List.finRange 128).find? fun j : Fin 128 => S.verify pk (chainVouch S (domainOf M) j M) (sig j)).getD 0
/-- The forger against the vote key: it runs `B` once and turns a forged vouch into the chain's string at an index where it
passes. -/
def toVoteKey (B : (sideScheme S).Forger (Bytes × (sideScheme S).Sig)) : S.Forger := fun pk =>
  aside (fun _ => unif Out) (((B pk).via (sideCalls S)).bind fun r => pure (match vouchOf r.1 with
    | some M => (chainVouch S (domainOf M) (placeOf S pk M r.2) M, r.2 (placeOf S pk M r.2))
    | none => (r.1, r.2 0)))
/-- The logs of a run with the vote key's own secret: the requests with their answers, and the strings that the key signed. -/
abbrev Logs (S : Consensus.Suite) := List (Bytes × Option (sideScheme S).Sig) × List (Bytes × Option Bytes)
/-- The vote key signs one string and notes it. -/
def signNoting (sk x : Bytes) (l : List (Bytes × Option Bytes)) :
    Prog Bytes (fun _ => Out) (Option Bytes × List (Bytes × Option Bytes)) := (fun σ => (σ, (x, σ) :: l)) <$> sample (S.sign sk x)
/-- A request of `B` answered with the vote key's own secret, with both logs kept. -/
def sideHost (sk : Bytes) : (x : Bytes ⊕ Bytes) → Logs S →
    Prog Bytes (fun _ => Out) (Two (fun _ => Out) (fun _ => Option (sideScheme S).Sig) x × Logs S)
  | .inl y, s => (·, s) <$> call y
  | .inr m, (asked, signed) => match vouchOf m with
    | some M => (fun r => (some r.1, (m, some r.1) :: asked, r.2)) <$>
        (signAll S (domainOf M) M).serve (signNoting S sk) signed
    | none => if KindEight m then pure (none, (m, none) :: asked, signed) else
        (fun σ => (Option.map (fun s _ => s) σ, (m, Option.map (fun s _ => s) σ) :: asked, (m, σ) :: signed)) <$>
          sample (S.sign sk m)
/-- The finder of collisions: it plays the game of `B` with a key of its own and a random oracle of its own, and compares
the statements that were asked or forged as vouches, over all pairs of them. -/
def sideFinder (B : (sideScheme S).Forger (Bytes × (sideScheme S).Sig)) : Consensus.Closed ((Bytes × Bytes) × (Bytes × Bytes)) :=
  aside (fun _ => unif Out) ((do
    let k ← sample S.keygen
    let r ← (B k.1).serve (sideHost S k.2) ([], [])
    let label := Consensus.ascii "side-signer/vouch"
    let xs : List Bytes := (r.1.1 :: r.2.1.map Prod.fst).filterMap vouchOf
    pure ((((xs ×ˢ xs : List (Bytes × Bytes))).find? fun x : Bytes × Bytes => x.1 ≠ x.2 ∧ S.hash label x.1 = S.hash label x.2).elim
      (([], []), ([], [])) fun x => ((label, x.1), (label, x.2)))).via fun y => call (R := Two (fun _ => Unit) fun _ => Out) (.inr y))

/-! ## The claims -/
/-- **The vote key serves as an identity key.** A forger against `sideScheme` gives a forger against the vote key with its
other uses (128 signing calls for each vouch it asks), or a collision of the hash cut at 48 bytes. -/
def SideEuf : Prop := ∀ (S : Consensus.Suite) (B : (sideScheme S).Forger (Bytes × (sideScheme S).Sig)),
  (sideScheme S).euf (Env.random fun _ => unif Out) B ≤ S.euf (toVoteKey S B) + S.coll (sideFinder S B)
/-- **Nilas beside the chain.** Nilas's classical claim with vote keys as identity keys: each identity key's term is that
of the vote key, plus a collision. -/
def SideBound : Prop := ∀ (P : Params) (S : Consensus.Suite) (W : ShortLived.Widths) (eS μ : ℝ)
  (n q qS U w : ℕ) (𝒜 : Adversary P (sideScheme S)), (signer P).Fit W eS μ → Counted P (sideScheme S) 𝒜 q qS U w →
  chance P (sideScheme S) n 𝒜 ≤
    classicalSide P (sideScheme S) W eS μ n q qS U w 0 𝒜 -
      ∑ p ∈ Finset.range n, (sideScheme S).euf (Env.random fun _ => unif Out) (toEuf P (sideScheme S) n p 𝒜) +
      ∑ p ∈ Finset.range n, (S.euf (toVoteKey S (toEuf P (sideScheme S) n p 𝒜)) +
        S.coll (sideFinder S (toEuf P (sideScheme S) n p 𝒜)))
end Nilas
