import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Proof.RestMask
/-! # Suites 7 and 11: the parts of the layer toShown

toShown (Repair.Proof.ShownPlan) plays the game after key generation on the signer with estimates, over the game after
key generation on residuals (Proof.Rest) with the masked signer of Proof.RestMask. It gets the bare estimates from
below and builds on them the estimates whose sums hold the hidden piece. It computes the other estimates of the honest
parties as the signer does. It forwards Offer, Commit, Reveal and Sign, shows the flags alone at Sign and keeps the
responses, and at Respond adds the part of the share that the estimates give. -/
open Rime.Estimates.Masked Rime.Estimates.Rest.Masked
noncomputable section
namespace Rime.Estimates.Shown
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}
/-- The setting of a row and a world. -/
abbrev Gs (ρ : Row) (W : World ρ.n) : Setting := Masked.setting ρ W
/-- The masked signer on residuals, below the layer. -/
abbrev Low (ρ : Row) (W : World ρ.n) : Rest.Signer (Gs ρ W) := Rest.Masked.signer ρ W
/-- What a call of load names for a party: its pieces and its pair keys. -/
abbrev Loaded (ρ : Row) (W : World ρ.n) := (PieceSet (Gs ρ W) → Pair) × (Fin ρ.n → Key)
/-- It sends the input of estimates to hint, and each other input of the hash to low. -/
def tagged {M : Type → Type _} (hint : Dig → M Dig) (low : (x : Rest.Masked.Point ρ W) → M x.Ans) : (x : Masked.Point ρ W) → M x.Ans
  | .estimate gid => hint gid | .handle r => low (.handle r) | .token gid i u salt => low (.token gid i u salt)
  | .nonce tau k => low (.nonce tau k) | .coin tau X k => low (.coin tau X k) | .mask X k => low (.mask X k)
  | .commit gid i sd => low (.commit gid i sd) | .session gid mu S cms sealed => low (.session gid mu S cms sealed) | .challenges ct cts => low (.challenges ct cts)

/-- Blocks for the noise of estimates: those of the own estimate of party i at (none, i), and those of the pair i < j at
(some i, j). -/
abbrev Draw (ρ : Row) := Option (Fin ρ.n) × Fin ρ.n → Strings
/-- The blocks that party i reads for party j: from X for itself and for an honest j, and from F under the pair key for a
corrupt j. -/
def strings (X : Draw ρ) (lab : Dig) (i : Fin ρ.n) (k : Fin ρ.n → Key) (j : Fin ρ.n) : Strings :=
  if j = i then X (none, i) else if j ∉ W.C then X (some (min i j), max i j) else W.prf.use (k j) (.dither lab)
variable (C' : PieceSet (Gs ρ W))
/-- The pairs and the parties outside C' that have an estimate at this row, in the order of Row.family. The pair (i, i)
stands for the own estimate of party i. -/
def places : List (Fin ρ.n × Fin ρ.n) :=
  (if ρ.u1 = 0 ∧ ρ.u2 = 0 then [] else {p ∈ C'.1ᶜ ×ˢ C'.1ᶜ | p.1 < p.2}.toList) ++
    ρ.own.elim [] fun _ => C'.1ᶜ.toList.map fun i => (i, i)
/-- The estimate of party i with party j. If the pair is in places, it is the bare estimate at that place of y plus the
scaled sum of the other pieces that both hold. Otherwise it is computed as the signer does, on the blocks that strings
gives, and it is 0 if that draw fails. -/
def hints (y : List Pair) (X : Draw ρ) (lab : Dig) (i : Fin ρ.n) (a : Loaded ρ W) (j : Fin ρ.n) : Pair :=
  if (min i j, max i j) ∈ places C' then y.getD ((places C').idxOf (min i j, max i j)) 0 +
    scaled (∑ C ∈ univ.filter fun C : PieceSet (Gs ρ W) => i ∉ C.1 ∧ j ∉ C.1 ∧ C ≠ C', a.1 C)
  else (estimate i a.1 (strings (W := W) X lab i a.2) j).getD 0
/-- The pieces E together with the value kap S that is subtracted for each signer set S. -/
def slots (E : PieceSet (Gs ρ W) → Pair) (kap : SignerSet (Gs ρ W) → Pair) : Rest.Slot (Gs ρ W) → Pair
  | .part C => E C | .centre S => kap S

/-- A request of the signer below, read as the request of the same name of the signer with estimates. -/
def up : Rest.Masked.Req ρ W → Masked.Req ρ W
  | .offer => .offer | .commit u salt => .commit u salt
  | .reveal u S cms sealed ctx M => .reveal u S cms sealed ctx M | .sign u sd => .sign u sd
/-- The reply to pass up. At Sign it is the flag of each attempt, set where the signer below sent a response. -/
def back : (x : Rest.Masked.Req ρ W) → x.Rep → (up x).Rep
  | .offer, r => r | .commit .., r => r | .reveal .., r => r | .sign .., z => fun m => (z m).isSome
/-- What the layer keeps for a link: the signer set of the last Reveal that answered, and the handle, responses and
challenge inputs of a Sign that a Respond may follow. -/
structure Keep (ρ : Row) (W : World ρ.n) where
  (S : Option (SignerSet (Gs ρ W))) (held : Option (Dig × (Fin ρ.K → Option (Vec 5 Fq × Bytes))))
/-- The challenge input that the records of a Sign give for attempt m. -/
def noted (l : List (Note (Gs ρ W))) (m : ℕ) : Bytes := ((l.flatMap fun | .answer _ pts => pts | _ => []).lookup m).getD []
/-- What the layer keeps after a forwarded request. A Commit that answers drops the kept responses, a Reveal that answers
sets the signer set, and a Sign that answers keeps its responses. -/
def after : (x : Rest.Masked.Req ρ W) → Option x.Rep → List (Note (Gs ρ W)) → Keep ρ W → Keep ρ W
  | .offer, _, _, e => e
  | .commit .., r, _, e => if r.isSome then { e with held := none } else e
  | .reveal _ S .., r, _, e => if r.isSome then { e with S := some S } else e
  | .sign u _, r, l, e => r.elim e fun z => { e with held := some (u, fun m => (z m).map (·, noted l m)) }
/-- The challenge of a challenge input, by two calls of the hash of FIPS 204. -/
def challenge (point : Bytes) : P Challenge := do sampleInBall <$> call (take 48 (← call point))
/-- Respond, from the kept responses. If it names the kept handle and at most four attempts, it sends for each named
attempt with a response that response plus c times the first part of kap S, divided by L. Here S is the kept signer
set, and c is the challenge of the attempt's challenge input. It then drops the kept responses. -/
def reply (kap : SignerSet (Gs ρ W) → Pair) (u : Dig) (want : Fin ρ.K → Bool) (e : Keep ρ W) :
    P (Option (Fin ρ.K → Option (Vec 5 Fq)) × Keep ρ W) :=
  match e.S, e.held with
  | some S, some (u', z) => if u' = u ∧ #{m | want m} ≤ 4 then
      (fun z => (some z, { e with held := none })) <$> each ρ.K fun m => ((z m).filter fun _ => want m).elim (pure none) fun x =>
        (fun c => some (x.1 + scale c ((ρ.L : Fq)⁻¹ • modq (kap S).1))) <$> challenge x.2
    else pure (none, e)
  | _, _ => pure (none, e)

/-- The state of the layer: A, the bare estimates, the images, the loads that it holds back until the group is named, all
estimates once they are computed, and what it keeps for each link. -/
structure Above (ρ : Row) (W : World ρ.n) where
  (A : Mat) (y : List Pair) (img : Option (PieceSet (Gs ρ W) → Vec 6 Fq)) (kept : Fin ρ.n → Option (Loaded ρ W))
  (hints : Option (Fin ρ.n → Fin ρ.n → Pair)) (links : Fin ρ.n × ℕ × ℕ → Keep ρ W)
/-- A program that calls the game below and a private oracle for the label of estimates. -/
abbrev U (ρ : Row) (W : World ρ.n) := Prog (Rest.Dealt.Call (Low ρ W) ⊕ Dig) (Two Rest.Dealt.Call.Reply fun _ => Dig)
/-- A call of the game below. -/
def below (x : Rest.Dealt.Call (Low ρ W)) : U ρ W x.Reply := call (Sum.inl x)
/-- A call of the private oracle for the label of estimates. -/
def side (gid : Dig) : U ρ W Dig := call (Sum.inr gid)
/-- It sends a request below. The function back gives the reply to pass up, and the function after gives what the layer
then keeps. -/
def forward (i : Fin ρ.n) (l : ℕ × ℕ) (free : Bool) (x : Rest.Masked.Req ρ W) (e : Keep ρ W) :
    U ρ W ((Option (up x).Rep × List (Note (Gs ρ W))) × Keep ρ W) :=
  (fun r => ((r.1.map (back x), r.2), after x r.1 r.2 e)) <$> below (.request i l free x)
/-- How the layer answers a request: Offer, Commit, Reveal and Sign are forwarded, and Respond is answered by reply. -/
def request (kap : SignerSet (Gs ρ W) → Pair) (i : Fin ρ.n) (l : ℕ × ℕ) (free : Bool) :
    (x : Masked.Req ρ W) → Keep ρ W → U ρ W ((Option x.Rep × List (Note (Gs ρ W))) × Keep ρ W)
  | .offer, e => forward i l free .offer e
  | .commit u salt, e => forward i l free (.commit u salt) e
  | .reveal u S cms sealed ctx M, e => forward i l free (.reveal u S cms sealed ctx M) e
  | .sign u sd, e => forward i l free (.sign u sd) e
  | .answer u want, e => (fun r => ((r.1, []), r.2)) <$> (reply kap u want e).via fun y => below (.f y)
/-- It sends the held loads of the listed parties below. The value to subtract for a signer set is the weighted sum of the
party's estimates h (Row.guess). -/
def loads (kept : Fin ρ.n → Option (Loaded ρ W)) (h : Fin ρ.n → Fin ρ.n → Pair) : List (Fin ρ.n) → U ρ W Unit
  | [] => pure ()
  | i :: l => (kept i).elim (loads kept h l) fun a => do
    let _ ← below (.load i (slots a.1 fun S => ρ.guess i S.1 (h i)) a.2); loads kept h l
abbrev isOra' : Rest.Dealt.Call (Low ρ W) → Bool := Rest.Dealt.Call.isOra

abbrev Ora (ρ : Row) (W : World ρ.n) := Dig ⊕ Rest.Dealt.Ora (Low ρ W)
abbrev Ans (ρ : Row) (W : World ρ.n) : Ora ρ W → Type := Two (fun _ => Dig) Rest.Dealt.Ora.Ans

def starred (s : Pair) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) : PieceSet (Gs ρ W) → Pair := if i ∈ C'.1 then E else update E C' s
def Noises : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)) (s : Pair) (lab : Dig) (a : Fin ρ.n → Loaded ρ W)
  (Φ : (Fin ρ.n → Fin ρ.n → Pair) → ℝ≥0∞), 0 < ρ.t → ρ.t ≤ ρ.n → W.C ⊆ C'.1 →
  avg (unif (Draw ρ)) (fun X => let h i j := estimate i (starred C' s i (a i).1) (strings (W := W) X lab i (a i).2) j
    if ∀ i ∉ C'.1, ∀ j, (h i j).isSome then Φ fun i j => (h i j).getD 0 else 0) ≤
  avg (Rest.hintLaw ρ.family s) fun y => avg (unif (Draw ρ)) fun X => Φ fun i => hints C' y X lab i (a i)
abbrev Asks (ρ : Row) (W : World ρ.n) := (x : Ask (Gs ρ W) (Masked.Point ρ W)) → x.Reply Masked.Point.Ans
abbrev Asks' (ρ : Row) (W : World ρ.n) := (x : Ask (Gs ρ W) (Rest.Masked.Point ρ W)) → x.Reply Rest.Masked.Point.Ans
structure Agree (τ : Asks ρ W) (τ' : Asks' ρ W) : Prop where
  h : ∀ x, τ (.h x) = tagged (M := Id) (fun gid => τ (.h (.estimate gid))) (fun x => τ' (.h x)) x
  f : ∀ y, τ (.f y) = τ' (.f y)
  own : ∀ u, ¬ (u matches .dither _) → τ (.own u) = τ' (.own u)
  pair : ∀ j u, ¬ (u matches .dither _) → τ (.pair j u) = τ' (.pair j u)
end Rime.Estimates.Shown
