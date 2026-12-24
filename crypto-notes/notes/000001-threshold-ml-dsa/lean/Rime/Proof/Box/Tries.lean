import Rime.Model.Dealer
import Rime.Model.OpenForm
/-! # Rime: the law of the sampler, and the box of attempts of the open form

The box holds the hidden piece, the key and the hash of FIPS 204. In each session the share of one honest signer holds
that piece, and the box holds this signer's coins and its nonces for the live attempts, which are those that Reveal
does not open. Its caller plays all else. -/
open Common Common.Hop
noncomputable section
namespace Rime
open Classical Finset Function Shared.Games Common
/-- The law of the Gaussian sampler on uniform strings, given that the draw does not fail. -/
def sampLaw (v₁ v₂ : ℕ × ℕ) : PMF Pair := (given ((unif Strings).map (gaussianSample v₁ v₂)) (·.isSome)).map (·.getD 0)
namespace Tries
variable (ℓ : Line) (W : World ℓ.n)
inductive Call
  | f (y : Bytes) | tries | deal (rest : Vec 6 Fq) | load (place : ℕ) (e : Pair)
  | bind (row : ℕ) (mu : Dig) (pick : Key) (off : Fin ℓ.K → Wrap ℓ.t) | sign (m : ℕ)
inductive Result | accept (z : Vec 5 ℤ) | excuse (U : B 8) | mark
variable {ℓ}
abbrev Call.Reply : Call ℓ → Type
  | f _ => Out | tries => Option (Fin 64) | deal _ => Option (Vec 6 Fq) | load .. => Bool
  | bind .. => Option (Fin ℓ.K → High) | sign _ => Option (Fin ℓ.K → Option (Pick × Result))
def Call.isOra : Call ℓ → Bool | f _ => true | _ => false
structure Bound (ℓ : Line) where
  (P : Place) (N : Pair) (mu : Dig) (pick : Key) (x : Fin ℓ.K → Pair) (picks : Fin ℓ.K → Option Pick) (signed : Bool)
structure State (ℓ : Line) where
  (rho : Key) (A : Mat) (star : Option (Option (Fin 64 × Pair))) (key : Option (Vec 6 Fq)) (rows : List (Place × Pair))
  (lost : Bool) (bound : List (Bound ℓ))
def result (P : Place) (c : Challenge) (N x : Pair) (xi : ℤ) (U R : B 8) : Result :=
  match floorRule P c N x xi (le U) (le R) with
  | .accept => .accept (x.1 + scale c N.1) | .excuse => .excuse U | .mark => .mark
def answer : (x : Call ℓ) → State ℓ → P (x.Reply × State ℓ)
  | .f y, s => (·, s) <$> call y
  | .tries, s => if s.star = none then
      (fun r => (r.map (·.1), { s with star := some r })) <$> sample (pieceLaw (Open.setting ℓ W) (List.finRange 64))
    else pure (none, s)
  | .deal rest, s => pure <| match s.star, s.key with
    | some (some x), none => (some (Common.image s.A x.2), { s with key := some (Common.image s.A x.2 + rest) })
    | _, _ => (none, s)
  | .load j e, s => pure <| match s.star, s.key with
    | some (some x), some _ => let N := scaled (x.2 + e)
      if Open.checkAt ℓ (ℓ.place j) N then (true, { s with rows := s.rows ++ [(ℓ.place j, N)] }) else (false, { s with lost := true })
    | _, _ => (false, s)
  | .bind r mu pick off, s => match s.key, s.rows[r]? with
    | some t, some (P, N) => if s.bound.length < W.qS then do
        let x ← sample (each ℓ.K fun _ => sampLaw (32 * P.V, 1) (P.V, 1)); let hv := fun k => encodeHigh (Common.image s.A (x k))
        let p ← each ℓ.K fun k => steer call s.A t ℓ.hidden mu.bytes (dec ℓ.t (off k + (hv k).wrap))
        pure (some hv, { s with bound := s.bound ++ [⟨P, N, mu, pick, x, p, false⟩] })
      else pure (none, s)
    | _, _ => pure (none, s)
  | .sign m, s => match s.bound[m]? with
    | some b => if b.signed then pure (none, s) else do
        let dv ← sample (sampLaw (2 ^ 32 - 16, 1) (2 ^ 28, 1)); let u ← sample (unif (Fin ℓ.K → B 8 × B 8))
        pure (some fun k => (b.picks k).map fun p => (p, result b.P p.c b.N (b.x k) (dither dv (live ℓ.K b.pick k)) (u k).1 (u k).2),
          { s with bound := s.bound.set m { b with signed := true } })
    | none => pure (none, s)
def Wins (weak : Bool) (s : State ℓ) (x : Bytes) : Prop := ∀ b ∈ s.bound,
  if weak then x.take 64 ≠ b.mu.bytes else b.signed → ∀ k, ∀ p ∈ b.picks k, p.point = x → p.ctilde = List.replicate 48 0
end Tries
def triesOpen (ℓ : Line) (W : World ℓ.n) (weak : Bool) : Game (Key × Mat) (Tries.Call.Reply (ℓ := ℓ)) (Bytes × Bytes) where
  σ := Tries.State ℓ
  Z := Bytes
  V _ := Out
  ν _ := unif Out
  first _ := do let i ← sample (unif (Key × Mat)); pure (i, ⟨i.1, i.2, none, none, [], false, []⟩)
  host x s := lower (Tries.answer W x s)
  last o s := lower <| s.key.elim (pure false) fun t =>
    (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, Tries.Wins weak s x)) <$> pointOf call ⟨s.rho, s.A, high t⟩ o.1 o.2
end Rime
