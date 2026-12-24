import Rime.Estimates.Proof.RestMask
/-! # Suites 7 and 11: the box of attempts

The box holds the hidden piece, the key, the nonces and coins of the honest signers, and the hash of FIPS 204. Its
caller plays all else. The box shows the bare estimates, the image of the hidden piece, the cells of the nonces'
images, the picks, the flags, and the sum of the honest responses with no masks once all honest signers have accepted
an attempt. A session that is signed before all honest signers have bound it shows no pick and no sum. -/
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Rest
open Classical Finset Function Shared.Games Common
namespace Sums
variable (ρ : Row) (W : World ρ.n)
/-- f calls the hash of FIPS 204. tries, deal and load are those of the game after key generation on residuals, with no
pair keys. start opens a session on a signer set and μ. bind draws the nonces of an honest member and shows the cells
of their images. For the last member it also finds the picks, where the caller names in off the sum of the other
members' cells. sign gives the flags of a member, with the picks and, once all honest members have accepted an
attempt, the sum of their responses with no masks. If a member signs before all honest members have bound the session,
the session gets no picks and no sums, and its flags use the challenges of the caller's streams c. -/
inductive Call
  | f (y : Bytes) | tries | deal (img : PieceSet (Masked.setting ρ W) → Vec 6 Fq)
  | load (i : Fin ρ.n) (E : Slot (Masked.setting ρ W) → Pair) | start (S : SignerSet (Masked.setting ρ W)) (mu : Dig)
  | bind (m : ℕ) (i : Fin ρ.n) (off : Masked.Wraps ρ) | sign (m : ℕ) (i : Fin ρ.n) (c : Fin ρ.K → Option Out)
variable {ρ W}
/-- The type of the reply to each call. -/
abbrev Call.Reply : Call ρ W → Type
  | f _ => Out | tries => Option (List Pair) | deal _ => Option (Vec 6 Fq) | load .. | start .. => Bool
  | bind .. => Option (Fin ρ.K → High) | sign .. => Option (Fin ρ.K → Option Pick × Bool × Option (Vec 5 Fq))
def Call.isOra : Call ρ W → Bool | f _ => true | _ => false
structure Content (ρ : Row) (W : World ρ.n) where
  (S : SignerSet (Masked.setting ρ W)) (mu : Dig) (x : Fin ρ.n → Option (Fin ρ.K → Pair)) (picks : Option (Fin ρ.K → Option Pick))
  (spoilt : Bool) (flags : Fin ρ.n → Option (Fin ρ.K → Bool))
structure State (ρ : Row) (W : World ρ.n) where
  (rho : Key) (A : Mat) (star : Option (Option (List Pair × Pair))) (img : Option (PieceSet (Masked.setting ρ W) → Vec 6 Fq))
  (shares : Fin ρ.n → Option (Slot (Masked.setting ρ W) → Pair)) (lost : Bool) (contents : List (Content ρ W))
def Content.honest (c : Content ρ W) : Finset (Fin ρ.n) := c.S.1 \ W.C
def Content.Released (c : Content ρ W) (k : Fin ρ.K) : Prop := ∀ i ∈ c.honest, ∃ f ∈ c.flags i, f k
variable (C' : PieceSet (Masked.setting ρ W))
def answer : (x : Call ρ W) → State ρ W → P (x.Reply × State ρ W)
  | .f y, s => (·, s) <$> call y
  | .tries, s => if s.star = none then
      (fun r => (r.map (·.1), { s with star := some r })) <$> sample (starLaw (Masked.setting ρ W) ρ.family)
    else pure (none, s)
  | .deal img, s => pure <| match s.star, s.img with
    | some (some x), none => (some (Common.image s.A x.2), { s with img := some (update img C' (Common.image s.A x.2)) })
    | _, _ => (none, s)
  | .load i E, s => pure <| match s.star, s.img with
    | some (some x), some img => if i ∉ W.C ∧ s.shares i = none then
        let E := if i ∈ C'.1 then E else update E C' x.2
        if (∀ C ∈ held (G := Masked.setting ρ W) i, Common.image s.A (E C) = img C) ∧
            ∀ S : SignerSet (Masked.setting ρ W), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf E i S) then
          (true, { s with shares := update s.shares i (some E) }) else (false, { s with lost := true })
      else (false, s)
    | _, _ => (false, s)
  | .start S mu, s => pure <| if s.contents.length < W.qS ∧ ∀ i ∉ W.C, (s.shares i).isSome then
      (true, { s with contents := s.contents ++ [⟨S, mu, fun _ => none, none, false, fun _ => none⟩] }) else (false, s)
  | .bind m i off, s => match s.img, s.contents[m]? with
    | some img, some c => if i ∈ c.honest ∧ c.x i = none then do
        let x ← sample (each ρ.K fun _ => sampLaw (32 * ρ.V, 1) (ρ.V, 1)); let hv := fun k => encodeHigh (Common.image s.A (x k))
        let c := { c with x := update c.x i (some x) }
        let p ← if ¬ c.spoilt ∧ ∀ j ∈ c.honest, (c.x j).isSome then
            some <$> each ρ.K fun k => steer call s.A (∑ C, img C) ρ.hidden c.mu.bytes (dec ρ.t (off k + (hv k).wrap))
          else pure none
        pure (some hv, { s with contents := s.contents.set m { c with picks := p } })
      else pure (none, s)
    | _, _ => pure (none, s)
  | .sign m i steered, s => match s.contents[m]? with
    | some c => match c.x i, s.shares i, c.flags i with
      | some x, some E, none => do
        let ch (k : Fin ρ.K) : Option Challenge := c.picks.elim (((steered k).map sampleInBall).filter admissible) fun p => (p k).map (·.c)
        let u ← sample (unif (Fin ρ.K → Fin 64 → B 8))
        let f (k : Fin ρ.K) : Bool := (ch k).any fun ch => accept ρ.Z ρ.L ρ.lnMZ ch (shareOf E i c.S) (x k) (u k)
        let c := { c with flags := update c.flags i (some f), spoilt := c.picks.isNone }
        pure (some fun k => (c.picks.bind (· k), f k, if c.picks.isSome ∧ c.Released k then (ch k).map fun ch =>
          ∑ j ∈ c.honest, (modq ((c.x j).elim 0 (· k)).1 + scale ch ((ρ.L : Fq)⁻¹ • modq (shareOf ((s.shares j).getD 0) j c.S).1))
          else none), { s with contents := s.contents.set m c })
      | _, _, _ => pure (none, s)
    | none => pure (none, s)
def Wins (weak : Bool) (s : State ρ W) (x : Bytes) : Prop := ∀ c ∈ s.contents,
  if weak then x.take 64 ≠ c.mu.bytes else ∀ p ∈ c.picks, ∀ k, c.Released k → ∀ y ∈ p k, y.point ≠ x
end Sums
def triesMasked (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (weak : Bool) :
    Game (Key × Mat) (Sums.Call.Reply (ρ := ρ) (W := W)) (Bytes × Bytes) where
  σ := Sums.State ρ W
  Z := Bytes
  V _ := Out
  ν _ := unif Out
  first _ := do let i ← sample (unif (Key × Mat)); pure (i, ⟨i.1, i.2, none, none, fun _ => none, false, []⟩)
  host x s := lower (Sums.answer C' x s)
  last o s := lower <| s.img.elim (pure false) fun img =>
    (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, Sums.Wins weak s x)) <$> pointOf call ⟨s.rho, s.A, high (∑ C, img C)⟩ o.1 o.2
end Rime.Estimates.Rest
