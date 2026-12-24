import Rime.Mldsa87.Masked.Model.Signing
import Rime.Mldsa87.Proof.Dealt
import Rime.Mldsa87.Proof.Figures.Defs
/-! # The masked form at ML-DSA-87: the box of attempts

The box holds the hidden piece, the key, the nonces and coins of all honest signers, and the hash of FIPS 204. The
caller plays all else: handles, commitments, pads and masks. The box shows the cells of each honest signer's nonces,
its flags, and the sum of the unmasked responses of an attempt once all honest signers have flagged it.
Rime.Mldsa87.Masked.Proof.Sessions.PlanSpec leads from the game after key generation to this box, and
Rime.Mldsa87.Masked.Proof.Box.ManySpec from this box to the ideal box. -/
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm
open Classical Finset Function Shared.Games Common
namespace Sums
variable (ρ : Row) (W : World ρ.n)
/-- f calls the hash. tries draws the hidden piece and shows the number of the kept draw. deal takes the other images and
shows that of the hidden piece. load takes the other pieces of an honest party and runs the checks of Load on images
and shares. start opens a session with signers S and μ. bind draws the nonces of an honest signer and shows their
cells, where the caller names as off the sum of all signers' cells mod 1,024, with the pads taken off, less these
cells. sign gives a signer's flags, and c holds the streams of the challenges that the caller computed. -/
inductive Call
  | f (y : Bytes) | tries | deal (img : PieceSet (Masked.setting ρ W) → Vec 8 Fq)
  | load (i : Fin ρ.n) (E : PieceSet (Masked.setting ρ W) → Pair) | start (S : SignerSet (Masked.setting ρ W)) (mu : Dig)
  | bind (m : ℕ) (i : Fin ρ.n) (off : Masked.Wraps ρ) | sign (m : ℕ) (i : Fin ρ.n) (c : Fin ρ.K → Option Out)
variable {ρ W}
abbrev Call.Reply : Call ρ W → Type
  | f _ => Out | tries => Option (Fin 64) | deal _ => Option (Vec 8 Fq) | load .. | start .. => Bool
  | bind .. => Option (Fin ρ.K → High) | sign .. => Option (Fin ρ.K → Option Pick × Bool × Option (Vec 7 Fq))
def Call.isOra : Call ρ W → Bool | f _ => true | _ => false
/-- A session: its signers and μ, the nonces of the honest signers that bound it, the picks once all have bound it,
whether a Sign came before that (spoilt), and the flags so far. -/
structure Content (ρ : Row) (W : World ρ.n) where
  (S : SignerSet (Masked.setting ρ W)) (mu : Dig) (x : Fin ρ.n → Option (Fin ρ.K → Pair)) (picks : Option (Fin ρ.K → Option Pick))
  (spoilt : Bool) (flags : Fin ρ.n → Option (Fin ρ.K → Bool))
/-- ρ and A, the outcome of the draw of the hidden piece, the images, the pieces of the loaded parties, whether a check of
Load failed (lost), and the sessions. -/
structure State (ρ : Row) (W : World ρ.n) where
  (rho : Key) (A : Mat) (star : Option (Option (Fin 64 × Pair))) (img : Option (PieceSet (Masked.setting ρ W) → Vec 8 Fq))
  (shares : Fin ρ.n → Option (PieceSet (Masked.setting ρ W) → Pair)) (lost : Bool) (contents : List (Content ρ W))
/-- The honest signers of the session. -/
def Content.honest (c : Content ρ W) : Finset (Fin ρ.n) := c.S.1 \ W.C
/-- Each honest signer has flagged attempt k. -/
def Content.Released (c : Content ρ W) (k : Fin ρ.K) : Prop := ∀ i ∈ c.honest, ∃ f ∈ c.flags i, f k
variable (C' : PieceSet (Masked.setting ρ W))
/-- How the box answers a call. Nonces follow the sampler's law, given that it does not fail, and coins are uniform. The
last honest signer's bind runs Steer on all attempts. A sign on a session with picks uses them, shows them, and gives
the sum of the unmasked responses of each attempt that all honest signers have now flagged. A sign on a session with
no picks takes its challenges from the caller's streams, gives no sum, and keeps the session from ever getting picks. -/
def answer : (x : Call ρ W) → State ρ W → P (x.Reply × State ρ W)
  | .f y, s => (·, s) <$> call y
  | .tries, s => if s.star = none then
      (fun r => (r.map (·.1), { s with star := some r })) <$> sample (pieceLaw (Masked.setting ρ W) (List.finRange 64))
    else pure (none, s)
  | .deal img, s => pure <| match s.star, s.img with
    | some (some x), none => (some (image s.A x.2), { s with img := some (update img C' (image s.A x.2)) })
    | _, _ => (none, s)
  | .load i E, s => pure <| match s.star, s.img with
    | some (some x), some img => if i ∉ W.C ∧ s.shares i = none then
        let E := if i ∈ C'.1 then E else update E C' x.2
        if (∀ C ∈ held (G := Masked.setting ρ W) i, image s.A (E C) = img C) ∧
            ∀ S : SignerSet (Masked.setting ρ W), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf E i S) then
          (true, { s with shares := update s.shares i (some E) }) else (false, { s with lost := true })
      else (false, s)
    | _, _ => (false, s)
  | .start S mu, s => pure <| if s.contents.length < W.qS ∧ ∀ i ∉ W.C, (s.shares i).isSome then
      (true, { s with contents := s.contents ++ [⟨S, mu, fun _ => none, none, false, fun _ => none⟩] }) else (false, s)
  | .bind m i off, s => match s.img, s.contents[m]? with
    | some img, some c => if i ∈ c.honest ∧ c.x i = none then do
        let x ← sample (each ρ.K fun _ => sampLaw (32 * ρ.V, 1) (ρ.V, 1)); let hv := fun k => cellOf (image s.A (x k))
        let c := { c with x := update c.x i (some x) }
        let p ← if ¬ c.spoilt ∧ ∀ j ∈ c.honest, (c.x j).isSome then
            some <$> each ρ.K fun k => steer call s.A (∑ C, img C) ρ.hidden c.mu.bytes (openSum ρ.t (off k + (hv k).wrap))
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
/-- For the weak win, the μ of the forgery is that of no session. Otherwise its challenge input is the pick of no released
attempt. -/
def Wins (weak : Bool) (s : State ρ W) (x : Bytes) : Prop := ∀ c ∈ s.contents,
  if weak then x.take 64 ≠ c.mu.bytes else ∀ p ∈ c.picks, ∀ k, c.Released k → ∀ y ∈ p k, y.point ≠ x
end Sums
/-- The box of attempts as a game. It shows ρ and A. The caller wins if no check of Load failed, its signature verifies on
its formatted message under the sum of the images, and Wins holds. -/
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
end Rime.Mldsa87.MaskedForm
