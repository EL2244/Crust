import Graupel.Proof.Strong.Release.Steer
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.Pass.Guard
open Common Common.Hop Graupel.Proof Graupel.Proof.Sign
/-! # After key generation, the strong forms with tokens: the layer guard at a fixed table -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Function Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Up (hashOf streamsOf tauOf val_call val_yields yields_streams yields_hash)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Ask)
open Graupel.Release.Marks (yields_steerAt)
open Graupel.Turns.Whole.Pass (Mirror Moved)
open scoped ENNReal
attribute [local irreducible] Signer.least bestOffset offsetPoint firstGood
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (g : (z : Sign.Top) → z.Ans E) (R : Rosters S) (κ : Proof.Up.Keys E) {Y σ : Type}

/-- The point that the attempt x picks when the sum of the shares of w is w. -/
def spotAt (T : Up.Table E) (x : Up.Tokens.Moment) (w : Vec 6 Fq) : Option Bytes :=
  x.m.bind fun m => Release.Marks.spotOf g T.A (muOf (hashOf g) T.pk m) (x.rounded w)
/-- The state of guard after the call x with its reply. -/
def Seen.next (s : Seen S) : (x : Ask S) → x.Reply → Seen S
  | .add e, b => if b then { s with e := e } else s
  | .sum (.more x) .., some u =>
    { s with blocks := s.blocks ++ List.ofFn (streamsOf g (tauOf g (x.pre ++ List.ofFn u ++ x.post)) x.nb) }
  | .sum (.moment x) r _, some w => (s.blocks[x.no]?).elim s fun α => x.m.elim s fun m => { s with
      live := update s.live x.τ ((x.pick g κ.table w).map fun o => ⟨r, x, α, o.2, muOf (hashOf g) κ.table.pk m⟩)
      point := update s.point x.τ (spotAt g κ.table x w) }
  | .sum (.close τ l') .., some _ => (s.live τ).elim s fun h =>
    if s.Frees R κ h l' then { s with freed := (h.mu, τ, (s.point τ).getD []) :: s.freed } else s
  | _, _ => s
theorem val_guarding (K : (x : Ask S) → σ → PMF (x.Reply × σ))
    (reads : ∀ z u F, avg (K (.sum (.ora z) 0 0) u) F = F (g z, u)) (x s u F) :
    Hop.val (Up.beside (fun e : Empty => e.elim) K) F (guarding R κ x s) u =
      avg (K x u) fun r => F (r.1, s.next g R κ x r.1) r.2 := by
  have one {δ : Type} (x) (F : δ → σ → ℝ≥0∞) (k u) : Hop.val (Up.beside (V := Nothing) (fun e : Empty => e.elim) K) F (ask x >>= k) u =
      avg (K x u) fun r => Hop.val (Up.beside (fun e : Empty => e.elim) K) F (k r.1) r.2 :=
    (val_bind ..).trans (val_call _ (Sum.inl x) ..)
  have y {δ : Type} (F : δ → σ → ℝ≥0∞) (u z) :
      Yields (Hop.val (Up.beside (V := Nothing) (fun e : Empty => e.elim) K) F · u) (top z) (g z) := fun k => (one ..).trans (reads ..)
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ, r, n⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩
  case sum.more =>
    refine (one ..).trans (congrArg _ (funext fun ⟨b, u⟩ => ?_))
    cases b
    exacts [val_pure .., val_yields ((y _ _ _).bind ((yields_streams (y _ _) _ _).map _))]
  case sum.moment =>
    refine (one ..).trans (congrArg _ (funext fun ⟨b, u⟩ => ?_))
    rcases b with _ | w
    · exact val_pure ..
    simp only [Seen.next, Up.Tokens.Moment.pick, spotAt]
    cases s.blocks[x.no]? <;> cases x.m <;> try exact val_pure ..
    exact val_yields ((yields_digest (yields_hash (y _ _)) _ _).bind ((yields_steerAt (y _ _) _ _ _).map _))
  case sum.close =>
    refine (one ..).trans (congrArg _ (funext fun ⟨b, u⟩ => (val_pure ..).trans ?_))
    rcases b with _ | w
    · rfl
    simp only [Seen.next]
    cases s.live τ <;> rfl
  case add | sum.ora | token => exact (one ..).trans (congrArg _ (funext fun _ => val_pure ..))
  all_goals exact (one ..).trans (congrArg _ (funext fun ⟨b, u⟩ => by cases b <;> exact val_pure ..))
/-- The state with no points, as the layer guard for plain forgery keeps it. -/
def Seen.plain (s : Seen S) : Whole.Pass.Seen S := ⟨s.e, s.blocks, s.live, s.freed.map (·.1)⟩
theorem plain_next (s : Seen S) (x y) : (s.next g R κ x y).plain = s.plain.next g R κ x y := by
  rcases x with e | ⟨z | x | x | τ | ⟨τ, l'⟩ | ⟨τ, j, x⟩ | τ, r, n⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩ <;> try rfl
  all_goals cases y <;> try rfl
  · simp only [Seen.next, Whole.Pass.Seen.next, Seen.plain]
    cases s.blocks[x.no]? <;> cases x.m <;> rfl
  · simp only [Seen.next, Whole.Pass.Seen.next, show s.plain.live = s.live from rfl]
    rcases s.live τ with _ | h
    · rfl
    · exact apply_ite Seen.plain ..
variable {g R κ}
/-- The state of guard goes on following the state of the sums. -/
theorem mirror_next {γ : Seen S} {s s' : Two.Up.Tokens.Held.State S Y} (m : Mirror g κ γ.plain s) {x y}
    (h : Moved g R κ.table s s' x y) : Mirror g κ (γ.next g R κ x y).plain s' := plain_next g R κ γ x y ▸ m.next h
end Graupel.Turns.Keys.Strong.Tokens
