import Rime.Estimates.Proof.Guarded.MaskBase
import Rime.Estimates.Proof.Recorded.Base
import Rime.Estimates.Repair.Proof.Guarded.Plan
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Strict.Masked
open Rime.Estimates.Strict Rime.Estimates.Strict.Masked
open Classical Function Shared.Games Common Rime.Estimates.Recorded
open Rime.Estimates.Masked
open Rime.Estimates.Repair.Masked
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {β : Type} (τ : Asks (Repair.Masked.signer ρ W)) (g : Group (setting ρ W)) (a : Share (setting ρ W))
def handle (r : Seed) : Dig := τ (.h (.handle r))
def label (tau : Dig) (k : Fin ρ.K) : Dig := τ (.h (.nonce tau k))
def vals (u : Dig) (salt : Key) : Values ρ :=
  let tau : Dig := τ (.h (.token g.gid a.i u salt)); let sd : Seed := τ (.own (.sd tau)); let o : Dig × Wraps ρ := τ (.h (.commit g.gid a.i sd))
  ⟨tau, fun k => gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (τ (.own (.nonce (label τ tau k)))), sd, o.1, o.2⟩
def fireOf (prev : Option Seed) (r : Seed) : Option (Fire (Repair.Masked.signer ρ W)) :=
  if r = 0 ∨ prev = some r then some .draw else if handle τ r = prev.elim 0 (handle τ) ∨ handle τ r = 0 then
    some (.points ((r :: prev.toList).map fun x => .inl (.handle x))) else none
theorem fx_dry {α : Type} {p : Z ρ W α} (h : NoDraw p) (f : α → Z ρ W β) : fixed τ (p >>= f) = fixed τ (f (Hop.eval τ p)) := by
  rw [fixed_bind, fixed_eval τ h, PMF.pure_bind]
theorem fx_values (u salt) (f : Values ρ → Z ρ W β) : fixed τ (values g a u salt >>= f) = fixed τ (f (vals τ g a u salt)) := by
  have dry : NoDraw (values g a u salt) := by
    unfold values
    exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_bind (noDraw_call _) fun _ =>
      noDraw_map _ (noDraw_call _)) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
  rw [fx_dry τ dry]
  simp only [vals, label, values, eval_bind, eval_each, eval_map, eval_pure, Masked.H, Masked.own]
  rfl
theorem fx_labels (tau) (f : (Fin ρ.K → Dig) → Z ρ W β) :
    fixed τ ((each ρ.K fun k => Masked.H (.nonce tau k)) >>= f) = fixed τ (f (label τ tau)) := by
  rw [fx_dry τ (noDraw_each fun k => noDraw_call (Ask.h (Point.nonce tau k)))]
  exact congrArg (fixed τ <| f ·) (eval_each ..)
theorem fx_watch (prev) (f : _ → Z ρ W β) :
    fixed τ (watchOffer prev >>= f) = (unif Seed).bind fun r => fixed τ (f ((r, handle τ r), fireOf τ prev r)) := by cases prev <;> rfl
theorem fx_strict (last) (f : _ → Z ρ W β) : fixed τ (offer last >>= f) = (unif Seed).bind fun r =>
    fixed τ (f (if handle τ r ≠ last ∧ handle τ r ≠ 0 ∧ r ≠ 0 then some (handle τ r) else none)) := rfl
theorem fx_lax (f : _ → Z ρ W β) : fixed τ (Estimates.Masked.offer >>= f) = (unif Seed).bind fun r => fixed τ (f (handle τ r)) := rfl
export Rime.Estimates.Strict.Masked (late)
theorem keeps_offer (room) {x : Req ρ W} (hx : late x) (s : Link ρ W) :
    Ends τ (Repair.Masked.step g a room x s) (·.2.1.offer = s.offer) := by
  cases x with
  | offer => cases hx
  | commit => cases hx
  | reveal u S cms sealed ctx M =>
    rw [Repair.Masked.step]; split
    · exact ends_ite (ends_then fun _ => ends_ite (ends_then fun _ => ends_then fun _ => ends_pure (by split <;> rfl)) (ends_pure rfl))
        (ends_pure rfl)
    · exact ends_pure rfl
  | sign u sd =>
    rw [Repair.Masked.step]; split
    · exact ends_ite (ends_then fun _ => ends_ite (ends_then fun _ => ends_ite (ends_then fun _ => ends_then fun _ =>
        ends_then fun _ => ends_then fun _ => ends_pure rfl) (ends_pure rfl)) (ends_pure rfl)) (ends_pure rfl)
    · exact ends_pure rfl
  | answer u want =>
    rw [Repair.Masked.step]; split
    · exact ends_ite (ends_then fun _ => ends_then fun _ => ends_pure rfl) (ends_pure rfl)
    · exact ends_pure rfl

def Rel (_ : Dig) (_ : Fin ρ.n) (s' : Link ρ W × Dig) (s : Link ρ W) (m : Option Seed) : Prop :=
  s'.1 = s ∧ s'.2 = m.elim 0 (handle τ) ∧ ∀ u, s.offer = some u → s'.2 = u
theorem passes {m : Option Seed} {r : Seed} (h : ¬ (fireOf τ m r).isSome) :
    handle τ r ≠ m.elim 0 (handle τ) ∧ handle τ r ≠ 0 ∧ r ≠ 0 := by
  unfold fireOf at h
  split_ifs at h with h₁ h₂
  · simp at h
  · simp at h
  · exact ⟨fun e => h₂ (.inl e), fun e => h₂ (.inr e), fun e => h₁ (.inl e)⟩
theorem same (room) (x : Req ρ W) (s : Link ρ W) (m : Option Seed) :
    (fixed τ (watchStep g a room x s m)).map (·.1) = fixed τ (Repair.Masked.step g a room x s) := by
  cases x with
  | offer =>
    rw [watchStep, Repair.Masked.step]
    split_ifs
    · rw [fx_watch, fx_lax, PMF.map_bind]; exact congrArg _ (funext fun _ => PMF.pure_map ..)
    · exact PMF.pure_map ..
  | commit u salt =>
    rw [watchStep, Repair.Masked.step]
    split_ifs
    · rw [fx_values, fx_values]
      by_cases n : ∀ k, ((vals τ g a u salt).nonce k).isSome
      · rw [if_pos n, if_pos n, fx_labels, fx_watch, fx_lax, PMF.map_bind]; exact congrArg _ (funext fun _ => PMF.pure_map ..)
      · rw [if_neg n, if_neg n]; exact PMF.pure_map ..
    · exact PMF.pure_map ..
  | _ => exact (congrArg _ (fixed_map ..)).trans ((PMF.map_comp ..).trans (PMF.map_id _))
theorem follows (room) (x : Req ρ W) (s : Link ρ W) (last : Dig) (m : Option Seed)
    (F : Option x.Rep × (Link ρ W × Dig) × List (Note (setting ρ W)) → ℝ≥0∞)
    (F' : Result (Repair.Masked.signer ρ W) x × Option Seed × Option (Fire (Repair.Masked.signer ρ W)) → ℝ≥0∞)
    (e : last = m.elim 0 (handle τ)) (o : ∀ u, s.offer = some u → last = u)
    (le : ∀ r' r, r.2.2.isSome ∨ (r'.1 = r.1.1 ∧ r'.2.2 = r.1.2.2 ∧ Rel τ g.gid a.i r'.2.1 r.1.2.1 r.2.1) → F r' ≤ F' r) :
    avg (fixed τ (step g a room x (s, last))) F ≤ avg (fixed τ (watchStep g a room x s m)) F' := by
  have still (hx : late x) :
      avg (fixed τ ((fun r => (r.1, (r.2.1, last), r.2.2)) <$> Repair.Masked.step g a room x s)) F ≤
        avg (fixed τ ((·, m, none) <$> Repair.Masked.step g a room x s)) F' := by
    rw [fixed_map, fixed_map, avg_map, avg_map]
    exact avg_le_avg fun r hr => le _ _ (.inr ⟨rfl, rfl, rfl, e, fun u h => o u (keeps_offer τ g a room hx s r hr ▸ h)⟩)
  have one {p p'} (h : F p ≤ F' p') : avg (fixed τ (pure p : Z ρ W _)) F ≤ avg (fixed τ (pure p' : Z ρ W _)) F' := by
    rwa [fixed_pure, fixed_pure, avg_pure, avg_pure]
  cases x with
  | offer =>
    rw [watchStep, step]
    split_ifs
    · rw [fx_watch, fx_strict, avg_bind, avg_bind]
      refine avg_le_avg fun r _ => one (le _ _ ?_)
      by_cases f : (fireOf τ m r).isSome
      · exact .inl f
      · rw [if_pos (e ▸ passes τ f)]; exact .inr ⟨rfl, rfl, rfl, rfl, fun _ h => Option.some.inj h⟩
    · exact one (le _ _ (.inr ⟨rfl, rfl, rfl, e, o⟩))
  | commit u salt =>
    rw [watchStep, step]
    split_ifs with h
    · rw [fx_values, fx_values]
      by_cases n : ∀ k, ((vals τ g a u salt).nonce k).isSome
      · rw [if_pos n, fx_labels, fx_watch, avg_bind]
        by_cases d : Hidden g.toGroup (vals τ g a u salt)
        · rw [if_pos ⟨n, d⟩, fx_strict, avg_bind]
          refine avg_le_avg fun r _ => one (le _ _ ?_)
          rw [if_neg (not_not.2 d)]
          by_cases f : (fireOf τ m r).isSome
          · exact .inl f
          · rw [if_pos ((e.symm.trans (o u h.1)) ▸ passes τ f)]; exact .inr ⟨rfl, rfl, rfl, rfl, fun _ h => Option.some.inj h⟩
        · rw [if_neg fun k => d k.2, ← avg_const (unif Seed) (avg _ F)]
          exact avg_le_avg fun r _ => one (le _ _ (.inl (by rw [if_pos d]; rfl)))
      · rw [if_neg n, if_neg fun k => n k.1]
        exact one (le _ _ (.inr ⟨rfl, rfl, rfl, e, nofun⟩))
    · exact one (le _ _ (.inr ⟨rfl, rfl, rfl, e, o⟩))
  | reveal => exact still trivial
  | sign => exact still trivial
  | answer => exact still trivial
theorem mirrors : (watch ρ W).Mirrors (⟨none, none⟩, 0) step Rel where
  start _ _ _ := ⟨rfl, rfl, nofun⟩
  same τ g a room x s m := (fixed_map ..).trans (same τ g a room x s m)
  step τ g a room x := by
    rintro ⟨s', last⟩ s m F F' ⟨rfl, e, o⟩ le
    exact follows τ g a room x s' last m F F' e o le
end Rime.Estimates.Repair.Strict.Masked
