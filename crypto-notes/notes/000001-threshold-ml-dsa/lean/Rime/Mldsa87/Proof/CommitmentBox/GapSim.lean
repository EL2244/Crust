import Common.Hops.Proof.LawVia
import Rime.Mldsa87.Proof.CommitmentBox.GapBase
import Shared.Games.Base.MeanRime
open Common.Hop Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Tokens.Gapping
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {n M : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

abbrev Ent (ρ : Row) := Tok.Entry (Mldsa87.Mixes ρ) Dig (Cores ρ) (Cores ρ)
def entryOf (z : ℕ) (A : Mat) : Role ρ → Pack ρ Cn M → Ent ρ × Bool
  | .real b stop, v => ((v.1, if stop then none else some (b.x, blend b.r v.1.1 b.g)), false)
  | .gadget R d, v => let s := Lat.stack fun k => O.one A (d k) (v.2.1 k)
      (((s.1, v.1.2), s.2.map fun w => (fun k => (w k).1, blend R s.1 fun k => (w k).2)), false)
  | .mute .., v => ((v.1, none), false)
  | .shadow _ _ u ans, v => if v.2.2.1.val < z then (((u, v.2.2.2.val), ans), true) else ((v.1, none), false)
variable (A : Mat) (c : Cast ρ n) (f : Fin n → Dig → Pack ρ Cn M)
def tapes : Fin n → Tape ρ := fun θ =>
  (((c.roles θ).shown O A).1, ((c.roles θ).shown O A).2, fun mu => (entryOf O c.z A (c.roles θ) (f θ mu)).1)
def notes (a : Fin n → Option Dig) : Fin n → Option Bool :=
  fun θ => (a θ).map fun mu => (entryOf O c.z A (c.roles θ) (f θ mu)).2
def tapedH (ts : Fin n → Tape ρ) (x : Call ρ n) (s : Fin n → Option Dig) :
    Prog Empty Nothing (x.Reply × (Fin n → Option Dig)) :=
  raise ((taped A ts (fun _ => none)).host x s)
def tapedLaw (B : Caller ρ n) (ts : Fin n → Tape ρ) : PMF (Bool × (Fin n → Option Dig)) :=
  lazy (fun e : Empty => (e.elim : PMF (Nothing e))) ((B A).serve (tapedH A ts) fun _ => none) fun _ => none

section Eval
variable {O A f}
theorem noDraw_plain {Z α : Type} {V : Z → Type} {p : Prog Z V α} {k : ℕ} (h : Law.Plain (fun _ => true) p k) : NoDraw p := by
  induction p generalizing k with
  | ret a => trivial
  | draw q g ih => exact h.elim
  | ask x g ih => exact fun r => ih r (h.2.2 r)
variable (z : ℕ) (θ : Fin n) (mu : Dig) (r : Role ρ)
theorem noDraw_answer (u : Mldsa87.Mixes ρ) : NoDraw (r.answer (M := M) O A θ mu (z := z) u) := by
  cases r with
  | gadget R d => exact noDraw_map _ (noDraw_each fun _ => noDraw_call _)
  | shadow D d v ans => exact noDraw_map _ (noDraw_plain (Building.plain_marked z θ mu (.shadow D d v ans)))
  | _ => trivial
theorem eval_marked : Hop.eval (unpack f) (r.marked (Cn := Cn) (M := M) z θ mu) = (entryOf O z A r (f θ mu)).2 := by
  cases r with
  | shadow D d u ans => by_cases hz : (f θ mu).2.2.1.val < z <;> simp [Role.marked, entryOf, side, hz, unpack]
  | _ => rfl
theorem eval_ct : Hop.eval (unpack f) (r.ct (Cn := Cn) (M := M) z θ mu) = (entryOf O z A r (f θ mu)).1.1.2 := by
  cases r with
  | shadow D d u ans => by_cases hz : (f θ mu).2.2.1.val < z <;> simp [Role.ct, Role.marked, entryOf, side, hz, unpack]
  | _ => rfl
theorem eval_digits (k : Fin ρ.K) :
    Hop.eval (unpack f) (r.digits O z A θ mu k) = (entryOf O z A r (f θ mu)).1.1.1 k := by
  cases r with
  | shadow D d u ans => by_cases hz : (f θ mu).2.2.1.val < z <;> simp [Role.digits, Role.marked, entryOf, side, hz, unpack]
  | _ => rfl
theorem eval_answer :
    Hop.eval (unpack f) (r.answer O A θ mu (z := z) fun k => (entryOf O z A r (f θ mu)).1.1.1 k) = (entryOf O z A r (f θ mu)).1.2 := by
  cases r with
  | shadow D d u ans => by_cases hz : (f θ mu).2.2.1.val < z <;> simp [Role.answer, Role.marked, entryOf, side, hz, unpack]
  | gadget R d => simp only [Role.answer, entryOf, side, eval_map, eval_each, eval_call]; rfl
  | _ => rfl
end Eval

section Step
variable {O A c f} (pre : Mat → Vec 8 Fq → PMF (Cast ρ n))
theorem notes_none (a : Fin n → Option Dig) (θ : Fin n) : notes O A c f a θ = none ↔ a θ = none := Option.map_eq_none_iff
theorem notes_update (a : Fin n → Option Dig) (θ : Fin n) (mu : Dig) :
    notes O A c f (update a θ (some mu)) = update (notes O A c f a) θ (some (entryOf O c.z A (c.roles θ) (f θ mu)).2) := by
  funext θ'
  by_cases h : θ' = θ
  · subst h; simp [notes]
  · simp [notes, update_of_ne h]
variable (O A c f)
abbrev σ₀ (ρ : Row) (n : ℕ) := (Mat × Cast ρ n) × (Fin n → Option Bool)
def hostS (x : Call ρ n) (s : σ₀ ρ n) : Prog (Side ρ n) (Side.Ans Cn M) (x.Reply × σ₀ ρ n) := raise ((solver O M pre).host x s)
theorem step (x : Call ρ n) (a : Fin n → Option Dig) :
    fixed (unpack f) (hostS O pre x ((A, c), notes O A c f a)) =
      (lazy (fun e : Empty => e.elim) (tapedH A (tapes O A c f) x a) fun _ => none).map
        fun r => (r.1, ((A, c), notes O A c f r.2)) := by
  cases x with
  | «show» θ =>
    simp only [hostS, tapedH, taped, Game.on, raise_lower, lazy_pure, PMF.pure_map]
    exact congrArg PMF.pure (Prod.ext (Prod.ext rfl rfl) rfl)
  | ct θ mu =>
    show fixed (unpack f) (raise ((·, ((A, c), notes O A c f a)) <$> lower ((c.roles θ).ct c.z θ mu))) = _
    rw [raise_map, raise_lower, fixed_map, fixed_eval _ (noDraw_plain (Building.plain_ct c.z θ mu (c.roles θ))), eval_ct (O := O) (A := A)]
    simp only [tapedH, taped, Game.on, raise_lower, lazy_pure, PMF.pure_map]
    rfl
  | digits θ mu k =>
    show fixed (unpack f) (raise ((·, ((A, c), notes O A c f a)) <$> lower ((c.roles θ).digits O c.z A θ mu k))) = _
    rw [raise_map, raise_lower, fixed_map, fixed_eval _ (noDraw_plain (Building.plain_digits O c.z A θ mu (c.roles θ) k)),
      eval_digits]
    simp only [tapedH, taped, Game.on, raise_lower, lazy_pure, PMF.pure_map]
    rfl
  | ask θ mu =>
    show fixed (unpack f) (raise (lower (do
      let u ← each ρ.K fun k => (c.roles θ).digits O c.z A θ mu k; let ct ← (c.roles θ).ct c.z θ mu
      if notes O A c f a θ = none ∧ Passes u ct then do
        pure (some (← (c.roles θ).answer O A θ mu (z := c.z) u), (A, c),
          update (notes O A c f a) θ (some (← (c.roles θ).marked c.z θ mu)))
      else pure (none, ((A, c), notes O A c f a))))) = _
    rw [raise_lower, fixed_eval _ ?nd]
    case nd =>
      refine noDraw_bind (noDraw_each fun k => noDraw_plain (Building.plain_digits O c.z A θ mu (c.roles θ) k)) fun u =>
        noDraw_bind (noDraw_plain (Building.plain_ct c.z θ mu (c.roles θ))) fun ct => ?_
      split
      · exact noDraw_bind (noDraw_answer c.z θ mu (c.roles θ) u) fun _ =>
          noDraw_bind (noDraw_plain (Building.plain_marked c.z θ mu (c.roles θ))) fun _ => trivial
      · trivial
    simp only [tapedH, taped, Game.on, raise_lower, eval_bind, eval_each, eval_pure, tapes, lazy_pure, PMF.pure_map]
    simp only [eval_digits (O := O) (A := A), eval_ct (O := O) (A := A)]
    by_cases h : a θ = none ∧ Passes (entryOf O c.z A (c.roles θ) (f θ mu)).1.1.1 (entryOf O c.z A (c.roles θ) (f θ mu)).1.1.2
    · have h' : notes O A c f a θ = none ∧ Passes (entryOf O c.z A (c.roles θ) (f θ mu)).1.1.1
          (entryOf O c.z A (c.roles θ) (f θ mu)).1.1.2 := ⟨(notes_none a θ).2 h.1, h.2⟩
      rw [if_pos h', if_pos h]
      simp only [eval_bind, eval_pure, eval_answer (O := O) (A := A), eval_marked (O := O) (A := A), notes_update]
    · have h' : ¬ (notes O A c f a θ = none ∧ Passes (entryOf O c.z A (c.roles θ) (f θ mu)).1.1.1
          (entryOf O c.z A (c.roles θ) (f θ mu)).1.1.2) := fun h' => h ⟨(notes_none a θ).1 h'.1, h'.2⟩
      rw [if_neg h', if_neg h]
      rfl
end Step
end Rime.Mldsa87.Tokens.Gapping
