import Graupel.Adaptive.Keys.Witness.Claims
import Graupel.Adaptive.Keys.Witness.HiddenSpec
/-! # The witnesses of the form with hidden keys -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden
open Classical Finset Function Common Common.Threshold
open Graupel.Adaptive.After.Control (moves)
open Graupel.Tamper (mm mb bm)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {α β : Type}
attribute [local irreducible] Tamper.Short

theorem lazy_next {q : Prog Cell Cell.Ans α} {f f' : α → Prog Cell Cell.Ans β} {ν} (h : ∀ a t, lazy ν (f a) t = lazy ν (f' a) t) (t) :
    lazy ν (q >>= f) t = lazy ν (q >>= f') t := by rw [lazy_bind, lazy_bind]; exact congrArg _ (funext fun r => h ..)
variable (test : Tamper.Release.Test E) (new : List Release.Entry → Log (scheme F T N) → Forgery types → Prop)
/-- The rest of each game. -/
def hiddenRest (p : Prog _ (Reply S F T N) (Forgery types)) (s : Kept F T N) : Prog Cell Cell.Ans Prop :=
  p.serve (answer S F T N test) s >>= fun r => (fun forged => r.2.play.changed ∧ Short r.2.play.κ ∧
    (∀ a ∈ r.2.hashed, ∀ b ∈ r.2.hashed, F.hash a = F.hash b → a = b) ∧ forged) <$>
    ((model F T N).forged 4 (new r.2.play.record) r.1 r.2.play.g).via shared
def openRest (p : Prog _ (Reply S F T N) (Forgery types)) (s : Play F T N) : Prog Query Query.Ans Prop :=
  p.serve (After.answer S F T N test) s >>= fun r => (fun forged => r.2.changed ∧ Short r.2.κ ∧ forged) <$>
    (model F T N).forged 4 (new r.2.record) r.1 r.2.g
theorem rest_eq {ν} (p : Prog _ (Reply S F T N) (Forgery types)) (h : Law.Calls touches p 0) : ∀ (s : Play F T N) C t,
    lazy ν (hiddenRest test new p ⟨s, C, []⟩) t = lazy ν ((openRest test new p s).via shared) t := by
  induction p with
  | ret a =>
    refine fun s C t => congrArg (lazy ν · t) (Eq.trans ?_ (Eq.symm (Common.via_map ..)))
    exact congrArg (· <$> ((model F T N).forged 4 (new s.record) a s.g).via shared) (funext fun _ => by simp)
  | draw q k ih =>
    refine fun s C t => PMF.ext fun b => tsum_congr fun a => ?_
    by_cases m : a ∈ q.support
    · exact congrArg (q a * · b) (ih a (h a m) s C t)
    · rw [not_not.1 m, zero_mul, zero_mul]
  | ask x k ih =>
    rintro ⟨a, b, κ, g, l⟩ C t
    have step (c : Reply S F T N x × Play F T N → Finset Party) (e : answer S F T N test x ⟨⟨a, b, κ, g, l⟩, C, []⟩ =
        (fun r => (r.1, ⟨r.2, c r, []⟩)) <$> (After.answer S F T N test x ⟨a, b, κ, g, l⟩).via shared) :
        lazy ν (hiddenRest test new (.ask x k) ⟨⟨a, b, κ, g, l⟩, C, []⟩) t = lazy ν ((openRest test new (.ask x k) ⟨a, b, κ, g, l⟩).via shared) t := by
      have u : hiddenRest test new (.ask x k) ⟨⟨a, b, κ, g, l⟩, C, []⟩ = (After.answer S F T N test x ⟨a, b, κ, g, l⟩).via shared >>= fun r =>
        hiddenRest test new (k r.1) ⟨r.2, c r, []⟩ := (Law.bind_assoc ..).trans ((congrArg (· >>= _) e).trans (bm ..))
      have v : openRest test new (.ask x k) ⟨a, b, κ, g, l⟩ = After.answer S F T N test x ⟨a, b, κ, g, l⟩ >>= fun r =>
        openRest test new (k r.1) r.2 := Law.bind_assoc ..
      rw [u, v, Common.via_bind]
      exact lazy_next (fun r => ih r.1 (by simpa using h.2 r.1) r.2 (c r)) t
    rcases x with (x | d) | c
    · cases b
      · exact step _ rfl
      refine step (fun _ => C) ?_
      rcases x with (z | z) | _ | i | ⟨_, x⟩
      · rfl
      · exact absurd h.1 (by simp [touches])
      · exact absurd h.1 (by simp [touches])
      · simp only [answer, After.answer, Falls.hosting, Model.answer]; split_ifs <;> rfl
      · exact x.elim
    all_goals exact step _ rfl
theorem alike : Alike := fun S E F T N A test new h => by
  rw [chance, After.chance, Env.Pr, Env.Pr, Out.law_random, Out.law_random, ← Hop.Moment.tables.1 _ _ _ _ _ Query.law
    (laws PrfInput.dist Query.law) Sum.inr (fun _ v => v) _ Sum.inr_injective fun _ => PMF.map_id _]
  refine congrArg (fun p : PMF Prop => (p True).toReal) ((lazy_next (fun y => rest_eq test new _ (h _) _ _) _).trans ?_)
  exact congrArg (lazy _ · _) (Common.via_bind ..).symm
theorem won : Won := fun S E F T N C C' c d msg apart few => by
  intro A
  have up {α : Type} {p : Adaptive.Control.Player F T N α} (u : Law.Calls (fun x => touches (S := S) (.inl (.inl x))) p 0) :
      Law.Calls touches (moves S F T N p) 0 := by
    induction p with
    | ret _ => trivial
    | draw _ k ih => exact fun y m => ih y (u y m)
    | ask x k ih => exact ⟨u.1, fun r => Law.calls_mono (ih r (Law.calls_mono (u.2 r) (Nat.sub_le ..))) (Nat.zero_le _)⟩
  have falls (l : List Party) : Law.Calls (fun x => touches (S := S) (.inl (.inl x))) (Adaptive.Control.falls F T N l) 0 := by
    induction l with
    | nil => trivial
    | cons j l ih => exact ⟨le_rfl, fun _ => Hop.calls_add (p := Adaptive.Control.falls F T N l) (m := 0) ih fun _ => trivial⟩
  have none (y) : Law.Calls touches (A y) 0 := Hop.calls_add (n := 0) (m := 0) (up (falls _)) fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ =>
    up (Hop.calls_add (n := 0) (m := 0) (falls _) fun _ => Law.calls_map.2
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩)⟩⟩
  obtain ⟨-, a, b⟩ := Control.won S E F T N C C' c d msg apart few
  exact ⟨fun m => (alike S E F T N A _ _ none).trans (a m), fun t => (alike S E F T N A _ _ none).trans (b t)⟩
end Graupel.Adaptive.After.Hidden
