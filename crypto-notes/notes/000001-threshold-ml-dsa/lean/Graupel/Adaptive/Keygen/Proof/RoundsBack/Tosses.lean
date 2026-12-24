import Graupel.Adaptive.Keygen.Proof.RoundsBack.Plan
import Graupel.Adaptive.Keygen.Proof.Rounds.Hides
/-! # Part (b) on real messages: the tosses become real again -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Common.Hop (calls_add calls_ite calls_via)
open Common.Channels (win)
open Moulin.Engine (Crs Trapdoor FirstDraws)
open Graupel.Keygen.Links (Hosting)
open Graupel.Keygen.Whole.Counting (serve_one)
open Net (Seat Base)
open Rounds (Joint Toss Tag tosses tossed recast win_recast prune₂ moves_steps isHash isEarly)
open Counting
open scoped ENNReal
set_option exponentiation.threshold 600
namespace Toss

/-! ## A bound on wins in one direction gives a bound on means in the other -/
section
variable {Q α σ σ' : Type} {R : Q → Type}
/-- A coin that is false with chance a. -/
def against (a : ℝ≥0∞) : PMF Bool := .ofFintype (fun b => if b then 1 - min a 1 else min a 1) (by simp [tsub_add_cancel_of_le])
def failing (p : Prog Q R α) (ψ : α → ℝ≥0∞) : Prog Q R Prop := p >>= fun a => (· = true) <$> sample (against (ψ a))
theorem win_failing (g : Hosting R σ) (p : Prog Q R α) {ψ : α → ℝ≥0∞} (one : ∀ a, ψ a ≤ 1) (s : σ) :
    win g (failing p ψ) s + mean (lawWith g p s) (fun r => ψ r.1) = 1 := by
  rw [win, failing, mean_lawWith_seq, ← mean_add, ← mean_const (lawWith g p s) 1]
  refine congrArg _ (funext fun r => ?_)
  rw [mean_lawWith_map, lawWith_sample, mean_map, mean_ind_eq, against, PMF.ofFintype_apply, if_pos rfl, min_eq_left (one _)]
  exact tsub_add_cancel_of_le (one _)
theorem flip {g : Hosting R σ} {g' : Hosting R σ'} {p : Prog Q R α} {ψ : α → ℝ≥0∞} (one : ∀ a, ψ a ≤ 1) {s s' ε}
    (e : win g (failing p ψ) s ≤ win g' (failing p ψ) s' + ε) :
    mean (lawWith g' p s') (fun r => ψ r.1) ≤ mean (lawWith g p s) (fun r => ψ r.1) + ε := by
  have a := win_failing g p one s
  have b := win_failing g' p one s'
  refine (ENNReal.add_le_add_iff_left (a := win g' (failing p ψ) s') (ne_top_of_le_ne_top ENNReal.one_ne_top (Channels.win_le_one ..))).1 ?_
  rw [b, ← a, add_comm _ ε, ← add_assoc]
  exact add_le_add_left e _
end

/-! ## The run as a program on the tosses -/
variable {T N : ℕ} {J : Joint N} {E : Evaluator} {F : Primitives E} (h : Seat N) (s : Crs (Base N)) (π : Trapdoor (Base N)) {τ : Type}
  (H : Hosting (Asked.Ans (Λ := J.late) (T := T) (N := N) (F := F)) τ)
abbrev Rest (J : Joint N) := Tab (fun _ : Tag J => Key) × (Seat N → List (Option (FirstDraws (Base N)))) × Option Keygen.Whole.Held
/-- The code of porch with the host H inside and the tosses left open. -/
def inner (C : Finset Party) : (x : Calls T F J) → Rest J × τ → Prog (Toss J) (Tosses.Call.Ans _) (x.Ans T F J × Rest J × τ)
  | .inr (.inl (.inl x)), u => (·, u) <$> call x
  | x, u => (fun r => (r.1.1, r.1.2.2, r.2)) <$> sample (lawWith H (porch T J F h true s π C x (.init _, u.1)) u.2)
abbrev Seen (J : Joint N) := Prop × Rounds.Front J × Finset Party
def outer (x : Rounds.Move T J F) (u : Seen J × Rest J × τ) : Prog (Toss J) (Tosses.Call.Ans _) (x.Ans T J F × Seen J × Rest J × τ) :=
  (fun r => (r.1.1, (u.1.1 ∨ x = .late (.fall h.party) ∧ #u.1.2.2 + 1 < T ∨
    u.1.2.1.went h.party = none ∧ r.1.2.1.went h.party ≠ none ∧ r.2.1.2.2 = none, r.1.2), r.2)) <$>
    (agreeing (near T F J s u.1.2.1.world) x u.1.2).serve (inner h s π H u.1.2.2) u.2
def opened (A : Rounds.Adversary T J F) (t : τ) : Prog (Toss J) (Tosses.Call.Ans _) (Forgery types × τ) :=
  (fun r => (if r.2.1.1 ∨ r.2.1.2.1.went h.party = none then { r.1 with sig := ⟨[], 0, fun _ => false⟩ } else r.1, r.2.2.2)) <$>
    (A s).serve (outer h s π H) ((False, .start J, ∅), (fun _ => none, fun _ => [], none), t)
variable (real : Bool)
theorem inner_law (C x) (u : (Rest J × τ) × Tosses.State (J.plan {h})) :
    (under (tossed J h real) (inner h s π H C) x u).map (fun r => (r.1, ((r.2.2, r.2.1.1), r.2.1.2))) =
      under H (porch T J F h real s π C) x ((u.2, u.1.1), u.1.2) := by
  obtain ⟨⟨⟨g, f, y⟩, t⟩, z⟩ := u
  rcases x with x | (x | a) | ⟨j, x⟩ | ⟨w, a⟩
  · cases x <;> simp only [under, inner, porch, lawWith_map, lawWith_sample, PMF.map_comp] <;> rfl
  · simp only [under, inner, porch, lawWith_map, lawWith_sample, lawWith_call, PMF.map_comp]; rfl
  · simp only [under, inner, porch]
    cases g a <;> simp only [Option.elim_none, Option.elim_some, lawWith_map, lawWith_sample, lawWith_pure, PMF.map_comp, PMF.pure_map] <;> rfl
  all_goals simp only [under, inner, porch, lawWith_map, lawWith_sample, lawWith_pure, PMF.pure_map]
theorem native_law (A : Rounds.Adversary T J F) (t : τ) (φ : Forgery types → τ → ℝ≥0∞) :
    (mean (lawWith H (native T J F h real s π A) t) fun r => φ r.1 r.2) =
      mean (lawWith (tossed J h real) (opened h s π H A t) (.init _)) fun r => φ r.1.1 r.1.2 := by
  rw [native, opened, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  rw [← lawWith_abs (h := under (tossed J h real) (outer h s π H)) (fun u => ((u.1.1, u.2, u.1.2.1), u.1.2.2)) (fun x u => ?_) (A s)
    (((False, .start J, ∅), (fun _ => none, fun _ => [], none), t), .init _), mean_map]
  have e := lawWith_abs (h := under (tossed J h real) (inner h s π H u.1.1.2.2)) (h' := under H (porch T J F h real s π u.1.1.2.2))
    (fun v => ((v.2, v.1.1), v.1.2)) (inner_law h s π H real _)
    (agreeing (near T F J s u.1.1.2.1.world) x u.1.1.2) (u.1.2, u.2)
  refine PMF.ext fun z => ?_
  rw [← mean_ind_eq, ← mean_ind_eq, mean_map, under, under, mean_map, mean_map, outer, mean_lawWith_map, mean_lawWith_map,
    mean_lawWith_serve, mean_lawWith_serve]
  exact Eq.symm ((congrArg (mean · _) e.symm).trans (mean_map ..))
variable {h s π H} in
theorem opened_calls {A : Rounds.Adversary T J F} {qH q M m a b : ℕ} (u : Rounds.Counted T J F A qH q M m) (o : Toss J → Bool)
    (e : ∀ x, (o x).toNat ≤ match x with | .G _ => a | _ => b) (t : τ) : Law.Calls o (opened h s π H A t) (a * q + 3 * b * m) := by
  let k : Calls T F J → Bool := Sum.elim (fun _ => false) (Sum.elim (Sum.elim o fun _ => false) fun _ => false)
  have all (w C x v) : Law.Calls k (Rounds.moves 1 (near T F J s w) C x v) (a * (isHash x).toNat + 3 * b * (isEarly x).toNat) :=
    moves_steps (P := near T F J s w) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) (fun x => ⟨e x, fun _ => trivial⟩) ..
  have agrees (w x v) : Law.Calls k (agreeing (near T F J s w) x v) (a * (isHash x).toNat + 3 * b * (isEarly x).toNat) := by
    cases x with
    | pass j i t => exact calls_ite (Law.calls_map.2 (all ..)) trivial
    | _ => exact Law.calls_map.2 (all ..)
  have below (C x v) : Law.Calls o (inner h s π H C x v) (k x).toNat := by
    rcases x with x | (x | z) | x
    exacts [fun _ _ => trivial, Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial, fun _ _ => trivial]
  refine Law.calls_map.2 (serve_pair (a := isHash) (b := isEarly) (fun x v => ?_) (u.hashes s) (u.early s) _)
  exact Law.calls_map.2 (serve_one (below _) (agrees _ x _) _)
/-- The claim on tosses, for a program on the calls of both plans. -/
theorem claim (most : N ≤ 128) (p : Prog (Toss J) (Tosses.Call.Ans _) Prop) {q m : ℕ}
    (u : ∀ a b (o : Toss J → Bool), (∀ x, (o x).toNat ≤ match x with | .G _ => a | _ => b) → Law.Calls o p (a * q + 3 * b * m)) :
    win (tossed J h true) p (.init _) ≤ win (tossed J h false) p (.init _) + .ofReal (tosses q m) := by
  rw [win_recast, win_recast]
  have count {a b} (o : Tosses.Call (J.plan {h}) → Bool) (o' : Toss J → Bool) (e : ∀ x, (o' x).toNat ≤ match x with | .G _ => a | _ => b)
      (e' : ∀ x, Law.Calls o (recast J h x) (1 * (o' x).toNat)) := calls_via (u a b o' e) e'
  obtain ⟨p, one, two, same⟩ := prune₂
    (count (a := 1) (b := 0) (· matches .G _) (· matches .G _) (fun x => by cases x <;> exact le_rfl) fun x => by
      rcases x with (_ | _ | _) | _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
    (count (a := 0) (b := 1) (fun x => !(x matches .G _)) (fun x => !(x matches .G _)) (fun x => by cases x <;> exact le_rfl) fun x => by
      rcases x with (_ | _ | _) | _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
  rw [win, win, same, same]
  have := Tosses.claim (J.plan {h}) p (1 * (1 * q + 3 * 0 * m)) (1 * (0 * q + 3 * 1 * m))
    (by convert one using 2 with x; cases x <;> rfl) (by convert two using 2 with x; cases x <;> rfl)
  rw [wins_eq_t, wins_eq_t] at this
  refine this.trans (add_le_add_right ?_ _)
  have card : (Fintype.card Moulin.Engine.Piece : ℝ≥0∞) = 2 ^ 512 := by
    rw [ZMod.card]; unfold Moulin.Engine.pieces; exact Nat.cast_pow ..
  have le : 1 * (1 * q + 3 * 0 * m) + 1 * (0 * q + 3 * 1 * m) * (N + 2) ≤ q + 390 * m := by nlinarith
  have e : ENNReal.ofReal (tosses q m) = 6 * ((q + 390 * m : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 512 := by
    rw [tosses, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), show (q + 390 * m : ℝ) = (q + 390 * m : ℕ) by push_cast; rfl, ENNReal.ofReal_natCast]
    simp only [ENNReal.ofReal_ofNat]
  rw [e, Tosses.guesses]
  erw [card]
  rw [← ENNReal.add_div, ← ENNReal.add_div, ← add_mul, ← add_mul, show (2 + 2 + 2 : ℝ≥0∞) = 6 by norm_num]
  gcongr
end Toss
attribute [local irreducible] Toss.opened in
theorem tosses_le : Tosses := fun T N J E F h A qH q M m τ H φ t s π most u later => by
  rw [Toss.native_law, Toss.native_law]
  exact Toss.flip (ψ := fun r : Forgery types × τ => φ r.1 r.2) (fun _ => later.one ..) (Toss.claim h most _ fun a b o e =>
    calls_add (m := 0) (Toss.opened_calls u o e t) fun _ _ _ => trivial)
end Graupel.Adaptive.Keygen.RoundsBack
