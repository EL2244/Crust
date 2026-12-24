import Rime.Proof.Shake.MarkStep
import Rime.Reasons.Proof.Shake.WhyCertify
import Rime.Reasons.Statement.Shake.Reductions
open Common.Hop Rime.Model Rime.Reasons Rime.Shake.Shown
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace Rime.Shake.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control Rime.Shake.Mk
open Rime.Reasons (Why roundKeys blankInst Lens val_attempt keys_from roundWhy_blank sure_firstOf sure_last sure_orSay sure_naming sure_unnamed sure_attempt sure_loadWhy)
variable {ρ : Row} {W : World ρ.n} {σ α D : Type}

def blankRun : Run ρ W σ → Run ρ W σ | .two _ _ v e m => .two 0 0 v e m | .other a => .other (blankInst a)
def blank (s : State ρ W σ) : State ρ W σ := ⟨_root_.Rime.Reasons.blank s.base, fun m => (s.live m).map blankRun⟩
def LensRun (j : Party (setting ρ W)) : Run ρ W σ → Prop | .other a => Lens j a | _ => True
structure Inv (s : State ρ W σ) : Prop where
  base : _root_.Rime.Reasons.Inv s.base
  live : ∀ m a, s.live m = some a → s.base.description.isSome ∧ ∃ j u, s.base.runs[m]? = some (j, u) ∧ j ∉ W.C ∧ LensRun j a

variable {C : Whole.Coding (signer ρ W)} {S : Coded C.L W.identity.VK σ}
theorem still_lift {p : Code C.L α} (h : NoDraw p) : Still C (OptionT.lift p : Step C α) := Live.noDraw_bind h fun _ => trivial
section
variable (h : S.Each Drawless)
include h
theorem still_unboxed (p i seed r) : Still C (unboxed C S p i seed r) := (still_check C p h r).bind fun _ => .up (sure_unbox _ _ _ _)
attribute [local irreducible] Sure in
theorem still_roundWhy (p i) {k} (hk : ∀ a y, Sure (k a y)) (a : Run ρ W σ) (r) : Still C (roundWhy C S p i k a r) := by
  rcases a with ⟨_, _, vw, e₁, mine⟩ | a
  · cases r <;> try exact trivial
    refine (still_lift (noDraw_each fun j => (Still.up (sure_round ..)).bind fun _ => still_passes C h ..)).bind fun v => .up ?_
    repeat' first
      | with_reducible first
        | exact Sure.H _ | exact Sure.test _ | exact Sure.need _ | exact Sure.pure _ | apply sure_firstOf | apply sure_last
        | apply sure_orSay | apply sure_naming | apply sure_unnamed | apply Sure.bind | intro _
  · show Still C ((unsigned r).elim _ _)
    cases unsigned r
    · trivial
    · exact .up ((hk ..).bind fun _ => sure_roundWhy ..)
omit h in
theorem sure_recoverWhy (i) (r : Rec ρ W σ) (b) : Sure (recoverWhy i r b) :=
  sure_firstOf (sure_orSay (.test _)) (sure_last (.elim (.pure _) fun _ => sure_loadWhy ..))
theorem still_whyWith {k b} (hk : ∀ j a y, Sure (k j a y)) (hb : ∀ p j r, Still C (b p j r)) (y : Move ρ W σ) (s) :
    Still C (whyWith C S k b y s) := by
  cases y
  · trivial
  · exact .up (sure_why ..)
  · exact (Still.up (.need _)).bind fun p => (Still.up (.need _)).bind fun ⟨j, _⟩ => (Still.up (.need _)).bind fun a =>
      (Still.up (.test _)).bind fun _ => still_roundWhy h p j (hk j) a _
  · exact (Still.up (.need _)).bind fun p => (Still.up (.test _)).bind fun _ => (still_lift (hb ..)).bind fun _ =>
      .up (sure_recoverWhy ..)
  · exact .up (sure_why ..)
  · exact .up (sure_why ..)
theorem still_why (y : Move ρ W σ) (s) : Still C (why C S y s) :=
  still_whyWith h sure_roundKeys (fun _ _ _ => still_unboxed h ..) y s
theorem still_whyFrom (d) (y : Move ρ W σ) (s) : Still C (whyFrom C S d y s) := by
  unfold whyFrom
  split
  · trivial
  · exact still_whyWith h (sure_spiltKeys d) (fun _ _ _ => .up ((Sure.test _).bind fun _ => .pure _)) y s
omit h in
theorem sure_spillRun (x p seed j) (a : Run ρ W σ) (r) : Sure (shownByRun x p seed j a r) := by
  unfold shownByRun
  split
  · exact (sure_attempt (sure_spill ..)).bind fun _ => .pure _
  · exact (sure_attempt (sure_toCert ..)).bind fun _ => (Sure.test _).bind fun _ => (sure_attempt (sure_spill ..)).bind fun _ => .pure _
  · exact .failure
theorem still_shows (x) (y : Move ρ W σ) (s) : NoDraw ((Shown.shows x C S).tell y s) := by
  refine Live.noDraw_map _ (show Still C (Shown.shownAt x C S y s) from ?_)
  cases y <;> try exact trivial
  · exact .up ((Sure.need _).bind fun _ => (Sure.need _).bind fun ⟨_, _⟩ => (Sure.need _).bind fun _ => sure_spillRun ..)
  · exact (Still.up (.need _)).bind fun _ => (Still.up (.test _)).bind fun _ => (still_unboxed h ..).bind fun _ => .pure _
end
attribute [local irreducible] Sure in
theorem sure_after (p) (a : Run ρ W σ) (r m) : Sure (after p a r m) := by
  unfold after
  split <;> repeat' first
    | with_reducible first | exact Sure.H _ | exact Sure.pure _ | exact Sure.failure | exact sure_view .. | apply Sure.bind | intro _
theorem sure_track (y : Move ρ W σ) (r s) : Sure (track y r s) := by
  cases y
  · exact (_root_.Rime.Reasons.sure_track ..).map _
  · exact (Sure.test _).bind fun _ => .pure _
  · exact (Sure.need _).bind fun _ => (Sure.test _).bind fun _ => (Sure.need _).bind fun _ =>
      (sure_attempt ((Sure.need _).bind fun _ => sure_after ..)).bind fun _ => .pure _
  · exact (Sure.need _).bind fun _ => (Sure.test _).bind fun _ => (sure_named _ _ _).bind fun _ => .pure _
  · exact .failure
  · exact (_root_.Rime.Reasons.sure_track ..).map _

variable (G : (z : Hash) → Ans C.L z) (x : Tests)
theorem sval_lift (p : Code C.L α) : sval C G (OptionT.lift p) = some (ev G p) := ev_bind ..
theorem fixed_told (τ : Tell ρ W σ C.L D) (h : ∀ y s, NoDraw (τ.tell y s)) (y : Move ρ W σ) (s) :
    fixed G (answer x C S τ y s) = (fixed G (Shake.answer x C S y s)).map fun r =>
      ((r.1, if refuses y r.1 then ev G (τ.tell y s) else τ.quiet), r.2) := by
  rw [answer, Hop.fixed_bind, PMF.map]
  congr 1; funext r
  rw [fixed_map, comp_apply]
  split
  · rw [fixed_of_noDraw G (h y s), PMF.pure_map]
  · exact PMF.pure_map ..
theorem box_ne {p i seed} {r : Rec ρ W σ} {b} (h : sval C G (unboxed C S p i seed r) = some b) : b ≠ [] := by
  simp only [unboxed, sval_bind, sval_check, sval_up, unbox, val_bind, Option.bind_eq_some_iff, val_test_some, val_H, val_pure,
    Option.some.injEq, Option.ite_none_right_eq_some] at h
  obtain ⟨_, ⟨⟨t, -⟩, -⟩, _, rfl, _, -, _, -, rfl⟩ := h
  have w : 0 < (setting ρ W).width := lt_of_lt_of_le i.pos (Nat.le_add_right ..)
  intro e
  have n := congrArg List.length e
  simp only [xorBytes, List.length_zipWith, (t i).2, secretLength, B.bytes, List.length_ofFn, List.length_nil] at n
  dsimp only [setting] at *; omega
def Certifies : Run ρ W σ → Reply ρ W σ → Prop | .other (.four ..), .four _ => True | _, _ => False
theorem certifying_iff {s : State ρ W σ} {m a} (e : s.live m = some (blankRun a)) (r) : Certifying (.deliver m r) s ↔ Certifies a r := by
  cases r <;> rcases a with _ | a <;> (try cases a) <;> simp only [Certifying, Certifies, e, blankRun, blankInst, reduceCtorEq]
theorem round_from (p seed j) {a : Run ρ W σ} (l : LensRun j a) (r) (d : ShownValues)
    (hd : d = (Live.val (tab C G) (shownByRun x p seed j a r)).getD .none) (P : Prop)
    (hP : P ↔ Certifies a r) :
    (if P ∧ d.keys = [] then some .nobody else sval C G (roundWhy C S p j (keysFrom d j) (blankRun a) r)) =
      sval C G (roundWhy C S p j (roundKeys j) a r) := by
  rcases a with ⟨_, _, vw, e₁, mine⟩ | a
  · rw [if_neg fun c => by cases r <;> exact hP.1 c.1]; cases r <;> rfl
  cases r with
  | one e =>
    rw [if_neg fun c => by cases a <;> exact hP.1 c.1]
    simp only [roundWhy, blankRun, unsigned, Option.elim_some, sval_up, roundWhy_blank]
    cases a <;> rfl
  | two e => rw [if_neg fun c => by cases a <;> exact hP.1 c.1]; rfl
  | three e u =>
    rw [if_neg fun c => by cases a <;> exact hP.1 c.1]
    simp only [shownByRun, val_bind, val_attempt, Option.bind_some, val_pure, Option.getD_some] at hd
    simp only [roundWhy, blankRun, unsigned, Option.elim_some, sval_up, roundWhy_blank, val_bind, hd, keys_from _ j l]
  | four e =>
    cases a with
    | four run rs v₂ v₃ rho sid e₃ ps got mine =>
      simp only [shownByRun, val_bind, val_attempt, Option.bind_some, val_pure, val_test] at hd
      simp only [roundWhy, blankRun, unsigned, Option.elim_some, sval_up, roundWhy_blank, val_bind]
      cases c : Live.val (tab C G) (toCert x p seed j run rs v₂ v₃ rho sid e₃ ps got mine e) with
      | some y =>
        rw [c] at hd
        rw [if_pos ⟨hP.2 trivial, by rw [hd, if_neg nofun]; rfl⟩, certify_nobody _ c]
      | none =>
        rw [c] at hd
        simp only [Option.isNone_none, if_true, Option.bind_some, Option.getD_some] at hd
        rw [if_neg fun u => ?_, hd, keys_from _ j (a := .four run rs v₂ v₃ rho sid e₃ ps got mine) l]
        have := u.2
        simp only [hd, Run.spill, val_bind, val_mapM', val_H, mapM_some, Option.bind_some, val_pure, shownBy] at this
        cases this
    | _ => rw [if_neg fun c => hP.1 c.1]; rfl
theorem why_from (y : Move ρ W σ) {s : State ρ W σ} (h : Inv s) :
    sval C G (whyFrom C S (ev G ((Shown.shows x C S).tell y s)) y (blank s)) = sval C G (why C S y s) := by
  have told : ev G ((Shown.shows x C S).tell y s) = (sval C G (Shown.shownAt x C S y s)).getD .none := ev_map ..
  rw [told, whyFrom, apply_ite (sval C G), sval_pure]
  cases y with
  | name p => exact if_neg fun c => c.1
  | start j => exact (if_neg fun c => c.1).trans ((sval_up ..).trans (sval_up ..).symm)
  | ack j gid => exact (if_neg fun c => c.1).trans ((sval_up ..).trans (sval_up ..).symm)
  | request m y =>
    exact (if_neg fun c => c.1).trans ((sval_up ..).trans ((_root_.Rime.Reasons.why_from (tab C G) (.request m y) h.base).trans (sval_up ..).symm))
  | recover j r =>
    rw [if_neg fun c => c.1]
    obtain ⟨⟨seed, vk, params, runs, procs, kept, log⟩, live⟩ := s
    simp only [why, whyWith, Shown.shownAt, blank, _root_.Rime.Reasons.blank, sval_bind, sval_up, val_need, val_test, sval_pure, sval_lift]
    rcases params with _ | p
    · rfl
    by_cases c : j ∈ W.C
    · simp only [c, not_true, if_false, Option.bind_some, Option.bind_none]
    simp only [c, not_false_eq_true, if_true, Option.bind_some]
    refine congrArg (fun b => Live.val (tab C G) (recoverWhy j r b)) ((sval_up ..).trans ?_)
    show _ = sval C G (unboxed C S p j (seed j) r)
    cases e : sval C G (unboxed C S p j (seed j) r) with
    | none => simp [val_test, ShownValues.none]
    | some b => simp [val_test, box_ne G e]
  | deliver m r =>
    cases e : s.live m with
    | none =>
      have n : (blank s).live m = none := by simp only [blank, e, Option.map_none]
      rw [if_neg fun c => by cases r <;> first | exact c.1 | (have := c.1; simp only [Certifying, n] at this; cases this)]
      simp only [why, whyWith, sval_bind, sval_up, val_need, n, e, Option.bind_none, Option.bind_fun_none]
    | some a =>
      obtain ⟨hp, j, u, hr, hj, l⟩ := h.live m a e
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hp
      have n : (blank s).live m = some (blankRun a) := by simp only [blank, e, Option.map_some]
      have n₁ : (blank s).base.description = some p := hp
      have n₂ : (blank s).base.runs[m]? = some (j, u.map blankInst) := by simp only [blank, _root_.Rime.Reasons.blank, List.getElem?_map, hr, Option.map_some]
      simp only [why, whyWith, Shown.shownAt, sval_bind, sval_up, val_bind, val_need, n, n₁, n₂, e, hp, hr, Option.bind_some, val_test,
        if_pos hj]
      exact round_from G x p (s.base.seed j) j l r _ rfl _ (certifying_iff n r)
end Rime.Shake.Reasons
