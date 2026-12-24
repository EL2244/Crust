import Rime.Mldsa87.Proof.EndPlantMid
import Rime.Mldsa87.Proof.EndPlantTwo
open Common.Hop Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Tool Rime.Kit
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn α : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (g : (z : Deep ρ T) → z.Ans Cn)
theorem fixed_each_prog {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {β : Type} {n : ℕ} (f : Fin n → Prog Z V β) :
    fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show fixed g (f 0 >>= fun a => each n (fun i => f i.succ) >>= fun v => pure (Fin.cons (α := fun _ => β) a v)) = _
    rw [fixed_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [fixed_bind, ih]; rfl
theorem fixed_deep (z : Deep ρ T) : fixed g (deep z : Y ρ T Cn (z.Ans Cn)) = .pure (g z) := rfl
theorem gives_midSrc (c : Bool) (ω : Whole) (sl : Slots ρ T) : Gives (midSrc O c ω) g (tabsM O g ω c) sl := by
  have base (y : Bytes) (e : ¬ y.length = 64) : (tabsM O g ω c).base y = g (.old (.f y)) := if_neg e
  have read (y : Bytes) : (tabsM O g ω c).read sl y = ((tabsM O g ω c).place sl y).getD ((tabsM O g ω c).base y) :=
    if_pos trivial
  have place (y : Bytes) : (tabsM O g ω c).place sl y = if y.length = 1088 then
      (named (fun h => ω.1 h) sl (toDig y)).bind fun a => if Lat.Good ρ.V a.2.A then
        (spot a.2 (g (.coins (ω, a.2, a.1, toDig y))) (pointsOf a.2 (toDig y) (fun k => (g (.seed (ω, a.2, a.1, toDig y)) k).2)
          (fun k => (g (.seed (ω, a.2, a.1, toDig y)) k).1)) y).map fun k => g (.own (ω, a.2, a.1, toDig y) k) else none
      else none := rfl
  refine ⟨fun h => rfl, fun y => ?_, fun y => ?_, fun tk d _ mu => ?_, fun tk d _ mu => ?_, fun tk d _ mu => rfl,
    fun tk d _ mu l => ?_, fun tk d _ mu p => ?_, fun _ _ => rfl, Iff.rfl⟩
  · rw [read, place]
    by_cases e : y.length = 64
    · simp only [midSrc, dRead, if_pos e, if_neg (show y.length ≠ 1088 by omega), Option.getD_none, tabsM]; rfl
    rw [base y e]; simp only [midSrc, dRead, if_neg e]
    by_cases f : y.length = 1088
    · simp only [if_pos f]
      cases named (fun h => ω.1 h) sl (toDig y) with
      | none => rfl
      | some a =>
        simp only [Option.elim, Option.bind_some]
        by_cases hg : Lat.Good ρ.V a.2.A
        · simp only [if_pos hg]
          erw [fixed_bind, fixed_deep, PMF.pure_bind, fixed_bind, fixed_deep, PMF.pure_bind]
          cases spot a.2 (g (.coins (ω, a.2, a.1, toDig y)))
            (pointsOf a.2 (toDig y) (fun k => (g (.seed (ω, a.2, a.1, toDig y)) k).2)
              (fun k => (g (.seed (ω, a.2, a.1, toDig y)) k).1)) y <;> rfl
        · rw [if_neg hg, if_neg hg]; rfl
    · simp only [if_neg f, Option.getD_none]; rfl
  · rw [place]
    simp only [midSrc, dHit]
    by_cases f : y.length = 1088
    · simp only [if_pos f]
      cases named (fun h => ω.1 h) sl (toDig y) with
      | none => rfl
      | some a =>
        simp only [Option.elim, Option.bind_some]
        by_cases hg : Lat.Good ρ.V a.2.A
        · simp only [if_pos hg]
          erw [fixed_bind, fixed_deep, PMF.pure_bind, fixed_bind, fixed_deep, PMF.pure_bind, fixed_pure]
          simp only [ne_eq, Option.map_eq_none_iff]
        · simp only [if_neg hg]; rfl
    · simp only [if_neg f]; rfl
  · simp only [midSrc, fixed_map]; erw [fixed_deep, PMF.pure_map]; rfl
  · simp only [midSrc, fixed_map]; erw [fixed_deep, PMF.pure_map]; rfl
  · dsimp only [midSrc, tabsM]
    erw [fixed_bind, fixed_deep, PMF.pure_bind, fixed_bind,
      fixed_each (v := fun k => g (.own (ω, d, tk, mu) k)) fun k => rfl, PMF.pure_bind, fixed_bind, fixed_sample]
    refine congrArg _ (funext fun f' => ?_)
    rw [fixed_bind, fixed_ite]
    split_ifs
    · erw [fixed_deep, PMF.pure_bind, PMF.pure_map]; rfl
    · rw [fixed_sample, ← PMF.bind_pure_comp]; rfl
  · dsimp only [midSrc, tabsM]
    erw [fixed_bind, fixed_deep, PMF.pure_bind, fixed_each_prog]
    refine congrArg _ (funext fun k => ?_)
    cases p k with
    | none => rfl
    | some y =>
      simp only [Option.elim, fixed_map, fixed_ite]
      split_ifs
      · rfl
      · rw [fixed_sample]; rfl
theorem chance_mid (c real guard : Bool) (w : Win) (B : Caller ρ T) : (mid T O c real guard w).chance B =
    (lazy (Deep.law O) (play (startOf T real guard) (midHost O c) (fun o s => close (midSrc O c s.1) w o s.2) B)
      (fun _ => none) true).toReal := chance_on ..
theorem fixed_mid (c real guard : Bool) (w : Win) (B : Caller ρ T) :
    fixed g (play (startOf T real guard) (midHost O c) (fun o s => close (midSrc O c s.1) w o s.2) B) true =
      avg (unif Whole) fun ω => avg (startLaw real guard) fun y =>
        Hop.val (step O (tabsM O g ω c)) (win (tabsM O g ω c) w) (B y.1) y.2 := by
  rw [play, fixed_bind, fixed_startOf, bind_true, avg_bind]
  refine congrArg (avg (unif Whole)) (funext fun ω => ?_)
  rw [avg_map]
  refine congrArg (avg (startLaw real guard)) (funext fun y => ?_)
  dsimp only [comp]
  refine (fixed_run g (midHost O c) (fun o s => close (midSrc O c s.1) w o s.2) (B y.1) (ω, y.2)).trans ?_
  rw [← val_carry (fun ω => step O (tabsM O g ω c)) (fun ω => win (tabsM O g ω c) w)]
  have h1 : (fun (x : Call ρ T) (st : Whole × State ρ T) => fixed g (midHost O c x st)) =
      fun x st => (step O (tabsM O g st.1 c) x st.2).map fun r => (r.1, (st.1, r.2)) := by
    funext x st; rw [midHost, fixed_map, fixed_engine O (gives_midSrc O g c st.1 st.2.slots)]
  have h2 : (fun (a : Dig × Bytes) (st : Whole × State ρ T) => fixed g (close (midSrc O c st.1) w a st.2) true) =
      fun a st => win (tabsM O g st.1 c) w a st.2 := by
    funext a st; rw [fixed_close (gives_midSrc O g c st.1 st.2.slots)]; exact win_pure _ _ _ _
  rw [h1, h2]
end Rime.Mldsa87.Ideal
