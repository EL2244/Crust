import Model.Lighter.GaMass
import Model.Skel.FSMain
/-! Masks are drawn at the calls, on a flat state. -/
namespace Lighter
open Skel Sig E2E Classical Skel.Dist Skel.Prog
/-- A value that one step alone reads may be drawn at this step. -/
theorem once {W σ Q A α : Type} {D : Dist W} (hD : D.mass = 1) (st : W → Step σ Q A) (st' : Step σ Q A) (hot : σ → Q → Prop) (spent : σ → Prop)
    (h1 : ∀ s q, ¬ hot s q → ∀ w, st w s q = st' s q)
    (h2 : ∀ s q, hot s q → (∀ G, (st' s q).E G = D.E fun w => (st w s q).E G) ∧ ∀ w r, (st w s q).Supp r → spent r.2)
    (h3 : ∀ s q, spent s → ¬ hot s q ∧ ∀ r, (st' s q).Supp r → spent r.2)
    (T : Prog Q A α) (s : σ) (G : α × σ → Rat) : D.E (fun w => (T.run (st w) s).E G) = (T.run st' s).E G := by
  have aux : ∀ (w : W) (T : Prog Q A α) (s : σ), spent s → (T.run (st w) s).E G = (T.run st' s).E G := by
    intro w T
    induction T with
    | ret x => intro s _; rfl
    | ask q k ih =>
      intro s hs
      simp only [run, E_bind]
      rw [h1 s q (h3 s q hs).1]
      exact E_congr_supp fun r hr => ih r.1 r.2 ((h3 s q hs).2 r hr)
    | coin d k ih => intro s hs; simp only [run, E_bind]; exact E_congr _ fun b => ih b s hs
  induction T generalizing s with
  | ret x => simp only [run, E_pure]; exact PF.E_one hD _
  | ask q k ih =>
    simp only [run, E_bind]
    by_cases h : hot s q
    · rw [(h2 s q h).1]
      exact E_congr _ fun w => E_congr_supp fun r hr => aux w _ _ ((h2 s q h).2 w r hr)
    · simp only [h1 s q h]
      rw [E_comm]
      exact E_congr _ fun r => ih r.1 r.2
  | coin d k ih => simp only [run, E_bind]; rw [E_comm]; exact E_congr _ fun b => ih b s

/-- The flat form of a state. -/
def flatOf (σ : St) : Flat Pre := ⟨σ.tbl, σ.used, σ.stage, σ.blocks.length, fun j => (σ.blocks[j.1]?.map (· j.2)).getD .done⟩
theorem flat_get (σ : St) (i a : Nat) : (flatOf σ).get .done i a = Layer.St.get σ i a := by
  unfold Flat.get Layer.St.get flatOf
  by_cases ha : a < 32 <;> by_cases hi : i < σ.blocks.length <;> simp [ha, hi]
theorem get_lt {σ : St} {i a : Nat} (h : Layer.St.get σ i a ≠ .done) : i < σ.blocks.length := by
  refine Classical.byContradiction fun hi => h ?_
  unfold Layer.St.get
  split
  · rw [List.getElem?_eq_none (by omega)]; rfl
  · rfl
theorem flat_put (σ : St) {i : Nat} (a : Nat) (p : Pre) (h : i < σ.blocks.length) : flatOf (Layer.St.put σ i a p) = (flatOf σ).put i a p := by
  unfold flatOf Layer.St.put Flat.put
  simp only [List.length_modify]
  congr 1
  funext j
  obtain ⟨j, b⟩ := j
  rw [List.getElem?_modify]
  by_cases e : i = j
  · subst e
    rw [List.getElem?_eq_getElem h]
    by_cases e' : b = a <;> simp [setAt, e', List.getElem?_eq_getElem h]
  · have : (j, b) ≠ (i, a) := fun x => e (Prod.mk.inj x).1.symm
    rw [setAt_ne _ _ this]
    cases σ.blocks[j]? <;> simp [e]
theorem flat_add (σ : St) (b : Nat → Pre) : flatOf { σ with blocks := σ.blocks ++ [b] } = (flatOf σ).add b := by
  unfold flatOf Flat.add
  simp only [List.length_append, List.length_cons, List.length_nil]
  congr 1
  funext j
  by_cases e : j.1 = σ.blocks.length
  · simp [e]
  · rw [if_neg e]
    by_cases l : j.1 < σ.blocks.length
    · rw [List.getElem?_append_left l]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

namespace Layer
variable (K : Layer) (sb : Ball) (A : Mat) (s : Nat → Int)
/-- The flat functionality with given laws of the two answers of key generation. -/
noncomputable def stepG (sd tt : Nat → Nat) (Dk : Dist (Nat → Int)) (Dc : (Nat → Nat → Fin 256) → Dist (Nat → Int)) (σ : Flat Pre) :
    Call → Dist (Ans × Flat Pre)
  | .key => if σ.stage = 0 then Dk.map fun m => (.key sd tt m, { σ with stage := 1 }) else .pure (.no, σ)
  | .convert V => if σ.stage = 1 then (Dc V).map fun m => (.ints m, { σ with stage := 2 }) else .pure (.no, σ)
  | q => K.stepL sb A s false sd tt σ q
theorem stepG_eq (sd tt : Nat → Nat) : K.stepG sb A s sd tt (masked K.d (-1) s) (fun V => masked 49 1 (K.blindOf s V))
    = K.stepL sb A s false sd tt := by
  funext σ q; cases q <;> rfl
theorem stepG_stage (sd tt : Nat → Nat) (Dk Dc) (σ : Flat Pre) (q : Call) (r) (h : (K.stepG sb A s sd tt Dk Dc σ q).Supp r) :
    σ.stage ≤ r.2.stage := by
  have p : ∀ {r : Ans × Flat Pre} {a : Ans} {σ' : Flat Pre}, (Dist.pure (a, σ')).Supp r → σ.stage ≤ σ'.stage → σ.stage ≤ r.2.stage :=
    fun h e => by rw [supp_pure h]; exact e
  have m : ∀ {β : Type} {d : Dist β} {f : β → Ans × Flat Pre} {r : Ans × Flat Pre}, (d.map f).Supp r → (∀ x, σ.stage ≤ (f x).2.stage) →
      σ.stage ≤ r.2.stage := fun h e => by obtain ⟨x, _, rfl⟩ := supp_map h; exact e x
  cases q with
  | hash x => exact m h fun _ => Nat.le_refl _
  | key =>
    simp only [stepG] at h; split at h
    · exact m h fun _ => by show σ.stage ≤ 1; omega
    · exact p h (Nat.le_refl _)
  | convert V =>
    simp only [stepG] at h; split at h
    · exact m h fun _ => by show σ.stage ≤ 2; omega
    · exact p h (Nat.le_refl _)
  | sample row f xa void =>
    simp only [stepG, stepL] at h; split at h
    · split at h
      · exact m h fun _ => Nat.le_refl _
      · exact p h (Nat.le_refl _)
    · exact p h (Nat.le_refl _)
  | opn i a μ wa =>
    simp only [stepG, stepL] at h; split at h
    · obtain ⟨y, _, h⟩ := supp_bind h
      simp only [Bool.false_eq_true, if_false] at h
      exact m h fun _ => Nat.le_refl _
    · exact p h (Nat.le_refl _)
  | test i a c =>
    simp only [stepG, stepL] at h; split at h
    · split at h
      · exact m h fun _ => Nat.le_refl _
      · exact p h (Nat.le_refl _)
    · exact p h (Nat.le_refl _)
  | release i a =>
    simp only [stepG, stepL] at h; split at h
    · rw [supp_pure h]; split <;> exact Nat.le_refl _
    · exact p h (Nat.le_refl _)
theorem once_key {W α : Type} {D : Dist W} (hD : D.mass = 1) (m : W → Nat → Int) (sd tt : Nat → Nat) (Dc) (T : Prog Call Ans α) (σ G) :
    D.E (fun w => (T.run (K.stepG sb A s sd tt (.pure (m w)) Dc) σ).E G) = (T.run (K.stepG sb A s sd tt (D.map m) Dc) σ).E G := by
  refine once hD _ _ (fun σ q => q = .key ∧ σ.stage = 0) (fun σ => 1 ≤ σ.stage) (fun σ q h w => ?_) (fun σ q h => ?_) (fun σ q h => ?_) T σ G
  · cases q with
    | key => have : σ.stage ≠ 0 := fun e => h ⟨rfl, e⟩; simp only [stepG, if_neg this]
    | _ => rfl
  · obtain ⟨rfl, e⟩ := h
    simp only [stepG, if_pos e, E_map, E_pure]
    exact ⟨fun _ => trivial, fun w r hr => by obtain ⟨x, _, rfl⟩ := supp_map hr; exact Nat.le_refl _⟩
  · exact ⟨fun e => by have := e.2; omega, fun r hr => Nat.le_trans h (K.stepG_stage sb A s sd tt _ _ σ q r hr)⟩
theorem once_conv {W α : Type} {D : Dist W} (hD : D.mass = 1) (m : (Nat → Nat → Fin 256) → W → Nat → Int) (sd tt : Nat → Nat) (Dk)
    (T : Prog Call Ans α) (σ G) :
    D.E (fun w => (T.run (K.stepG sb A s sd tt Dk fun V => .pure (m V w)) σ).E G) = (T.run (K.stepG sb A s sd tt Dk fun V => D.map (m V)) σ).E G := by
  refine once hD _ _ (fun σ q => (∃ V, q = .convert V) ∧ σ.stage = 1) (fun σ => 2 ≤ σ.stage) (fun σ q h w => ?_) (fun σ q h => ?_)
    (fun σ q h => ?_) T σ G
  · cases q with
    | convert V => have : σ.stage ≠ 1 := fun e => h ⟨⟨V, rfl⟩, e⟩; simp only [stepG, if_neg this]
    | _ => rfl
  · obtain ⟨⟨V, rfl⟩, e⟩ := h
    simp only [stepG, if_pos e, E_map, E_pure]
    exact ⟨fun _ => trivial, fun w r hr => by obtain ⟨x, _, rfl⟩ := supp_map hr; exact Nat.le_refl _⟩
  · exact ⟨fun e => by have := e.2; omega, fun r hr => Nat.le_trans h (K.stepG_stage sb A s sd tt _ _ σ q r hr)⟩
def keyAns (w : Nat → Int) (i : Nat) : Int := if i < K.d then s i + -1 * w i else 0
def convAns (V : Nat → Nat → Fin 256) (w : Nat → Int) (i : Nat) : Int := if i < 49 then K.blindOf s V i + 1 * w i else 0
theorem step_flat (sd ξ : Nat → Nat) (w : Nat → Int) (σ : St) (q : Call) (G : Ans × Flat Pre → Rat) :
    (K.stepG sb A s sd (K.tt A ⟨s, sd, ξ, fun _ => 0⟩) (.pure (K.keyAns s w)) (fun V => .pure (K.convAns s V fun l => w (K.d + l))) (flatOf σ) q).E G
      = (K.step sb A ⟨s, sd, ξ, w⟩ σ q).E fun r => G (r.1, flatOf r.2) := by
  cases q with
  | hash x => simp only [stepG, stepL, step, E_map]; rfl
  | key =>
    have e : K.keyAns s w = fun n => if n < K.d then s n - w n else 0 := by funext n; unfold keyAns; split <;> omega
    simp only [stepG, step, E_pure, e]
    show (if σ.stage = 0 then _ else _ : Dist _).E G = _
    split
    · simp only [E_map, E_pure]; rfl
    · simp only [E_pure]
  | convert V =>
    have e : (K.convAns s V fun l => w (K.d + l)) = fun r => if r < 49 then
        sumTo K.d (fun n => ((((V r n).val % 16 : Nat) : Int) - 8) * s n) + w (K.d + r) else 0 := by
      funext n; unfold convAns blindOf; rw [Int.one_mul]
    simp only [stepG, step, E_pure, e]
    show (if σ.stage = 1 then _ else _ : Dist _).E G = _
    split
    · simp only [E_map, E_pure]; rfl
    · simp only [E_pure]
  | sample row f xa void =>
    simp only [stepG, stepL, step]
    cases K.rows[row]? with
    | none => simp only [E_pure]
    | some R =>
      simp only []
      split
      · simp only [E_map, flat_add]
      · simp only [E_pure]
  | opn i a μ wa =>
    simp only [stepG, stepL, step, flat_get]
    cases h : St.get σ i a with
    | fresh R f x xa =>
      have hi : i < σ.blocks.length := get_lt (by rw [h]; exact fun e => nomatch e)
      simp only [E_bind, E_map, Bool.false_eq_true, if_false]
      refine E_congr _ fun y => E_congr _ fun r => ?_
      rw [flat_put _ _ _ (by exact hi)]; rfl
    | _ => simp only [E_pure]
  | test i a c =>
    simp only [stepG, stepL, step, flat_get]
    cases h : St.get σ i a with
    | opened R x y sel =>
      have hi : i < σ.blocks.length := get_lt (by rw [h]; exact fun e => nomatch e)
      simp only []
      split
      · simp only [E_map, flat_put _ _ _ hi]
      · simp only [E_pure]
    | _ => simp only [E_pure]
  | release i a =>
    simp only [stepG, stepL, step, flat_get]
    cases h : St.get σ i a with
    | tested y sel c j =>
      have hi : i < σ.blocks.length := get_lt (by rw [h]; exact fun e => nomatch e)
      simp only [E_pure]
      split
      · simp only [flat_put _ _ _ hi]; rfl
      · rfl
    | _ => simp only [E_pure]
end Layer
end Lighter
namespace Lighter.Layer
open Skel Sig E2E Classical
open Sig.Assemble (coef toq)
variable {K : Layer} {sb : Ball} {A : Mat} {s : Nat → Int}
theorem hop_flat_gen {α : Type} (sd ξ : Nat → Nat) (T : Prog Call Ans α) (G : α → Table Bytes Y → List Y → Rat) :
    (draws wideN 0 (K.d + 49)).E (fun w => (T.run (K.step sb A ⟨s, sd, ξ, w⟩) ⟨[], [], 0, []⟩).E fun r => G r.1 r.2.tbl r.2.used)
      = (T.run (K.stepL sb A s false sd (K.tt A ⟨s, sd, ξ, fun _ => 0⟩)) (.init .done)).E fun r => G r.1 r.2.tbl r.2.used := by
  let g : α × Flat Pre → Rat := fun r => G r.1 r.2.tbl r.2.used
  let tt := K.tt A ⟨s, sd, ξ, fun _ => 0⟩
  let F : (Nat → Int) → (Nat → Int) → Rat := fun x y =>
    (T.run (K.stepG sb A s sd tt (.pure (K.keyAns s x)) fun V => .pure (K.convAns s V y)) (.init .done)).E g
  let ext : (Fin K.d → Int) → Nat → Int := fun x n => if h : n < K.d then x ⟨n, h⟩ else 0
  have e1 : ∀ x : Nat → Int, K.keyAns s (ext fun j => x j.val) = K.keyAns s x := fun x => by
    funext n; unfold keyAns; split
    · rename_i h; simp only [ext, dif_pos h]
    · rfl
  have e2 : ∀ (x y : Nat → Int), F (ext fun j => x j.val) y = F x y := fun x y => by simp only [F, e1]
  have h0 : flatOf ⟨[], [], 0, []⟩ = Flat.init .done := rfl
  have h1 : ∀ w, ((T.run (K.step sb A ⟨s, sd, ξ, w⟩) ⟨[], [], 0, []⟩).E fun r => G r.1 r.2.tbl r.2.used)
      = F (ext fun j => w j.val) fun l => w (K.d + l) := fun w => by
    rw [e2]
    exact (Prog.run_map flatOf (K.step_flat sb A s sd ξ w) T ⟨[], [], 0, []⟩ g).symm
  rw [Dist.E_congr _ h1, PF.draws_split wideN 0 K.d 49 fun x y => F (ext x) y]
  simp only [e2]
  have h2 : ∀ x, ((draws wideN 0 49).E fun y => F x y)
      = (T.run (K.stepG sb A s sd tt (.pure (K.keyAns s x)) fun V => masked 49 1 (K.blindOf s V)) (.init .done)).E g := fun x =>
    K.once_conv sb A s (draws_mass wide_mass _ _) (K.convAns s) sd tt _ T _ g
  rw [Dist.E_congr _ h2, K.once_key sb A s (draws_mass wide_mass _ _) (K.keyAns s) sd tt _ T _ g]
  rw [← K.stepG_eq sb A s sd tt]
  rfl
theorem hop_flat (sd ξ : Nat → Nat) (ζ : Int) (T : Prog Call Ans Sol) :
    (draws wideN 0 (K.d + 49)).E (fun w => (T.run (K.step sb A ⟨s, sd, ξ, w⟩) ⟨[], [], 0, []⟩).E fun r =>
      K.fin sb A ζ (K.abar A s) r.1 r.2.tbl r.2.used) = K.winL sb A s false sd (K.tt A ⟨s, sd, ξ, fun _ => 0⟩) ζ T :=
  hop_flat_gen sd ξ T (K.fin sb A ζ (K.abar A s))
end Lighter.Layer
