import Ml87.Glaze.Moulin.Proof.Engine.BaseSame
import Ml87.Glaze.Moulin.Proof.Engine.HopCoef
-- A copy of `Moulin.Proof.Engine.HopView`, cut to what is used here, with no constant changed.
open Common Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {σ : Type}

def coverReal (s : Crs G) (v : Fin 86 → O) : Field G → O
  | .line .ca => s.ca * v 0 + v 1 | .cm g => low (s.cm * v 0) g + nth v (2 + g)
  | .line (.cb g) => low (s.cb * v 0) g + Θ • nth v (2 + g) + nth v (44 + g) | _ => 0
def coverFlat (u : Field G → O) : Field G → O
  | .line .ca => u (.line .ca) | .cm g => u (.cm g) | .line (.cb g) => u (.line (.cb g)) | _ => 0
def stage (n : ℕ) (s : Crs G) (j : Party G) (rk : Fin 6 → O) (sk uk : O) (e2 : Fin 6 → O) (e3 : Fin 32 → O)
    (e0 e1 : Fin 1 → O) (nz : Fin 176 → O) (u : Field G → O) : Field G → O
  | .line (.ua i c) => if i = j then (if n < 1 then ∑ e, s.Ae c e * rk e + e2 c else u (.line (.ua i c))) else 0
  | .line (.ub g) => if n < 1 then ∑ e, s.W j g e * rk e + Θ • strand 16 (g % 16) (if g.val < 16 then sk else uk) + e3 g
    else u (.line (.ub g))
  | .kb r => if n < 2 then Γ • sk - s.ka r * uk + e1 r else u (.kb r)
  | .ka r => if n < 3 then s.ka r * sk + e0 r else u (.ka r)
  | .ct k => if n < 3 then s.a k * sk + (Moulin.P : ℤ) • nz k else u (.ct k) | _ => 0
def stageMean (n : ℕ) (s : Crs G) (j : Party G) (Ψ : (Field G → O) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (Subgaussian.pi fun _ => bell 16) fun rk => mean (bell 1) fun sk => mean (bell 1) fun uk => mean (Subgaussian.pi fun _ => bell 16) fun e2 =>
    mean (Subgaussian.pi fun _ => bell 16) fun e3 => mean (Subgaussian.pi fun _ => bell 1) fun e0 => mean (Subgaussian.pi fun _ => bell 1) fun e1 =>
      mean (Subgaussian.pi fun _ => bell 1) fun nz => mean flatLaw fun u => Ψ (stage n s j rk sk uk e2 e3 e0 e1 nz u)
structure View (s : Crs G) (j : Party G) (V : Code G → ℝ≥0∞) : Prop where
  seat : ∀ own own', (∀ D, own D j = own' D j) → V own = V own'
  fail : V (fun _ _ _ => failure) = 0
  real : V coveredReal = mean (Subgaussian.pi fun i : Fin 86 => bell (if i.val < 2 then 1 else 128)) fun v =>
    V (Scene.covered (coverReal s v))
  flat : V coveredFlat = mean flatLaw fun u => V (Scene.covered (coverFlat u))
  staged : ∀ n, V (staged n) = stageMean n s j fun y => V (Scene.formed y)

variable (h : Network G σ) (u : σ) (g : Kept G → σ → ℝ≥0∞) (D : Scene G) (j : Party G)
theorem honest_of_ok {D : Scene G} {j : Party G} (hD : D.Ok j) : j ∈ D.t.old ∧ j ∉ G.C :=
  mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? hD.2.2.2.1))
theorem Quiet.hard (d : ℕ) : Quiet (Engine.hard (G := G) d) := .elt _ (.draw _)
theorem worth_run (own : Code G) : worth true h (D.run j own) u g = mean (lawD true (drawn j)) fun x =>
    worth true h.logged (own D j x) (none, u) fun kept w => if ∃ y ∈ w.1, D.Sound y.1 y.2.1 y.2.2 kept then g kept w.2 else 0 := by
  rw [worth_scene_run, worth_quiet_bind _ _ _ (Quiet.drawn j)]
theorem quiet_hards {ι : Type} [Fintype ι] (d : ι → ℕ) : Quiet (family fun i => hard (G := G) (d i)) :=
  .family fun _ => Quiet.hard _
theorem worth_real : worth true h (D.run j coveredReal) u g =
    mean (Subgaussian.pi fun i : Fin 86 => bell (if i.val < 2 then 1 else 128)) fun v =>
      worth true h (D.run j (Scene.covered (coverReal D.s v))) u g := by
  simp only [worth_run, coveredReal, liftM_eq, worth_quiet_bind _ _ _ (quiet_hards _), Base.mean_comm (lawD true (drawn j))]
  simp only [lawD_eq _ (family _), law_family, law_hard]
  refine congrArg _ (funext fun v => congrArg _ (funext fun x => ?_))
  congr 2
attribute [local irreducible] flat
theorem worth_flat : worth true h (D.run j coveredFlat) u g =
    mean flatLaw fun v => worth true h (D.run j (Scene.covered (coverFlat v))) u g := by
  simp only [worth_run, coveredFlat, liftM_eq, worth_quiet_bind _ _ _ Quiet.flat, Base.mean_comm (lawD true (drawn j))]
  simp only [lawD_eq _ flat, law_flat]
  refine congrArg _ (funext fun v => congrArg _ (funext fun x => ?_))
  congr 2
section
variable (φ : (Part G → O) × (Relation G → O) → ℝ≥0∞) (ψ : (Fin 6 → O) → O → O → (Fin 6 → O) → (Fin 32 → O) → ℝ≥0∞)
  (hφ : ∀ w e, (∀ i ≠ j, ∀ c, w (.rk i c) = 0 ∧ e (.ua i c) = 0) →
    φ (w, e) = ψ (fun c => w (.rk j c)) (w .sk) (w .uk) (fun c => e (.ua j c)) fun g => e (.ub g))
include hφ
theorem mean_blocks (P : Part G → PMF O) (P' : Relation G → PMF O) (hrk : ∀ c, P (.rk j c) = bell 16) (hsk : P .sk = bell 1)
    (huk : P .uk = bell 1) (hua : ∀ c, P' (.ua j c) = bell 16) (hub : ∀ c, P' (.ub c) = bell 16)
    (h0 : ∀ i ≠ j, ∀ c, P (.rk i c) = .pure 0 ∧ P' (.ua i c) = .pure 0) :
    mean (Subgaussian.pi P) (fun w => mean (Subgaussian.pi P') fun e => φ (w, e)) = mean (Subgaussian.pi fun _ => bell 16) fun rk => mean (bell 1) fun sk =>
      mean (bell 1) fun uk => mean (Subgaussian.pi fun _ => bell 16) fun e2 => mean (Subgaussian.pi fun _ => bell 16) fun e3 => ψ rk sk uk e2 e3 := by
  refine (Base.mean_congr _ fun w hw => Base.mean_congr _ fun e he => hφ w e fun i hi c => ⟨?_, ?_⟩).trans ?_
  · simpa [h0 i hi] using mem_pi.1 hw (.rk i c)
  · simpa [h0 i hi] using mem_pi.1 he (.ua i c)
  have irk : Injective (Part.rk (G := G) j) := fun _ _ h => (Part.rk.inj h).2
  have iua : Injective (Relation.ua (G := G) j) := fun _ _ h => (Relation.ua.inj h).2
  have iub : Injective (Relation.ub (G := G)) := fun _ _ h => Relation.ub.inj h
  simp only [mean_pi_two P' iua iub (fun _ _ h => nomatch h) (ψ _ _ _), hua, hub]
  rw [mean_pi_split P irk]
  simp only [hrk, irk.extend_apply, extend_apply' (f := Part.rk j) _ _ Part.sk (fun ⟨_, h⟩ => nomatch h),
    extend_apply' (f := Part.rk j) _ _ Part.uk (fun ⟨_, h⟩ => nomatch h)]
  refine congrArg _ (funext fun rk => ?_)
  rw [mean_pi_update P .sk, hsk]
  refine congrArg _ (funext fun sk => ?_)
  simp only [update_self, update_of_ne (show Part.uk (G := G) ≠ Part.sk from nofun)]
  rw [← huk]
  exact mean_pi_eval P .uk fun uk => mean (Subgaussian.pi fun _ => bell 16) fun e2 => mean (Subgaussian.pi fun _ => bell 16) (ψ rk sk uk e2)
theorem mean_secrets : mean (lawOf (portLaw true) (secrets j (.around 3.2 0))) φ =
    mean (Subgaussian.pi fun _ => bell 16) fun rk => mean (bell 1) fun sk => mean (bell 1) fun uk => mean (Subgaussian.pi fun _ => bell 16) fun e2 =>
      mean (Subgaussian.pi fun _ => bell 16) fun e3 => ψ rk sk uk e2 e3 := by
  simp only [secrets, lawOf_bind, lawOf_pure, law_family, Base.mean_bind, Base.mean_pure]
  have h1 {p : Prop} {_ : Decidable p} (hp : p) (d : ℕ) :
      lawOf (portLaw true) (if p then elt d (draw (G := G) (.around 3.2 0)) else pure 0) = bell d :=
    (congrArg _ (if_pos hp)).trans (law_hard d)
  have h0 {p : Prop} {_ : Decidable p} (hp : ¬ p) (d : ℕ) :
      lawOf (portLaw true) (if p then elt d (draw (G := G) (.around 3.2 0)) else pure 0) = .pure 0 := by rw [if_neg hp]; rfl
  exact mean_blocks j φ ψ hφ _ _ (fun _ => h1 rfl _) (h1 trivial _) (h1 trivial _) (fun _ => h1 rfl _)
    (fun _ => h1 trivial _) fun i hi c => ⟨h0 hi _, h0 hi _⟩
end
theorem worth_staged (hj : j ∈ D.t.old) (n : ℕ) : worth true h (D.run j (staged n)) u g =
    stageMean n D.s j fun y => worth true h (D.run j (Scene.formed y)) u g := by
  simp only [worth_run, staged, stageMean, liftM_eq, worth_quiet_bind _ _ _ (Quiet.secrets j _),
    worth_quiet_bind _ _ _ (quiet_hards _), worth_quiet_bind _ _ _ Quiet.flat, Base.mean_comm (lawD true (drawn j))]
  simp only [lawD_eq _ (family _), lawD_eq _ flat, lawD_eq _ (secrets _ _), law_family, law_hard, law_flat]
  refine mean_secrets j _ _ fun w e hz => ?_
  iterate 5 refine congrArg _ (funext fun _ => ?_)
  refine congrArg (fun y => worth true h.logged (Scene.formed y D j _) _ _) ?_
  funext f
  rcases f with ((⟨i, c⟩ | g | _ | g | r | c) | k | r | r | g | p | l | p) <;> dsimp only [stage, Scene.plain]
  · by_cases hi : i = j
    · subst hi; simp only [if_true]
    · simp only [hi, if_false, hz i hi, mul_zero, sum_const_zero, add_zero, ite_self]
  · rw [sum_eq_single_of_mem j hj fun i _ hi => by simp only [hz i hi, mul_zero, sum_const_zero]]
theorem view_worth {s : Crs G} {π : Trapdoor G} (hD : D.Ok j) (hs : D.s = s.withTrapdoor π) :
    View s j fun own => worth true h (D.run j own) u g := by
  obtain ⟨hj, hC⟩ := honest_of_ok hD
  refine ⟨fun own own' ho => ?_, ?_, ?_, worth_flat h u g D j, fun n => ?_⟩
  · simp only [worth_scene_run, ho]
  · simp only [worth_scene_run, worth_quiet_bind _ _ _ (Quiet.drawn j), worth_failure, Base.mean_const]
  · rw [worth_real, hs]; rfl
  · have hW : (s.withTrapdoor π).W j = s.W j := funext fun g => funext fun i => if_neg fun hc => hC hc.1
    rw [worth_staged h u g D j hj, hs]
    unfold stageMean stage
    simp only [hW]; rfl
end Moulin.Engine.Hop
