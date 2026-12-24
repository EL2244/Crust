import Ml87.Glaze.Moulin.Proof.Engine.BaseEachLaw
import Ml87.Glaze.Moulin.Proof.Engine.EndDraws
-- A copy of `Moulin.Proof.Engine.EndRows`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.End
open Classical Finset Function
open _root_.Common (each gauss)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β γ : Type} {a b : ℕ}

theorem familyP_eq (μ : Fin a → PMF β) : familyP μ = each a μ := PMF.ext fun v => by
  let e := Fintype.equivFin (Fin a)
  have : (fun w : Fin (Fintype.card (Fin a)) → β => w ∘ e) = ⇑(Equiv.arrowCongr e.symm (Equiv.refl β)) := rfl
  rw [familyP, this, Base.map_apply_equiv, Base.each_apply, Base.each_apply]
  exact Fintype.prod_equiv e.symm _ _ fun i => rfl
theorem mean_entry (ν : PMF β) (c : Fin a) (g : Fin b) (ψ : (Fin a → Fin b → β) → ℝ≥0∞) :
    mean (each a fun _ => each b fun _ => ν) ψ =
      mean ν fun r => mean (each a fun _ => each b fun _ => ν) fun M => ψ (update M c (update (M c) g r)) := by
  rw [Base.mean_each_update _ c, Base.mean_each_update _ g]
  congr 1; funext r
  rw [Base.mean_each_update _ c fun M => ψ (update M c (update (M c) g r))]
  simp only [update_self, update_idem]
theorem mean_swap (ν : PMF β) (ψ : (Fin a → Fin a → β) → ℝ≥0∞) :
    mean (each a fun _ => each a fun _ => ν) (fun A => ψ fun e i => A i e) = mean (each a fun _ => each a fun _ => ν) ψ := by
  unfold mean
  rw [← (Equiv.piComm fun _ _ : Fin a => β).tsum_eq fun A => (each a fun _ => each a fun _ => ν) A * ψ A]
  refine tsum_congr fun A => ?_
  simp only [Base.each_apply]
  rw [prod_comm]; rfl

def entryP : PMF O := eltP 16 (belowP Q0)
def rowP (μ : PMF O) : PMF (Fin 6 → O) := each 6 fun _ => μ
attribute [local irreducible] eltP familyP
theorem mean_string (φ : Crs G → ℝ≥0∞) : mean (stringP G) φ = mean (stringP G) fun s =>
    mean (each 6 fun _ => rowP entryP) fun A => mean (each G.n fun _ => each 32 fun _ => rowP entryP) fun W =>
      φ { s with Ae := A, W := W } := by
  simp only [stringP, mean_bind, mean_pure, mean_const, familyP_eq, rowP, entryP]
theorem again_Ae (φ : Crs G → ℝ≥0∞) : (mean (each 6 fun _ => rowP entryP) fun A => mean (stringP G) fun s =>
    φ { s with Ae := fun e i => A i e }) = mean (stringP G) φ := by
  rw [mean_string φ]
  conv_lhs => enter [2, A]; rw [mean_string]
  simp only [mean_const]
  rw [mean_comm]
  congr 1; funext s
  exact mean_swap entryP fun A => mean (each G.n fun _ => each 32 fun _ => rowP entryP) fun W => φ { s with Ae := A, W := W }
def put (n : ℕ) (b : Fin 6 → O) (s : Crs G) : Crs G :=
  { s with W := fun c g => if c ∈ G.C ∧ 32 * c.val + g.val = n then b else s.W c g }
theorem row_eq {c c' : Party G} {g g' : Fin 32} : 32 * c'.val + g'.val = 32 * c.val + g.val ↔ c' = c ∧ g' = g := by
  rw [Fin.ext_iff, Fin.ext_iff]; omega
theorem update_entry (M : Party G → Fin 32 → β) (c c' : Party G) (g g' : Fin 32) (r : β) :
    update M c (update (M c) g r) c' g' = if 32 * c'.val + g'.val = 32 * c.val + g.val then r else M c' g' := by
  simp only [row_eq]
  by_cases h : c' = c
  · subst h; simp [update_apply]
  · simp [h]
theorem again_W (c : Party G) (g : Fin 32) (φ : Crs G → ℝ≥0∞) :
    (mean (stringP G) fun s => mean (rowP entryP) fun b => φ (put (32 * c.val + g.val) b s)) = mean (stringP G) φ := by
  by_cases hc : c ∈ G.C
  · rw [mean_string, mean_string φ]
    congr 1; funext s; congr 1; funext A
    rw [mean_comm, mean_entry _ c g]
    congr 1; funext b; congr 1; funext W; unfold put; congr 2; funext c' g'
    rw [update_entry]
    exact if_congr (and_iff_right_of_imp fun h => (row_eq.1 h).1 ▸ hc) rfl rfl
  · have (b) (s : Crs G) : put (32 * c.val + g.val) b s = s := by
      unfold put; congr 1; funext c' g'
      exact if_neg fun ⟨h1, h2⟩ => hc ((row_eq.1 h2).1 ▸ h1)
    simp only [this, mean_const]
theorem put_planted (n : ℕ) (b : Fin 6 → O) (s : Crs G) (π : Trapdoor G) : put n b (s.withTrapdoor π n) = (put n b s).withTrapdoor π n := by
  unfold put Crs.withTrapdoor; congr 1; funext c g i
  by_cases h : c ∈ G.C ∧ 32 * c.val + g.val = n
  · simp only [h, and_self, if_true, lt_self_iff_false, and_false, if_false]
  · simp only [h, if_false]
theorem planted_succ (c : Party G) (g : Fin 32) (x e : Fin 6 → O) (s : Crs G) (π : Trapdoor G) :
    put (32 * c.val + g.val) (fun i => pos Q0 (∑ j, s.Ae j i * x j + e i)) (s.withTrapdoor π (32 * c.val + g.val)) =
      s.withTrapdoor (update π c (update (π c) g (x, e))) (32 * c.val + g.val + 1) := by
  unfold put Crs.withTrapdoor; congr 1; funext c' g' i
  rw [update_entry]
  by_cases h : 32 * c'.val + g'.val = 32 * c.val + g.val
  · by_cases hc : c' ∈ G.C <;> simp only [h, hc, and_self, if_true, false_and, true_and, if_false, Nat.lt_succ_self]
    simp only [mul_comm]
  · simp only [h, and_false, if_false, Nat.lt_succ_iff_lt_or_eq, or_false]
theorem mean_plant (μ : PMF ℤ) (c : Party G) (g : Fin 32) (ψ : Trapdoor G → ℝ≥0∞) : mean (plantP G μ) ψ =
    mean (rowP (eltP 16 μ)) fun x => mean (rowP (eltP 16 μ)) fun e => mean (plantP G μ) fun π =>
      ψ (update π c (update (π c) g (x, e))) := by
  simp only [plantP, familyP_eq]
  rw [mean_entry _ c g]
  simp only [mean_bind, mean_pure, rowP]

variable (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F α) (U : Upper F) (event : α → U.σ → Prop)
def onString (s : Crs G) : ℝ≥0∞ := pays U H (fun e l => l.pmf e) true (runs ρ s (real ρ s) 𝒜) (hits U event)
def upTo (n : ℕ) : ℝ≥0∞ := mean (stringP G) fun s => mean (plantP G (gauss 3.2 0)) fun π =>
  onString H ρ 𝒜 U event (s.withTrapdoor π n)
theorem pays_plant (p : Trapdoor G → F.I → Mid F β) (g : β × U.σ → ℝ≥0∞) :
    pays U H (fun e l => l.pmf e) true (fun k => trapdoor >>= fun π => p π k) g =
      mean (plantP G (gauss 3.2 0)) fun π => pays U H (fun e l => l.pmf e) true (p π) g := by
  unfold pays
  rw [mean_comm]
  simp only [ev_bind, Has.plant U _ _ _, mean_bind, mean_map]
  rfl
theorem toPlant_eq (n A b) : distM H (toPlant ρ 𝒜 U event n A b) true = mean (stringP G) fun s =>
    mean (plantP G (gauss 3.2 0)) fun π =>
      onString H ρ 𝒜 U event (put n b (({ s with Ae := fun e i => A i e } : Crs G).withTrapdoor π n)) := by
  rw [toPlant, lawM_true, lawM_string]
  congr 1; funext s
  refine (congrArg (distM H · true) (by rfl)).trans ((lawM_decide _ fun y : (α × World G) × U.σ => event y.1.1 y.2).trans
    ((mean_play U _ _).trans ((pays_plant H U _ _).trans (congrArg _ (funext fun π => ?_)))))
  rw [onString]; rfl
theorem lwe_eq {n : ℕ} (hn : n < 32 * G.n) : lwe H 16 Q0 6 6 (toPlant ρ 𝒜 U event n) =
    |(upTo H ρ 𝒜 U event (n + 1)).toReal - (upTo H ρ 𝒜 U event n).toReal| := by
  obtain ⟨c, g, rfl⟩ : ∃ (c : Party G) (g : Fin 32), n = 32 * c.val + g.val :=
    ⟨⟨n / 32, by omega⟩, ⟨n % 32, by omega⟩, by dsimp only; omega⟩
  have row : distM H (each 6 fun _ => elt 16 (below Q0)) = rowP entryP := (Has.each fun _ => (Has.below _).elt _).lawM
  have mat : distM H (each 6 fun _ => each 6 fun _ => elt 16 (below Q0)) = each 6 fun _ => rowP entryP :=
    (Has.each fun _ => .each fun _ => (Has.below _).elt _).lawM
  have err : distM H (each 6 fun _ => elt 16 (Coin.call (Ask.gauss 3.2 0))) = rowP (eltP 16 (gauss 3.2 0)) :=
    (Has.each fun _ => (Has.gauss _ _).elt _).lawM
  simp only [lwe, PrM, lawM_true, row, mat, err, toPlant_eq, upTo]
  congr 3
  · rw [← again_Ae]
    congr 1; funext A
    conv_rhs => enter [2, s]; rw [mean_plant _ c g]
    rw [mean_comm (stringP G)]
    congr 1; funext x
    rw [mean_comm (stringP G)]
    simp only [← planted_succ]
  · rw [← again_W c g, ← again_Ae]
    congr 1; funext A
    rw [mean_comm]
    simp only [put_planted]
theorem plants : Plants := by
  intro G F α H ρ 𝒜 U event _
  have first : chance H ρ U 𝒜 event = (upTo H ρ 𝒜 U event 0).toReal := by
    have (s : Crs G) (π : Trapdoor G) : s.withTrapdoor π 0 = s := by simp [Crs.withTrapdoor]
    simp only [upTo, this, mean_const]
    unfold chance PrM
    rw [lawM_true, lawM_string]
    congr 2; funext s
    exact (lawM_decide _ fun y : (α × World G) × U.σ => event y.1.1 y.2).trans (mean_play U _ _)
  have last : planted H ρ 𝒜 U event (fun s _ => real ρ s) = (upTo H ρ 𝒜 U event (32 * G.n)).toReal := by
    rw [planted_eq, chanceBy, upTo]
    refine congrArg (fun f => (mean (stringP G) f).toReal) (funext fun s => ?_)
    exact pays_plant H U _ _
  rw [first, last, ← sub_le_iff_le_add, ← sum_range_sub' fun n => (upTo H ρ 𝒜 U event n).toReal]
  refine sum_le_sum fun n hn => ?_
  rw [lwe_eq H ρ 𝒜 U event (mem_range.1 hn), abs_sub_comm]
  exact le_abs_self _
end Moulin.Engine.End
