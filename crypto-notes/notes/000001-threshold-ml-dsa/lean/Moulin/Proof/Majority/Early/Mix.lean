import Common.Hops.Proof.LawSim
import Common.Regularity.Proof.Ring
import Moulin.Proof.Circuit.Base1
open Common.Hop
noncomputable section
namespace MoulinMajority.Check
open Classical Common
open scoped ENNReal
variable {Q α σ V : Type} {R : Q → Type}

theorem avg_congr_on {β : Type} {p : PMF β} {F F' : β → ℝ≥0∞} (h : ∀ a ∈ p.support, F a = F' a) : avg p F = avg p F' :=
  le_antisymm (avg_le_avg fun a ha => (h a ha).le) (avg_le_avg fun a ha => (h a ha).ge)
theorem avg_swap {β γ : Type} (p : PMF β) (q : PMF γ) (F : β → γ → ℝ≥0∞) :
    avg p (fun b => avg q (F b)) = avg q fun c => avg p fun b => F b c := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm ..
theorem val_agree {h h' : (x : Q) → σ → PMF (R x × σ)} (fin : α → σ → ℝ≥0∞) (M : σ → Prop)
    (stay : ∀ x s, M s → ∀ r ∈ (h x s).support, M r.2) (same : ∀ x s, M s → h' x s = h x s) (p : Prog Q R α) :
    ∀ s, M s → val h' fin p s = val h fin p s := by
  induction p with
  | ret a => intro s _; rw [val_ret, val_ret]
  | draw q k ih => intro s e; rw [val_draw, val_draw]; exact avg_congr_on fun b _ => ih b s e
  | ask x k ih => intro s e; rw [val_ask, val_ask, same x s e]; exact avg_congr_on fun r hr => ih r.1 r.2 (stay x s e r hr)
theorem val_mix (ν : PMF V) {h : (x : Q) → σ → PMF (R x × σ)} {h' : V → (x : Q) → σ → PMF (R x × σ)}
    (fin : α → σ → ℝ≥0∞) (Inv M : σ → Prop)
    (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (keep' : ∀ v x s, Inv s → ∀ r ∈ (h' v x s).support, Inv r.2)
    (stay : ∀ x s, Inv s → M s → ∀ r ∈ (h x s).support, M r.2) (after : ∀ v x s, Inv s → M s → h' v x s = h x s)
    (pass : ∀ x s, Inv s → ¬ M s → h x s = ν.bind fun v => h' v x s)
    (before : ∀ x s, Inv s → ¬ M s → ∀ v v' r, ¬ M r.2 → h' v x s r = h' v' x s r) (p : Prog Q R α) :
    ∀ s, Inv s → val h fin p s = avg ν fun v => val (h' v) fin p s := by
  have late (v) (q : Prog Q R α) (s) (i : Inv s) (m : M s) : val (h' v) fin q s = val h fin q s :=
    val_agree fin (fun s => Inv s ∧ M s) (fun x s e r hr => ⟨keep x s e.1 r hr, stay x s e.1 e.2 r hr⟩)
      (fun x s e => after v x s e.1 e.2) q s ⟨i, m⟩
  induction p with
  | ret a => intro s _; simp only [val_ret]; exact (avg_const _ _).symm
  | draw q k ih =>
    intro s e
    simp only [val_draw]
    rw [avg_swap]
    exact avg_congr_on fun b _ => ih b s e
  | ask x k ih =>
    intro s e
    by_cases m : M s
    · simp only [late _ _ s e m]; exact (avg_const _ _).symm
    simp only [val_ask]
    rw [pass x s e m, show avg (ν.bind fun v => h' v x s) _ = _ from avg_bind ν _ _]
    unfold avg
    simp only [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun v r => ν v * (h' v x s r * val (h' v) fin (k r.1) r.2))]
    refine tsum_congr fun r => ?_
    by_cases i : Inv r.2
    swap
    · have z (v) : h' v x s r = 0 := by
        by_contra z; exact i (keep' v x s e r z)
      simp [z]
    by_cases mr : M r.2
    · simp only [late _ _ _ i mr]
    rw [ih r.1 r.2 i]
    calc ∑' v, ν v * (h' v x s r * avg ν fun v' => val (h' v') fin (k r.1) r.2)
        = ∑' v, ν v * ∑' v', ν v' * (h' v' x s r * val (h' v') fin (k r.1) r.2) := by
          refine tsum_congr fun v => ?_
          unfold avg
          rw [← ENNReal.tsum_mul_left (a := h' v x s r)]
          refine congrArg _ (tsum_congr fun v' => ?_)
          rw [before x s e m v v' r mr, mul_left_comm]
      _ = _ := avg_const ν _
end MoulinMajority.Check
