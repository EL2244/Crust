import Sylvanite.Proof.Math.Quantum.PrfCut
import Sylvanite.Proof.Math.Quantum.PrfTest
import Sylvanite.Proof.Math.Quantum.PrfLaw
import Sylvanite.Proof.Math.Quantum.PrfExpAlg
import Sylvanite.Proof.Math.Quantum.Veil
import Sylvanite.Proof.Math.Quantum.HybridTwo
/-! From R1' to R2: the error is bounded by the two search experiments. -/
open ENNReal Filter
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α : Type}
  {K : Keys S u} {G : Syms S u} {Z : Outs S u} {η : Eta S u} [DecidableEq QR]
  [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] {H : ∀ q, R S RR q} {i : Fin u}

variable (K G Z η H i) in
/-- The chance that `test` passes after `pre k`, for uniform `k < n`, on the function `H` with symbols `G i`. -/
noncomputable def winFor {β : Type} (pre : ℕ → EProg K RR M β) (test : β → S.Sym Bool) (n : ℕ)
    [NeZero n] : ℝ≥0∞ :=
  Ex (PMF.uniformOfFintype (Fin n)) fun k =>
    EProg.winAt K (pre k >>= fun o => syms K (test o)) H (G i)

theorem winAt_exp1 (B : Adv S u RR M α) (n) [NeZero n] : (exp1 K G i B n).winAt K H (G i) =
    Ex (PMF.uniformOfFintype _) fun Z => Ex (PMF.uniformOfFintype _) fun η =>
      winFor K G H i (pre1 K Z η G i B) (fun o => test1 K η i o.1 o.2) n := rfl

theorem winAt_exp2 (B : Adv S u RR M α) (n) [NeZero n] : (exp2 K G i B n).winAt K H (G i) =
    Ex (PMF.uniformOfFintype _) fun Z => Ex (PMF.uniformOfFintype _) fun η =>
      winFor K G H i (pre2 K Z η G i B) (fun o => test2 i o.1 o.2) n := rfl

theorem tot_e1 {B : Adv S u RR M α} {n} [NeZero n] (hc : (wired K (cut i B)).Cost w1 n) :
    tot (hK K G Z η H) (e1 K G η i) (wired K B) ([], []) (start _ _) ≤
      n * winFor K G H i (pre1 K Z η G i B) (fun o => test1 K η i o.1 o.2) n := by
  classical
  refine (tot_upTo e1_cor (fun x s ψ h => ?_) (fun _ _ _ _ => rfl) B hc _).trans_eq ?_
  · refine Veil.nsq_proj_false (fun b ⟨p, hp, hh⟩ => ?_) ψ
    rcases x with I | _ | ⟨_, (_ | _ | _ | _ | _ | _) | _⟩ | (g | _ | _ | _ | _ | _ | _) <;>
      first | (cases hp; exact hh) | simp_all [w1, WX.point]
  rw [winFor, mul_ex_fin]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [EProg.winAt, pre1, bind_assoc, wp_sim_bind, wp_syms, test1_eval, ex_pure]
  refine congrArg (wp _ · _) (funext₂ fun o φ => ?_)
  refine .symm ((wp_sim_query ..).trans <| .trans (wp_co_act (M := (reg K M).left) (Instr.readOut M.W) _)
    (.trans (Finset.sum_congr rfl fun j _ => ?_)
    ((sum_test_proj Finset.univ (fun b : CBas K M => Fintype.equivFin M.W b.1) (by simp)
      (fun j => Win1 K η i (G i) o.1 ((Fintype.equivFin M.W).symm j)) φ).trans ?_)))
  · simp only [Quantum.out, decide_eq_true_eq]
    exact congrArg (fun φ => _ * nsq φ) (onW_basis (M := (reg K M).left) j φ)
  · rcases o with ⟨_ | x, L⟩
    · exact Veil.nsq_proj_false (by simp [Win1]) _
    · simp [e1]

theorem tot_e2 {B : Adv S u RR M α} {n} [NeZero n] (hc : (wired K (cut i B)).Cost w2 n) :
    tot (hK K G Z η H) (e2 K G i) (wired K B) ([], []) (start _ _) ≤
      n * winFor K G H i (pre2 K Z η G i B) (fun o => test2 i o.1 o.2) n := by
  classical
  refine (tot_upTo e2_cor (fun x s ψ h => ?_) (fun _ _ _ _ => rfl) B hc _).trans_eq ?_
  · refine Veil.nsq_proj_false (fun b ⟨s, y, hx, _⟩ => ?_) ψ
    cases hx; cases h
  rw [winFor, mul_ex_fin]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [EProg.winAt, pre2, bind_assoc, bind_map_left, wp_sim_bind, wp_syms, test2_eval, ex_pure]
  refine congrArg (wp _ · _) (funext₂ fun o φ => ?_)
  rw [ecall, sim_ask, eK, coX, wp_map, wp_cmeas]
  simp only [Quantum.out, decide_eq_true_eq]
  refine .symm ((sum_test_proj _ (fun b : CBas K M => knownChunks o.1 (Quantum.view o.2 b.2))
    (fun b => by simp) (Win2 i (G i) o.1) φ).trans ?_)
  rcases o with ⟨_ | x, L⟩
  · exact Veil.nsq_proj_false (by simp [Win2]) _
  · rfl

/-- `a` and `b` are within `d` in amplitude. -/
def Amp (a b d : ℝ≥0∞) : Prop := rt a ≤ rt b + d ∧ rt b ≤ rt a + d

variable {B : Adv S u RR M α} {T n N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {g : α → ℝ≥0∞}

theorem vval_amp (hK : K.kid.Injective) (hT : B.Cost wK T) (hn : B.Cost wE n) (h₁ : T + n ≤ N₁)
    (h₂ : n ≤ N₂) (hg : ∀ a, g a ≤ 1) :
    Amp (vval K G Z η H false B g) (vval K G Z η H true B g)
      (rt ((2 * N₁) ^ 2 * ∑ i, winFor K G H i (pre1 K Z η G i B) (fun o => test1 K η i o.1 o.2) N₁) +
       rt ((2 * N₂) ^ 2 * ∑ i, winFor K G H i (pre2 K Z η G i B) (fun o => test2 i o.1 o.2) N₂)) := by
  have a := vgame_wf (K := K) (G := G) (Z := Z) (η := η) (H := H) B
  obtain ⟨b, c⟩ := vgame_cost (K := K) (G := G) (Z := Z) (η := η) (H := H) hT hn
  have A : (meaning K G Z η H).totA (vgame K G Z η H B) [] ≤ N₁ *
      ∑ i, winFor K G H i (pre1 K Z η G i B) (fun o => test1 K η i o.1 o.2) N₁ := by
    rw [Veil.totA, vgame, tot_map, tot_subst, Finset.mul_sum]
    refine (tot_safe (e' := fun x s ψ => ∑ i, e1 K G η i x s ψ) (fun x T L ψ h => stepA hK x T L ψ h)
      (safe_wired B) _ _).trans ?_
    rw [tot_sum]
    exact Finset.sum_le_sum fun i _ => tot_e1 ((cost_wired_cut hT hn i).1.mono h₁)
  have C : (meaning K G Z η H).totC (vgame K G Z η H B) [] ≤ N₂ *
      ∑ i, winFor K G H i (pre2 K Z η G i B) (fun o => test2 i o.1 o.2) N₂ := by
    rw [Veil.totC, vgame, tot_map, tot_subst, Finset.mul_sum]
    refine (tot_safe (e' := fun x s ψ => ∑ i, e2 K G i x s ψ) (fun x T L ψ h => stepC x T L ψ h)
      (safe_wired B) _ _).trans ?_
    rw [tot_sum]
    exact Finset.sum_le_sum fun i _ => tot_e2 ((cost_wired_cut hT hn i).2.mono h₂)
  have k : ∀ {N : ℕ} {t w : ℝ≥0∞}, t ≤ N * w → 2 * rt (N * t) ≤ rt ((2 * N) ^ 2 * w) := fun h => by
    rw [mul_pow, mul_assoc, rt_sq_mul, sq, mul_assoc]
    exact mul_le_mul_right (rt_mono (mul_le_mul_right h _)) _
  have := (meaning K G Z η H).veil_close a (b.mono h₁) (c.mono h₂) hg []
  exact ⟨this.1.trans (add_le_add le_rfl (add_le_add (k A) (k C))),
    this.2.trans (add_le_add le_rfl (add_le_add (k A) (k C)))⟩

theorem Amp.ex {β : Type} (p : PMF β) {a b e₁ e₂ : β → ℝ≥0∞}
    (h : ∀ x, Amp (a x) (b x) (rt (e₁ x) + rt (e₂ x))) :
    Amp (Ex p a) (Ex p b) (rt (Ex p e₁) + rt (Ex p e₂)) :=
  ⟨Two.rt_Ex_le₂ p fun x _ => (h x).1,
    Two.rt_Ex_le₂ p fun x _ => (h x).2⟩

theorem Amp.mean {a b e₁ e₂ : (∀ q, R S RR q) → ℝ≥0∞} {va vb v₁ v₂ : ℝ≥0∞} (ha : Mean a va)
    (hb : Mean b vb) (h₁ : Mean e₁ v₁) (h₂ : Mean e₂ v₂)
    (h : ∀ x, Amp (a x) (b x) (rt (e₁ x) + rt (e₂ x))) : Amp va vb (rt v₁ + rt v₂) := by
  have c : Continuous rt := ENNReal.continuous_rpow_const
  have t := fun {f v} (h : Mean (R := R S RR) f v) => (c.tendsto _).comp h
  exact ⟨le_of_tendsto_of_tendsto' (t ha) ((t hb).add ((t h₁).add (t h₂))) fun D => (Amp.ex _ h).1,
    le_of_tendsto_of_tendsto' (t hb) ((t ha).add ((t h₁).add (t h₂))) fun D => (Amp.ex _ h).2⟩

theorem ex_sum {β ι : Type} [Fintype ι] (p : PMF β) (f : ι → β → ℝ≥0∞) :
    (Ex p fun b => ∑ i, f i b) = ∑ i, Ex p (f i) := by
  simp only [Ex, Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable

theorem mean_mul_sum {c : ℝ≥0∞} (hc : c ≠ ∞) {f : Fin u → (∀ q, R S RR q) → ℝ≥0∞}
    {v : Fin u → ℝ≥0∞} (h : ∀ i, Mean (f i) (v i)) :
    Mean (fun H => c * ∑ i, f i H) (c * ∑ i, v i) := by
  simp only [Mean, ex_const_mul, ex_sum]
  exact ENNReal.Tendsto.const_mul (tendsto_finsetSum _ fun i _ => h i) (.inr hc)

/-- **R1' against R2.** `P₁ i` and `P₂ i` are the success probabilities of the experiments. -/
theorem veil_game_of (hK : K.kid.Injective) {L} (hL : Clear K L) (hT : B.Cost wK T)
    (hn : B.Cost wE n) (h₁ : T + n ≤ N₁) (h₂ : n ≤ N₂) (hg : ∀ a, g a ≤ 1) {P₁ P₂ : Fin u → ℝ≥0∞}
    (p₁ : ∀ i, Mean (fun H => (exp1 K G i B N₁).winAt K (L.overlay H) (G i)) (P₁ i))
    (p₂ : ∀ i, Mean (fun H => (exp2 K G i B N₂).winAt K (L.overlay H) (G i)) (P₂ i)) :
    Amp (Ex (PMF.uniformOfFintype _) fun Z => val K G Z false B g L)
      (Ex (PMF.uniformOfFintype _) fun Z => val K G Z true B g L)
      (2 * N₁ * rt (∑ i, P₁ i) + 2 * N₂ * rt (∑ i, P₂ i)) := by
  have le1 : ∀ veil Z η H, vval K G Z η H veil B g ≤ 1 := fun veil Z η H => by
    cases veil <;> simp only [vval, ← law_eq_cval, Bool.false_eq_true, if_true, if_false] <;>
      exact ex_le_of_le _ fun _ _ => hg _
  have m : ∀ veil, Mean (fun H => Ex (PMF.uniformOfFintype _) fun Z =>
      Ex (PMF.uniformOfFintype _) fun η => vval K G Z η (L.overlay H) veil B g)
      (Ex (PMF.uniformOfFintype _) fun Z => val K G Z veil B g L) := fun veil => by
    simp only [Mean, Hidden.ex_comm (window _ _)]
    refine tendsto_ex _ (fun D Z => ?_) fun Z => ?_
    · exact ex_le_of_le _ fun _ _ => ex_le_of_le _ fun _ _ => le1 ..
    · simpa only [Mean, Hidden.ex_comm (window _ _)] using mean_vval G Z hK hL veil B hg
  rw [← rt_sq_mul, ← rt_sq_mul (2 * N₂)]
  refine Amp.mean (m false) (m true) (mean_mul_sum (by finiteness) p₁)
    (mean_mul_sum (by finiteness) p₂) fun H => ?_
  simp only [winAt_exp1, winAt_exp2, ← ex_sum, ← ex_const_mul]
  exact Amp.ex _ fun Z => Amp.ex _ fun η => vval_amp hK hT hn h₁ h₂ hg

/-- The same for the experiments run as quantum programs. -/
theorem veil_game (hK : K.kid.Injective) {L} (hL : Clear K L) (hT : B.Cost wK T)
    (hn : B.Cost wE n) (h₁ : T + n ≤ N₁) (h₂ : n ≤ N₂) (hg : ∀ a, g a ≤ 1) :
    Amp (Ex (PMF.uniformOfFintype _) fun Z => val K G Z false B g L)
      (Ex (PMF.uniformOfFintype _) fun Z => val K G Z true B g L)
      (2 * N₁ * rt (∑ i, Exp.pr ((exp1 K G i B N₁).alg K) (G i) L) +
        2 * N₂ * rt (∑ i, Exp.pr ((exp2 K G i B N₂).alg K) (G i) L)) :=
  veil_game_of hK hL hT hn h₁ h₂ hg (fun _ => EProg.mean_winAt ..) fun _ => EProg.mean_winAt ..

end Sylvanite.Suite.QPrf
