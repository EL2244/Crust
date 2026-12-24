import Common.Hops.Proof.HiddenBase
import Common.Hops.Proof.LawVia
import Common.Tools.Encoding
import Common.Tools.Prog
import Rime.Mldsa87.Proof.IdealSpec
import Rime.Mldsa87.Proof.ToolTv
open Common.Hop Rime.Lemmas.OneRound Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Ideal.Stopping
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row}

abbrev Seed (ρ : Row) := Fin ρ.K → Digits ρ × Offsets
def ptAt (d : Data ρ) (mu : Dig) (s : Seed ρ) (k : Fin ρ.K) : Bytes :=
  pointAt d.A ρ.hidden mu (aim d.A d.a.total k (s k).2 (s k).1)
def Shared (d : Data ρ) (mu : Dig) (s : Seed ρ) : Prop :=
  Lat.Good ρ.V d.A ∧ ∃ j k, j ≠ k ∧ ptAt d mu s j = ptAt d mu s k

theorem w1_of_point {A : Mat} {h : ℕ} {mu : Dig} {V V' : Vec 8 Fq} (e : pointAt A h mu V = pointAt A h mu V') :
    (cells A h V).w1 = (cells A h V').w1 := by
  obtain ⟨-, e2⟩ := List.append_inj e rfl
  have := bitPack_inj (b := 4) (by norm_num) (fun i => ZMod.val_lt ((cells A h V).w1 i))
    (fun i => ZMod.val_lt ((cells A h V').w1 i)) ((w1Encode_form _).symm.trans (e2.trans (w1Encode_form _)))
  exact funext fun i => ZMod.val_injective _ (congrFun this i)
theorem avg_unif_ind {β : Type} [Fintype β] [Nonempty β] (S : Finset β) :
    avg (unif β) (fun b => if b ∈ S then 1 else 0) = S.card / Fintype.card β := by
  unfold avg
  simp only [PMF.uniformOfFintype_apply, tsum_fintype, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
theorem avg_unif_prod {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (F : A × B → ℝ≥0∞) :
    avg (unif (A × B)) F = avg (unif A) fun a => avg (unif B) fun b => F (a, b) := by
  have e := congrArg (avg · F) (Reprogram.unif_prod (A := A) (B := B) PMF.pure)
  simp only [Key.avg_bind', avg_pure] at e
  exact e
theorem unif_ind_le {β : Type} [Fintype β] [Nonempty β] (P Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ b, P b → Q b) : avg (unif β) (fun b => if P b then 1 else 0) ≤ (univ.filter Q).card / Fintype.card β := by
  rw [← avg_unif_ind]
  refine avg_le_avg fun b _ => ?_
  by_cases p : P b
  · rw [if_pos p, if_pos (mem_filter.2 ⟨mem_univ _, h b p⟩)]
  · rw [if_neg p]; exact zero_le
theorem pair_mass (fresh : Lat.Fresh) (d : Data ρ) (mu : Dig) (good : Lat.Good ρ.V d.A) {j k : Fin ρ.K}
    (ne : j ≠ k) : avg (unif (Seed ρ)) (fun s => if ptAt d mu s j = ptAt d mu s k then 1 else 0) ≤
      .ofReal (1 / 2 ^ 535) := by
  rw [show avg (unif (Seed ρ)) (fun s => if ptAt d mu s j = ptAt d mu s k then 1 else 0) = avg (unif (Digits ρ × Offsets)) fun n =>
      avg (unif (Seed ρ)) fun f => if ptAt d mu (update f k n) j = ptAt d mu (update f k n) k then 1 else 0 by
    convert Key.avg_redraw k _]
  have bound : ((2 ^ 12 : ℕ) : ℝ≥0∞) / Fintype.card Offsets ≤ .ofReal (1 / 2 ^ 535) := by
    have hc : ((2 ^ 547 : ℕ) : ℝ≥0∞) ≤ Fintype.card Offsets := Nat.cast_le.2 fresh.1.le
    refine (ENNReal.div_le_div_left hc _).trans (le_of_eq ?_)
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_eq_inv_mul,
      show (2 : ℝ≥0∞) ^ 547 = 2 ^ 535 * 2 ^ 12 by rw [← pow_add], ENNReal.mul_inv (by simp) (by simp), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  rw [Key.avg_comm]
  refine (avg_le_avg fun f _ => ?_).trans (Key.avg_const _ _).le
  rw [avg_unif_prod]
  refine (avg_le_avg fun u _ => ?_).trans (Key.avg_const _ _).le
  have hF := fresh.2 d.A ρ.hidden (d.a.total.1 k + mix u d.a.total.2)
    (cells d.A ρ.hidden (aim d.A d.a.total j (f j).2 (f j).1)).w1 good.2
  have step := unif_ind_le (fun y => ptAt d mu (update f k (u, y)) j = ptAt d mu (update f k (u, y)) k)
    (fun y : Offsets => (cells d.A ρ.hidden (d.A.app (modq y.vec) + (d.a.total.1 k + mix u d.a.total.2))).w1 =
      (cells d.A ρ.hidden (aim d.A d.a.total j (f j).2 (f j).1)).w1) fun y e => by
    have := w1_of_point e
    simp only [update_of_ne ne, update_self] at this
    rw [this]
    simp only [aim, add_assoc]
  refine step.trans ((ENNReal.div_le_div_right ?_ _).trans bound)
  exact Nat.cast_le.2 (by convert hF)
theorem pairs_card (n : ℕ) : 2 * (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card ≤ n ^ 2 := by
  set P := univ.filter fun p : Fin n × Fin n => p.1 < p.2 with hP
  have d : Disjoint P (P.map (Equiv.prodComm _ _).toEmbedding) := by
    refine disjoint_left.2 fun p hp hq => ?_
    obtain ⟨q, hq, e⟩ := mem_map.1 hq
    have h1 := (mem_filter.1 hp).2; have h2 := (mem_filter.1 hq).2
    rw [← e] at h1
    exact absurd (h1.trans h2) (lt_irrefl _)
  have := card_le_univ (P ∪ P.map (Equiv.prodComm _ _).toEmbedding)
  rw [card_union_of_disjoint d, card_map, Fintype.card_prod, Fintype.card_fin] at this
  rw [sq]; omega
theorem avg_sum {β ι : Type} (p : PMF β) (I : Finset ι) (F : ι → β → ℝ≥0∞) :
    avg p (fun b => ∑ i ∈ I, F i b) = ∑ i ∈ I, avg p (F i) := by
  unfold avg
  simp only [Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem shared_mass (fresh : Lat.Fresh) (d : Data ρ) (mu : Dig) :
    (unif (Seed ρ)).toOuterMeasure {s | Shared d mu s} ≤ .ofReal (ρ.K ^ 2 / 2 ^ 536) := by
  by_cases good : Lat.Good ρ.V d.A
  swap
  · have : {s | Shared d mu s} = ∅ := Set.eq_empty_of_forall_notMem fun s h => good h.1
    simp [this]
  let P := univ.filter fun p : Fin ρ.K × Fin ρ.K => p.1 < p.2
  rw [Rime.measure_eq_avg]
  calc avg (unif (Seed ρ)) ({s | Shared d mu s}.indicator 1)
      ≤ avg (unif (Seed ρ)) fun s => ∑ p ∈ P, if ptAt d mu s p.1 = ptAt d mu s p.2 then 1 else 0 := by
        refine avg_le_avg fun s _ => ?_
        by_cases h : Shared d mu s
        · rw [Set.indicator_of_mem (show s ∈ {s | Shared d mu s} from h), Pi.one_apply]
          obtain ⟨-, j, k, ne, e⟩ := h
          rcases lt_or_gt_of_ne ne with l | l
          · refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_filter.2 ⟨mem_univ (j, k), l⟩))
            rw [if_pos e]
          · refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_filter.2 ⟨mem_univ (k, j), l⟩))
            rw [if_pos e.symm]
        · rw [Set.indicator_of_notMem (show s ∉ {s | Shared d mu s} from h)]; exact zero_le
    _ = ∑ p ∈ P, avg (unif (Seed ρ)) fun s => if ptAt d mu s p.1 = ptAt d mu s p.2 then 1 else 0 := avg_sum _ _ _
    _ ≤ ∑ _p ∈ P, ENNReal.ofReal (1 / 2 ^ 535) :=
        sum_le_sum fun p hp => pair_mass fresh d mu good (ne_of_lt (mem_filter.1 hp).2)
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have c := pairs_card ρ.K
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (2 * P.card : ℝ) ≤ ρ.K ^ 2 := by exact_mod_cast c
        rw [show (2 : ℝ) ^ 536 = 2 * 2 ^ 535 by rw [pow_succ, mul_comm], mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right this (le_of_lt (show (0 : ℝ) < 2 ^ 535 by positivity))
        exact le_of_eq_of_le (by ring) this
end Rime.Mldsa87.Ideal.Stopping
