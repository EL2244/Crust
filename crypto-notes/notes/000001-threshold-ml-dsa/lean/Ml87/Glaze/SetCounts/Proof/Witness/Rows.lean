import Ml87.Glaze.SetCounts.Proof.Witness.Key
import Ml87.Glaze.SetCounts.Proof.Witness.Slots
import Ml87.Glaze.SetCounts.Proof.Counts
-- A copy of `Glaze.SetCounts.Witness.Rows` at the constants of ML-DSA-87.
/-! # The controls on slots and counts at the rows of ML-DSA-87 -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts.Witness
open Common Finset Function Classical Matrix Keys
open Glaze.Game.Joined
open scoped ENNReal

theorem at_rows : AtRows := by
  intro x hx f h U A hU F
  obtain ⟨⟨-, T1, TN, -, -, -, -, mT⟩, ⟨-, -, -, pools, room⟩, -, fmt⟩ := facts x hx
  obtain ⟨-, v₁, v₂, v₀⟩ := fmt f
  have fine : Keys.Fine (x.keyOn h 15 7) U := ⟨range_of hx .., hU⟩
  obtain ⟨_, l⟩ := rowsMeet x hx
  replace l := (l 15 7).2.2.2.2.2.2 f
  have fit : F.Fits := frame_fits fine l.1 l.2.1 (Nat.cast_nonneg _) (by simp [Entry.caps, pos_iff_ne_zero]) A
  have low : F.chance ≤ 1 := pow_le_one₀ zero_le (by simp)
  obtain ⟨i, hi⟩ : (Uᶜ).Nonempty := card_pos.1 (fine.outside ▸ m_pos _)
  let k : F.Pool := (⟨insert i U, by rw [card_insert_of_notMem (mem_compl.1 hi), hU]; exact Nat.sub_add_cancel T1⟩, ⟨0, pools⟩)
  have one : 1 = #(k.1.1 ∩ F.H) := by simp only [k, F, insert_inter_of_mem hi, inter_compl, insert_empty_eq, card_singleton]
  have e : 1 - (1 : ℕ) * F.p 1 ≠ 0 := by
    have := (by decide +kernel : ∀ x ∈ table, 1 - x.key.share 1 ≠ 0) x hx
    simp only [F, Nat.cast_one, one_mul]; exact_mod_cast this
  have a : (32 * 941 ^ 2 : ℝ) ≤ x.var.1 / 10 := by exact_mod_cast v₁
  have b : (941 ^ 2 : ℝ) ≤ x.var.2 / 10 := by exact_mod_cast v₂
  have floor : F.floor ≤ (1 - F.η) • x.narrow := fun i => by
    have d : i.divNat.val < 7 ↔ i.val < 7 * 256 := by simp only [Fin.divNat]; omega
    simp only [F, Pi.smul_apply, Entry.narrow, smul_eq_mul, d]
    split_ifs with c c'
    · linarith
    · have : (x.var.2 : ℝ) ≤ x.second x.dev.2.2 := by exact_mod_cast v₀ c'.2
      linarith
    · linarith
  have least (i : Fin (15 * 256)) : F.least i.divNat ≤ x.narrow i := by
    simp only [F, Entry.narrow, Entry.caps]
    split_ifs with c c'
    exacts [le_rfl, by exact_mod_cast v₀ c'.2, le_rfl]
  obtain ⟨c, adm⟩ : ∃ c, Counted.Admissible 60 5490 c := ⟨_, Counted.fit₂⟩
  have some : ∃ y : Vec 15 ℝ, scale c y ≠ 0 := by
    by_contra! z
    have zero (j : Fin 256) : c j = 0 := by
      have := congrFun (z (Pi.single (finProdFinEquiv (0, 0)) 1)) (finProdFinEquiv (0, j))
      simp only [scale, ringMul, Gauss.fpe_div, Gauss.fpe_mod] at this
      rw [sum_eq_single 0 (fun e _ ne => by simp [ne]) (by simp)] at this
      simpa using this
    simpa [zero] using adm.1
  obtain ⟨y, hy⟩ := some
  refine ⟨ledger_needed (F := { F with tests := false }) (k := (k, ⟨0, two_pos⟩)) fit low rfl ⟨rfl, le_rfl, floor, fun _ h => by cases h; exact ⟨one, least⟩⟩ e (fun j => (Counted.under_peak adm j)) hy,
    lanes_needed fit (by norm_num) floor least one le_rfl e, ⟨sized fit, ?_, fun b l c w₀ => (named_refused ?_ b l c w₀).2⟩, fun t ht => ?_⟩
  · rw [← sum_sets (sized fit)]
    refine sum_pos' (fun _ _ => weight_nonneg _) ⟨k.1, mem_univ _, ?_⟩
    rw [Frame.honest, ← one, Frame.weight]; positivity
  · have big : 2048 < Fintype.card (Vec 8 Fq) := by
      refine lt_of_lt_of_le ?_ (Fintype.card_le_of_injective (fun (a : Fq) (_ : Fin (8 * 256)) => a) fun a b h => congrFun h 0)
      rw [ZMod.card]; decide
    show _ < (2⁻¹ ^ 11 : ℝ≥0∞)
    rw [← ENNReal.inv_pow, ENNReal.inv_lt_inv]
    exact_mod_cast big
  · have : 0 < F.sets t := by
      obtain ⟨a, b⟩ := mem_Icc.1 ht
      rw [Frame.sets, if_pos (b.trans mT)]
      exact Nat.mul_pos (Nat.choose_pos b) (Nat.choose_pos (Nat.sub_le_sub_left a _))
    obtain ⟨S, hS⟩ := card_pos.1 (card_sets (sized fit) t ▸ this)
    have hS := (mem_filter.1 hS).2
    exact ⟨((S, ⟨0, pools⟩), 0), c, hS, adm, through fit low rfl ⟨rfl, (mem_Icc.1 ht).1, floor, fun _ h => by cases h; exact ⟨hS.symm, least⟩⟩
      fun j => ⟨(Counted.under_peak adm j), (Counted.under_peak adm j).trans (show (682 : ℝ) ≤ x.key.bound by exact_mod_cast room)⟩⟩
end SetCounts.Witness
