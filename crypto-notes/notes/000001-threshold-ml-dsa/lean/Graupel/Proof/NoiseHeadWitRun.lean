import Graupel.Proof.NoiseSlotRules
import Graupel.Proof.RowsLimbs
noncomputable section
namespace Graupel.Proof.Noise.Slots.Outs
open Function Graupel.Proof.Rows
open Common (Pair)

theorem clear_congr {t : Step} {w s} {vs vs' : ℕ → RingSk} {v} (same : ∀ j ∈ t.inputs, vs' j = vs j) (c : t.Clear w s vs v) :
    t.Clear w s vs' v := by
  cases t with
  | seed | sbar => exact c
  | sum t k0 => exact c.trans (congrArg (·.sum + k0) (List.map_congr_left fun j hj => by
      rw [same j.1 (List.mem_map_of_mem hj)]))
  | product t n => exact c.trans (congrArg List.sum (List.map_congr_left fun j hj => by
      rw [same j.1 (List.mem_append_left _ (List.mem_map_of_mem hj)), same j.2 (List.mem_append_right _ (List.mem_map_of_mem hj))]))
  | _ => simp only [Step.Clear] at c ⊢; rwa [same _ (List.mem_singleton_self _)]
theorem exists_clear (t : Step) (w s vs) : ∃ v, t.Clear w s vs v := by
  cases t with
  | seed b => exact ⟨_, by rw [Step.Clear, sub_self]; exact dvd_zero _⟩
  | sbar i => exact ⟨_, by rw [Step.Clear, sub_self]; exact dvd_zero _⟩
  | down x e l d =>
    have c : (dropped l d).prod.Coprime 769 := Nat.coprime_list_prod_left_iff.2 fun p hp =>
      (by decide +kernel : ∀ p ∈ chainPrimes, p.gcd 769 = 1) p (List.mem_of_mem_take (List.mem_of_mem_drop hp))
    obtain ⟨a, b, h⟩ : IsCoprime (Rows.tp ^ e) (((dropped l d).prod : ℕ) : RingSk) :=
      (c.symm.cast.of_isCoprime_of_dvd_left ⟨-five tpBar, by rw [mul_neg, tp_bar]; norm_num⟩).pow_left
    exact ⟨b * vs x, -(a * vs x), by linear_combination vs x * h⟩
  | _ => exact ⟨_, rfl⟩
def ordered : ℕ → List Line → Bool
  | _, [] => true
  | n, l :: t => l.reads.all (· < n) && ordered (n + 1) t
theorem exists_holds (E w s) : ∀ (P : List Line) n (vs0 : ℕ → RingSk), ordered n P → ∃ vs : ℕ → RingSk, (∀ j < n, vs j = vs0 j) ∧
    ∀ i : Fin P.length, (P[i].step E).Clear w s vs (vs (n + i))
  | [], _, vs0, _ => ⟨vs0, fun _ _ => rfl, fun i => i.elim0⟩
  | l :: P, n, vs0, h => by
    simp only [ordered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨v, hv⟩ := exists_clear (l.step E) w s vs0
    obtain ⟨vs, old, new⟩ := exists_holds E w s P (n + 1) (update vs0 n v) h.2
    have low (j) (hj : j < n) : vs j = vs0 j := (old j (by omega)).trans (update_of_ne hj.ne ..)
    refine ⟨vs, low, Fin.cases ?_ fun i => by simpa [add_assoc, add_comm 1] using new i⟩
    rw [show vs (n + (0 : Fin (P.length + 1))) = v from (old n (by omega)).trans (update_self ..)]
    exact clear_congr (fun j hj => low j (h.1 j (l.same E ▸ hj))) hv
variable [hF : Fact First]
theorem exists_fits : ∃ C : Short, C.Fits := by
  choose y hy using hF.out.1.2.2.2.1
  refine ⟨⟨fun _ k => k.val, fun _ => y, fun f => y fun s => f s.2.2,
    fun h => y fun s => ⟨(h s.2.2).1.val, (h s.2.2).2.val⟩⟩,
    fun _ _ => by simp, fun _ _ => .of_eq (hy _), fun _ _ => by rw [hy], fun h s => ?_⟩
  have back (a : ZP) : ((a.val : ZMod P4).val : ZP) = a := by
    rw [ZMod.val_natCast_of_lt ((ZMod.val_lt a).trans (by decide)), ZMod.natCast_zmod_val]
  simp only [hy, FieldP2.toSlot, low, back]
end Graupel.Proof.Noise.Slots.Outs
