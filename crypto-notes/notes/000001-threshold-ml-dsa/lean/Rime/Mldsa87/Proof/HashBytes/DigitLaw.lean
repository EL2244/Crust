import Rime.Mldsa87.Proof.HashBytes.Reset
noncomputable section
namespace Rime.Mldsa87.Streamed
open Function Shared.Games Common
variable {ρ : Row}
theorem top_le (ρ : Row) : top ρ ≤ 256 := by
  unfold top
  generalize (ρ.bases.map fun b => 256 / b * b) = l
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact (min_le_right _ _).trans ih
def newDigit (d : Digits ρ) (k : ℕ) (v : Fin 256) : Fin 256 := if h : k / 256 < ρ.m then
  .ofNat 256 (v.val / ρ.bases[k / 256] * ρ.bases[k / 256] + d ⟨k / 256, h⟩ (.ofNat 256 k)) else v
theorem plant_bytes (d : Digits ρ) (u : B (280 * ρ.m)) :
    (plantDigits d u).bytes = reset (fun _ v => v.val < top ρ) (newDigit d) 0 u.bytes :=
  bytes_getD ((reset_length ..).trans (bytes_len u))
theorem kept_taken (u : B (280 * ρ.m)) : kept u = taken (fun _ v => v.val < top ρ) 0 u.bytes := (taken_filter _ _ _).symm
variable (h : Bases ρ)
include h
theorem base_facts (a : ℕ) (ha : a < ρ.m) : 2 * (ρ.bases[a] / 2) + 1 = ρ.bases[a] ∧ ρ.bases[a] ∣ top ρ := by
  obtain ⟨o, e⟩ := h.1 _ (List.getElem_mem ha)
  exact ⟨by omega, e ▸ Dvd.intro_left _ rfl⟩
theorem new_val (d : Digits ρ) {k : ℕ} (hk : k / 256 < ρ.m) {v : Fin 256} (hv : v.val < top ρ) :
    (newDigit d k v).val = v.val / ρ.bases[k / 256] * ρ.bases[k / 256] + d ⟨k / 256, hk⟩ (.ofNat 256 k) ∧
    (newDigit d k v).val < top ρ ∧ (d ⟨k / 256, hk⟩ (.ofNat 256 k)).val < ρ.bases[k / 256] := by
  obtain ⟨o, t, e⟩ := base_facts h _ hk
  have c : (d ⟨k / 256, hk⟩ (.ofNat 256 k)).val < ρ.bases[k / 256] := (d ⟨k / 256, hk⟩ _).2.trans_eq o
  have := top_le ρ
  have q : v.val / ρ.bases[k / 256] < t := Nat.div_lt_of_lt_mul (e ▸ hv)
  have r := Nat.mul_le_mul_right ρ.bases[k / 256] (Nat.succ_le_of_lt q)
  rw [Nat.succ_mul, mul_comm t, ← e] at r
  have s : (newDigit d k v).val = v.val / ρ.bases[k / 256] * ρ.bases[k / 256] + d ⟨k / 256, hk⟩ (.ofNat 256 k) := by
    rw [newDigit, dif_pos hk, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨s, by omega, c⟩
theorem new_keeps (d : Digits ρ) (k : ℕ) (v : Fin 256) (hv : decide (v.val < top ρ)) : decide ((newDigit d k v).val < top ρ) := by
  by_cases hk : k / 256 < ρ.m
  · exact decide_eq_true (new_val h d hk (of_decide_eq_true hv)).2.1
  · rwa [newDigit, dif_neg hk]
theorem kept_plant (d : Digits ρ) (u : B (280 * ρ.m)) : kept (plantDigits d u) = (kept u).mapIdx (newDigit d) := by
  rw [kept_taken, plant_bytes, taken_reset (new_keeps h d), kept_taken]; simp only [zero_add]
omit h in
theorem kept_lt (u : B (280 * ρ.m)) {k : ℕ} (hk : k < (kept u).length) : ((kept u)[k]).val < top ρ :=
  of_decide_eq_true (List.mem_filter.1 (List.getElem_mem hk)).2
theorem digits_val (u : B (280 * ρ.m)) (a : Fin ρ.m) (p : Fin 256) (hk : 256 * a.val + p.val < (kept u).length) :
    (digitsOf u a p).val = ((kept u)[256 * a.val + p.val]).val % ρ.bases[a.val] := by
  have o := (base_facts h a a.2).1
  simp only [digitsOf, Fin.val_ofNat, List.getD_eq_getElem _ _ hk, Fin.getElem_fin]
  exact Nat.mod_eq_of_lt (o.symm ▸ Nat.mod_lt _ (by omega))
theorem digits_plant (d : Digits ρ) (u : B (280 * ρ.m)) (a : Fin ρ.m) (p : Fin 256)
    (hk : 256 * a.val + p.val < (kept u).length) : digitsOf (plantDigits d u) a p = d a p := by
  have e := kept_plant h d u
  have hk' : 256 * a.val + p.val < (kept (plantDigits d u)).length := by rwa [e, List.length_mapIdx]
  have q : (256 * a.val + p.val) / 256 = a.val := by omega
  have m : (256 * a.val + p.val) / 256 < ρ.m := q.symm ▸ a.2
  obtain ⟨s, -, c⟩ := new_val h d m (kept_lt u hk)
  have r : Fin.ofNat 256 (256 * a.val + p.val) = p := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have z : (d ⟨(256 * a.val + p.val) / 256, m⟩ (.ofNat 256 (256 * a.val + p.val))).val = (d a p).val := by
    rw [r]; congr 2 <;> first | exact Fin.ext q | simp [q]
  refine Fin.ext ?_
  rw [digits_val h _ a p hk', List.getElem_of_eq e, List.getElem_mapIdx, s, z]
  rw [z] at c
  simp only [q] at c ⊢
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c]
omit h in
def swapDigits (z : Digits ρ × B (280 * ρ.m)) : Digits ρ × B (280 * ρ.m) :=
  (fun a p => if 256 * a.val + p.val < (kept z.2).length then digitsOf z.2 a p else z.1 a p, plantDigits z.1 z.2)
theorem swapDigits_twice : Involutive (swapDigits (ρ := ρ)) := by
  rintro ⟨d, u⟩
  have len : (kept (plantDigits d u)).length = (kept u).length := by rw [kept_plant h, List.length_mapIdx]
  refine Prod.ext (funext fun a => funext fun p => ?_) ?_
  · simp only [swapDigits, len]
    split_ifs with c
    exacts [digits_plant h d u a p c, rfl]
  · refine List.ofFn_injective (show B.bytes _ = u.bytes from ?_)
    simp only [swapDigits]
    rw [plant_bytes, plant_bytes]
    refine reset_reset (new_keeps h d) 0 _ fun i hi => ?_
    simp only [← kept_taken, zero_add] at hi ⊢
    by_cases hk : i / 256 < ρ.m
    · obtain ⟨s, t, c⟩ := new_val h d hk (kept_lt u hi)
      have e : 256 * (i / 256) + (Fin.ofNat 256 i).val = i := by simp only [Fin.val_ofNat]; omega
      refine Fin.ext ?_
      rw [(new_val h _ hk t).1, if_pos (by simpa only [e] using hi), digits_val h u ⟨_, hk⟩ _ (by simpa only [e] using hi), s]
      simp only [e]
      rw [Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.div_eq_of_lt c, add_zero, Nat.mul_div_cancel _ (by omega),
        Nat.div_add_mod']
    · rw [newDigit, dif_neg hk, newDigit, dif_neg hk]
theorem digits_law : ((unif (Digits ρ)).bind fun d => (unif (B (280 * ρ.m))).map (plantDigits d)) = unif _ :=
  swap_law (swapDigits_twice h)
theorem digits_back (d : Digits ρ) (u : B (280 * ρ.m)) (n : ¬ (kept (plantDigits d u)).length < 256 * ρ.m) :
    digitsOf (plantDigits d u) = d := funext fun a => funext fun p => digits_plant h d u a p (by
  rw [kept_plant h, List.length_mapIdx] at n; have := a.2; have := p.2; omega)
end Rime.Mldsa87.Streamed
