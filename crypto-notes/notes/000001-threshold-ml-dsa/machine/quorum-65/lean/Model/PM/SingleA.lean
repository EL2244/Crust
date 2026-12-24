import Model.PM.Stmt
/-! Values of H that agree on their first 48 bytes. -/
namespace E2E.PM.Sg1
open MM Fields Classical Skel Skel.Dist Skel.Prog PF2
open Lighter (tri tri_mono tri_eq look_val ar_a ar_b ind_or pot_run)
attribute [local irreducible] unifNat draws prodF unif

def hd (y : Y) : Bytes := (bytesOf y).take 48
theorem same48 {y y' : Y} (h1 : hd y = hd y') (h2 : ∀ i : Fin 16, y ⟨48 + i, by omega⟩ = y' ⟨48 + i, by omega⟩) : y = y' := by
  funext i
  by_cases c : i.val < 48
  · have a := PF.bytesOf_getD y i.isLt
    have b := PF.bytesOf_getD y' i.isLt
    have e := congrArg (fun l : List Nat => l.getD i.val 0) h1
    simp only [hd, List.getD_eq_getElem?_getD, List.getElem?_take, c, if_true] at e a b
    exact Fin.ext (by rw [← a, ← b]; exact e)
  · have := h2 ⟨i.val - 48, by omega⟩
    have e : (⟨48 + (i.val - 48), by omega⟩ : Fin 64) = i := Fin.ext (by show 48 + (i.val - 48) = i.val; omega)
    simpa only [e] using this
theorem num48 : ((256 ^ 16 : Nat) : Rat) / ((256 ^ 64 : Nat) : Rat) ≤ 1 / 2 ^ 384 := by decide +kernel
theorem rare48 (x : Bytes) : (unif (univ Y)).E (fun y => ind (decide (x = hd y))) ≤ 1 / 2 ^ 384 := by
  have c : MM.card Y = 256 ^ 64 := by rw [MM.card_fun, MM.card_fin, MM.card_fin]
  have c' : MM.card (Fin 16 → Fin 256) = 256 ^ 16 := by rw [MM.card_fun, MM.card_fin, MM.card_fin]
  have a : MM.cnt (fun y : Y => x = hd y) ≤ 256 ^ 16 := by
    have := MM.cnt_le_of_inj (p := fun y : Y => x = hd y) (q := fun _ : Fin 16 → Fin 256 => True) (fun y i => y ⟨48 + i, by omega⟩)
      (fun _ _ => trivial) fun a b ha hb e => same48 (ha.symm.trans hb) fun i => congrFun e i
    rwa [MM.cnt_true, c'] at this
  have p := PF.Pr_unifT (fun y : Y => x = hd y)
  refine Rat.le_trans (le_of_eq' (Eq.trans (E_congr _ fun y => by congr) p)) (Rat.le_trans ?_ num48)
  rw [c, Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 a) (inv_nonneg' Rat.natCast_nonneg)
def Meets (τ : Table Bytes Y) : Prop := ∃ x x' y y', x ≠ x' ∧ look τ x = some y ∧ look τ x' = some y' ∧ hd y = hd y'
noncomputable def pot48 (τ : Table Bytes Y) (N : Nat) : Rat := ind (decide (Meets τ)) + (tri τ.length N : Nat) * (1 / 2 ^ 384)
theorem p384 : (0 : Rat) ≤ 1 / 2 ^ 384 := by decide +kernel
theorem pot48_mono (τ : Table Bytes Y) {N M : Nat} (h : N ≤ M) : pot48 τ N ≤ pot48 τ M :=
  Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (tri_mono τ.length h)) p384)
theorem pot48_nonneg (τ : Table Bytes Y) (N : Nat) : 0 ≤ pot48 τ N :=
  Rat.add_nonneg (ind_nonneg _) (Rat.mul_nonneg Rat.natCast_nonneg p384)
theorem meets_cons {τ : Table Bytes Y} {x : Bytes} {y : Y} (h : Meets ((x, y) :: τ)) : Meets τ ∨ ∃ e ∈ τ, hd e.2 = hd y := by
  obtain ⟨a, b, z, z', hab, ha, hb, e⟩ := h
  simp only [look] at ha hb
  split at ha <;> split at hb
  · rename_i u v; exact absurd (u.symm.trans v) hab
  · obtain ⟨w, m, rfl⟩ := look_val hb; cases ha; exact .inr ⟨w, m, e.symm⟩
  · obtain ⟨w, m, rfl⟩ := look_val ha; cases hb; exact .inr ⟨w, m, e⟩
  · exact .inl ⟨a, b, z, z', hab, ha, hb, e⟩
theorem hit48 (τ : Table Bytes Y) : (unif (univ Y)).E (fun y => ind (decide (∃ e ∈ τ, hd e.2 = hd y))) ≤ (τ.length : Nat) * (1 / 2 ^ 384) := by
  refine Rat.le_trans (E_le_lsum_of_cover _ τ (h := fun e y => ind (decide (hd e.2 = hd y))) fun y _ => ?_) ?_
  · by_cases c : ∃ e ∈ τ, hd e.2 = hd y
    · obtain ⟨e, he, q⟩ := c
      refine Rat.le_trans (ind_le_one _) (Rat.le_trans ?_ (le_lsum_of_mem (fun _ _ => ind_nonneg _) he))
      simp [ind, q]
    · rw [decide_eq_false c]; exact Skel.lsum_nonneg fun _ _ => ind_nonneg _
  · rw [← Skel.lsum_const]
    exact Skel.lsum_le fun e _ => rare48 _
theorem pot48_lazy (τ : Table Bytes Y) (x : Bytes) (N : Nat) : (lazy (univ Y) τ x).E (fun r => pot48 r.2 N) ≤ pot48 τ (N + 1) := by
  cases h : look τ x with
  | some y => rw [E_lazy_some h]; exact pot48_mono τ (Nat.le_succ N)
  | none =>
    rw [E_lazy_none h]
    have c0 : 0 ≤ ind (decide (Meets τ)) + (tri (τ.length + 1) N : Nat) * (1 / 2 ^ 384 : Rat) :=
      Rat.add_nonneg (ind_nonneg _) (Rat.mul_nonneg Rat.natCast_nonneg p384)
    refine Rat.le_trans (E_mono _ (g := fun y => (ind (decide (Meets τ)) + (tri (τ.length + 1) N : Nat) * (1 / 2 ^ 384))
      + ind (decide (∃ e ∈ τ, hd e.2 = hd y))) fun y => by unfold pot48; rw [List.length_cons]; exact ar_a (ind_or meets_cons)) ?_
    rw [E_add, pot48, tri, Rat.natCast_add]
    exact ar_b (E_le_const _ c0 fun _ _ => Rat.le_refl) (hit48 τ)
theorem meets_le {α : Type} {T : Prog Bytes Y α} {n : Nat} (hT : Budget (fun _ => 1) T n) :
    (T.run (lazy (univ Y)) []).E (fun r => ind (decide (Meets r.2))) ≤ (n * n : Nat) * (1 / 2 ^ 384) := by
  have a := pot_run (st := lazy (univ Y)) (fun _ => 1) pot48 pot48_nonneg (fun s _ _ => pot48_mono s) (fun s q n => pot48_lazy s q n) T 0 n hT []
  have b : tri 0 (0 + n) ≤ n * n := by
    have u := tri_eq (0 + n) 0
    rw [Nat.zero_add] at *
    omega
  have c := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 b) p384
  have d : ¬ Meets [] := fun ⟨_, _, _, _, _, h, _⟩ => nomatch h
  simp only [pot48, tri, decide_eq_false d, List.length_nil] at a
  refine Rat.le_trans (le_of_eq' (E_congr _ fun r => ?_)) (Rat.le_trans a (Rat.le_trans ?_ c))
  · simp
  · simp [ind]

end E2E.PM.Sg1
