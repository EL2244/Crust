import MoulinUnaided.Proof.Box.Gadget
import MoulinUnaided.Statement.ProgramsGive
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open scoped ENNReal
variable {ι κ : Type} [Fintype ι] [Fintype κ] {view : ℕ → Fp} {w : ℕ}

theorem total_pairing (a b : Fp) (x y : Both Fp) (F : (Fin 256 → Fp) → ℕ → ℝ≥0∞) :
    (pairing a b x y).total view w F = F (slots a b x y) w := rfl
theorem tagged_eq (tk : Fin 3 → Fp) (v : KeyVec Fp) (b : Fin 982) (c : Fin 3) :
    tagged tk v b c = ∑ a, ∑ a', coords (Y ^ (a.val + a'.val)) c • (tk a * v b a') := by
  simp only [tagged, elem_eq, sum_mul_sum, map_sum, smul_mul_smul_comm, map_smul, ← pow_add, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm (coords _ c)]
theorem total_tags (tk : Fin 3 → Fp) (v : KeyVec Fp) (F : KeyVec Fp → ℕ → ℝ≥0∞) :
    (tags tk v).total view w F = F (tagged tk v) w :=
  congrArg (F · w) (funext₂ fun b c => (tagged_eq tk v b c).symm)

def Row.blank (t : ι → Fp) : Row ι Fp := ⟨t, 0, 0, 0⟩
omit [Fintype ι] in
theorem Row.blank_plus (t v : ι → Fp) (α : Moulin.F) :
    (Row.blank t).plus v α = ⟨t, v - t, coords α, fun l k => coords α l * (v - t) k⟩ := by
  simp only [Row.plus, Row.put, Row.blank, zero_add, Pi.zero_apply]
theorem total_rows (tie mask : κ → ι → Fp) (F : (κ → Row ι Fp) → ℕ → ℝ≥0∞) : (rows tie mask).total view w F =
    ∑' α : κ → Moulin.F, F (fun b => (Row.blank (tie b)).plus (mask b + tie b) (α b)) w := by
  simp only [rows, total_bind, total_fresh, total_mul, total_pure, Row.blank_plus, add_sub_cancel_right]
  rw [tsum_curry, ← (Equiv.piCongrRight fun _ : κ => coords.toEquiv).tsum_eq]
  rfl
theorem total_ties (v : κ → ι → Fp) (F : (κ → ι → Fp) × (κ → ι → Fp) → ℕ → ℝ≥0∞) : (ties v).total view w F =
    F (curry (since (κ × ι) view w), v - curry (since (κ × ι) view w)) (w + Fintype.card (κ × ι)) := by
  simp only [ties, total_bind, total_fresh, total_tell, total_pure]
  rw [tsum_eq_single (uncurry v - since (κ × ι) view w) fun m hm => if_neg fun e => hm (by rw [e, sub_sub_cancel]),
    sub_sub_cancel, if_pos rfl]
  rfl
theorem total_tied (κ ι : Type) [Fintype κ] [Fintype ι] (view : ℕ → Fp) (w : ℕ) : ∃ (t : κ → ι → Fp) (w' : ℕ), ∀ v F,
    (tied v).total view w F = ∑' α : κ → Moulin.F, F (fun b => (Row.blank (t b)).plus (v b) (α b)) w' :=
  ⟨curry (since (κ × ι) view w), w + Fintype.card (κ × ι), fun v F => by
    simp only [tied, total_bind, total_ties, total_rows, Pi.sub_apply, sub_add_cancel]⟩
theorem total_tiedBeside (κ ι : Type) [Fintype κ] [Fintype ι] (view : ℕ → Fp) (w : ℕ) :
    ∃ (t : κ → ι → Fp) (w' : ℕ), ∀ v a F, (tiedBeside v a).total view w F =
      ∑' α : κ → Moulin.F, F (fun b => (Row.blank (Sum.elim (t b) 0)).plus (Sum.elim (v b) (a b)) (α b)) w' :=
  ⟨curry (since (κ × ι) view w), w + Fintype.card (κ × ι), fun v a F => by
    simp only [tiedBeside, total_bind, total_ties, total_rows]
    refine tsum_congr fun α => congrArg (F · _) (funext fun b => ?_)
    congr 1
    funext i
    cases i <;> simp⟩
theorem total_untied (F : (κ → Row ι Fp) → ℕ → ℝ≥0∞) : (untied κ ι).total view w F =
    ∑' m : κ → ι → Fp, ∑' α : κ → Moulin.F, F (fun b => (Row.blank 0).plus (m b) (α b)) w := by
  simp only [untied, total_bind, total_fresh, total_rows, Pi.zero_apply, add_zero]
  exact tsum_curry _

def Loading.blank (t : Fin 982 → Fin 3 ⊕ Fin 3 → Fp) : Loading Fp := ⟨0, fun b => .blank (Sum.elim (t b) 0)⟩
theorem total_entering (view : ℕ → Fp) (w : ℕ) : ∃ t w', ∀ F,
    loading.total view w F = ∑' k : Auth Fp, ∑' α : Fin 982 → Moulin.F, F ((Loading.blank t).plus k α) w' := by
  obtain ⟨t, w', h⟩ := total_tiedBeside (Fin 982) (Fin 3 ⊕ Fin 3) view w
  refine ⟨t, w', fun F => ?_⟩
  simp only [loading, total_bind, total_fresh, total_tags, h, total_pure, Loading.plus, Loading.blank, zero_add]
  rfl
def Conversion.blank (t : Fin 7 → Fin (5 * 256) → Fp) : Conversion Fp := ⟨fun i => .blank (Sum.elim (t i) 0), fun _ => .blank 0⟩
theorem total_moving (view : ℕ → Fp) (w : ℕ) : ∃ t w', ∀ base F, (conversion base).total view w F =
    ∑' x : Moving, F ((Conversion.blank t).plus base x.1 x.2.1 x.2.2.1 x.2.2.2) w' := by
  obtain ⟨t, w', h⟩ := total_tiedBeside (Fin 7) (Fin (5 * 256)) view w
  refine ⟨t, w', fun base F => ?_⟩
  simp only [conversion, total_bind, total_fresh, h, total_untied, total_pure, tsum_pair]
  rw [tsum_curry]
  exact tsum_congr fun mb => ENNReal.tsum_comm
theorem ext_at_spot (a : Fin 3 → Fp) (l : Fin 3) : ext a (spot l) = a l := by
  have ne (b c : Fin 3) (h : c ≠ b) : spot b - spot c ≠ 0 := fun e => h <| by
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (sub_eq_zero.1 e)
    rw [Nat.mod_eq_of_lt (by have := b.2; unfold P; omega), Nat.mod_eq_of_lt (by have := c.2; unfold P; omega)] at this
    exact Fin.ext (by omega)
  rw [ext, sum_eq_single l, prod_eq_one, one_smul]
  · exact fun c hc => div_self (ne l c (mem_erase.1 hc).1)
  · exact fun b _ hb => by rw [prod_eq_zero (mem_erase.2 ⟨hb.symm, mem_univ l⟩) (by rw [sub_self, zero_div]), zero_smul]
  · exact fun h => absurd (mem_univ l) h
theorem cover_masks {n : ℕ} (vl : Fin 3 → Fp) (t : Fin n → Unit → Fp) (i : Fin (3 + n)) :
    Fin.append (fun l _ => vl l) ((fun (i : Fin n) _ => ext vl (spot (i + 3))) - t) i + Fin.append 0 t i =
      fun _ => ext vl (spot i) := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [Fin.append_left, Fin.append_left, Pi.zero_apply, add_zero]
    exact funext fun _ => (ext_at_spot _ l).symm
  · rw [Fin.append_right, Fin.append_right, Pi.sub_apply, sub_add_cancel, Fin.val_natAdd, add_comm]
theorem total_covering (view : ℕ → Fp) (w : ℕ) : ∃ (t : Fin 429 → Unit → Fp) (w' : ℕ), ∀ F,
    covering.total view w F = ∑' vl : Moulin.F, ∑' α : Fin 429 → Moulin.F, F (covers (fun i => .blank (t i)) vl α) w' := by
  obtain ⟨t, w', h⟩ : ∃ t w', ∀ (v : Fin 426 → Unit → Fp) F, (ties v).total view w F = F (t, v - t) w' :=
    ⟨_, _, total_ties⟩
  refine ⟨Fin.append (0 : Fin 3 → Unit → Fp) t, w', fun F => ?_⟩
  simp only [covering, total_bind, total_fresh, h, total_rows]
  rw [← coords.toEquiv.tsum_eq]
  refine tsum_congr fun vl => tsum_congr fun α => congrFun (congrArg F (funext fun i => ?_)) w'
  exact congrArg (fun v => Row.plus _ v (α i)) (cover_masks (coords vl) t i)
end MoulinUnaided.Box
