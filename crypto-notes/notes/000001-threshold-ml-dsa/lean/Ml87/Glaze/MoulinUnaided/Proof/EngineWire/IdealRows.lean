import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.IdealEarly
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Names
import Ml87.Glaze.Common.Tools.Product
-- A copy of `MoulinUnaided.Proof.EngineWire.IdealRows`, cut to what is used here, with no constant changed.
/-! # Rows drawn at the start against rows drawn as they are read -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Subgaussian Moulin.Engine Classical Finset Function
open scoped ENNReal
variable {G : Setup} {β γ : Type} {L : Limits}

theorem distM_seq (p : M β) (f : β → M γ) : distM 0 (p >>= f) = (distM 0 p).bind fun a => distM 0 (f a) := by
  induction p with
  | ret a => rw [distM, PMF.pure_bind]; rfl
  | coin n k ih => rw [distM, PMF.bind_bind]; exact congrArg (PMF.bind _) (funext ih)
  | ask x k ih =>
    rcases x with x | ⟨s, c⟩ | μ
    · exact ih _
    all_goals rw [distM, PMF.bind_bind]; exact congrArg (PMF.bind _) (funext ih)
theorem distM_each {n : ℕ} (p : Fin n → M β) : distM 0 (each n p) = each n fun i => distM 0 (p i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, distM_seq, ih]; rfl
theorem distM_family {n : ℕ} (p : M β) : distM 0 (family fun _ : Fin n => p) = each n fun _ => distM 0 p := by
  rw [family, ← bind_pure_comp, distM_seq, distM_each, ← pi_eq_each, ← pi_eq_each]
  ext y
  refine (map_equiv_apply _ (Equiv.arrowCongr (Fintype.equivFin (Fin n)).symm (.refl β)) y).trans ?_
  simp only [pi_apply]
  exact Fintype.prod_equiv (Fintype.equivFin (Fin n)).symm _ _ fun _ => rfl
/-- Some of many independent draws. -/
theorem mean_some (μ : PMF β) {m n : ℕ} (e : Fin m → Fin n) (he : Injective e) (Φ : (Fin m → β) → ℝ≥0∞) :
    mean (each n fun _ => μ) (fun g => Φ fun k => g (e k)) = mean (each m fun _ => μ) Φ := by
  induction m with
  | zero => exact (mean_congr _ fun g _ => congrArg Φ (Subsingleton.elim _ _)).trans ((mean_const _ (Φ Fin.elim0)).trans (mean_pure _ Φ).symm)
  | succ m ih =>
    rw [mean_each_update _ (e 0)]
    show _ = mean (PMF.bind _ _) _
    rw [mean_bind]
    refine mean_congr _ fun a _ => ?_
    show _ = mean (PMF.bind _ _) _
    rw [mean_bind]
    refine .trans (mean_congr _ fun g _ => congrArg Φ ?_) ((ih (fun k => e k.succ) (he.comp (Fin.succ_injective m))
      fun v => Φ (Fin.cons a v)).trans (mean_congr _ fun v _ => (mean_pure _ Φ).symm))
    funext k
    refine Fin.cases (update_self ..) (fun k => update_of_ne (fun c => Fin.succ_ne_zero k (he c)) ..) k
/-- The key of a name. -/
def keyOfName (x : Fin ((L.tries + 1) * (128 * 2))) : ℕ × ℕ × Prop := (x.divNat.val, x.modNat.divNat.val, x.modNat.modNat = 1)
theorem slot_key (x : Fin ((L.tries + 1) * (128 * 2))) : slot L x.divNat.val x.modNat.divNat.val (x.modNat.modNat = 1) = x := by
  have e : (if x.modNat.modNat = 1 then 1 else 0 : Fin 2) = x.modNat.modNat := by
    generalize x.modNat.modNat = b; revert b; decide
  have e' (i : Decidable (x.modNat.modNat = 1)) : @ite (Fin 2) _ i 1 0 = x.modNat.modNat := by convert e
  rw [slot, Fin.ofNat_val_eq_self, Fin.ofNat_val_eq_self, e',
    show finProdFinEquiv (x.modNat.divNat, x.modNat.modNat) = x.modNat from finProdFinEquiv.apply_symm_apply x.modNat]
  exact finProdFinEquiv.apply_symm_apply x
theorem key_slot {y : ℕ × ℕ × Prop} (h : y.1 ≤ L.tries ∧ y.2.1 < 128) : keyOfName (slot L y.1 y.2.1 y.2.2) = y := by
  obtain ⟨h1, h2, h3⟩ := slot_parts L y.1 y.2.1 y.2.2
  rw [keyOfName, h1, h2, propext h3, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h.1), Nat.mod_eq_of_lt h.2]
/-- The constant rows and those of the names in `U`. -/
def part (G : Setup) (U : Finset (Fin ((L.tries + 1) * (128 * 2)))) (g : Fin ((L.tries + 1) * (128 * 2)) → Matrix) : Rows G := fun y =>
  if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth (consts G g) y.2.1)
  else if (y.1 ≤ L.tries ∧ y.2.1 < 128) ∧ slot L y.1 y.2.1 y.2.2 ∈ U then some (g (slot L y.1 y.2.1 y.2.2)) else none
theorem mean_part (V : Matrices → Rows G → ℝ≥0∞) (hV : ∀ W T q, mean (value matrix T q) (fun y => V W y.2) = V W T)
    (U : Finset (Fin ((L.tries + 1) * (128 * 2)))) (hU : ∀ x ∈ U, ∀ k : Fin 128, slot L 0 k (Marked L G k) ≠ x) :
    mean (each _ fun _ => matrix) (fun g => V (consts G g) (part G U g)) =
      mean (each _ fun _ => matrix) fun g => V (consts G g) (part (L := L) G ∅ g) := by
  induction U using Finset.induction_on with
  | empty => rfl
  | insert x U hx ih =>
    have n0 := hU x (mem_insert_self ..)
    have xs : slot L (keyOfName x).1 (keyOfName x).2.1 (keyOfName x).2.2 = x := slot_key x
    have xl : (keyOfName x).1 ≤ L.tries ∧ (keyOfName x).2.1 < 128 := ⟨Nat.lt_succ_iff.1 x.divNat.2, x.modNat.divNat.2⟩
    have x0 : ¬ ((keyOfName x).1 = 0 ∧ ((keyOfName x).2.2 ↔ Marked L G (keyOfName x).2.1)) := fun c =>
      n0 ⟨_, xl.2⟩ (by rw [← c.1, ← propext c.2]; exact xs)
    rw [← ih fun y hy => hU y (mem_insert_of_mem hy), mean_each_update _ x, mean_comm]
    refine mean_congr _ fun g _ => ?_
    rw [← hV _ (part G U g) (keyOfName x), value_none (by simp only [part, if_neg x0, xs, hx, and_false, if_false]), mean_map]
    refine mean_congr _ fun y _ => ?_
    have hc : consts G (update g x y) = consts G g := funext fun k => update_of_ne (n0 k) ..
    rw [hc]
    congr 1
    funext p
    by_cases e : p = keyOfName x
    · subst e; simp only [part, if_neg x0, xl, xs, mem_insert_self, and_self, if_true, update_self]
    · simp only [ne_eq, e, not_false_eq_true, update_of_ne, part, hc, mem_insert]
      by_cases h : p.1 ≤ L.tries ∧ p.2.1 < 128
      · have ne : slot L p.1 p.2.1 p.2.2 ≠ x := fun c => e (by rw [← c, key_slot h])
        simp only [ne, false_or, update_of_ne ne]
      · simp only [h, false_and, if_false]
theorem mean_crs (hG : G.Ok) (V : Crs G → Rows G → ℝ≥0∞) (hV : ∀ s T q, mean (value matrix T q) (fun y => V s y.2) = V s T) :
    mean (distM 0 crs) (fun s : Crs G => mean (each 128 fun _ => matrix) fun c : Matrices => V { s with W := fun j => nth c (G.point j - 1) }
      fun y => if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth c y.2.1) else none) =
      mean (distM 0 crs) fun S : Crs (naming L G).N => V (base₀ S) (filled S) := by
  simp only [crs, distM_seq, mean_bind]
  iterate 6 refine mean_congr _ fun _ _ => ?_
  rename_i a _ ka _ ca _ cb _ cm _ Ae _
  have f (n : ℕ) : distM 0 (family fun _ : Fin n => family fun _ : Fin 32 => family fun _ : Fin 6 => elt 16 (Moulin.Engine.below Q0)) =
      each n fun _ => matrix := distM_family _
  erw [f ((L.tries + 1) * (128 * 2))]
  simp only [show ∀ (G : Setup) (s : Crs G), distM 0 (pure s : M _) = .pure s from fun _ _ => rfl, mean_pure, mean_const]
  have := mean_part (L := L) (fun c => V ⟨a, ka, ca, cb, cm, Ae, fun j => nth c (G.point j - 1)⟩) (fun W => hV _)
    {x | ∀ k : Fin 128, slot L 0 k (Marked L G k) ≠ x} fun x hx => (mem_filter.1 hx).2
  have inj : Injective fun k : Fin 128 => slot L 0 k (Marked L G k) := fun k k' e => by
    have := congrArg (·.modNat.divNat) e
    simpa only [(slot_parts L ..).2.1, Fin.ofNat_val_eq_self] using this
  refine ((mean_some matrix _ inj _).symm.trans (.trans ?_ this.symm)).trans (mean_congr _ fun g _ => ?_)
  · exact mean_congr _ fun g _ => congrArg _ (funext fun y => by simp only [part, notMem_empty, and_false, if_false]; rfl)
  · congr 1
    · refine congrArg (Crs.mk a ka ca cb cm Ae) (funext fun j => ?_)
      have := hG.1 j
      rw [nth, dif_pos (by omega)]
      exact (base_W ⟨a, ka, ca, cb, cm, Ae, g⟩ hG j).symm
    · funext y
      unfold part filled
      refine if_ctx_congr Iff.rfl (fun _ => rfl) fun h0 => if_congr ⟨And.left, fun h => ⟨h, mem_filter.2 ⟨mem_univ _, fun k e => h0 ?_⟩⟩⟩ rfl rfl
      have := (key_slot (y := (0, k.val, Marked L G k)) ⟨Nat.zero_le _, k.2⟩).symm.trans ((congrArg keyOfName e).trans (key_slot h))
      rw [← this]
      exact ⟨rfl, Iff.rfl⟩
end MoulinUnaided.EngineWire
