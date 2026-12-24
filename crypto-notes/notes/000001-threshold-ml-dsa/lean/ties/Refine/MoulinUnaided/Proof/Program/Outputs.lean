import Refine.MoulinUnaided.Statement.Runs
import Refine.MoulinUnaided.Proof.Read
import MoulinUnaided.Proof.Box.AlgRingRoot
/-! # The outputs of the programs in the relations of the later steps -/
noncomputable section
namespace Refine.MoulinUnaided.Runs
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Wire Finset
open _root_.MoulinUnaided.Layout (Kind Lab takenBy spotAt)
open _root_.Moulin.Engine (Results)
open _root_.Moulin.Proof (intt ntt)

theorem swap {n : ℕ} (A B : Matrix (Fin n) (Fin n) Fp) (h : B * A = 1) : A * B = 1 := mul_eq_one_comm.1 h
section Slots
variable {S : Type} [AddCommGroup S] [Module Fp S]
theorem slot_intt (w : Fin 256 → S) : slot (intt w) = w := by
  let A : Matrix (Fin 256) (Fin 256) Fp := fun k i => psi ^ ((2 * k.val + 1) * i.val)
  let B : Matrix (Fin 256) (Fin 256) Fp := fun i k => (256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * k.val + 1) * i.val)
  have ba : B * A = 1 := by
    ext i j
    have := congrFun (Box.intt_ntt (Pi.single j (1 : Fp))) i
    simp only [intt, ntt, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, mul_sum] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    exact sum_congr rfl fun k _ => mul_assoc ..
  have ab := swap A B ba
  funext k
  have : ∑ j, (A * B) k j • w j = w k := by simp [ab, Matrix.one_apply]
  rw [← this]
  simp only [slot, intt, smul_sum, smul_smul, Matrix.mul_apply, sum_smul]
  rw [sum_comm]; rfl
attribute [local irreducible] slot intt
theorem slots_unslots (n a : ℕ) (w : ℕ → S) (c : Fin (n * 256)) : slots (unslots n a w) c = w (a + c) := by
  have e : (fun i => unslots n a w (finProdFinEquiv (c.divNat, i))) = intt fun i => w (a + 256 * c.divNat + i) := funext fun i => by
    simp only [unslots, finProdFinEquiv_symm_apply, ← finProdFinEquiv_symm_apply]
    have := finProdFinEquiv.symm_apply_apply (c.divNat, i)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at this
    rw [this.1, this.2]
  rw [slots, e, slot_intt]
  simp only [Fin.coe_divNat, Fin.coe_modNat, Nat.add_assoc, Nat.div_add_mod]
theorem both_slots (w : ℕ → S) (j : Fin (5 * 256 + 6 * 256)) :
    Fin.append (slots (unslots 5 0 w)) (slots (unslots 6 1280 w)) j = w j := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left, slots_unslots, Nat.zero_add, Fin.val_castAdd]
  · rw [Fin.append_right, slots_unslots, Fin.val_natAdd]
theorem inSlots_out (w : Fin 3201 → S) : inSlots (outSlots w) = w := by
  funext n
  have back (m : ℕ) (e : m = n.val) : w (.ofNat _ m) = w n := congrArg w (Fin.ext (e ▸ Nat.mod_eq_of_lt (e ▸ n.2)))
  unfold inSlots
  split_ifs with h1 h2 h3 h4
  · exact (slots_unslots 5 0 (fun i => w (.ofNat _ i)) ⟨n, h1⟩).trans (back _ (Nat.zero_add _))
  · exact (slots_unslots 6 1280 (fun i => w (.ofNat _ i)) ⟨n - 1280, by omega⟩).trans (back _ (by dsimp only; omega))
  · have e : (fun k => outSlots w (.inr (.inl k))) = intt fun i => w (.ofNat _ (2816 + i)) := funext fun k => by
      show intt _ _ = _
      congr 1
      · funext i; exact congrArg (fun n => w (.ofNat _ (n + i.val))) (show 2816 + 256 * (k.val / 256) = 2816 by omega)
      · exact Fin.ext (Nat.mod_eq_of_lt k.2)
    rw [e, slot_intt]; exact back _ (by dsimp only; omega)
  · exact back _ (by dsimp only; omega)
  · exact back _ (by omega)
end Slots
attribute [local irreducible] intt in
theorem el_out (w : Fin 3201 → Fp) : (fun k => el (outSlots w k)) = outSlots fun i => el (w i) := by
  have e (a : Fin 256 → Fp) (i) : el (intt a i) = intt (fun j => el (a j)) i := by
    unfold intt
    simp only [el, smul_eq_mul, map_mul, map_sum, Algebra.smul_def]
  funext k
  rcases k with (_ | _) | _ | _ | _
  exacts [e _ _, e _ _, e _ _, rfl, rfl]
theorem auth_values (x : Fin 5895 → Fp) : authValues (authOf x) = x := by
  funext i
  have g (a b : ℕ) (hb : b < 3) (h : 3 * a + b < 5895) : coords (group x a) ⟨b, hb⟩ = x ⟨3 * a + b, h⟩ := by
    rw [group, LinearEquiv.apply_symm_apply, dif_pos h]
  refine Fin.addCases (m := 2946 + 3) (n := 2946) (fun j => Fin.addCases (m := 2946) (n := 3) (fun j => ?_) (fun j => ?_) j)
    (fun j => ?_) i <;> simp only [authValues, authOf, Fin.append_left, Fin.append_right, ungroup] <;> have := j.2
  · rw [dif_pos (by omega), g _ _ _ (by omega)]
    exact congrArg x (Fin.ext (by simp; omega))
  · rw [dif_pos (by omega), g _ _ _ (by omega)]
    exact congrArg x (Fin.ext (by simp; omega))
  · exact g 982 j j.2 (by omega)

variable {h : Holder} {o : Results}
theorem kept_is {y} (a : LoadedAs h o y) : KeptIs y h.least (masksOf h o) (keyRows h o) :=
  ⟨by rw [masksOf, auth_values]; exact a.2, _, a.1, fun _ => rfl⟩
theorem rows_are {k : Kind} (bare : ∀ x : Lab, x.round k = 0 → told o x = 0) {z a} (b : AttemptAs h o z a) (nb party size pk) :
    RowsAre (settingOf (batchOf h o nb).1 party h.least size pk 0 0 a) ((batchOf h o nb).1.pub a) z.2 := by
  obtain ⟨-, d, t, c, v⟩ := b
  have zero : (rowsOf h o 3 (.digit a)).tie = 0 := funext₂ fun g i => bare _ rfl
  refine ⟨⟨_, d, fun g => ⟨rfl, fun i => ?_⟩, zero⟩, ⟨_, t, ?_⟩, ?_, ⟨_, c, rfl⟩, _, v, fun _ => rfl, fun l => ?_⟩
  · simp only [RowsOf.held, zero, Pi.zero_apply, ite_self, add_zero]
    refine congrArg el (congrArg₂ _ (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega
  · refine Prod.ext rfl (Prod.ext ?_ (inSlots_out _).symm)
    exact ((congrArg inSlots (el_out _)).trans (inSlots_out _)).symm
  · have w := t.ties.upto
    refine Upto.below ⟨by rw [List.length_take, w.1]; rfl, fun i hi => ?_⟩
    have e : (z.2.test.ties.val.take 2816)[i.val]! = z.2.test.ties.val[i.val]! := by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show i.val < 2816 from hi)]
    rw [e]
    refine (w.2 ⟨i, by omega⟩ (by dsimp only; omega)).congr ?_
    refine Eq.trans ?_ (both_slots (fun n => (rowsOf h o 3201 fun _ : Fin 1 => .gate a).tie 0 (.ofNat _ n)) i).symm
    exact congrArg₂ _ (Subsingleton.elim _ _) (Fin.ext ((Fin.coe_modNat _).trans (Fin.val_ofNat 3201 i).symm))
  · exact congrFun (coords.apply_symm_apply _) l
theorem slots_rise (p : Slot → Bool) :
    ((((List.finRange 8).product (List.finRange 4)).filter p).map slotNo).IsChain (· < ·) :=
  (((by decide : (((List.finRange 8).product (List.finRange 4)).map slotNo).Pairwise (· < ·))).sublist
    (List.filter_sublist.map _)).isChain
end Refine.MoulinUnaided.Runs
