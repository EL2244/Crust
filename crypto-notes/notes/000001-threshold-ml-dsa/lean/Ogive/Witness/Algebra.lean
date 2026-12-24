import Ogive.Witness.Statement
import Ogive.Proof.Tables
/-! # Honest values decode, and the controls on functions -/
noncomputable section
namespace Ogive.Witness
open Classical Function Common Common.Hop
open Finset hiding image
open Three
variable {Γ : Setting}

theorem marksNeed : MarksNeed := by
  intro Γ k d₁ pid mu places pb sealed called x hl hx nd
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  refine ⟨fun v hv => by simp [reclaim, hl, hv, Keeper.setList], ?_, ?_⟩
  · have : (places.drop (called + 1)).find? (fun a => (a.pid, a.j) = (places[called].pid, places[called].j)) = none := by
      rw [List.find?_eq_none]; intro a ha e
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [List.getElem_drop] at e; rw [List.length_drop] at hi
      have := (List.nodup_iff_injective_getElem.1 nd) (a₁ := ⟨called + 1 + i, by simp; omega⟩) (a₂ := ⟨called, by simpa⟩)
        (by simpa using e)
      simp at this; omega
    simp only [reclaim, hl, if_true, Keeper.release, Keeper.setList, this]; rfl
  · simp only [Keeper.release]; rw [List.drop_eq_getElem_cons lt]; simp
theorem onceNeeds : OnceNeeds := by
  refine ⟨fun y c c' X => funext fun e => ?_, fun ρ r n n' => by push_cast; ring, fun Γ s p o b x k hk h => ?_⟩
  · have : (3 : ZMod p') * 699049 = 1 := by decide +kernel
    have sc : scale (c - c') X.1 e = scale c X.1 e - scale c' X.1 e := by
      simp only [scale, ringMul, Pi.sub_apply, Int.cast_id, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> ring
    simp only [response, Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul, sc]; push_cast
    linear_combination ((scale c X.1 e : ℤ) - (scale c' X.1 e : ℤ) : ZMod p') * this
  · simp only [tables, below_lt _ hk, h, add_zero]
theorem stageNeeds : StageNeeds := by
  intro Γ s o b x e he v
  refine ⟨fun h => ?_, fun h => ?_, fun h v v' => ?_⟩
  · rw [word_apply o b x he, sum_eq_single e]
    · rw [veiled_sum, mul_one]; rfl
    · intro k hk ne
      have : k < e := lt_of_le_of_ne (mem_filter.1 hk).2 ne
      simp [veiled, this, h]
    · simp
  · rw [place_sum o b x he ⟨le_rfl, he⟩, veiled_sum, mul_one]; simp [cancel, h, v, bitAt]
  · simp only [rowsAt]
    rw [rows_sum o b x he ⟨le_rfl, he⟩ v _ fun p => by ring, rows_sum o b x he ⟨le_rfl, he⟩ v' _ fun p => by ring, veiled_sum]
    simp only [h, Pi.zero_apply, add_zero, mul_one, bitAt]
    linear_combination (∑ p, cancel (x p) e e) * two
theorem decodes : Decodes := by
  refine ⟨fun f ρ x pad => ?_, fun f ρ a L => ?_, fun Γ s S y c R h => funext fun e => ?_, fun Γ g pid S lb l => ?_⟩
  · cases f <;> simp [Form.add] <;> constructor <;> abel
  · have sm : ρ.span = ρ.m := by simp [Row.span, Row.m, L]
    have add (u v : Fin 768 → ZMod ρ.span) : ρ.bracket (u + v) = ρ.bracket u + ρ.bracket v := funext fun p => by
      simp only [Row.bracket, if_neg L, Pi.add_apply, ZMod.val_add]
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ← sm, Nat.mod_mod]
    have hf (b : Bool) (u v : ρ.Value) : half 768 b (u + v) = half 768 b u + half 768 b v := rfl
    cases f <;> simp [Form.add, Row.part, Form.part, Fin.sum_univ_three, Fin.sum_univ_two, add, hf] <;> constructor <;> abel
  · have three : (3 : ZMod p') * 699049 = 1 := by decide +kernel
    have key : ∑ g, response (y g) c (triple s S g) e = (((∑ g, y g + scale c (∑ v, s v).1) e : ℤ) : ZMod p') := by
      have : ∑ g, scale c (triple s S g).1 e = 3 * scale c (∑ v, s v).1 e := by
        rw [← Finset.sum_apply, ← scale_sum, ← Prod.fst_sum, triple_sum s h, Prod.smul_fst, ← Nat.cast_smul_eq_nsmul ℤ, scale_smul]; rfl
      simp only [response, sum_add_distrib, ← mul_sum, ← Int.cast_sum, this, Pi.add_apply, Finset.sum_apply]; push_cast
      linear_combination ((scale c (∑ v, s v).1 e : ℤ) : ZMod p') * three
    rw [← key]
    by_cases he : e.val < 640 <;> simp [join, he, Form.add, coded, Form.part, half, Fin.sum_univ_three]
    · ring
    · simp [Nat.sub_add_cancel (not_lt.1 he)]; ring
  · have h1 : l ≠ l + 1 := by fin_cases l <;> decide
    have h2 : l ≠ l + 2 := by fin_cases l <;> decide
    simp only [covered, sealOf, eval_each, if_neg h1, if_neg h2, eval_bind, eval_pure]
    rw [add_add_add_comm, show ∀ a : Key, a + a = 0 from fun a => funext fun i => two_zero _, add_zero]
theorem claimNeeds : ClaimNeeds := by
  intro pc claimed p p' ne
  have z (a : Word) : a + a = 0 := funext fun _ => two_zero _
  have key (r : Fin 3) : pc r + pc (r + 2) + claimed = pc (r + 1) ↔ claimed = ∑ g, pc g := by
    rw [← three_sum pc r]
    exact ⟨fun h => by rw [← h, ← add_assoc, z, zero_add], fun h => by rw [h, ← add_assoc, z, zero_add]⟩
  refine ⟨fun h => (key p).1 ?_, fun h => by rw [(key p).2 h, (key p').2 h, update_eq_self, update_eq_self]⟩
  have := congrFun h (p + 1)
  rwa [update_self, update_of_ne fun e => ne (add_right_cancel e)] at this
section
variable {f : Form} {α σ : Type} (g : (z : Ora f Γ) → z.Ans)
theorem eval_orElse (s : σ) (p : Step f Γ (α × σ)) : Hop.eval g (orElse s p) = (eval g p.run).elim (none, s) fun r => (some r.1, r.2) := eval_map ..
theorem eval_need (o : Option α) : Hop.eval g (need o : Step f Γ α).run = o := rfl
theorem eval_test (p : Prop) : Hop.eval g (test p : Step f Γ Unit).run = if p then some () else none := rfl
end
theorem callNeeds : CallNeeds := by
  intro slots Γ g A s k d₁ n value l y hl hy bad
  have no : ¬ (y.sent ∧ value = y.shown ∧ y.flag) := fun h => bad.elim (· h.2.1) (· h.2.2)
  simp only [Pairs.call, eval_orElse, eval_optionBind, eval_need, hl, Option.bind_some, hy, eval_test, if_neg no, Option.bind_none]
  cases k.pools l.pid <;> rfl
theorem stepsOnce : StepsOnce := by
  intro f Γ X Y g k pid a K
  refine ⟨fun sd K' sd' => ?_, fun A i a' K' => ?_⟩
  · have none' (k : Keeper f Γ X Y) (h : k.blocks (pid, a) = none) : (Hop.eval g (takeBlock k pid a K' sd')).1 = none := by
      simp only [takeBlock, eval_orElse, eval_optionBind, eval_need, h]; cases k.pools pid <;> rfl
    refine none' _ ?_
    have gone : (k.setBlock (pid, a) none).blocks (pid, a) = none := by simp [Keeper.setBlock]
    simp only [takeBlock, eval_orElse, eval_optionBind, eval_need]
    rcases k.pools pid with _ | P
    · exact gone
    rcases k.blocks (pid, a) with _ | _ | _
    · exact gone
    · exact gone
    simp only [Option.bind_some, eval_optionBind, eval_test]
    split_ifs
    · rw [Option.bind_some]; generalize Hop.eval g (OptionT.run _) = o; cases o <;> simp [Keeper.release, Keeper.setBlock]
    · exact gone
  · intro r hr lt
    have : ∃ P, r.2.pools pid = some P ∧ P.next = a + K := by
      revert hr; simp only [r, commit]
      rcases (k.pools pid).filter _ with _ | P
      · exact nofun
      simp only [Option.elim_some, eval_bind]
      generalize padsOf K _ = o; cases o
      · exact nofun
      simp only [Option.elim_some, eval_bind, eval_pure]
      generalize Hop.eval g (OptionT.run _) = o; cases o
      · exact nofun
      exact fun _ => by simp [Keeper.setBlock, Keeper.setPool]
    obtain ⟨P, hP, e⟩ := this
    rw [commit, hP, Option.filter_eq_none_iff.2 fun P' h => by cases h; simp; omega]; rfl
end Ogive.Witness
