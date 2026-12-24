import Graupel.Proof.OneMore.Plan
open Common.Hop Graupel.Proof.Hops
/-! # Graupel: a packed list reads back, and the layer that packs it makes few calls -/
noncomputable section
namespace Graupel.OneMore
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Gains Sends)

theorem decode_encode (e : High × Sig) (h : e.2.ct.length = 48) : decode (encode e) = e := by
  obtain ⟨w, ct, z, b⟩ := e
  dsimp only at h
  have a : (fun i : Fin (6 * 256) => (((encode (w, ⟨ct, z, b⟩) ⟨i, by omega⟩).val : ℕ) : ZMod 16)) = w := funext fun i => by
    have l : (w i).val < 16 := ZMod.val_lt _
    rw [encode, dif_pos (show i.val < 1536 from i.2), Fin.val_ofNat, Nat.mod_eq_of_lt (l.trans (by decide)), ZMod.natCast_zmod_val]
  have c : (List.ofFn fun i : Fin 48 => encode (w, ⟨ct, z, b⟩) ⟨1536 + i, by omega⟩) = ct :=
    List.ext_getElem (by rw [List.length_ofFn, h]) fun i h₁ h₂ => by
      have : i < 48 := h ▸ h₂
      rw [List.getElem_ofFn, encode, dif_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]
      simp [List.getD_eq_getElem?_getD, h₂]
  have d : (fun i : Fin (5 * 256) => ((∑ k : Fin 3, (encode (w, ⟨ct, z, b⟩) ⟨1584 + 3 * i + k, by omega⟩).val * 256 ^ k.val : ℕ) : Fq)) = z :=
    funext fun i => by
      have one (k : Fin 3) : (encode (w, ⟨ct, z, b⟩) ⟨1584 + 3 * i + k, by omega⟩).val = (z i).val / 256 ^ k.val % 256 := by
        rw [encode, dif_neg (by dsimp only; omega), if_neg (by dsimp only; omega), dif_pos (by dsimp only; omega), Fin.val_ofNat]
        have p : (1584 + 3 * i.val + k.val - 1584) / 3 = i.val := by omega
        have r : (1584 + 3 * i.val + k.val - 1584) % 3 = k.val := by omega
        simp only [p, r]
      have l : (z i).val < 8380417 := ZMod.val_lt _
      simp only [one, Fin.sum_univ_three]
      rw [show (z i).val / 256 ^ (0 : Fin 3).val % 256 * 256 ^ (0 : Fin 3).val + (z i).val / 256 ^ (1 : Fin 3).val % 256 * 256 ^ (1 : Fin 3).val +
        (z i).val / 256 ^ (2 : Fin 3).val % 256 * 256 ^ (2 : Fin 3).val = (z i).val by
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega, ZMod.natCast_zmod_val]
  have f : (fun i : Fin (6 * 256) => decide (encode (w, ⟨ct, z, b⟩) ⟨5424 + i, by omega⟩ = 1)) = b := funext fun i => by
    rw [encode, dif_neg (by dsimp only; omega), if_neg (by dsimp only; omega), dif_neg (by dsimp only; omega)]
    simp only [Nat.add_sub_cancel_left, Fin.eta]
    cases b i <;> simp
  unfold decode
  push_cast at d ⊢
  rw [a, c, d, f]
theorem length_pack (l : List (High × Sig)) : (pack l).length = 6960 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [pack, List.flatMap_cons, List.length_append, List.length_ofFn, ← pack, ih, List.length_cons]; omega
theorem pack_at (l : List (High × Sig)) : ∀ (k : ℕ) (h : k < l.length) (i : Fin 6960),
    (pack l).getD (6960 * k + i) 0 = encode l[k] i := by
  induction l with
  | nil => exact nofun
  | cons e l ih =>
    intro k h i
    rw [pack, List.flatMap_cons, ← pack]
    cases k with
    | zero =>
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; omega), List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega),
        List.getElem_ofFn]
      exact congrArg _ (Fin.ext (Nat.zero_add _))
    | succ k =>
      rw [List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn,
        show 6960 * (k + 1) + i.val - 6960 = 6960 * k + i by omega, ih k (by simpa using h) i]
      rfl
theorem length_unpack (l : List (High × Sig)) : (unpack (pack l)).length = l.length := by
  rw [unpack, List.length_ofFn, length_pack]; omega
theorem unpacks : Unpacks := fun l h => List.ext_getElem (length_unpack l) fun k h₁ h₂ => by
  simp only [unpack, List.getElem_ofFn, pack_at l k h₂]
  exact decode_encode _ (h _ (List.getElem_mem h₂))

/-! ## Calls -/
theorem calls_marked {Q : Type} {R : Q → Type} {c : Q → Bool} {hash : Bytes → Prog Q R Out} {j : ℕ}
    (h : ∀ y, Law.Calls c (hash y) j) (n pk a) : Law.Calls c (marked n hash pk a) (7 * j * n) := by
  have again (s) : Law.Calls c (recompute hash pk a.2.1 s) (j + j + j) :=
    calls_add (n := j + j) (m := j) (calls_add (n := j) (m := j) (h _) fun _ => calls_add (m := 0) (h _) fun _ => calls_pure _)
      fun _ => calls_add (m := 0) (h _) fun _ => calls_pure _
  have all (l : List Sig) : Law.Calls c (l.mapM fun s => do
      pure (← accepts hash 55 pk a.2.1 s, (← recompute hash pk a.2.1 s).2.1, s)) (7 * j * l.length) := by
    induction l with
    | nil => exact calls_pure _
    | cons s l ih =>
      rw [List.mapM_cons]
      refine calls_le (n := j + j + j + j + (j + j + j)) (m := 7 * j * l.length) (calls_add (calls_add (m := 0)
        (calls_add (again s) fun ⟨_, _, _⟩ => calls_add (m := 0) (h _) fun _ => calls_pure _) fun _ => calls_pure _) fun _ =>
        calls_add (m := 0) (again s) fun _ => calls_pure _) (fun _ => calls_add (m := 0) ih fun _ => calls_pure _) ?_
      rw [List.length_cons]; exact le_of_eq (by ring)
  exact Law.calls_mono (all _) (Nat.mul_le_mul_left _ (List.length_take_le ..))
theorem packs : Packs := fun E F T N n A M sends => by
  have profile : (packing F T N n).Profile Move.isOracle Move.isOracle id := fun x s h =>
    ⟨_, rfl, fun _ => weigh_below h le_rfl⟩
  have owns (c) := (tools.owns _ _ _ _ _ _ _ _ (packing F T N n) Move.isOracle c A M sends).2.1
  refine ⟨(tools.passes _ _ _ _ _ _ _ _ _ _ _ _ profile).2.1 A M (owns _ (fun _ m => m) _ ⟨fun _ => le_rfl, fun x s m h => ?_,
    fun a s m => ?_⟩), profile, owns _ (fun _ _ => 7 * n) _ ⟨fun _ => le_rfl, fun x s m h => ?_, fun a s m => ?_⟩⟩
  · refine ⟨(Bool.toNat_le _).trans (Nat.le_add_left ..), fun _ => ?_⟩
    show m ≤ m + 1 - (!x.isOracle).toNat
    have := Bool.toNat_le (!x.isOracle); omega
  · exact Law.calls_mono (Law.calls_map.2 (calls_marked (j := 0) (fun _ => calls_call _ le_rfl) ..)) (by omega)
  · have e : x.isOracle.toNat = 0 := by simp [h]
    exact ⟨e.le.trans (Nat.zero_le _), fun _ => show 7 * n ≤ 7 * n - x.isOracle.toNat by omega⟩
  · exact Law.calls_mono (Law.calls_map.2 (calls_marked (j := 1) (fun _ => calls_one _) ..)) (by omega)
end Graupel.OneMore
