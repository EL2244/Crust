import Refine.Pingo.Proof.Bound.Take
import Refine.Pingo.Proof.Bound.Reveal.Gates
/-! # The sum of the gates -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
variable {Γ : Family} [Keys] {key : key.Key} {K : Signer Γ} {O : Outside} {live}
theorem xor_loop (want g : zeroize.Zeroizing (Std.Array U8 32#usize)) :
    session.bound.gated_loop0_loop0 ⟨0#usize, 32#usize⟩ want g ⦃ r => bytes r.val.val = xor (bytes want.val.val) (bytes g.val.val) ⦄ := by
  unfold session.bound.gated_loop0_loop0
  refine index_loop _ (fun k (v : zeroize.Zeroizing (Std.Array U8 32#usize)) => ∀ j < 32,
    v.val.val[j]! = if j < k then want.val.val[j]! ^^^ g.val.val[j]! else want.val.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e q
    have hi : i.val < 32 := by simpa using hi
    simp only [session.bound.gated_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Cm.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with Mldsa.read_spec g.val i (by simpa using hi) as ⟨a, ha⟩
    step with Mldsa.read_spec v.val i (by simpa using hi) as ⟨d, hd⟩
    simp only [lift, bind_tc_ok]
    step as ⟨z, hz⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    dsimp only
    by_cases e : j = i.val
    · subst e
      rw [hz, if_pos (by omega), hd, ha, q _ hj, if_neg (by omega), getElem!_pos _ _ (by simpa using hj)]; simp
    · rw [hz, Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD, q j hj]
      exact if_congr (by omega) rfl rfl
  · rintro it it' v e q
    simp only [session.bound.gated_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [xor]) fun i h1 h2 => ?_⟩
    have hi : i < 32 := by simpa using h1
    have := q i hi
    rw [if_pos (by simpa using hi), getElem!_pos _ _ (by simpa using hi), getElem!_pos _ _ (by simpa using hi), getElem!_pos _ _ (by simpa using hi)] at this
    simp only [xor, bytes, List.getElem_map, List.getElem_zipWith, this]
    refine Fin.ext ?_
    simp only [byte_val, UScalar.val_xor]
    rw [Fin.xor_val_of_two_pow (w := 8)]; rfl

theorem gated_spec (c : Ctx key K O live) (ct : Digest) (sum : Slice U8) (hs : sum.length = 32) : session.bound.gated key ct sum ⦃ r =>
    r = decide (bytes sum.val = (others K).foldl (fun s p => xor s (K.gate p (bytes ct.val) p K.j)) (.replicate 32 0)) ⦄ := by
  have pl := c.isKey.set.2
  have ls : key.set.val.length = Γ.row.T := c.set.1
  rw [fold_others]
  generalize eg : (fun (s : Bytes) (p : Place Γ) => if p ≠ K.j then xor s (K.gate p (bytes ct.val) p K.j) else s) = g
  unfold session.bound.gated session.bound.gated_loop0
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (show _ ⦃ (v : zeroize.Zeroizing (Std.Array U8 32#usize)) => bytes v.val.val = (List.finRange _).foldl g (.replicate 32 0) ⦄ from ?_) fun v hv => ?_
  · refine index_loop _ (fun k (v : zeroize.Zeroizing (Std.Array U8 32#usize)) => bytes v.val.val = ((List.finRange _).take k).foldl g (.replicate 32 0))
      _ _ _ _ (by simp) (by simp [bytes]; rfl) ?_ ?_
    · rintro i it it' v hi e h1
      have hi : i.val < Γ.row.T := by simpa [ls] using hi
      have nx : ((List.finRange _).take (i.val + 1)).foldl g (.replicate 32 0) = g (bytes v.val.val) ⟨i.val, hi⟩ := by
        rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append, ← h1]; simp
      simp only [session.bound.gated_loop0.body, e, bind_tc_ok, uncurry_apply_pair, nx, zeroize.Zeroizing.new]
      subst eg
      split
      · have ne : (⟨i.val, hi⟩ : Place Γ) ≠ K.j := fun q => by have := congrArg Fin.val q; scalar_tac
        step with c.set_spec ⟨i.val, hi⟩ i rfl as ⟨w, hw⟩
        step with c.set_spec K.j _ pl as ⟨party, hp⟩
        step with gate_spec c ⟨i.val, hi⟩ ⟨i.val, hi⟩ K.j i w party ct rfl hw hp as ⟨y, hy⟩
        step with xor_loop v ⟨y⟩ as ⟨v1, hv⟩
        exact ⟨_, rfl, by simp only [if_pos ne, hv, hy]⟩
      · have eq : (⟨i.val, hi⟩ : Place Γ) = K.j := Fin.ext (by scalar_tac)
        exact (spec_ok _).2 ⟨_, rfl, by dsimp only; rw [if_neg (not_not.2 eq)]⟩
    · rintro it it' v e h1
      simp only [session.bound.gated_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [ls])]⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index, bind_tc_ok, _root_.ct.open]
  refine spec_bind (equal_spec v.val.to_slice sum (by simp [hs])) fun r hr => (spec_ok _).2 ?_
  rw [to_slice_val, hv] at hr
  by_cases q : bytes sum.val = (List.finRange _).foldl g (.replicate 32 0)
  · rw [if_pos q.symm] at hr; simp only [q, decide_true]; scalar_tac
  · rw [if_neg (Ne.symm q)] at hr; simp only [q, decide_false]; simp [show r = 0#u8 by scalar_tac]

end Bound
end Refine.Pingo
