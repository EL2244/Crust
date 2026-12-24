import ShortChild.OpeningShapeValues
/-! A query round of the text is a query round of the oracle proof. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.ShortChildVerifier.ShortOpeningTests
open TowerField SignatureRow SignatureCalls TowerProofs Finset IndexedVerifierText CellExtract IP
open TowerProofs.HiddenFolds (ek ek_xor ek_mul ek_0 ek_1 ptE cbK chE fF fA val xw dec0 dec3 wdE σ TF)
open TowerProofs.CellExtract (Cell)
open HiddenVerifierText (On)
variable {S : Sh} {t : Text} {μ : K} {ρ : Env} {α : Type} {φ : α → Prop}
theorem rr_ask {u l} {r : Ro} {L n dec zt a rs} {k : List K → _ → _ → Tr α} (o : okQ S t u l r.2) (m : μ.toNat < 2 ^ t.jm) : let v := lvOf S zt a l r rs
    (∀ x ∈ v.s4.zipIdx.map fun (s, k) => s + stT u.d k, ev ρ x = 0) → (∀ w c, (∀ j : Fin u.t, ev ρ (ptsT u.d v)[j.1]! = ptE (HiddenFolds.ps u w j) ∧ InK ρ (ptsT u.d v)[j.1]! ∧ Col ρ (S.w l) (v.q.map (·.u))[j.1]! (c j)) →
      RR t ρ.v μ φ L (k (r.1.map ρ.v) (w, ev ρ v.gam) c)) → RR t ρ.v μ φ (r :: L) (.send n fun m => (HiddenFolds.lv u dec (rpS t μ u)).ask l (k m)) := by
  intro v z h
  simp only [okQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at o
  obtain ⟨⟨a1, rfl, a3, a4, -, a6, -, -, a7, a8, a9, b1, b2⟩, o⟩ := o
  have e : r.2.ix.flatMap (·.qs) = (qx r.2).map (·.1) := by simp only [qx, List.map_flatMap, List.map_map, Function.comp_def, List.zipIdx_map_fst]; rw [← List.flatMap_map (f := Prod.fst), List.zipIdx_map_fst]
  generalize hM : μ ^^^ .ofNat 64 (2 ^ u.d - 2 ^ t.jm) = M
  have p1 := Nat.pow_le_pow_right two_pos a7; have p2 := Nat.pow_le_pow_right two_pos a8; have p3 := Nat.two_pow_pos t.jm
  have mb : M.toNat = 2 ^ t.jm * (2 ^ (u.d - t.jm) - 1) + μ.toNat := by rw [← hM, BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.xor_comm, ← HiddenVerifierText.xa m, Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' a7]
  have ml : M.toNat < 2 ^ u.d := by rw [mb, Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' a7]; omega
  refine ⟨_, by rw [a1]; exact .snd (.snd .coin), fun c y => ?_⟩
  let q := fun j : Fin u.t => (qx r.2)[j.1]; let x := fun j : Fin u.t => (HiddenFolds.wd c (8 + j / (64 / u.d))).toNat / 2 ^ (j % (64 / u.d) * u.d) % 2 ^ u.d
  replace o := fun j : Fin u.t => o (q j, j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _))
  have xl : ∀ j, x j < 2 ^ u.d := fun j => Nat.mod_lt _ (by omega)
  have ps : ∀ j, (HiddenFolds.ps u (fun i => HiddenFolds.wd c (8 + i)) j).1 = x j + 2 ^ u.d * j := fun j => by simp only [HiddenFolds.ps, finProdFinEquiv_apply_val, Fin.val_ofNat, x]; rw [Nat.mod_eq_of_lt (b := 64) ((o j).2.1 ▸ (o j).2.2.2.2.2.2.1)]
  have ep : IndexedVerifierText.pos r.2 (t.dp r.2.l) t.jm μ (sqw r.2 c) = List.ofFn fun j => ((q j).1, x j &&& M.toNat, x j ^^^ (x j &&& M.toNat)) := by
    rw [show IndexedVerifierText.pos r.2 _ _ _ _ = (qx r.2).map fun q => let w := (sqw r.2 c).getD q.2.1 0; let y := w &&& kmul M (rp q.2.2.2 u.d); (q.1, y.toNat / 2 ^ (q.2.2.1 * u.d) % 2 ^ u.d, ((w &&& .ofNat 64 (2 ^ (q.2.2.2 * u.d) - 1)) ^^^ y).toNat / 2 ^ (q.2.2.1 * u.d) % 2 ^ u.d) by
      simp only [IndexedVerifierText.pos, qx, List.map_flatMap, List.map_map, Function.comp_def, a4, hM]]
    refine List.ext_getElem (by simpa) fun j _ v => ?_
    rw [List.length_ofFn] at v; have := o ⟨j, v⟩; have d := dig_eq ml this.2.2.2.2.1 this.2.2.2.1 (HiddenFolds.wd c (8 + (q ⟨j, v⟩).2.1)); have g := sqw_get _ c this.2.2.2.2.2.1
    simp only [List.getElem_map, List.getElem_ofFn, q, x] at d this g ⊢; rw [g, d.1, d.2, this.2.1, this.2.2.1]
  simp only [HiddenFolds.lv, show HiddenFolds.qc u.g c = some (fun i : Fin 64 => HiddenFolds.wd c (8 + i), ev ρ v.gam) from (if_pos (a3 ▸ y.1)).trans (congrArg (some <| Prod.mk _ ·) (coin_eq y)), if_true, ep, andThen]
  rw [show (fun j => rpS t μ u (HiddenFolds.ps u (fun i => HiddenFolds.wd c (8 + i)) j)) = fun j => (x j &&& M.toNat) + 2 ^ t.dp r.2.l * (q j).1.j from funext fun j => by
    rw [rpS, ps, hM, a4, (o j).1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (xl j), Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (xl j), zero_add]]
  refine rq_read _ _ _ fun w g => h _ w fun j => ?_
  obtain ⟨g1, g2⟩ := g j; obtain ⟨-, -, -, -, -, -, -, c1, c2, c3⟩ := o j
  have jl := Nat.mul_le_mul_right (2 ^ u.d) (Nat.succ_le_of_lt j.2); rw [Nat.succ_mul] at jl
  have lq : v.q.length = u.t := by simp [v, lvOf, e, b2]
  have st : ∀ i ≤ j.1, ek (ShortChildVerifier.om (i <<< u.d)) = ptE (i <<< u.d) := fun i v => om_eq cb_eq (by have := Nat.mul_le_mul_right (2 ^ u.d) v; rw [Nat.shiftLeft_eq]; omega)
  have pt : ev ρ (ptsT u.d v)[j.1]! = ptE (x j + 2 ^ u.d * j) := by
    have b := ev_bits _ _ fun e m => g1 e (List.mem_append_left _ m)
    rw [getElem!_pos _ _ (by simp [ptsT, lq]), add_comm, ← HiddenVerifierText.xa (xl j), pt_xor, show ptE (x j) = ptE (x j &&& M.toNat) + ptE (x j ^^^ (x j &&& M.toNat)) by rw [pt_xor, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero], mul_comm (2 ^ u.d), ← Nat.shiftLeft_eq]
    simp only [ptsT, List.getElem_map, List.getElem_zipIdx, zero_add, ev_mat, ev_sumF, List.map_cons, List.sum_cons, List.map_append, List.sum_append, ev_kF, lq]
    rw [show v.q[j.1] = ⟨bitsF (q j).1.gs, (q j).1.os.map wF, _⟩ by simp only [v, lvOf, e, List.getElem_map]; rfl, pt_bits cb_eq (by rw [b.1, c1]; exact Nat.and_lt_two_pow _ ml) ((b.1.trans c1).trans_le a8) (b.1 ▸ b.2),
      pt_bits cb_eq (y := x j ^^^ (x j &&& M.toNat)) ?_ (((List.length_map _).trans c2).trans_le (by omega)) fun i v => ?_]
    · congr 1; split; swap; exact st j le_rfl
      have := z (v.s4[j.1 % 4]! + stT u.d (j % 4)) (List.mem_map.2 ⟨(_, j % 4), List.mem_zipIdx_iff_getElem?.2 (by simp [show j.1 % 4 < v.s4.length by simp [v, lvOf, e, b2]; omega]), rfl⟩)
      rw [ev_add, CharTwo.add_eq_zero] at this
      rw [show ∀ a b : F, (a + b).a.v ρ = a.a.v ρ ^^^ b.a.v ρ from fun _ _ => v_x2 .., ek_xor, show (v.s4[j.1 % 4]!).a.v ρ = _ from congrArg T.c0 (iF_inj this)]
      refine (congrArg₂ _ (st _ (by omega)) (st _ (by omega))).trans ?_
      rw [← pt_xor, ← Nat.shiftLeft_xor_distrib, mul_comm, show 4 = 2 ^ 2 from rfl, HiddenVerifierText.xa (Nat.mod_lt _ (by omega)), Nat.div_add_mod]
    · refine Nat.lt_pow_two_of_testBit _ fun i v => ?_
      rw [List.length_map, c2] at v
      by_cases f : i < u.d; swap; simp [Nat.testBit_lt_two_pow ((xl j).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 f)))]
      simp [mb, Nat.testBit_two_pow_mul_add _ m, v.not_gt, show i - t.jm < u.d - t.jm by omega]
    · rw [List.length_map] at v
      have := g1 _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem v) : (_, i) ∈ _)))
      rw [getElem!_pos _ _ (by simpa), List.getElem_map, ← ek_bit]; exact (ev_kF _).trans (congrArg ek (show ρ.v _ = _ by simpa using this))
  rw [ps]
  refine ⟨pt, InK.iff.2 ⟨_, pt.trans (om_eq cb_eq (by have := xl j; rw [mul_comm]; omega)).symm⟩, (q j).1.cols.take (S.w r.2.l), by rw [getElem!_pos _ _ (by simp [lq])]; simp only [v, lvOf, e, List.getElem_map]; rfl, ?_⟩
  rw [a6] at g2
  exact (zip_eq _ _ (by simp [pad]; omega) (by rwa [List.zip_eq_zip_take_min, show min _ _ = S.w r.2.l by simp [pad]; omega, List.take_of_length_le (l := pad _ _) (by simp [pad])] at g2)).symm
end CompiledCircuits.ShortChildVerifier.ShortOpeningTests
