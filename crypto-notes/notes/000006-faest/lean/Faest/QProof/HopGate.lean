import Faest.QProof.HopGateB
import Faest.QProof.HopGateZ
import Faest.QProof.HopGateLink
import Faest.QProof.Run
/-! The gate hop: `G₃` to `G₄`. -/
namespace Faest
open Prog hiding pure bind
namespace HG0
theorem E0_mix {m : Nat} (LT : List Query) (B : Fn m) (f : Fn m → Rat) :
    E0 LT (fun H => f (mix LT B H)) = Es LT f B := by
  have h1 : Free (fun q => q ∉ LT) fun H => f (mix LT B H) := fun H H' e =>
    congrArg f (funext fun q => by
      by_cases h : q ∈ LT
      · simp only [mix, h, ite_true]; exact e q fun n => n h
      · simp only [mix, h, ite_false])
  unfold E0
  rw [free_Es h1 LT (fun _ => 0) (mix LT B fun _ => 0) fun q h => by
      simp only [mix, Classical.not_not.1 h, ite_true],
    Es_inv (L := LT) _ (H := B) fun q h => by simp only [mix, h, ite_false]]
  refine Es_congr_on fun H s => congrArg f (funext fun q => ?_)
  by_cases h : q ∈ LT
  · simp only [mix, h, ite_true]
  · simp only [mix, h, ite_false, s q h]
end HG0
namespace Ctx
namespace HG
variable {C : Ctx} {k : C.Key} {pk : PK C.P}

def FatB (C : Ctx) (B : Fn C.P.M) : Prop := SimBad.Fat fun x => B (SimBad.enc4 C x)

theorem cost_hW (q s) : (hW C k pk false true q s).AtMost isH5
    (if WQ.isSign q then 2 * C.P.nmult else if WQ.isRO .H5 q then 1 else 0) := by
  cases q with
  | ro q => exact atMost_query.2 ⟨fun h => by simp [WQ.isSign, WQ.isRO, of_decide_eq_true h], fun _ => trivial⟩
  | sign msg =>
    refine z_bind (z_head _) fun h => z_bind (z_coins _) fun ω => z_bind (z_stageA _ _ _ _ _) fun x => ?_
    unfold back
    simp only [Bool.false_eq_true, ite_false]
    split
    · trivial
    · have h1 : ∀ e l, (C.h5 x.iv e l).AtMost isH5 1 := fun e l =>
        atMost_query.2 ⟨fun _ => Nat.le_refl _, fun _ => trivial⟩
      have := AtMost.bind (atMost_mapList (p := isH5) (S := C.O) (n := 1 + (1 + 0))
        (l := (C.labels (preO C (C.chalOf h.a3) x ω).Y).zipIdx)
        (f := fun (le : C.Key × Nat) => (C.h5 x.iv le.2 le.1).bind fun h0 =>
          (C.h5 x.iv le.2 (le.1 ^^^ offO C h x ω)).bind fun h1 => .pure (h0, h1))
        fun _ _ => (h1 _ _).bind fun _ => (h1 _ _).bind fun _ => atMost_pure _ _)
        fun hs => atMost_pure (out C h (trO C k pk h x ω hs) s []) 0
      rw [List.length_zipIdx, labels_length] at this
      exact this.mono (by simp [WQ.isSign]; omega)

theorem progW_tag (h t) : ∀ e ∈ progW C h t, e.1.tag ≠ .H5 ∧ e.1.tag ≠ .H4 := by
  intro e he
  simp only [progW, q3Of, List.mem_cons, List.mem_map] at he
  rcases he with rfl | rfl | ⟨_, _, rfl⟩ <;> simp [q1Of, q2Of]

theorem tag_hW (q s) : (hW C k pk false true q s).All
    fun r => ∀ e ∈ r.2.2, e.1.tag ≠ .H5 ∧ e.1.tag ≠ .H4 := by
  cases q with
  | ro q => exact fun _ _ h => nomatch h
  | sign msg =>
    refine all_bind.2 (all_of_forall (fun h => all_bind.2 (all_of_forall (fun ω =>
      all_bind.2 (all_of_forall (fun x => ?_) _)) _)) _)
    unfold back
    simp only [Bool.false_eq_true, ite_false]
    split
    · exact fun _ h => nomatch h
    · refine all_bind.2 (all_of_forall (fun hs => ?_) _)
      show ∀ e ∈ progW C h _ ++ [], _
      rw [List.append_nil]; exact progW_tag _ _

theorem tri_good (hC : C.OK) {d α} {A : QProg C.WSig C.P.M d α} {fin} {q qs rt} (hA : C.QBnd A q qs) (hrt : IsRoot rt)
    {LT : List Query} (hn : LT.Nodup) (hT : ∀ x ∈ LT, isH5 x = true)
    (hL : ∀ iv e X, (⟨.H5, C.h5Input iv e X⟩ : Query) ∈ LT) {B} (hB : ¬ FatB C B) :
    Tri (Es LT (val C k pk false true A fin) B) (Es LT (val C k pk true true A fin) B) (C.qR5 rt q qs) 1 := by
  have p1 : (0 : Rat) < 2 ^ 128 := Rat.pow_pos (by decide)
  have p2 : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
  have e : (C.P.lam : Rat) / 2 ^ 128 * (1 / 2 ^ C.P.lam) * (q .H5 + 4 * C.P.nmult * qs : Nat) =
      C.P.lam * (q .H5 + 4 * C.P.nmult * qs : Nat) / 2 ^ (128 + C.P.lam) := by
    have pa : ∀ n : Nat, (2 : Rat) ^ (128 + n) = 2 ^ 128 * 2 ^ n := fun n => by
      induction n with
      | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
      | succ n ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ (2 : Rat) n, Rat.mul_assoc]
    rw [pa]
    have := Rat.ne_of_gt p1; have := Rat.ne_of_gt p2
    grind
  have hx := hrt (C.P.lam * (q .H5 + 4 * C.P.nmult * qs : Nat) / 2 ^ (128 + C.P.lam)) (by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))))
  have := hybrid isH5 LT hT (fun B => ¬ FatB C B) (fun _ => True) (hW C k pk false true) (hW C k pk true true)
    WQ.isSign (WQ.isRO .H5) (2 * C.P.nmult) (q .H5 + 4 * C.P.nmult * qs)
    (c := 2 * rt (C.P.lam * (q .H5 + 4 * C.P.nmult * qs : Nat) / 2 ^ (128 + C.P.lam)))
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt hx.1))
    (fun q s h _ => by cases q; rfl; cases h) (fun q s _ => cost_hW q s)
    (fun q s B hB _ => (tag_hW q s).mono fun r h => ⟨fun e he m => (h e he).1 (of_decide_eq_true (hT _ m)), by
      have : (fun x => wr r.2.2 B (SimBad.enc4 C x)) = fun x => B (SimBad.enc4 C x) := funext fun x =>
        HG0.wr_of_none (fun e he k => (h e he).2 (by rw [k]; rfl)) B
      unfold FatB; rw [this]; exact hB, trivial⟩)
    (fun q h => by
      cases q with
      | ro => cases h
      | sign msg => exact step hC hn hT hL (e ▸ hx.2) msg)
    (finK C fin) (finK_QF fin) A (q .H5) qs 0 ([], false) B (fun _ => qinit d)
    (hA.1 .H5) hA.2 (by rw [Nat.mul_comm qs, Nat.mul_assoc, Nat.mul_assoc]; omega) hB trivial
    (DegS.const _)
  rw [← HG0.E0_mix, ← HG0.E0_mix]
  refine this.mono Rat.le_refl Rat.le_refl ⟨Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt hx.1)), ?_⟩ ?_
  · unfold qR5; grind
  · unfold NN E0; rw [Es_const]; exact ⟨HG0.qnorm_nn _, qnorm_init_le _⟩

theorem val_range {d α} (a b) (A : QProg C.WSig C.P.M d α) (fin) (H) : 0 ≤ val C k pk a b A fin H ∧ val C k pk a b A fin H ≤ 1 :=
  have := HG0.runA_range (hW C k pk a b) (finK_range fin) A ([], false) H (qinit d)
  ⟨this.1, Rat.le_trans this.2 (qnorm_init_le _)⟩

end HG
end Ctx
open Ctx Ctx.HG
variable {C : Ctx} {d : Nat} {α : Type} {A : QProg C.WSig C.P.M d α} {fin : α → C.View → Prog C.O Bool}
  {q : Tag → Nat} {qs : Nat} {rt : Rat → Rat} {k : C.Key} {pk : PK C.P}

set_option linter.unusedVariables false in
theorem hop_gate (hC : C.OK) (hA : C.QBnd A q qs) (hrt : IsRoot rt) (hk : C.validKey pk k = true) :
    ∃ x, probQROM (C.G3 k pk A fin) ≤ C.qEpsK + qs / 2 ^ C.P.lam + x ∧
      Tri x (probQROM (C.G4 k pk A fin)) (C.qR5 rt q qs) 1 := by
  obtain ⟨L, hn, hc, w3, w4⟩ := exists_list (C.G3 k pk A fin) (C.G4 k pk A fin) (160 + 2 * C.P.lam)
  have hT : ∀ x ∈ L.filter isH5, isH5 x = true := fun x h => (List.mem_filter.1 h).2
  have hL : ∀ iv e X, (⟨.H5, C.h5Input iv e X⟩ : Query) ∈ L.filter isH5 := fun iv e X =>
    List.mem_filter.2 ⟨hc _ (by rw [h5Input_length]; omega), rfl⟩
  have hf : Free (fun q => isH5 q = true) fun B : Fn C.P.M => ind (¬ FatB C B) := fun H H' e => by
    have : (fun x => H (SimBad.enc4 C x)) = fun x => H' (SimBad.enc4 C x) := funext fun x =>
      e _ (by simp [isH5, SimBad.enc4])
    simp only [FatB, this]
  refine ⟨E0 (L.filter fun q => !isH5 q) fun B => ind (¬ FatB C B) *
    Es (L.filter isH5) (val C k pk false true A fin) B, ?_, ?_⟩
  · rw [probQROM_eq w3]
    simp only [link3 hC]
    have h1 : E0 L (fun H => ind (FatB C H)) ≤ C.qEpsK := by
      have := Es_enc (SimBad.enc4_inj (C := C)) (L := L) (fun x => hc _ (by
        simp [SimBad.enc4, zH4])) (fun H => ind (SimBad.Fat H)) fun _ => 0
      have h := SimBad.avg_fat hC.params
      rw [← this] at h; exact h
    have h2 : E0 L (fun H => ind (¬ FatB C H) * val C k pk false true A fin H) =
        E0 (L.filter fun q => !isH5 q) fun B => ind (¬ FatB C B) *
          Es (L.filter isH5) (val C k pk false true A fin) B := by
      unfold E0; rw [Es_filter L isH5]
      exact Es_congr fun B => Es_mul_free hf hT _ _
    have h3 : E0 L (fun H => val C k pk false false A fin H) ≤ E0 L fun H =>
        (ind (FatB C H) + qs / 2 ^ C.P.lam) + ind (¬ FatB C H) * val C k pk false true A fin H :=
      Es_mono fun H => by
        have a := val_abort (fin := fin) hC hA k pk H
        have b := val_range (k := k) (pk := pk) false true A fin H
        by_cases h : FatB C H
        · rw [ind_true h, ind_false (not_not_intro h)]; grind
        · rw [ind_false h, ind_true h]; grind
    unfold E0 at *
    rw [Es_add, Es_add, Es_const, h2] at h3
    grind
  · rw [probQROM_eq w4]
    simp only [link4 hC]
    unfold E0
    rw [Es_filter L isH5, ← Es_const (L.filter fun q => !isH5 q) (1 : Rat) (fun _ => (0 : C.Ans))]
    refine Tri.Es fun B => ?_
    have nn : 0 ≤ Es (L.filter isH5) (fun H => val C k pk true false A fin H) B :=
      Es_nonneg fun H => (val_range _ _ _ _ _).1
    by_cases h : FatB C B
    · rw [ind_false (not_not_intro h), Rat.zero_mul]
      exact Tri.of_le (Rat.add_nonneg nn (Rat.mul_nonneg (sq_pos _) (by decide))) nn (by decide)
    · rw [ind_true h, Rat.one_mul]
      intro t ht
      have a := tri_good (fin := fin) (k := k) (pk := pk) hC hA hrt (hn.filter _) hT hL h t ht
      have b := Rat.mul_le_mul_of_nonneg_left (Es_mono (L := L.filter isH5) (H := B) fun H =>
        val_noabort (A := A) (fin := fin) k pk H) (show 0 ≤ 1 + t by grind)
      exact Rat.le_trans a (Rat.add_le_add_right.2 b)

end Faest
