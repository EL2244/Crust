import Model.AM.Src
import Model.AM.Aff
import Model.PP.CoreFill
set_option linter.unusedSectionVars false
namespace E2E.AD.MP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index MM.Packed.Layout
open Par (upE)
open E2E.PP E2E.PP.Fill

section
variable {F E : Type} [Field F] [Field E] (X : Ext F E) (b : Nat → F) (o : Nat) (e : E)
theorem setEl_off {n : Nat} (h : n < o ∨ o + X.dim ≤ n) : setEl X b o e n = b n := if_neg (by omega)
theorem elt_setEl : eltAt X (setEl X b o e) o = e := eltAt_coord X fun x hx => by
  unfold setEl; rw [if_pos (by omega), Nat.add_sub_cancel_left]
theorem elt_congr {v w : Nat → F} {o : Nat} (h : ∀ n, o ≤ n → n < o + X.dim → v n = w n) : eltAt X v o = eltAt X w o :=
  X.ofCoords_congr fun k hk => h _ (by omega) (by omega)
theorem elt_zero {v : Nat → F} {o : Nat} (h : ∀ n, o ≤ n → n < o + X.dim → v n = 0) : eltAt X v o = 0 :=
  (elt_congr X (w := fun _ => 0) h).trans X.ofCoords_zero
theorem cmb_line (N : Nat) (γ : E) (hb : ∀ n, N ≤ n → n < N + X.dim → b n = 0) (v : Nat → F) (s : F) :
    cmb X N γ (fun n => v n + setEl X b N (- cmb X N γ b) n * s) = cmb X N γ v := by
  have e : cmb X N γ (setEl X b N (- cmb X N γ b)) = cmb X N γ fun _ => 0 := by
    have a : ∀ w, cmb X N γ w = eltAt X w N + tailE X γ N w := fun _ => rfl
    have z : tailE X γ N (fun _ => (0 : F)) = 0 := lsum_eq_zero fun _ _ => by rw [X.hom.zero]; grind
    rw [a (setEl X b N (- cmb X N γ b)), elt_setEl, tailE_congr X γ (w := b) fun k hk => setEl_off X b N _ (.inl hk), a b, elt_zero X hb,
      a fun _ => 0, elt_zero X fun _ _ _ => rfl, z]
    grind
  rw [← cmb_step X N γ e v s]
  exact cmb_congr X N γ fun n _ => by grind
end
theorem fix1 {E : Type} [Field E] {w : E} (hw : w ≠ 0) (r r0 : E) : w * ((w * 0 + r0 - (w * 0 + r)) * w⁻¹) + r = w * 0 + r0 := by
  have := Field.mul_inv_cancel hw; grind
theorem fix2 {E : Type} [Field E] {w : E} (hw : w ≠ 0) (z z0 : E) : z + w * ((z0 - z) * w⁻¹) = z0 := by
  have := Field.mul_inv_cancel hw; grind

attribute [local irreducible] Par.task Task.M1 Task.M2 Task.M Real.at'
variable {R : Par} (h : R.Ok) (k : R.pk) {c0 : List Common}
include h k
theorem LX_eq (b : Nat → FP) : LX R c0 b = wt0 R c0 * eltAt XP b (oE R.task + 12 * (2 * R.task.M1 + 2)) + (rW R c0 b).1 ∧
    LY R c0 b = wt0 R c0 * eltAt XP b (oE R.task + 12 * (2 * R.task.M1 + 3)) + (rW R c0 b).2 :=
  lxy'_eq (L := layG R c0) (layG_ok h k c0).1 _ _ _ _ _ b
theorem rW_ag {b b' : Nat → FP} (e : AgW R.task b b') : rW R c0 b = rW R c0 b' := restW_ag (L := layG R c0) (layG_ok h k c0).1 e _ _ _ _
theorem jz_facts (hc : CoinsOk R c0) : (jz R c0 = 0 ∨ R.task.M2 < jz R c0) ∧ jz R c0 < 2 * R.task.M2 + 1 ∧ wz R c0 ≠ 0 := by
  have Φ := (Φ_eq h k c0).2
  have d := (P_ok h k c0).fold.d2
  unfold wz jz
  cases e : (List.range (2 * R.task.M2 + 1)).find? fun j => decide (R.task.M2 < j ∧ (R.lay c0).γ2 = (R.lay c0).Φ.e2 j) with
  | none =>
    refine ⟨.inl rfl, Nat.succ_pos _, lag_ne d (List.mem_range.2 (Nat.succ_pos _)) fun j hj h0 z => ?_⟩
    by_cases c : j ≤ (R.lay c0).Φ.M2
    · exact hc.2 j (Nat.pos_of_ne_zero h0) c z
    · exact List.find?_eq_none.1 e j (Φ ▸ hj) (decide_eq_true ⟨by omega, z⟩)
  | some j =>
    have a0 := List.find?_some e
    have a : R.task.M2 < j ∧ (R.lay c0).γ2 = (R.lay c0).Φ.e2 j := of_decide_eq_true a0
    have m := List.mem_of_find?_eq_some e
    refine ⟨.inr a.1, List.mem_range.1 m, ?_⟩
    rw [Option.getD_some, a.2, lag_self d (Φ ▸ m)]
    exact fun x => Field.zero_ne_one x.symm
theorem LZ_bump (hc : CoinsOk R c0) {b b' : Nat → FP} {u : EP} (e : AgW R.task b' b)
    (e1 : ∀ n, oE R.task ≤ n → n < oE R.task + 12 * (2 * R.task.M1 + 2) → b' n = b n)
    (e2' : ∀ j, j ≠ jz R c0 → j ≠ 1 → j < 2 * R.task.M2 + 1 →
      eltAt XP b' (oE R.task + 12 * e2 R.task j) = eltAt XP b (oE R.task + 12 * e2 R.task j))
    (e3 : eltAt XP b' (oE R.task + 12 * e2 R.task (jz R c0)) = eltAt XP b (oE R.task + 12 * e2 R.task (jz R c0)) + u) :
    LZ R c0 b' = LZ R c0 b + wz R c0 * u := by
  have L := (layG_ok h k c0).1
  have Φ := Φ_eq h k c0
  have J := jz_facts h k hc
  have M := M_facts h k
  have t : ((R.lay c0).P.log (fun _ _ => 0) (upE b')).target (R.lay c0).γ (R.lay c0).ς 0
      = ((R.lay c0).P.log (fun _ _ => 0) (upE b)).target (R.lay c0).γ (R.lay c0).ς 0 := by
    have g := up_ag (L := layG R c0) e 0 0
    unfold Log.target
    refine congr (congrArg _ (lsum_congr fun j _ => congrArg _ (Aff.congr_on (rdT L j 0).2.2 g))) (lsum_congr fun s _ => congrArg _ ?_)
    exact congr (congrArg _ (congrArg _ (lsum_congr fun j _ => congrArg _ (Aff.congr_on (rdT L j s).1 g))))
      (congrArg _ (lsum_congr fun j _ => congrArg _ (Aff.congr_on (rdT L j s).2.1 g)))
  have f1 : ∀ v j, 1 ≤ j → j < 2 * R.task.M1 - 1 → ((R.lay c0).P.h1 j).fn (upE v) 0 = eltAt XP v (oE R.task + 12 * (3 + j)) :=
    fun v j a c => h1_fn L v a c
  have f2 : ∀ v j, j ≠ 1 → j < 2 * R.task.M2 + 1 → ((R.lay c0).P.h2 j).fn (upE v) 0 = eltAt XP v (oE R.task + 12 * e2 R.task j) :=
    fun v j a c => h2_fn L v a c
  unfold LZ wz Prog.lz
  simp only []
  rw [t, Chk.z1_congr _ _ (v' := fun j => ((R.lay c0).P.h1 j).fn (upE b) 0 + (R.lay c0).s1 j) fun j a c => by
    rw [Φ.1] at c
    rw [f1 _ j a c, f1 _ j a c, elt_congr XP fun n x y => e1 n (by omega) (by rw [dimP] at y; omega)]]
  refine z2_bump _ _ (Φ.2 ▸ J.1) (Φ.2 ▸ M.2.2.2) (Φ.2 ▸ J.2.1) (fun j a c d => ?_) ?_ _
  · rw [Φ.2] at d; rw [f2 _ j c d, f2 _ j c d, e2' j a c d]
  · rw [f2 _ _ (by omega) J.2.1, f2 _ _ (by omega) J.2.1, e3]; grind

variable (Δ : Sec)
theorem fillW_off (hc : CoinsOk R c0) {n : Nat} (hn : n < oE R.task + 12 * (2 * R.task.M1 + 2) ∨ (baseW R.task ≤ n ∧ n < nW R.task)) :
    fillW R c0 Δ n = lowW R c0 Δ n := by
  have bw := baseW_eq (T := R.task)
  have J := jz_facts h k hc
  have d := dimP
  have e : 2 * R.task.M1 + 4 ≤ e2 R.task (jz R c0) ∧ e2 R.task (jz R c0) < 2 * R.task.M1 + 4 + 2 * R.task.M2 := by
    have := (M_facts h k).2.2.2
    unfold e2; split <;> omega
  unfold fillW
  rw [setEl_off _ _ _ _ (by omega), setEl_off _ _ _ _ (by omega), setEl_off _ _ _ _ (by omega), setEl_off _ _ _ _ (by omega)]
theorem fillW_lists (hc : CoinsOk R c0) : LX R c0 (fillW R c0 Δ) = LX R c0 (fun _ => 0) ∧ LY R c0 (fillW R c0 Δ) = LY R c0 (fun _ => 0) ∧
    LZ R c0 (fillW R c0 Δ) = LZ R c0 fun _ => 0 := by
  have bw := baseW_eq (T := R.task)
  have J := jz_facts h k hc
  have M := (M_facts h k).2.2.2
  have d := dimP
  have w0 := wt0_ne h k c0 hc
  have ee : ∀ j, j ≠ 1 → j < 2 * R.task.M2 + 1 → 2 * R.task.M1 + 4 ≤ e2 R.task j ∧ e2 R.task j < 2 * R.task.M1 + 4 + 2 * R.task.M2 :=
    fun j _ _ => by unfold e2; split <;> omega
  have e := ee _ (by omega) J.2.1
  have ag : AgW R.task (fillW R c0 Δ) (lowW R c0 Δ) := fun n hn => fillW_off h k Δ hc (hn.imp (fun _ => by omega) id)
  have z0 : ∀ o, oE R.task ≤ o → eltAt XP (lowW R c0 Δ) o = 0 := fun o ho => elt_zero XP fun n x _ => lowW_high h k Δ (by omega)
  have z1 : ∀ o, eltAt XP (fun _ => (0 : FP)) o = 0 := fun o => elt_zero XP fun _ _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · have x : eltAt XP (fillW R c0 Δ) (oE R.task + 12 * (2 * R.task.M1 + 2))
        = (LX R c0 (fun _ => 0) - LX R c0 (lowW R c0 Δ)) * (wt0 R c0)⁻¹ := by
      refine Eq.trans (elt_congr XP fun n a c => ?_) (elt_setEl XP (lowW R c0 Δ) (oE R.task + 12 * (2 * R.task.M1 + 2)) _)
      unfold fillW
      rw [setEl_off _ _ _ _ (by omega), setEl_off _ _ _ _ (by omega), setEl_off _ _ _ _ (by omega)]; rfl
    rw [(LX_eq h k _).1, x, rW_ag h k ag, (LX_eq h k (lowW R c0 Δ)).1, (LX_eq h k fun _ => 0).1, z0 _ (by omega), z1]
    exact fix1 w0 _ _
  · have x : eltAt XP (fillW R c0 Δ) (oE R.task + 12 * (2 * R.task.M1 + 3))
        = (LY R c0 (fun _ => 0) - LY R c0 (lowW R c0 Δ)) * (wt0 R c0)⁻¹ := by
      refine Eq.trans (elt_congr XP fun n a c => ?_) (elt_setEl XP (lowW R c0 Δ) (oE R.task + 12 * (2 * R.task.M1 + 3)) _)
      unfold fillW
      rw [setEl_off _ _ _ _ (by omega), setEl_off _ _ _ _ (by omega)]
      unfold setEl
      rw [if_pos ⟨a, c⟩, if_pos ⟨a, c⟩]; rfl
    rw [(LX_eq h k _).2, x, rW_ag h k ag, (LX_eq h k (lowW R c0 Δ)).2, (LX_eq h k fun _ => 0).2, z0 _ (by omega), z1]
    exact fix1 w0 _ _
  · refine (LZ_bump h k hc (b := lowW R c0 Δ) (u := (LZ R c0 (fun _ => 0) - LZ R c0 (lowW R c0 Δ)) * (wz R c0)⁻¹) ag
      (fun n _ c => fillW_off h k Δ hc (.inl c)) (fun j a c l => ?_) ?_).trans (fix2 J.2.2 _ _)
    · have e' := ee j c l
      have ne : e2 R.task j ≠ e2 R.task (jz R c0) := by unfold e2; split <;> split <;> omega
      refine elt_congr XP fun n x y => ?_
      unfold fillW
      rw [setEl_off _ _ _ _ (by omega), setEl_off _ _ _ _ (by omega), setEl_off _ _ _ _ (by omega), setEl_off _ _ _ _ (by omega)]
    · rw [z0 _ (by omega)]
      refine Eq.trans (Eq.trans (elt_congr XP fun n a c => ?_) (elt_setEl XP (lowW R c0 Δ) (oE R.task + 12 * e2 R.task (jz R c0)) _))
        (Lean.Grind.AddCommMonoid.zero_add _).symm
      unfold fillW
      rw [setEl_off _ _ _ _ (by omega)]
      unfold setEl
      rw [if_pos ⟨a, c⟩, if_pos ⟨a, c⟩]
theorem fillW_cmb (hc : CoinsOk R c0) (v : Nat → FP) (s : FP) :
    cmb XP (nW R.task) (R.lay c0).γ (fun n => v n + fillW R c0 Δ n * s) = cmb XP (nW R.task) (R.lay c0).γ v := by
  have bw := baseW_eq (T := R.task)
  have J := jz_facts h k hc
  have d := dimP
  have e : e2 R.task (jz R c0) < 2 * R.task.M1 + 4 + 2 * R.task.M2 := by
    have := (M_facts h k).2.2.2
    unfold e2; split <;> omega
  refine cmb_line XP _ _ _ (fun n a _ => ?_) v s
  rw [setEl_off _ _ _ _ (by omega), setEl_off _ _ _ _ (by omega), setEl_off _ _ _ _ (by omega), lowW_high h k Δ (by omega)]
omit h k in
theorem lowQ_high {n : Nat} (hn : 3840 * R.task.Kc ≤ n) : lowQ R c0 Δ n = 0 :=
  lowQ_off Δ fun a ha e => by have := (live_ok R c0).1.lt a ha; omega

theorem gate_line (hc : CoinsOk R c0) (j : Id) (a v : Nat → FP) (u : Nat → Fq) (s : FP) (s' : Fq) :
    R.gateP j c0 a (fun n => v n + fillW R c0 Δ n * s) (fun n => u n + fillQ R c0 Δ n * s') = R.gateP j c0 a v u := by
  have o := P_ok h k c0
  have l := fillW_lists h k Δ hc
  have e1 : upE (fun n => v n + fillW R c0 Δ n * s) = K fun n => XP.emb (v n) + XP.emb (fillW R c0 Δ n) * XP.emb s := by
    funext n y; simp only [upE, K, XP.hom.add, XP.hom.mul]
  have e0 : upE (fun _ => 0) = K fun _ => (0 : EP) := by funext n y; simp only [upE, K, XP.hom.zero]
  unfold LX LY LZ at l
  simp only [e0] at l
  have x := Prog.lxy_congr o (upE fun n => v n + fillW R c0 Δ n * s) (upE v) (a := upE a) (a' := upE a) (x := ptE j)
    (fun _ _ => rfl) (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2
  have y1 := lx_line o (upE a) _ _ _ (fun n => XP.emb (v n)) (fun n => XP.emb (fillW R c0 Δ n)) l.1 (XP.emb s) (ptE j)
  have y2 := ly_line o (upE a) _ _ _ (fun n => XP.emb (v n)) (fun n => XP.emb (fillW R c0 Δ n)) l.2.1 (XP.emb s) (ptE j)
  have y3 := lz_line o (upE a) _ _ _ _ _ _ (fun n => XP.emb (v n)) (fun n => XP.emb (fillW R c0 Δ n)) l.2.2 (XP.emb s) (ptE j)
  rw [← e1] at y1 y2 y3
  have c2 : Packed.comb (fun _ => eltAt XP (fun n => v n + fillW R c0 Δ n * s) (nW R.task)) (nW R.task)
      (upE fun n => v n + fillW R c0 Δ n * s) (R.lay c0).γ (XP.emb (ptP j))
      = Packed.comb (fun _ => eltAt XP v (nW R.task)) (nW R.task) (upE v) (R.lay c0).γ (XP.emb (ptP j)) := fillW_cmb h k Δ hc v s
  have c3 := cmb_line XQ (lowQ R c0 Δ) (3840 * R.task.Kc) (R.pCoinQ c0) (fun n a _ => lowQ_high Δ a) u s'
  unfold cmb at c3
  unfold Par.gateP
  simp only []
  rw [x.1, x.2, y1, y2, y3, c2]
  exact congrArg (fun z => Vec.mk _ (if j ∈ R.S then coords XQ z else [])) c3

omit h k in
theorem fill : StFill := fun R t c0 Δ h k S sp => by
  have hc := coins_ok h k S
  have bw := baseW_eq (T := R.task)
  have M := (M_facts h k).2.2.1
  have dq := dimQ
  have ret : ∀ n, RetW R n → fillW R c0 Δ n = 0 := fun n hn =>
    (fillW_off h k Δ hc (.inr hn)).trans (lowW_high h k Δ (by have := hn.1; omega))
  have lq : ∀ n, n < 3840 * R.task.Kc → fillQ R c0 Δ n = lowQ R c0 Δ n := fun n hn => setEl_off _ _ _ _ (.inl hn)
  refine ⟨ret, fun n a c => (fillW_off h k Δ hc (.inl (by omega))).trans (lowW_high h k Δ a),
    fun x _ => (setEl_off _ _ _ _ (.inr (by omega))).trans (lowQ_high Δ (by omega)), fun u hu m hm => ?_, gate_line h k Δ hc,
    out_line h k Δ sp (fun n hn => fillW_off h k Δ hc (.inl (by omega))) ret lq⟩
  have l := aud_lt hu
  have xl := B.xAt_lt R (n := 3840 * u + m) (by omega)
  have o := oS_lt (T := R.task)
  exact ⟨(fillW_off h k Δ hc (.inl (by omega))).trans (lowW_aud h k Δ hu hm),
    (lq _ (by omega)).trans (lowQ_off Δ fun a ha e => (live_ok R c0).2 a ha (by rw [e, show (3840 * u + m) / 3840 = u by omega]; exact hu))⟩

end E2E.AD.MP
