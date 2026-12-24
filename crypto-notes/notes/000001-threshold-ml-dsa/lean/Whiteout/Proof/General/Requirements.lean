import Whiteout.Proof.General.Reductions
/-! # The requirements of the machine hold on every view that can occur -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
namespace Whiteout.General
open AdaptiveHints.Proof
variable {τ : Ty} {P : Par τ} {𝒜 : Adv τ} {L : Led P} {w : Wid τ}
namespace Requirements

lemma Γ_inv (H : Hyp P L w) {ct : τ.Ct} (h : P.okCt ct) : (L.Γ ct)⁻¹ = L.wgt ct • L.W0 := by
  refine inv_eq_right_inv ?_
  rw [Led.Γ, Led.W0, ← diagonal_smul, diagonal_mul_diagonal, ← diagonal_one]
  congr 1 with i
  have := H.sound.s0_pos i; have := (H.wgt_pos h).2
  simp only [Pi.smul_apply, smul_eq_mul, if_pos h]
  field_simp

lemma dl_eq (H : Hyp P L w) {ct : τ.Ct} (h : P.okCt ct) (c : Option τ.Ch) :
    Dl ((P.CzO c).map (Int.cast : ℤ → ℝ)) (L.Γ ct) = L.wgt ct • L.gram c := by
  rw [Dl, Γ_inv H h, Led.gram, Matrix.mul_smul, Matrix.smul_mul]

lemma wgt_nonneg (S : L.Sound) (ct : τ.Ct) : 0 ≤ L.wgt ct :=
  div_nonneg (S.dil_pos _).le (Nat.cast_nonneg _)

lemma psd_Tm (S : L.Sound) (y : Y4 τ) {b : ℝ} (h : ∀ j, L.TmS y j ≤ b) :
    (b • L.W0 - L.Tm y).PosSemidef := by
  refine S.diag (fun ct => if y.cnt ct then L.wgt ct else 0) (fun ct => (y.rcd ct).1) b
    (fun ct => ?_) (fun j => le_trans (le_of_eq ?_) (h j))
  · split_ifs
    · exact wgt_nonneg S ct
    · exact le_rfl
  · unfold Led.TmS
    refine Finset.sum_congr rfl fun ct _ => ?_
    split_ifs <;> simp

lemma psd_add (S : L.Sound) (y : Y4 τ) {ct : τ.Ct} (hn : ¬ y.cnt ct) (c : Option τ.Ch) {b : ℝ}
    (h : ∀ j, L.TmS y j + L.wgt ct * L.specO c j ≤ b) :
    (b • L.W0 - (L.Tm y + L.wgt ct • L.gram c)).PosSemidef := by
  have key := S.diag (fun k => if k = ct then L.wgt ct else if y.cnt k then L.wgt k else 0)
    (fun k => if k = ct then c else (y.rcd k).1) b (fun k => ?_) (fun j => le_trans (le_of_eq ?_) (h j))
  · convert key using 2
    unfold Led.Tm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ct), ← Finset.add_sum_erase _ _ (Finset.mem_univ ct)]
    simp only [if_neg hn, if_true, zero_smul, zero_add]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [if_neg (Finset.ne_of_mem_erase hk)]
  · split_ifs
    · exact wgt_nonneg S ct
    · exact wgt_nonneg S k
    · exact le_rfl
  · unfold Led.TmS
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ct), ← Finset.add_sum_erase _ _ (Finset.mem_univ ct)]
    simp only [if_neg hn, if_true, zero_add]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [if_neg (Finset.ne_of_mem_erase hk)]
    split_ifs <;> simp

lemma psd_one (S : L.Sound) (ct : τ.Ct) (c : Option τ.Ch) {b : ℝ}
    (h : ∀ j, L.wgt ct * L.specO c j ≤ b) : (b • L.W0 - L.wgt ct • L.gram c).PosSemidef := by
  have key := S.diag (fun k => if k = ct then L.wgt ct else 0) (fun _ => c) b (fun k => ?_)
    (fun j => le_trans (le_of_eq ?_) (h j))
  · convert key using 2
    simp [ite_smul]
  · split_ifs
    · exact wgt_nonneg S ct
    · exact le_rfl
  · simp [ite_mul]

lemma ledger_eq (H : Hyp P L w) (x : X4 τ) :
    (layout H).ledger L.W0 L.B0 9 L.β x = L.Tm x.1 := by
  simp [Layout.ledger, layout, Led.B]

lemma smooth [Nonempty τ.Salt] (H : Hyp P L w) (r : Rec τ) (hk : P.okCt r.2.2) (hs : P.isSel r.2.2) :
    (items H).IsSmooth w.sL (9 / (9 + 1)) r := by
  obtain ⟨l, hl⟩ := H.smooth _ hk hs
  refine ⟨l, ?_⟩
  change ((diagonal fun j => w.sR P r.2.2 j ^ 2) - (1 - (9 / (9 + 1) : ℝ)) • L.Γ r.2.2 -
    diagonal fun j => w.sL l j ^ 2).PosSemidef
  rw [Led.Γ, ← diagonal_smul, diagonal_sub, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  have := hl i
  simp only [Pi.smul_apply, smul_eq_mul, Wid.sR, if_pos hk]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  norm_num
  linarith

lemma ae_of_support {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (p : PMF X) {Q : X → Prop} (h : ∀ x ∈ p.support, Q x) : ∀ᵐ x ∂p.toMeasure, Q x := by
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet,
    Set.disjoint_left]
  exact fun x hx hq => hq (h x hx)

lemma hcm_pub (b : Base τ) (i : τ.Pa) (wh : τ.Wh) {b' : Base τ} (h : b' ∈ (b.hcm i wh).support) :
    b'.view.1 = b.view.1 := by
  unfold Base.hcm at h
  split at h
  · rw [PMF.support_pure, Set.mem_singleton_iff] at h; subst h; rfl
  · rw [PMF.support_map] at h
    obtain ⟨cm, -, rfl⟩ := h
    dsimp only; split_ifs <;> rfl

lemma s1_pub (b : Base τ) (i : τ.Pa) (kc : τ.Kc) {b' : Base τ} (h : b' ∈ (b.s1 P i kc).support) :
    b'.view.1 = b.view.1 := by
  unfold Base.s1 at h
  split_ifs at h
  · rw [PMF.support_pure, Set.mem_singleton_iff] at h; subst h; rfl
  · rw [PMF.support_map] at h
    obtain ⟨cm, -, rfl⟩ := h
    dsimp only; split_ifs <;> rfl

lemma ex_pub (b : Base τ) (i : τ.Pa) (ct : τ.Ct) : (b.ex P i ct).view.1 = b.view.1 := by
  unfold Base.ex; split <;> rfl

def Frame (y y' : Y4 τ) : Prop :=
  y'.cnt = y.cnt ∧ y'.rcd = y.rcd ∧ y'.live = y.live ∧ y'.b.view.1 = y.b.view.1

lemma plain_frame (y : Y4 τ) (g : τ.Pt → τ.CT) {y' : Y4 τ} (h : y' ∈ (y.plain P 𝒜 g).support) :
    Frame y y' := by
  unfold Y4.plain at h
  dsimp only at h
  split at h
  · rw [PMF.support_map] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, hcm_pub _ _ _ hb⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [PMF.support_map] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, s1_pub _ _ _ hb⟩
  · split_ifs at h
    · rw [PMF.support_map] at h
      obtain ⟨r, -, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · split at h
    · rw [PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
    · split at h
      · split at h
        · rw [PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [PMF.support_map] at h
          obtain ⟨v, -, rfl⟩ := h
          exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at h; subst h
    exact ⟨rfl, rfl, rfl, ex_pub _ _ _⟩

lemma plainX_frame (x : X4 τ) {x' : X4 τ} (h : x' ∈ (plainX P 𝒜 x).support) : Frame x.1 x'.1 := by
  unfold plainX at h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨t, -, h⟩ := h
  rw [PMF.support_map] at h
  obtain ⟨y, hy, rfl⟩ := h
  exact plain_frame _ _ hy

lemma op_one {y : Y4 τ} (h : y.op P 𝒜 = 1) : ∃ i ct, y.addr 𝒜 = some (i, ct) ∧ P.okCt ct := by
  unfold Y4.op at h; unfold Y4.addr
  split at h
  · rename_i i ct e
    split_ifs at h with hc
    · exact ⟨i, ct, by simp only [e], hc.1.2.2.2.1⟩
    · simp at h
  · split_ifs at h <;> simp at h
  · split_ifs at h <;> simp at h
  · simp at h

lemma op_two {y : Y4 τ} (h : y.op P 𝒜 = 2) : ∃ i ct whs r c, 𝒜.next y.b.view = .s3 i ct whs ∧
    y.b.opn i ct = some r ∧ (y.rcd ct).1 = some c ∧ y.live ct := by
  unfold Y4.op at h
  split at h
  · split_ifs at h <;> simp at h
  · rename_i i ct whs e
    split_ifs at h with hc
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hc.1
      obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hc.2.2.2.1
      exact ⟨i, ct, whs, r, c, e, hr, hc', hc.2.2.1⟩
    · simp at h
  · split_ifs at h <;> simp at h
  · simp at h

lemma op_three {y : Y4 τ} (h : y.op P 𝒜 = 3) :
    ∃ i ct, 𝒜.next y.b.view = .ex i ct ∧ y.live ct ∧ P.isSel ct := by
  unfold Y4.op at h
  split at h
  · split_ifs at h <;> simp at h
  · split_ifs at h <;> simp at h
  · rename_i i ct e
    split_ifs at h with hc
    · exact ⟨i, ct, e, hc.2⟩
    · simp at h
  · simp at h

lemma Tm_split (y : Y4 τ) (ct : τ.Ct) :
    L.Tm y = (if y.cnt ct then L.wgt ct else 0) • L.gram (y.rcd ct).1 +
    ∑ j ∈ Finset.univ.erase ct, (if y.cnt j then L.wgt j else 0) • L.gram (y.rcd j).1 := by
  unfold Led.Tm
  rw [Finset.add_sum_erase _ (fun j => (if y.cnt j then L.wgt j else 0) • L.gram (y.rcd j).1)
    (Finset.mem_univ ct)]

lemma Tm_rest {y y' : Y4 τ} (ct : τ.Ct) (h1 : ∀ j, j ≠ ct → y'.cnt j = y.cnt j)
    (h2 : ∀ j, j ≠ ct → y'.rcd j = y.rcd j) :
    (∑ j ∈ Finset.univ.erase ct, (if y'.cnt j then L.wgt j else 0) • L.gram (y'.rcd j).1) =
      ∑ j ∈ Finset.univ.erase ct, (if y.cnt j then L.wgt j else 0) • L.gram (y.rcd j).1 :=
  Finset.sum_congr rfl fun j hj => by
    have := Finset.ne_of_mem_erase hj
    rw [h1 j this, h2 j this]

lemma Tm_frame {y y' : Y4 τ} (h1 : y'.cnt = y.cnt) (h2 : y'.rcd = y.rcd) : L.Tm y' = L.Tm y := by
  unfold Led.Tm; rw [h1, h2]

lemma pbar_ne [Nonempty τ.Salt] (H : Hyp P L w) (x : X4 τ) {i : τ.Pa} {ct : τ.Ct}
    (ha : x.1.addr 𝒜 = some (i, ct)) (hs : P.isSel ct) :
    ((call 𝒜 L).sel (layout H)).pbar x ≠ 0 := by
  unfold Sel.pbar Sel.total
  refine mul_ne_zero (by simp) ?_
  rw [lintegral_fintype]
  let cts : Fin τ.K2 → τ.CT := fun _ => Classical.arbitrary _
  let a : Aux τ := (x.1.pick P i ct cts 0, cts)
  intro h0
  have h1 := (Finset.sum_eq_zero_iff.1 h0) a (Finset.mem_univ _)
  refine mul_ne_zero ?_ ?_ h1
  · intro h2
    have h3 := (Finset.sum_eq_zero_iff.1 h2) 0 (Finset.mem_univ _)
    simp [Call.sel, call, ha, a] at h3
  · change (auxLaw P 𝒜 x.1).toMeasure {a} ≠ 0
    have hsl : x.1.slot P 𝒜 = ct := by simp [Y4.slot, ha]
    rw [auxLaw, hsl, if_pos hs, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact (PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype a)

end Requirements
open Whiteout.General.Requirements

theorem stepReq [Nonempty τ.Salt] (H : Hyp P L w) (h : LedgerInv P 𝒜 L) : StepReq 𝒜 H := by
  intro s n p hp
  obtain ⟨hlc, hB', hcn, hop⟩ := h H.sound s n p hp
  have S := H.sound
  have hB := psd_Tm S _ hB'
  have hdl : ∀ r : Rec τ, P.okCt r.2.2 →
      Dl ((layout H).item.C r) ((layout H).item.Γ r) = L.wgt r.2.2 • L.gram r.1 :=
    fun r hr => dl_eq H hr r.1
  unfold Call.PlainReq
  simp only [ledger_eq]
  refine ⟨fun e => ⟨?_, fun u => ?_⟩, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · simpa [call, Dl] using hB
  · change ∀ᵐ x' ∂(plainX P 𝒜 p.1).toMeasure, _
    refine ae_of_support _ fun x' hx' => ?_
    obtain ⟨f1, f2, f3, f4⟩ := plainX_frame _ hx'
    refine ⟨by simp [call, Dl, Tm_frame f1 f2], fun j => ⟨?_, ?_⟩⟩
    · change x'.1.live j ↔ p.1.1.live j
      rw [f3]
    · simp only [layout, f2, f4]
  · obtain ⟨i, ct, ha, hk⟩ := op_one (y := p.1.1) e
    obtain ⟨hnc, hB1, hB2⟩ := hop e i ct ha
    have hsl : p.1.1.slot P 𝒜 = ct := by simp [Y4.slot, ha]
    have hslot : (call 𝒜 L).slot p.1 = ct := hsl
    have hrec : ∀ a : Aux τ, (call 𝒜 L).mkRec (p.1, a) =
        (p.1.1.chal P L.fit ct a.1 a.2, p.1.1.b.view.1.1, ct) := fun a => by
      simp only [call, hsl]
    have hdl' : ∀ a : Aux τ, Dl ((layout H).item.C ((call 𝒜 L).mkRec (p.1, a)))
        ((layout H).item.Γ ((call 𝒜 L).mkRec (p.1, a))) =
        L.wgt ct • L.gram (p.1.1.chal P L.fit ct a.1 a.2) := fun a => by
      rw [hrec, hdl _ hk]
    have hw := wgt_nonneg S ct
    refine ⟨?_, fun a om => ?_⟩
    · by_cases hs : P.isSel ct
      · refine Or.inl ⟨L.wgt ct * L.Bc, mul_nonneg hw S.Bc_pos.le,
          mul_le_mul_of_nonneg_right (S.wS_ge ct hk hs) S.Bc_pos.le, ?_, pbar_ne H _ ha hs,
          fun a hacc => ⟨?_, ?_⟩⟩
        · have := psd_Tm S p.1.1 (b := L.B0 - L.wgt ct * L.Bc) fun j => by linarith [hB1 hs j]
          convert this using 1
          rw [sub_smul]; abel
        · obtain ⟨om, hom⟩ := hacc
          have hpick : p.1.1.pick P i ct a.2 om = a.1 := by
            by_contra hne
            simp [call, ha, hne, hs] at hom
          rw [hdl']
          refine psd_one S ct _ fun j => mul_le_mul_of_nonneg_left ?_ hw
          cases hJ : a.1 with
          | none => simpa [Y4.chal, Led.specO] using S.Bc_pos.le
          | some k =>
            simpa [Y4.chal, Led.specO, hs] using
              S.filter ct _ _ (fun j => P.SIB (a.2 j)) k hs (hpick.trans hJ) j
        · rw [hrec]; exact smooth H _ hk hs
      · refine Or.inr fun a => ⟨fun om => by simp [call, ha, hs], ?_⟩
        rw [hdl']
        refine psd_add S _ hnc _ fun j => ?_
        cases hJ : a.1 with
        | none => simpa [Y4.chal, Led.specO] using hB' j
        | some k =>
          by_cases hf : L.fit p.1.1 ct (P.SIB (a.2 k))
          · simpa [Y4.chal, Led.specO, hs, hf] using hB2 hs _ hf j
          · simpa [Y4.chal, Led.specO, hs, hf] using hB' j
    · rw [hslot, hdl', hrec]
      simp only [call, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure, ha]
      refine ⟨by simp [layout, Y4.afterOpen], by simp [layout, Y4.afterOpen, Base.bind2, Base.say, say],
        ?_, fun j hj => ⟨by simp [layout, Y4.afterOpen, Function.update_of_ne hj], ?_⟩⟩
      · rw [Tm_split _ ct, Tm_split p.1.1 ct, if_neg hnc, zero_smul, zero_add, add_comm,
          Tm_rest (y := p.1.1) ct (fun j hj => by simp [Y4.afterOpen, Function.update_of_ne hj])
            (fun j hj => by simp [Y4.afterOpen, Function.update_of_ne hj])]
        simp [Y4.afterOpen]
      · simp [layout, Y4.afterOpen, Function.update_of_ne hj, Base.bind2, Base.say, say]
  · obtain ⟨i, ct, whs, r, c, hq, hr, hc, hl⟩ := op_two (y := p.1.1) e
    have hslot : (call 𝒜 L).slot p.1 = ct := by simp [call, Y4.slot, Y4.addr, hq]
    rw [hslot]
    refine ⟨hl, fun z => ?_⟩
    simp only [call, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure]
    refine ⟨by simp [layout, Y4.afterReveal, hq, hr, hc], ?_, fun j hj => ⟨?_, ?_⟩⟩
    · exact Tm_frame (by simp [Y4.afterReveal, hq, hr, hc]) (by simp [Y4.afterReveal, hq, hr, hc])
    · simp [layout, Y4.afterReveal, hq, hr, hc, Function.update_of_ne hj]
    · simp [layout, Y4.afterReveal, hq, hr, hc, Base.close, Base.say, say]
  · obtain ⟨i, ct, hq, hl, hs⟩ := op_three (y := p.1.1) e
    have hslot : (call 𝒜 L).slot p.1 = ct := by simp [call, Y4.slot, Y4.addr, hq]
    have hrc : ((call 𝒜 L).rc (layout H) p.1).1 = ((p.1.1.rcd ct).1, p.1.1.b.view.1.1, ct) := by
      unfold Call.rc; rw [hslot]; rfl
    obtain ⟨hk', hf⟩ := hcn ct (hlc ct hl)
    have hk : P.okCt ct := hk'
    rw [hslot, hrc, hdl (_, _, ct) hk]
    refine ⟨hl, hB, psd_one S ct _ fun j => ?_, smooth H _ hk hs, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (hf hs j) (wgt_nonneg S ct)).trans
        (mul_le_mul_of_nonneg_right (S.wS_ge ct hk hs) S.Bc_pos.le)
    simp only [call, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure]
    refine ⟨by simp [layout, Y4.afterWithdraw, hq], ?_, fun j hj => ⟨?_, ?_⟩⟩
    · rw [Tm_split _ ct, Tm_split p.1.1 ct, if_pos (hlc ct hl),
        Tm_rest (y := p.1.1) ct (fun j hj => by simp [Y4.afterWithdraw, hq, Function.update_of_ne hj])
          (fun j hj => by simp [Y4.afterWithdraw, hq])]
      simp [Y4.afterWithdraw, hq]
    · simp [layout, Y4.afterWithdraw, hq, Function.update_of_ne hj]
    · simp [layout, Y4.afterWithdraw, hq, ex_pub]

end Whiteout.General
