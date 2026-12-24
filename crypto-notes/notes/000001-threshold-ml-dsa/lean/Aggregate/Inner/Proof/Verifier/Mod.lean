import Aggregate.Inner.Proof.BoolHalf.All
import Aggregate.Inner.Proof.BoolHalf.Pins
import Aggregate.Inner.Proof.BoolHalf.Wit
import Aggregate.Inner.Proof.Link.All
import Aggregate.Inner.Proof.Machine.ModJoin
import Aggregate.Inner.Proof.Opening.Live
import Aggregate.Inner.Proof.Opening.Main
import Aggregate.Inner.Proof.RingCheck.All
import Aggregate.Inner.Proof.RingCheck.B
import Aggregate.Inner.Proof.Verifier.Top
open Aggregate.Iop.Fields Aggregate.Iop.Inner.BoolProof Aggregate.Iop.Mod.FrontA


open Finset Aggregate.Circuit Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt leafVal leafItem packB frontB leafCol Checks FrontBStmt itemLen StepStmt MachineStmt BaseStmt step_checks
open scoped Classical

namespace Aggregate.Iop.Mod

open Aggregate.Iop.Fields (K E4)

namespace Base

section Step
open Aggregate.Iop.Inner.Step
variable {K : Type} [Field K] [Algebra (ZMod 2) K] {c : ℕ} {M : Rm K} {a b : Tab K} {π : Fin 2}

theorem runs {t : Items K} (h : Mach.Rows c M t a b) (π : Fin 2) : M.Runs t b π := by
  refine ⟨fun ρ hρ h28 => ?_, (h π).2.1, (h π).2.2.1⟩
  have := row_field ((h π).1 ρ hρ)
  rw [link_none h28, link_none h28, add_zero, add_zero] at this
  exact this.symm

theorem ehat_eq {s : Shape} {l : InnerStmt} (hs : s.s0 = 2 ^ c) (hbm : M.bm = l.bm) (hC : Mach.Count c M)
    {t : Items K} (h : Mach.Rows c M t a b) {V : ValsA (F π)}
    (he : ∀ j < 2 ^ M.n, ∀ h < 4, M.value b π (M.we + (4 * j + h)) = V.e M.n j h) {key : ℕ}
    (hk : key < 2 ^ M.n) : M.ehatValue b π key = ehat s V M.n l key := by
  have hw := (h π).2.2.2 key hk
  unfold ehat Rm.ehatValue readF
  rw [← hbm]
  by_cases hb : key ∈ M.bm
  · have hlt : Mach.slotOf c M key < 2 ^ M.n := by
      have : #{y ∈ M.bm | y < key} < #M.bm :=
        card_lt_card (filter_ssubset.2 ⟨key, hb, lt_irrefl _⟩)
      have h1 := hC.1
      have h2 := hC.2
      unfold Mach.slotOf
      omega
    have := he _ hlt 0 (by norm_num)
    rw [if_pos hb, show l.slot s key = Mach.slotOf c M key by
      rw [InnerStmt.slot, Mach.slotOf, hbm, hs]]
    simp only [ValsA.e, mul_zero, pow_zero, mul_one, add_zero] at this
    rw [← this]
    refine sum_congr rfl fun u hu => ?_
    rw [hw (u / 2) (by have := mem_range.1 hu; omega), if_pos hb]
    rfl
  · rw [if_neg hb]
    refine sum_eq_zero fun u hu => ?_
    rw [hw (u / 2) (by have := mem_range.1 hu; omega), if_neg hb, limb_zero]
    simp

end Step

section Tie
open Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Rounds.Circ.Slot.Each Aggregate.Iop.Inner.BoolProof

theorem slot_circuit {K E : Type} [Field K] [Algebra (ZMod 2) K]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (B : Bool8 K E) {n lr0 j : ℕ} {a : Tab K}
    {m : List Octet} (hc : B.c = eachCirc) (hj : j < B.s) (hs : B.s ≤ 2 ^ n)
    (hm : ∀ k < 27, B.msg j k = sw m k) (hC : B.Circuit β n lr0 a) :
    (slotCirc m).check (Inner.words β n lr0 a j) := by
  have e1 : B.inSlot j = remap eachCirc (fun p k => if p ∈ pub then sw m (pub.idxOf p) else k) id := by
    unfold Bool8.inSlot
    rw [hc]
    congr 1
    · funext p k
      by_cases hp : p ∈ pub
      · rw [if_pos hp, if_pos hp, hm _ (by rw [← pub_length]; exact List.idxOf_lt_length_of_mem hp)]
      · rw [if_neg hp, if_neg hp, if_pos hj]
    · funext r; rw [if_pos hj]; rfl
  have e2 : remap eachCirc (fun p k => if p ∈ pub then sw m (pub.idxOf p) else k) id =
      remap eachCirc (fun p k => if p ∈ pub then k ^^^ sw m (pub.idxOf p) else k) id := by
    rw [eachCirc, remap_remap, remap_remap]
    congr 1
    funext p k
    by_cases hp : p ∈ pub <;> simp [hp]
  have := hC j (lt_of_lt_of_le hj hs)
  rwa [e1, e2, with_words] at this

end Tie

instance (P : Pins) : Decidable (((P.width + 2 ^ 23 + 2 * 2 ^ P.n + (2 ^ 6 + 22) +
    2 ^ (P.lclear + 1) + 2 ^ (P.lr + 1) : ℕ) : ℚ) / ((2 ^ 256 : ℕ) : ℚ) * pass P.gR0 ≤ 1 / 2 ^ 218) :=
  inferInstance

theorem r0_numbers : [pins8, pins10, pins12].all (fun P => decide (((P.width + 2 ^ 23 + 2 * 2 ^ P.n +
    (2 ^ 6 + 22) + 2 ^ (P.lclear + 1) + 2 ^ (P.lr + 1) : ℕ) : ℚ) / ((2 ^ 256 : ℕ) : ℚ) * pass P.gR0 ≤
      1 / 2 ^ 218)) = true := by decide +kernel

theorem pass_18 : (1 / 2 ^ 24 : ℚ) < pass 18 := by decide +kernel

variable {S : Statement}

theorem numbers (h : S.Fits) : Top.Numbers S.pins :=
  of_decide_eq_true (List.all_eq_true.1 Top.numbers_all _ h.1)

theorem ids₂_sub (h : S.Fits) : S.M.ids₂ ⊆ range (2 ^ (S.pins.g₁.kappa - 1)) := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, -⟩ := numbers h
  obtain ⟨-, -, -, hn, -, hc, -⟩ := h
  refine range_subset_range.2 ?_
  calc 14 * 2 ^ (S.M.n + 4 - S.M.hc) ≤ 2 ^ 4 * 2 ^ (S.M.n + 4 - S.M.hc) :=
        Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ (4 + (S.M.n + 4 - S.M.hc)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

theorem ids₃_sub (h : S.Fits) :
    S.M.ids₃ ⊆ Ico (2 ^ (S.pins.g₁.kappa - 1)) (2 ^ S.pins.g₁.kappa) := by
  obtain ⟨-, hM, -, -, -, -, hk, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, k1, k2, -⟩ := hM.sizes
  have e : 2 ^ S.M.kappa = 2 ^ (S.M.kappa - 1) + 2 ^ (S.M.kappa - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  rw [← hk]
  exact Ico_subset_Ico le_rfl (by omega)

theorem ids₁_sub (h : S.Fits) : S.ids₁ ⊆ range (2 ^ S.pins.g₀.kappa) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

theorem layout (h : S.Fits) : S.parts.Layout := by
  obtain ⟨-, -, n1, n2, n3, -, -, -, n4, -⟩ := numbers h
  exact ⟨n1, n2, n3, ids₁_sub h, by change 1 ≤ S.pins.g₁.kappa; omega, ids₂_sub h, ids₃_sub h⟩

theorem union_sub (h : S.Fits) : S.M.ids₂ ∪ S.M.ids₃ ⊆ range (2 ^ S.pins.g₁.kappa) :=
  fun _ hc => mem_range.2 ((mem_union.1 hc).elim (fun hc => (Parts.top₂ (layout h) hc).1)
    fun hc => (Parts.top₃ (layout h) hc).1)

theorem lists (h : S.Fits) :
    S.parts.Lists S.pins.L₀ S.pins.L₁ (Pins.otherOne (2 ^ 256)) (1 / 2 ^ 218) := by
  obtain ⟨l0, l1, l2, l3, e0, e1⟩ := of_decide_eq_true (List.all_eq_true.1 list_numbers _ h.1)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, d0, d1, a0, a1, -⟩ := numbers h
  have inj : ∀ m ≤ 32, Set.InjOn cm (Set.Iio (2 ^ m)) := fun m hm =>
    cantor_ok.1.mono (Set.Iio_subset_Iio (Nat.pow_le_pow_right two_pos hm))
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_, ?_, ?_, l2, l3⟩
  · rw [e0]; exact list_at K _ _ _ f (inj _ d0) a0
  · rw [e1]; exact list_at K _ _ _ f (inj _ d1) a1
  · rw [e1]; exact list_at K _ _ _ f (inj _ d1) a1
  · rw [Top.card_E4]; exact l0
  · rw [Top.card_E4]; exact l1

theorem bm_eq (h : S.Fits) : S.M.bm = S.l.bm := h.2.2.2.2.2.2.2.2.2.2.2.1

theorem count_iff (h : S.Fits) : S.Counted ↔ Mach.Count 6 S.M := by
  unfold Statement.Counted Count Mach.Count
  rw [h.2.2.2.1, bm_eq h]
  rfl

theorem fits (h : S.Fits) : Mach.Fits 6 S.M S.parts (XLink.xlink S.pins.n S.pins.g₁) :=
  ⟨h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1.symm,
    ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩, rfl, rfl,
    count_iff h⟩

theorem fills : S.old.bool8.Fills S.parts := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sizes (h : S.Fits) : XLink.Sizes S.pins.n S.pins.g₁ := by
  obtain ⟨-, -, -, -, -, n1, n2, n3, n4, -⟩ := numbers h
  exact ⟨n1, n2, n3, n4⟩

theorem bm_sub (h : S.Fits) : S.l.bm ⊆ range (2 ^ S.pins.n) := by
  rw [← h.2.2.2.1, ← bm_eq h]; exact h.2.1.stmt.2

theorem words_eq (h : S.Fits) {a : Tab K} (ha : On S.pins.g₀ S.ids₁ a) :
    Inner.words Fields.β S.pins.n S.pins.lr0 a = S.old.slotsOf a := by
  obtain ⟨hl, hk, -, hi, -⟩ := layout h
  funext i j
  show Inner.words Fields.β S.pins.n S.pins.lr0 a i j = slots Fields.β S.pins.n S.pins.lr0 a i j
  unfold Inner.words slots
  split_ifs with hj
  · rfl
  · have hz : slot S.pins.n S.pins.lr0 a i j = 0 := ha _ _ (Or.inl fun hc => by
      have h1 : j / 2 ^ S.pins.lr0 < 2 ^ (13 - S.pins.lr0) := by
        have := mem_range.1 (hi hc)
        exact (show S.pins.g₀.kappa = 13 - S.pins.lr0 from hk) ▸ this
      have h2 := (Nat.div_lt_iff_lt_mul (by positivity)).1 h1
      rw [← pow_add, Nat.sub_add_cancel (show S.pins.lr0 ≤ 13 from hl)] at h2
      exact hj h2)
    rw [hz]
    simp [wordNat, bit]

theorem good_of (h : S.Fits) (hc : S.Counted) (hm : S.Messages) {a : Tab K}
    (ha : On S.pins.g₀ S.ids₁ a) (hci : S.parts.Circuit a) (hr : S.parts.Ring a)
    (ht : S.parts.Tie a) : Good pinned S.l (S.old.slotsOf a) := by
  refine (front_all.1 pinned S.l _ lines.1).2 (fun i hi => ?_) hr.1 hr.2 ht
  rw [← words_eq h ha]
  refine slot_circuit Fields.β S.old.bool8 rfl ?_ hc.2 (hm i hi) hci
  have : #{j ∈ S.l.bm | j < i} < #S.l.bm := card_lt_card (filter_ssubset.2 ⟨i, hi, by simp⟩)
  have h1 := hc.1
  show S.l.slot pinned i < S.M.s
  unfold InnerStmt.slot
  omega

end Base

open Aggregate.Iop.Mod.Base Aggregate.Iop.Inner.Step in
theorem step_checks : StepStmt := by
  intro K _ _ s c M l nq t a b hs hM h6 h1 h2 hbm hC hT h π
  obtain ⟨hE, hK, c1, c2, c3, c4⟩ := hT t b π (Base.runs h π)
  have hlr : 2 ^ 11 ≤ 2 ^ M.lr := Nat.pow_le_pow_right two_pos hM.sizes.1
  exact ⟨c1 _ fun m hm u hu => ls_eq hM hE hm hu ((h π).1 _ (by omega)), c2,
    c3 fun key hk => Base.ehat_eq hs hbm hC h hE hk,
    c4 _ fun v hv u hu => lk_eq hM h6 h1 h2 hK hv hu ((h π).1 _ (by omega))⟩

theorem machine_lines : MachineLinesStmt := by
  refine ⟨rfl, fun P hP M hn hkb hg hlr hlc hck => ?_⟩
  have h := machine_ok hP M hn hkb hg hlr hlc hck
  have h0 := of_decide_eq_true (List.all_eq_true.1 Base.r0_numbers P hP)
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  rw [hn, hg, hlr, hlc]
  exact h0

open Aggregate.Iop.Mod.Base in
theorem base_sound : BaseStmt := by
  intro S f₁ h hP hG
  have hN := Mod.Base.numbers h
  have hL := lines.2.2.2.2 _ h.1
  have hx : S.parts.XLinkOk (1 / 2 ^ 218) (XLink.xlink S.pins.n S.pins.g₁) :=
    XLink.xlink_sound K E4 S.parts _ (sizes h) (by rw [Top.card_E4]; norm_num)
  have hm := machine_sound K E4 6 S.parts S.M _ S.pins.width _ h.2.1 (fits h)
    (by rw [Top.card_E4]; exact h.2.2.2.2.2.2.2.2.1) hx
  refine pairs K E4 S.parts _ _ _ _ f₁ (layout h) (lists h) ⟨?_, ?_, ?_, hm.1, hm.2, ?_, ?_, ?_, ?_⟩
    fun a ha hg => hG a ha (hg ha.1)
  · exact fun hc a hr => front_all.2.2.1 K Fields.β pinned (pinsOf S.pins 18) S.l _ _ _ a lines.1
      hL.1 hL.2.1 (bm_sub h) hc hr
  · exact fun _ t a c _ hr =>
      front_b_all.1 K Fields.β pinned (pinsOf S.pins 18) S.l _ _ _ _ t a c hL.1 hL.2.1 hr
  · intro hC t a b hr
    obtain ⟨-, -, -, -, -, n1, n2, n3, -⟩ := hN
    have hn := h.2.2.2.1
    have hh := h.2.2.2.2.2.1
    have := step_checks K pinned 6 S.M S.l S.pins.t t a b rfl h.2.1 (by omega) (by omega) (by omega)
      (bm_eq h) ((count_iff h).1 hC) (hP hC).1 hr
    rw [h.2.2.1, hn, h.2.2.2.2.1] at this
    exact this
  · exact fun a hr => front_all.2.2.2.2.1 K E4 Fields.β pinned 6 S.l _ _ _ a rfl hN.2.2.2.2.2.1
      (by rw [Top.card_E4]; norm_num) hr
  · refine bool_all.1 K E4 S.parts S.old.bool8 _ (layout h) (pinned_ok S.M.s S.msg) fills
      (by rw [Top.card_E4]; exact le_rfl) ?_
    rw [Top.card_E4]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hN.2.2.2.2.2.2.2.2.2.1) (by positivity)
  · exact fun f₀ f c cs hh => Open.open_sound K E4 Fields.β cm _ _ cantor_ok (by
      rw [Top.card_E4]; exact open_ok h.1 (ids₁_sub h) (Mod.Base.union_sub h)) f₀ f c cs hh
  · exact fun hc a hr ht hci ha => ⟨good_of h hc (hP hc).2 ha hci hr ht, ht⟩

open Aggregate.Iop.Mod.Base in
theorem base_live : BaseLiveStmt := by
  intro S a f₁ h hc hS ha h0 hf hci hr ht hfill
  obtain ⟨-, -, -, -, -, n1, n2, n3, -, -, -, -, -, -, ag, p1, p2, p3⟩ := Mod.Base.numbers h
  have hL := lines.2.2.2.2 _ h.1
  have hh := h.2.2.2.2.2.1
  have hn := h.2.2.2.1
  refine ⟨⟨ha, ?_⟩, ?_⟩
  · have e : {x : Fin (2 ^ (S.pins.g₀.logMsg + S.pins.g₀.rate)) |
        ∀ c ∈ S.ids₁, enc S.pins.g₀.logMsg (a c) (cm x) = f₁ x c} = Set.univ :=
      Set.eq_univ_of_forall fun x c hc => (hf x.1 x.2 c hc).symm
    refine le_of_le_of_eq ag ?_
    refine Eq.trans ?_ (congrArg Set.ncard e).symm
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨fa, fl⟩ := front_all.2.2.2.2.2.2 K E4 Fields.β pinned (pinsOf S.pins 18) S.l S.pins.lr0
    S.M.s 6 (1 / 2 ^ 24) a (by norm_num)
  refine pairs_live K E4 S.parts _ a f₁ (layout h) (by norm_num) (by norm_num)
    ⟨fa lines.1 hL.1 (bm_sub h) hc (fun b hb => ?_) hr.1 hr.2 hfill, fun t hm => ?_,
      fun t c hc₂ hk => ?_, fl rfl n1 (by norm_num) ht, ?_, ?_⟩ hf
  · simp only [pinsOf, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    exacts [pass_18, p1 _ (by simp), p1 _ (by simp), p1 _ (by simp)]
  · obtain ⟨c, h1, h2⟩ := front_b_all.2.2.2 K Fields.β pinned (pinsOf S.pins 18) S.l S.pins.lr0
      S.M.hc S.M.s S.pins.g₁ (1 / 2 ^ 24) t a hL.1 n1 (by change S.pins.n ≤ _; omega)
      (by change _ ≤ S.pins.n + 4; omega) hh.symm (by norm_num) (fun b hb => by
        simp only [pinsOf, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> exact p1 _ (by simp)) hm
    refine ⟨c, ?_, h2⟩
    change On S.pins.g₁ (range (14 * 2 ^ (S.M.n + 4 - S.M.hc))) c
    rw [hn]; exact h1
  · obtain ⟨b, b1, b2, b3⟩ := hS t a c hc₂ (by
      rw [h.2.2.1, hn, h.2.2.2.2.1]; exact hk)
    refine ⟨b, b1, b2, machine_live K E4 6 S.parts S.M _ _ t a b h.2.1 (fits h)
      (XLink.xlink_live K E4 S.parts _ (sizes h) (by norm_num) (by rw [Top.card_E4]; norm_num))
      (by norm_num) ?_ ((count_iff h).1 hc) b1 b3⟩
    rw [Top.card_E4, h.2.2.2.2.2.2.2.1]; exact p2
  · exact bool_all.2.1 K E4 S.parts S.old.bool8 _ a (layout h) (pinned_ok S.M.s S.msg) fills
      (by norm_num) (by norm_num) (by
        have := hc.1
        have h64 : pinned.s0 = 64 := rfl
        change 1 ≤ S.M.s
        omega) hc.2 hci
  · exact Open.open_live K E4 Fields.β cm (S.pins.toOpen S.ids₁ (S.M.ids₂ ∪ S.M.ids₃))
      (1 / 2 ^ 218) _ a cantor_ok (by
        rw [Top.card_E4]; exact open_ok h.1 (ids₁_sub h) (Mod.Base.union_sub h))
      (by norm_num) (by rw [Top.card_E4]; norm_num)
      (fun l hl => p3 l (by simpa [Pins.toOpen] using hl)) ha h0

namespace Base
open Top Aggregate.Iop.Inner.Top

attribute [local irreducible] Rm.r6 Mach.r7 in
theorem ty_machine {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]
    (c : ℕ) (M : Rm K) (n : ℕ) (g : Inner.Group) (t : Items K) :
    Always (fun m : Machine E => Typed m.wires) (Mach.machine c M (XLink.xlink n g) t) := by
  unfold Mach.machine
  refine always_draw fun _ => always_check (always_check (always_any _ fun b => ?_))
  refine always_bind (ty_link _ _ _ _ _) fun lo h4 => ?_
  refine always_bind (ty_r2 M _ _) fun x h1 => always_any _ fun c => ?_
  refine always_bind (ty_r45 M _ _ _) fun f h2 => ?_
  refine always_any _ fun _ => always_any _ fun _ => ?_
  exact doomed_ret.2 (not_not.2 (typed_of h1 h2 rfl h4))

end Base

open Top Aggregate.Iop.Inner.Top in
theorem base_types : BaseTypesStmt := by
  intro S f₁
  change Always (fun out : List (Leaving E4) => out.map Leaving.ty = [0, 1, 2, 3, 4]) _
  exact always_draw fun _ => always_send fun _ => always_any _ fun _ => always_send fun _ =>
    always_draw fun _ => always_send fun _ => always_any _ fun t => always_send fun _ =>
    always_draw fun _ => always_send fun _ => always_bind (Base.ty_machine 6 S.M _ _ t) fun m hm =>
    always_any _ fun _ => always_bind (ty_boolean S.old.bool8 _ _ _ _ _ _) fun o ho =>
    always_any _ fun _ => always_ret (by
      simp [List.ofFn_succ, ho, hm.1, hm.2.1, show (m.wires 2).ty = 3 from hm.2.2.1,
        show (m.wires 3).ty = 4 from hm.2.2.2])

theorem base_all : MachineStmt ∧ MachineLiveStmt ∧ MachineLinesStmt ∧ StepStmt ∧ BaseStmt ∧
    BaseLiveStmt ∧ BaseTypesStmt :=
  ⟨machine_sound, machine_live, machine_lines, step_checks, base_sound, base_live, base_types⟩

end Aggregate.Iop.Mod
