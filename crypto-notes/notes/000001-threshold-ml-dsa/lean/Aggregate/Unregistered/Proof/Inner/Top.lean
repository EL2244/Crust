import Aggregate.Inner.Proof.Verifier.Top
import Aggregate.Unregistered.Proof.Inner.Errors
import Aggregate.Unregistered.Proof.Inner.Open
import Aggregate.Unregistered.Proof.Inner.Pairs
import Aggregate.Unregistered.Proof.Key.LinkAll
import Aggregate.Unregistered.Statement.Inner.Top
open Aggregate.Circuit.Unregistered Aggregate.Iop.Fields

open Finset Aggregate.Circuit Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (fullCirc AllHold)
open scoped Classical

namespace Aggregate.Iop.Inner.Any

open Aggregate.Iop.Fields (K E4)
open Aggregate.Iop.Inner.Top (card_E4 frontOf Always always_bind always_any always_send always_draw always_check always_ret Typed typed_of)

def SlotTieStmt : Prop :=
  ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K) (n lr0 s : ℕ) (a : Tab K),
    Circuit β n lr0 s a → ∀ j < 2 ^ n, j < s → fullCirc.check (words β n lr0 a j)

namespace Top

instance decFrontLines (p : FrontPins) (κ : ℚ) : Decidable (frontLines p κ) := by
  unfold frontLines; infer_instance

structure Numbers (P : Pins) : Prop where
  front : (frontOf P).Ok ∧ frontLines (frontOf P) (1 / 2 ^ 218)
  g0 : P.lr0 ≤ 17 ∧ P.g₀.kappa = 17 - P.lr0 ∧ P.g₀.logMsg = P.n + P.lr0
  g1 : 6 ≤ P.n ∧ P.n + 1 ≤ P.g₁.logMsg ∧ P.g₁.logMsg ≤ P.n + 9 ∧ P.n + 9 - P.g₁.logMsg ≤ P.g₁.kappa - 1 ∧
    1 ≤ P.g₁.kappa ∧ P.n ≤ 10 ∧
    (216 + 2 ^ (P.g₁.logMsg - 1 - P.n) - 1) / 2 ^ (P.g₁.logMsg - 1 - P.n) ≤ 2 ^ (P.g₁.kappa - 1)
  codes : P.g₀.logMsg + P.g₀.rate ≤ 32 ∧ P.g₁.logMsg + P.g₁.rate ≤ 32 ∧
    2 ^ (P.g₀.logMsg + P.g₀.rate) * (2 ^ P.g₀.logMsg - 1) < P.g₀.agree ^ 2 ∧
    2 ^ (P.g₁.logMsg + P.g₁.rate) * (2 ^ P.g₁.logMsg - 1) < P.g₁.agree ^ 2 ∧
    P.g₀.agree ≤ 2 ^ (P.g₀.logMsg + P.g₀.rate)
  live : (∀ b ∈ [P.gW, P.gR, P.gSlot, P.gPhi, P.gReg, P.gRound], (1 / 2 ^ 24 : ℚ) < pass b) ∧
    (1 / 2 ^ 24 : ℚ) < pass P.gR0 * (1 - 10 / ((2 ^ 256 : ℕ) : ℚ)) ∧
    ∀ l ≤ P.levels.length, (1 / 2 ^ 24 : ℚ) < 1 / 2 ^ P.pow.getD l 0

theorem numbers_of {P : Pins} (h : P ∈ [any6, any8, any10]) : Numbers P := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

variable {S : Digested}

theorem numbers (h : S.Fits) : Numbers S.pins := numbers_of h.pin

theorem ids₂_sub (h : S.Fits) : S.M.ids₂ ⊆ range (2 ^ (S.pins.g₁.kappa - 1)) := by
  obtain ⟨-, hn, -, hc, -⟩ := h.sizes
  refine range_subset_range.2 ?_
  have e : S.M.hc - S.M.n = S.pins.g₁.logMsg - 1 - S.pins.n := by omega
  rw [e]
  exact (numbers h).g1.2.2.2.2.2.2

theorem ids₃_sub (h : S.Fits) : S.M.ids₃ ⊆ Ico (2 ^ (S.pins.g₁.kappa - 1)) (2 ^ S.pins.g₁.kappa) := by
  obtain ⟨-, -, -, -, hk⟩ := h.sizes
  obtain ⟨-, -, -, -, -, -, -, -, -, k1, k2, -⟩ := h.ok.sizes
  have e : 2 ^ S.M.kappa = 2 ^ (S.M.kappa - 1) + 2 ^ (S.M.kappa - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  rw [← hk]
  exact Ico_subset_Ico le_rfl (by omega)

theorem layout (h : S.Fits) : S.parts.Layout :=
  ⟨(numbers h).g0.1, (numbers h).g0.2.1, (numbers h).g0.2.2, h.cols, (numbers h).g1.2.2.2.2.1, ids₂_sub h, ids₃_sub h⟩

theorem union_sub (h : S.Fits) : S.M.ids₂ ∪ S.M.ids₃ ⊆ range (2 ^ S.pins.g₁.kappa) :=
  fun _ hc => mem_range.2 ((mem_union.1 hc).elim (fun hc => (Parts.top₂ (layout h) hc).1)
    fun hc => (Parts.top₃ (layout h) hc).1)

theorem lists (h : S.Fits) :
    S.parts.Lists S.pins.L₀ S.pins.L₁ (Pins.otherOne (2 ^ 256)) (1 / 2 ^ 218) := by
  obtain ⟨l0, l1, l2, l3, e0, e1⟩ := of_decide_eq_true (List.all_eq_true.1 list_numbers _ h.pin)
  obtain ⟨d0, d1, a0, a1, -⟩ := (numbers h).codes
  have inj : ∀ m ≤ 32, Set.InjOn cm (Set.Iio (2 ^ m)) := fun m hm =>
    cantor_ok.1.mono (Set.Iio_subset_Iio (Nat.pow_le_pow_right two_pos hm))
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_, ?_, ?_, l2, l3⟩
  · rw [e0]; exact list_at K _ _ _ f (inj _ d0) a0
  · rw [e1]; exact list_at K _ _ _ f (inj _ d1) a1
  · rw [e1]; exact list_at K _ _ _ f (inj _ d1) a1
  · rw [Top.card_E4]; exact l0
  · rw [Top.card_E4]; exact l1

theorem wired (S : Digested) : S.M.Wired S.data :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

theorem fits (h : S.Fits) : S.M.Fits S.parts (XLink.xlink S.pins.n S.pins.g₁) :=
  ⟨h.sizes.1.symm, h.sizes.2.1.symm, h.sizes.2.2.1.symm, h.sizes.2.2.2.1.symm, h.sizes.2.2.2.2.symm, wired S, rfl, rfl⟩

theorem fills : Fills S.bool8 S.parts := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sizes (h : S.Fits) : XLink.Sizes S.pins.n S.pins.g₁ := by
  obtain ⟨n1, n2, n3, n4, -⟩ := (numbers h).g1
  exact ⟨n1, n2, n3, n4⟩

theorem words_eq (h : S.Fits) {a : Tab K} (ha : On S.pins.g₀ S.ids₁ a) :
    words Fields.β S.pins.n S.pins.lr0 a = S.slotsOf a := by
  obtain ⟨hl, hk, -, hi, -⟩ := layout h
  funext i j
  unfold words Digested.slotsOf slots
  split_ifs with hj
  · rfl
  · have hz : slot S.pins.n S.pins.lr0 a i j = 0 := ha _ _ (Or.inl fun hc => by
      have h1 : j / 2 ^ S.pins.lr0 < 2 ^ (17 - S.pins.lr0) := by
        have := mem_range.1 (hi hc)
        exact (show S.pins.g₀.kappa = 17 - S.pins.lr0 from hk) ▸ this
      have h2 := (Nat.div_lt_iff_lt_mul (by positivity)).1 h1
      rw [← pow_add, Nat.sub_add_cancel (show S.pins.lr0 ≤ 17 from hl)] at h2
      exact hj h2)
    rw [hz]
    simp [wordNat, bit]

theorem stepOk (hS : StepStmt) (h : S.Fits) (hT : S.M.Means S.pins.t) : S.parts.StepOk := by
  intro t a b hr
  obtain ⟨hβ, hn, hl, -⟩ := h.sizes
  have := hS K S.M S.pins.t t a b h.ok hT hr
  rw [hβ, hn, hl, h.count.1] at this
  exact this

theorem good_of (hT : SlotTieStmt) (h : S.Fits) {a : Tab K} (ha : On S.pins.g₀ S.ids₁ a) (hr : S.parts.Ring a)
    (ht : S.parts.Tie a) (hp : S.parts.Pub a) (hc : S.parts.Circuit a) : S.l.Good (S.slotsOf a) := by
  have hs := h.count.2.2
  refine ⟨fun j hj => ⟨?_, hr.1 j hj⟩, hr.2, ht, fun j hj => ?_⟩
  · have := hT K Fields.β _ _ _ a hc j (lt_of_lt_of_le (mem_Ico.1 hj).2 hs) (mem_Ico.1 hj).2
    rwa [words_eq h ha] at this
  · obtain ⟨h1, h2⟩ := mem_Ico.1 hj
    have hlen : j - 16 < (rowsOf S.l).length := by
      simp only [rowsOf, List.length_map]; unfold KOk.KInner.s at h2; omega
    have := link_all.1.2.2.2.2.2 _ _ _ hp (j - 16) hlen (by omega)
    rw [show 16 + (j - 16) = j by omega] at this
    have e : (rowsOf S.l)[j - 16] = rowOf (S.l.pk j) (S.l.mu j) := by
      have hl : j - 16 < S.l.list.length := by simpa [rowsOf] using hlen
      simp [rowsOf, KOk.KInner.pk, KOk.KInner.mu, List.getD_eq_getElem?_getD, hl]
    rwa [e] at this

end Top

theorem consts_words {B : Bool8 K E4} (h : Consts B Fields.β) : ∀ b, Fields.β b = B.x ^ (b : ℕ) := h.2.2.2

open Aggregate.Iop.Inner.Any.Top Top in
theorem base_of (hX : XLink.XLinkStmt) (hM : MachineStmt) (hA : FrontAStmt) (hB : FrontBStmt) (hL : LinksStmt)
    (hBo : BoolStmt) (hS : StepStmt) (hT : SlotTieStmt) (hK : ∀ S : Digested, Consts S.bool8 Fields.β) : BaseStmt := by
  intro S f₁ h hP hG
  have hN := numbers h
  have hx : S.parts.XLinkOk (1 / 2 ^ 218) (XLink.xlink S.pins.n S.pins.g₁) :=
    hX K E4 S.parts _ (sizes h) (by rw [Inner.Top.card_E4]; norm_num)
  have hm := hM K E4 S.parts S.M _ S.pins.width _ h.ok (fits h) (by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.lines
    rw [Inner.Top.card_E4]; exact machine_ok h.pin S.M h.sizes.2.1 h1 h2 h3 h4 h5) hx
  have hl := fun a => hL K E4 Fields.β xK S.l S.pins.n S.pins.lr0 a (le_trans (by norm_num) hN.g1.1)
    (consts_words (hK S))
  refine pairs K E4 S.parts _ _ _ _ f₁ (layout h) (Top.lists h) ⟨?_, ?_, stepOk hS h hP, hm.1, hm.2, ?_, ?_, ?_, ?_, ?_⟩
    fun a ha hg => hG a ha (hg ha.1)
  · exact fun a hr => hA K Fields.β S.front S.l _ _ a hN.front.1 hN.front.2 h.count.2.2 hr
  · exact fun t a c _ hr => hB K Fields.β S.front S.l _ _ _ t a c hN.front.1 hN.front.2 h.count.2.2 hr
  · exact fun a hr => ((hl a).1 hr).trans (by rw [Inner.Top.card_E4]; norm_num)
  · refine fun a hr => ((hl a).2.1 hr).trans ?_
    rw [Inner.Top.card_E4]
    have h10 : (2 : ℚ) ^ (13 + S.pins.n) ≤ 2 ^ 23 :=
      pow_le_pow_right₀ (by norm_num) (by have := hN.g1.2.2.2.2.2.1; omega)
    refine (div_le_div_of_nonneg_right h10 (by positivity)).trans (by norm_num)
  · refine hBo K E4 S.parts S.bool8 _ (layout h) (hK S) fills (by rw [Inner.Top.card_E4]; exact le_rfl) ?_
    rw [Inner.Top.card_E4]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := hN.g1.2.2.2.2.2.1
    exact_mod_cast (show S.pins.n + 11 ≤ 127 by omega)
  · exact fun f₀ f c cs hh => Open.open_sound K E4 Fields.β cm _ _ cantor_ok (by
      rw [Inner.Top.card_E4]; exact open_ok h.pin h.cols (Any.Top.union_sub h)) f₀ f c cs hh
  · exact fun a hr ht hp hc ha => good_of hT h ha hr ht hp hc

open Aggregate.Iop.Inner.Any.Top Top in
theorem base_ext_of (hT : SlotTieStmt) : BaseExtStmt := by
  intro S a f₁ h ha hf
  refine ⟨⟨ha, ?_⟩, good_of hT h ha⟩
  have e : {x : Fin (2 ^ (S.pins.g₀.logMsg + S.pins.g₀.rate)) |
      ∀ c ∈ S.ids₁, enc S.pins.g₀.logMsg (a c) (cm x) = f₁ x c} = Set.univ :=
    Set.eq_univ_of_forall fun x c hc => (hf x.1 x.2 c hc).symm
  rw [e, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact (numbers h).codes.2.2.2.2

open Aggregate.Iop.Inner.Any.Top Top in
theorem base_live_of (hX : XLink.XLinkLiveStmt) (hM : MachineLiveStmt) (hF : FrontLiveStmt) (hL : LinksStmt)
    (hBo : BoolLiveStmt) (hK : ∀ S : Digested, Consts S.bool8 Fields.β) : BaseLiveStmt := by
  intro S a f₁ h hS ha h0 hf hci hr ht hp hfill
  have hN := numbers h
  obtain ⟨n1, n2, -⟩ := hN.g1
  obtain ⟨p1, p2, p3⟩ := hN.live
  obtain ⟨hβ, hn, hlr, hh, -⟩ := h.sizes
  obtain ⟨fa, fb⟩ := hF K Fields.β S.front S.l S.pins.lr0 S.M.hc S.pins.g₁ (1 / 2 ^ 24) a
    hN.front.1 n1 (by change S.pins.n ≤ _; omega) hh.symm h.count.2.2 (by norm_num) p1
  have hl := hL K E4 Fields.β xK S.l S.pins.n S.pins.lr0 a (le_trans (by norm_num) n1) (consts_words (hK S))
  refine pairs_live K E4 S.parts _ a f₁ (layout h) (by norm_num) (by norm_num)
    ⟨fa hr.1 hr.2 hfill, fun t hm => ?_, fun t c hc₂ hk => ?_, fun u => ⟨hl.2.2.1 ht u, hl.2.2.2 hp u⟩, ?_, ?_⟩ hf
  · obtain ⟨c, h1, h2⟩ := fb t hm
    refine ⟨c, ?_, h2⟩
    change On S.pins.g₁ (range ((216 + 2 ^ (S.M.hc - S.M.n) - 1) / 2 ^ (S.M.hc - S.M.n))) c
    rw [hn]; exact h1
  · obtain ⟨b, b1, b2, b3⟩ := hS t a c hc₂ (by rw [hβ, hn, hlr, h.count.1]; exact hk)
    refine ⟨b, b1, b2, hM K E4 S.parts S.M _ _ t a b h.ok (fits h)
      (hX K E4 S.parts _ (sizes h) (by norm_num) (by rw [Inner.Top.card_E4]; norm_num)) (by norm_num) ?_ b1 b3⟩
    rw [Inner.Top.card_E4, h.lines.2.1]; exact p2
  · exact hBo K E4 S.parts S.bool8 _ a (layout h) (hK S) fills (by norm_num) (by norm_num)
      (by have := h.count.2.1; change 1 ≤ S.l.s; omega) h.count.2.2 hci
  · exact Open.open_live K E4 Fields.β cm (S.pins.toOpen S.ids₁ (S.M.ids₂ ∪ S.M.ids₃)) (1 / 2 ^ 218) _ a
      cantor_ok (by rw [Inner.Top.card_E4]; exact open_ok h.pin h.cols (Any.Top.union_sub h))
      (by norm_num) (by rw [Inner.Top.card_E4]; norm_num)
      (fun l hl => p3 l (by simpa [Pins.toOpen] using hl)) ha h0

end Aggregate.Iop.Inner.Any
