import Aggregate.Inner.Proof.Verifier.Pairs
import Aggregate.Inner.Proof.Verifier.Step
import Aggregate.Inner.Statement.VerifierBase
open Aggregate.Iop.Fields

open Finset Aggregate.Circuit Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open scoped Classical

namespace Aggregate.Iop.Inner

open Aggregate.Iop.Fields (K E4)

namespace Top

theorem card_E4 : Fintype.card E4 = 2 ^ 256 := by
  rw [← Nat.card_eq_fintype_card, Fields.card_E4]

def frontOf (P : Pins) : FrontPins :=
  ⟨P.n, P.t, P.capLog, P.gW, P.gR, P.gSlot, P.gPhi, P.gReg, P.gRound⟩

instance decFrontOk (p : FrontPins) : Decidable p.Ok := by unfold FrontPins.Ok; infer_instance
instance decFrontLines (p : FrontPins) (κ : ℚ) : Decidable (p.Lines κ) := by
  unfold FrontPins.Lines; infer_instance

def Numbers (P : Pins) : Prop :=
  (frontOf P).Ok ∧ (frontOf P).Lines (1 / 2 ^ 218) ∧ P.lr0 ≤ 13 ∧ P.g₀.kappa = 13 - P.lr0 ∧
    P.g₀.logMsg = P.n + P.lr0 ∧ 6 ≤ P.n ∧ P.n + 1 ≤ P.g₁.logMsg ∧ P.g₁.logMsg ≤ P.n + 5 ∧
    4 + (P.n + 5 - P.g₁.logMsg) ≤ P.g₁.kappa - 1 ∧ P.n + 7 ≤ 127 ∧
    P.g₀.logMsg + P.g₀.rate ≤ 32 ∧ P.g₁.logMsg + P.g₁.rate ≤ 32 ∧
    2 ^ (P.g₀.logMsg + P.g₀.rate) * (2 ^ P.g₀.logMsg - 1) < P.g₀.agree ^ 2 ∧
    2 ^ (P.g₁.logMsg + P.g₁.rate) * (2 ^ P.g₁.logMsg - 1) < P.g₁.agree ^ 2 ∧
    P.g₀.agree ≤ 2 ^ (P.g₀.logMsg + P.g₀.rate) ∧
    (∀ b ∈ [P.gW, P.gR, P.gSlot, P.gPhi, P.gReg, P.gRound], (1 / 2 ^ 24 : ℚ) < pass b) ∧
    (1 / 2 ^ 24 : ℚ) < pass P.gR0 * (1 - 10 / ((2 ^ 256 : ℕ) : ℚ)) ∧
    ∀ l ≤ P.levels.length, (1 / 2 ^ 24 : ℚ) < 1 / 2 ^ P.pow.getD l 0

instance decNumbers (P : Pins) : Decidable (Numbers P) := by unfold Numbers; infer_instance

theorem numbers_all : [pins8, pins10, pins12].all (fun P => decide (Numbers P)) = true := by
  decide +kernel

variable {S : Statement}

theorem numbers (h : S.Fits) : Numbers S.pins :=
  of_decide_eq_true (List.all_eq_true.1 numbers_all _ h.1)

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

theorem layout (h : S.Fits) : S.parts.Layout := by
  obtain ⟨-, -, n1, n2, n3, -, -, -, n4, -⟩ := numbers h
  exact ⟨n1, n2, n3, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, by change 1 ≤ S.pins.g₁.kappa; omega,
    ids₂_sub h, ids₃_sub h⟩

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
  · rw [card_E4]; exact l0
  · rw [card_E4]; exact l1

theorem count_iff (h : S.Fits) : S.Counted ↔ S.M.Count := by
  obtain ⟨-, -, -, hn, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := h
  unfold Statement.Counted Count Rm.Count
  rw [hn, hb]

theorem fits (h : S.Fits) : S.M.Fits S.parts (XLink.xlink S.pins.n S.pins.g₁) :=
  ⟨h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1.symm,
    ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩, rfl, rfl,
    count_iff h⟩

theorem fills : S.bool8.Fills S.parts := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sizes (h : S.Fits) : XLink.Sizes S.pins.n S.pins.g₁ := by
  obtain ⟨-, -, -, -, -, n1, n2, n3, n4, -⟩ := numbers h
  exact ⟨n1, n2, n3, n4⟩

theorem bm_sub (h : S.Fits) : S.l.bm ⊆ range (2 ^ S.pins.n) := by
  obtain ⟨-, hM, -, hn, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := h
  rw [← hn, ← hb]; exact hM.stmt.2

theorem words_eq (h : S.Fits) {a : Tab K} (ha : On S.pins.g₀ S.ids₁ a) :
    words Fields.β S.pins.n S.pins.lr0 a = S.slotsOf a := by
  obtain ⟨hl, hk, -, hi, -⟩ := layout h
  funext i j
  unfold words Statement.slotsOf slots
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

theorem stepOk (h : S.Fits) (hT : S.Counted → S.M.Means S.l S.pins.t) : S.parts.StepOk := by
  intro hC t a b hr
  obtain ⟨-, -, -, -, -, n1, n2, n3, -⟩ := numbers h
  have hc := (count_iff h).1 hC
  obtain ⟨-, hM, hβ, hn, hl, hh, -, -, -, -, -, -, -, -, hb, -⟩ := h
  have := step_checks K S.M S.l S.pins.t t a b hM (by omega) (by omega) (by omega) hb hc (hT hC) hr
  rw [hβ, hn, hl] at this
  exact this

end Top

open Aggregate.Iop.Inner.Top Top in
theorem base_of (hO : Open.OpenStmt) (hX : XLink.XLinkStmt) (hM : MachineStmt) (hA : FrontAStmt)
    (hB : FrontBStmt) (hL : LinkOneStmt) (hBo : BoolStmt) (hT : SlotTieStmt)
    (hK : ∀ S : Statement, S.bool8.Ok Fields.β) : BaseStmt := by
  intro S f₁ h hP hG
  have hN := numbers h
  have hx : S.parts.XLinkOk (1 / 2 ^ 218) (XLink.xlink S.pins.n S.pins.g₁) :=
    hX K E4 S.parts _ (sizes h) (by rw [Inner.Top.card_E4]; norm_num)
  have hm := hM K E4 S.parts S.M _ S.pins.width _ h.2.1 (fits h) (by
    obtain ⟨hp, -, -, hn, -, -, -, h1, h2, h3, h4, h5, -⟩ := h
    rw [Inner.Top.card_E4]; exact machine_ok hp S.M hn h1 h2 h3 h4 h5) hx
  refine pairs K E4 S.parts _ _ _ _ f₁ (layout h) (Top.lists h) ⟨?_, ?_, stepOk h fun hc => (hP hc).1,
    hm.1, hm.2, ?_, ?_, ?_, ?_⟩ fun a ha hg => hG a ha (hg ha.1)
  · exact fun hc a hr => hA K Fields.β S.front S.l _ _ _ a hN.1 hN.2.1 (bm_sub h) hc hr
  · exact fun _ t a c _ hr => hB K Fields.β S.front S.l _ _ _ _ t a c hN.1 hN.2.1 hr
  · exact fun a hr => hL K E4 Fields.β S.l _ _ _ a (le_trans (by norm_num) hN.2.2.2.2.2.1)
      (by rw [Inner.Top.card_E4]; norm_num) hr
  · refine hBo K E4 S.parts S.bool8 _ (layout h) (hK S) fills (by rw [Inner.Top.card_E4]; exact le_rfl) ?_
    rw [Inner.Top.card_E4]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hN.2.2.2.2.2.2.2.2.2.1) (by positivity)
  · exact fun f₀ f c cs hh => hO K E4 Fields.β cm _ _ cantor_ok (by
      rw [Inner.Top.card_E4]; exact open_ok h.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Inner.Top.union_sub h)) f₀ f c cs hh
  · intro hc a hr ht hci ha
    have := hT.2 K E4 Fields.β S.bool8 S.l _ _ a rfl hc.1 hc.2 (hP hc).2 hci
    rw [words_eq h ha] at this
    exact ⟨⟨this, hr.1⟩, hr.2, ht⟩

namespace Top

def Always {T : Type} (Q : T → Prop) (p : Prot T) : Prop := Doomed 0 (fun x => ¬ Q x) p

theorem always_bind {T U : Type} {Q : T → Prop} {R : U → Prop} {p : Prot T} {q : T → Prot U}
    (hp : Always Q p) (hq : ∀ x, Q x → Always R (q x)) : Always R (p.bind q) :=
  Doomed.bind (fun x hx => hq x (not_not.1 hx)) hp

theorem always_any {T U : Type} {R : U → Prop} (p : Prot T) {q : T → Prot U}
    (hq : ∀ x, Always R (q x)) : Always R (p.bind q) := all_bind p hq

theorem always_send {T M : Type} {R : T → Prop} {k : M → Prot T} (h : ∀ m, Always R (k m)) :
    Always R (send M k) := h

theorem always_draw {T C : Type} [Fintype C] [Nonempty C] {R : T → Prop} {k : C → Prot T}
    (h : ∀ c, Always R (k c)) : Always R (draw C k) := all_draw h

theorem always_check {T : Type} {R : T → Prop} {b : Prop} {_ : Decidable b} {k : Prot T}
    (h : Always R k) : Always R (check b k) := doomed_check.2 fun _ => h

theorem always_ret {T : Type} {R : T → Prop} {x : T} (h : R x) : Always R (ret x) :=
  doomed_ret.2 (not_not.2 h)

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]

theorem ty_link (n : ℕ) (g : Group) (xi : ℕ → E) (ll nl : E) :
    Always (fun o => o.omega.ty = 4) (XLink.xlink n g xi ll nl) :=
  always_draw fun _ => always_any _ fun _ => always_send fun _ => always_check <|
    always_draw fun _ => always_any _ fun _ => always_send fun _ => always_check <|
      always_any _ fun _ => always_ret rfl

omit [Algebra K E] in
theorem ty_r2 (M : Rm K) (x : ℕ → E) (lt : E) :
    Always (fun o : (ℕ → E) × E × Leaving E => o.2.2.ty = 1) (M.r2 x lt) :=
  always_send fun _ => always_any _ fun _ => always_any _ fun _ => always_send fun _ =>
    always_check <| always_ret rfl

omit [Algebra K E] in
theorem ty_r45 (M : Rm K) (b lo c) :
    Always (fun o : Claim E × (ℕ → E) × E × Leaving E => o.2.2.2.ty = 2) (M.r45 b lo c) :=
  always_draw fun _ => always_any _ fun _ => always_send fun _ => always_check <| always_ret rfl

def Typed (w : Fin 4 → Leaving E) : Prop :=
  (w 0).ty = 1 ∧ (w 1).ty = 2 ∧ (w 2).ty = 3 ∧ (w 3).ty = 4

omit [Field E] [Fintype E] in
theorem typed_of {a b c d : Leaving E} (ha : a.ty = 1) (hb : b.ty = 2) (hc : c.ty = 3)
    (hd : d.ty = 4) : Typed ![a, b, c, d] := ⟨ha, hb, hc, hd⟩

omit [Algebra (ZMod 2) K] in
theorem ty_closing (B : Bool8 K E) (n lr0 : ℕ) (l₀ l₁ : Link E) (p1w : ℕ → E) (z : E)
    (rt zo zt zy : ℕ → E) (f : Fin 4 → E) (cb : E) (moved : Fin 3 → E) :
    Always (fun o => o.2.ty = 0) (B.closing n lr0 l₀ l₁ p1w z rt zo zt zy f cb moved) :=
  always_draw fun _ => always_any _ fun _ => always_send fun _ => always_check <|
    always_any _ fun _ => always_send fun _ => always_check <| always_draw fun _ => always_ret rfl

omit [Algebra (ZMod 2) K] in
theorem ty_boolean (B : Bool8 K E) (n lr0 : ℕ) (l₀ l₁ : Link E) (p : ℕ → E) (v : E) :
    Always (fun o => o.2.ty = 0) (B.boolean n lr0 l₀ l₁ p v) :=
  always_draw fun _ => always_send fun _ => always_draw fun _ => always_any _ fun _ =>
    always_send fun _ => always_check <| always_any _ fun _ => always_any _ fun _ =>
    always_send fun _ => always_check <| ty_closing B _ _ _ _ _ _ _ _ _ _ _ _ _

end Top

end Aggregate.Iop.Inner
