import Nunatak.Engine.Statement.Adder
import Nunatak.Proof.Adder.Rounds
/-! # The relations of the adder

Each relation is an equation of one bit that the sender sent, so the relations hold exactly when the bits are those of an
honest sender on the values that the two verifiers hold. -/
noncomputable section
namespace Nunatak.Engine.Adder
open Classical Common Finset Nunatak.Adder

theorem forall₂_append_iff {α β : Type} {R : α → β → Prop} {l₁ m₁ : List α} {l₂ m₂ : List β}
    (h : l₁.length = l₂.length) : List.Forall₂ R (l₁ ++ m₁) (l₂ ++ m₂) ↔ List.Forall₂ R l₁ l₂ ∧ List.Forall₂ R m₁ m₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => simp
    | cons _ _ => simp at h
  | cons a l ih => cases l₂ with
    | nil => simp at h
    | cons b l' =>
      simp only [List.cons_append, List.forall₂_cons, List.length_cons, Nat.add_right_cancel_iff] at h ⊢
      rw [ih h, and_assoc]

theorem forall₂_range_iff {α β : Type} {R : α → β → Prop} (k : ℕ) (f : ℕ → α) (g : ℕ → β) :
    List.Forall₂ R ((List.range k).map f) ((List.range k).map g) ↔ ∀ j < k, R (f j) (g j) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  simp

theorem forall₂_map_iff {α β γ δ : Type} {R : α → β → Prop} (f : γ → α) (g : δ → β) (l : List γ) (l' : List δ) :
    List.Forall₂ R (l.map f) (l'.map g) ↔ List.Forall₂ (fun a b => R (f a) (g b)) l l' := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]

theorem bit3_iff (a b c : Bit) : a + b + c = 0 ↔ c = a + b := by revert a b c; decide

theorem holds_iff (P₁ P₂ : List Bit × Bit) :
    Holds P₁ P₂ ↔ P₁.1.length = P₂.1.length ∧ P₂.2 = (List.zipWith (· * ·) P₁.1 P₂.1).sum + P₁.2 := by
  rw [Holds, bit3_iff]

theorem holds_carry {n : ℕ} (L₁ L₂ : Local n) (i : ℕ) : Holds (carryRel₁ L₁ i) (carryRel₂ L₂ i) ↔
    carryAt L₁.half (i + 1) + carryAt L₂.half (i + 1) =
      maj (L₁.own i) (L₂.own i) (carryAt L₁.half i + carryAt L₂.half i) := by
  simp only [Holds, carryRel₁, carryRel₂, List.length_cons, List.length_nil, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.sum_cons, List.sum_nil, true_and, maj]
  generalize carryAt L₁.half (i + 1) = a; generalize carryAt L₂.half (i + 1) = b
  generalize L₁.own i = c; generalize L₂.own i = d; generalize carryAt L₁.half i = e; generalize carryAt L₂.half i = f
  revert a b c d e f; decide

theorem holds_prod (y₁ z₁ x₁ y₂ z₂ x₂ : Bit) : Holds (prodRel₁ (y₁, z₁, x₁)) (prodRel₂ (y₂, z₂, x₂)) ↔
    x₁ + x₂ = (y₁ + y₂) * (z₁ + z₂) := by
  simp only [Holds, prodRel₁, prodRel₂, List.length_cons, List.length_nil, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.sum_cons, List.sum_nil, true_and]
  revert y₁ z₁ x₁ y₂ z₂ x₂; decide

/-! ## The shape -/

theorem length_firstTriples {n : ℕ} (L : Local n) {w : ℕ} (hw : w = 2 ∨ w = 3) :
    (firstTriples L w).length = firstCount w := by
  rcases hw with rfl | rfl <;> rfl

theorem length_firstHalves {n : ℕ} (L : Local n) {w : ℕ} (hw : w = 2 ∨ w = 3) :
    (firstHalves L w).length = 2 ^ w - 1 := by
  rcases hw with rfl | rfl <;> rfl

theorem length_firstCoeffs (r : ℕ → Bit) {w : ℕ} (hw : w = 2 ∨ w = 3) : (firstCoeffs r w).length = 2 ^ w - 1 := by
  rcases hw with rfl | rfl <;> rfl

theorem shapes : Shapes := by
  intro S L ε r e t hS
  have hw := hS.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [dealerRel₁, List.map_append, List.map_map, Function.comp_def, carryRel₁, prodRel₁,
      List.length_cons, List.length_nil, List.map_const', List.length_range, List.length_append, stepTriples,
      List.length_map, length_firstTriples L hw, List.replicate_add]
    simp [List.append_assoc, Nat.add_assoc]
  · simp only [dealerRel₂, List.map_append, List.map_map, Function.comp_def, carryRel₂, prodRel₂,
      List.length_cons, List.length_nil, List.map_const', List.length_range, List.length_append, stepTriples,
      List.length_map, length_firstTriples L hw, List.replicate_add]
    simp [List.append_assoc, Nat.add_assoc]
  · simp only [signerRel₁, List.map_cons, List.map_append, List.map_map, Function.comp_def, List.length_cons,
      List.length_nil, List.map_const', List.length_range, length_firstHalves L hw, List.cons_append]
  · simp only [signerRel₂, List.map_cons, List.map_append, List.map_map, Function.comp_def, List.length_cons,
      List.length_nil, List.map_const', List.length_range, length_firstCoeffs r hw, List.cons_append]

/-! ## The dealer's relations -/

theorem add_eq_iff_eq_add' (a b c : Bit) : a + b = c ↔ b = c + a := by revert a b c; decide

section Dealer
variable (S : Shape)

theorem dealerRel_split (L₁ L₂ : Local S.n) : List.Forall₂ Holds (dealerRel₁ S L₁) (dealerRel₂ S L₂) ↔
    (∀ j < S.n - 1, Holds (carryRel₁ L₁ j) (carryRel₂ L₂ j)) ∧
    List.Forall₂ (fun a b => Holds (prodRel₁ a) (prodRel₂ b)) (firstTriples L₁ S.w) (firstTriples L₂ S.w) ∧
    ∀ j < S.b - S.w, Holds (prodRel₁ (maskAt L₁.half (S.w + j), L₁.a (S.w + j), prodAt L₁.half (S.w + j)))
      (prodRel₂ (maskAt L₂.half (S.w + j), L₂.a (S.w + j), prodAt L₂.half (S.w + j))) := by
  unfold dealerRel₁ dealerRel₂
  rw [forall₂_append_iff (by simp), forall₂_range_iff, forall₂_map_iff,
    forall₂_append_iff (by unfold firstTriples; split <;> rfl)]
  unfold stepTriples
  rw [forall₂_map_iff (fun j => (maskAt L₁.half (S.w + j), L₁.a (S.w + j), prodAt L₁.half (S.w + j)))
    (fun j => (maskAt L₂.half (S.w + j), L₂.a (S.w + j), prodAt L₂.half (S.w + j))), List.forall₂_same]
  simp only [List.mem_range]

variable (iA iB : ℕ) (sA sB h : Seed S.n)

theorem carryAt_local₂ (i : ℕ) : carryAt (local₂ iB sB h).half i = carryAt h i := by
  unfold carryAt; split <;> rfl
theorem maskAt_local₂ (i : ℕ) : maskAt (local₂ iB sB h).half i = maskAt sB i := by
  unfold maskAt; split <;> rfl
theorem prodAt_local₂ (i : ℕ) : prodAt (local₂ iB sB h).half i = prodAt h i := by
  unfold prodAt; split <;> rfl

/-- Under the dealer's relations of the carries, the halves of the carries add up to the carries of `I_A + I_B`. -/
theorem carries_of_rel (hc : ∀ j < S.n - 1, Holds (carryRel₁ (local₁ iA sA) j) (carryRel₂ (local₂ iB sB h) j)) :
    ∀ i < S.n, carryAt sA i + carryAt h i = carries (bit iA) (bit iB) i := by
  intro i hi
  induction i with
  | zero => simp [carryAt, carries]
  | succ i ih =>
    have e := (holds_carry _ _ i).1 (hc i (by omega))
    rw [carryAt_local₂, carryAt_local₂] at e
    rw [show carryAt sA (i + 1) = carryAt (local₁ iA sA).half (i + 1) from rfl, e, carries,
      show carryAt (local₁ iA sA).half i = carryAt sA i from rfl, ih (by omega)]
    rfl

theorem a_sum_of_rel (hc : ∀ j < S.n - 1, Holds (carryRel₁ (local₁ iA sA) j) (carryRel₂ (local₂ iB sB h) j)) :
    ∀ i < S.n, (local₁ iA sA).a i + (local₂ iB sB h).a i = aBits iA iB i := by
  intro i hi
  simp only [Local.a, carryAt_local₂]
  rw [aBits, ← carries_of_rel S iA iB sA sB h hc i hi]
  simp only [local₁, local₂]
  ring
end Dealer

theorem dealt_apply (S : Shape) (iA iB : ℕ) (sA sB : Seed S.n) (l : Slot S.n) (hl : Dealt S l) :
    dealt S iA iB sA sB l =
      dealtValue (aBits iA iB) (carries (bit iA) (bit iB)) (fun i => maskAt sA i + maskAt sB i) l + sA l := by
  simp only [dealt, if_pos hl]

theorem dealerFixed : DealerFixed := by
  intro S iA iB sA sB h hS hrel l hl
  obtain ⟨hc, hf, hs⟩ := (dealerRel_split S _ _).1 hrel
  have ha := a_sum_of_rel S iA iB sA sB h hc
  rw [dealt_apply S iA iB sA sB l hl]
  cases l with
  | carry i =>
    have hi : 0 < i.val := by simpa only [Dealt] using hl
    have e := carries_of_rel S iA iB sA sB h hc i i.2
    simp only [carryAt, dif_pos (And.intro hi i.2), Fin.eta] at e
    simp only [dealtValue]
    rw [← e, add_comm (sA _), add_assoc, two_eq_zero, add_zero]
  | first j =>
    have hb := hS.2.1
    have hn := hS.2.2
    have hj : j.val < firstCount S.w := by simpa only [Dealt] using hl
    have hL₂ : ∀ k, (local₂ iB sB h).half (.first k) = h (.first k) := fun _ => rfl
    have hL₁ : ∀ k, (local₁ iA sA).half (.first k) = sA (.first k) := fun _ => rfl
    have fin : ∀ (x y : Bit), x + y = 0 → y = x := by decide
    have key : ∀ (x y z : Bit), x + y = z → y = z + x := fun x y z => (add_eq_iff_eq_add' x y z).1
    simp only [dealtValue]
    rcases hS.1 with h2 | h3
    · simp [firstTriples, h2] at hf
      have e := (holds_prod _ _ _ _ _ _).1 hf
      rw [ha 0 (by omega), ha 1 (by omega), hL₂, hL₁] at e
      have hj0 : j = 0 := by rw [h2] at hj; unfold firstCount at hj; exact Fin.ext (by simp at hj ⊢; omega)
      subst hj0
      exact key _ _ _ e
    · simp [firstTriples, h3] at hf
      obtain ⟨f0, f1, f2, f3⟩ := hf
      have e0 := (holds_prod _ _ _ _ _ _).1 f0
      have e1 := (holds_prod _ _ _ _ _ _).1 f1
      have e2 := (holds_prod _ _ _ _ _ _).1 f2
      have e3 := (holds_prod _ _ _ _ _ _).1 f3
      rw [ha 0 (by omega), ha 1 (by omega), hL₂, hL₁] at e0
      rw [ha 0 (by omega), ha 2 (by omega), hL₂, hL₁] at e1
      rw [ha 1 (by omega), ha 2 (by omega), hL₂, hL₁] at e2
      rw [ha 2 (by omega), hL₂, hL₂, hL₁, hL₁, e0] at e3
      fin_cases j
      · exact key _ _ _ e0
      · exact key _ _ _ e1
      · exact key _ _ _ e2
      · exact key _ _ _ e3
  | mask i => exact absurd hl id
  | prod i =>
    have hi : S.w ≤ i.val ∧ i.val < S.b := by simpa only [Dealt] using hl
    have e := (holds_prod _ _ _ _ _ _).1 (hs (i.val - S.w) (by omega))
    rw [show S.w + (i.val - S.w) = i.val by omega, maskAt_local₂, prodAt_local₂, ha i.val i.2] at e
    simp only [prodAt, dif_pos i.2, Fin.eta] at e
    simp only [dealtValue]
    rw [show (local₁ iA sA).half (.prod i) = sA (.prod i) from rfl,
      show maskAt (local₁ iA sA).half i.val = maskAt sA i.val from rfl] at e
    rw [← e, add_comm (sA _), add_assoc, two_eq_zero, add_zero]

/-! ## A signer's relations -/

theorem add_right_iff (a b c : Bit) : a + b = c ↔ a = c + b := by revert a b c; decide

section Signer
variable (S : Shape) (L : Local S.n) (r e t : ℕ → Bit)

theorem signerRel_split (ε : Fin 2) : List.Forall₂ Holds (signerRel₁ S ε L) (signerRel₂ S ε r e t) ↔
    Holds (firstHalves L S.w, maskAt L.half S.w) (firstCoeffs r S.w, t S.w) ∧
    (∀ j < S.b - S.w - 1, Holds ([L.a (S.w + j), maskAt L.half (S.w + j)],
        prodAt L.half (S.w + j) + maskAt L.half (S.w + j + 1))
      ([r (S.w + j) + e (S.w + j), r (S.w + j)], t (S.w + j + 1) + oneOf ε * (r (S.w + j) * e (S.w + j)))) ∧
    ∀ j < S.n - S.b, Holds ([L.a (S.b - 1), maskAt L.half (S.b - 1), prodAt L.half (S.b - 1)], L.a (S.b + j))
      ([(alphaBeta S r e j).2 * (r (S.b - 1) + e (S.b - 1)), (alphaBeta S r e j).2 * r (S.b - 1),
        (alphaBeta S r e j).2], t (S.b + j) + oneOf ε * (r (S.b + j) + (alphaBeta S r e j).1 +
          (alphaBeta S r e j).2 * r (S.b - 1) * e (S.b - 1))) := by
  unfold signerRel₁ signerRel₂
  rw [List.cons_append, List.cons_append, List.forall₂_cons, forall₂_append_iff (by simp), forall₂_range_iff,
    forall₂_range_iff]

theorem firstSum (hw : S.w = 2 ∨ S.w = 3) :
    (List.zipWith (· * ·) (firstHalves L S.w) (firstCoeffs r S.w)).sum = L.firstDigit r S.w := by
  rcases hw with h | h <;> simp [firstHalves, firstCoeffs, Local.firstDigit, h] <;> ring

theorem holds_first (hw : S.w = 2 ∨ S.w = 3) :
    Holds (firstHalves L S.w, maskAt L.half S.w) (firstCoeffs r S.w, t S.w) ↔
      t S.w = L.firstDigit r S.w + maskAt L.half S.w := by
  rw [holds_iff]
  simp only [length_firstHalves L hw, length_firstCoeffs r hw, true_and, firstSum S L r hw]

theorem holds_step (a m x m' ri ei tt o : Bit) :
    Holds ([a, m], x + m') ([ri + ei, ri], tt + o * (ri * ei)) ↔ tt = a * (ri + ei) + m * ri + (x + m') + o * (ri * ei) := by
  rw [holds_iff]
  simp only [List.length_cons, List.length_nil, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons,
    List.sum_nil, add_zero, true_and]
  exact add_right_iff _ _ _

theorem holds_top (a m x ai β u v tt k : Bit) :
    Holds ([a, m, x], ai) ([β * u, β * v, β], tt + k) ↔ tt = a * (β * u) + m * (β * v) + x * β + ai + k := by
  rw [holds_iff]
  simp only [List.length_cons, List.length_nil, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons,
    List.sum_nil, add_zero, true_and]
  rw [add_right_iff]; simp only [add_assoc]

theorem shareAt_w (th : ℕ → Bit) : shareAt S L r th S.w = start S L r := by
  rcases h : S.w with _ | k
  · rfl
  · simp only [shareAt]; rw [if_pos (by omega)]

theorem shareAt_succ (th : ℕ → Bit) {p : ℕ} (hp : S.w ≤ p) :
    shareAt S L r th (p + 1) = move S L r p (shareAt S L r th p) (th p) := by
  simp only [shareAt, if_neg (show ¬ p + 1 ≤ S.w by omega)]

theorem move_honest {p : ℕ} {c : Bit} (h : t p = send S L r p c) :
    move S L r p c (e p + t p) = if p < S.b then L.step r p (e p) else L.topCarry r p (e p) c := by
  have : send S L r p c + (e p + t p) = e p := by rw [h, add_comm (e p), ← add_assoc, two_eq_zero, zero_add]
  simp only [move, this]

theorem send_step {p : ℕ} (c : Bit) (h1 : S.w ≤ p) (h2 : p < S.b) : send S L r p c = c + maskAt L.half p := by
  simp only [send, Local.sends, if_pos (And.intro h1 h2)]

theorem send_top {p : ℕ} (c : Bit) (h1 : S.b ≤ p) : send S L r p c = L.top r p c := by
  simp only [send, Local.sends, if_neg (show ¬ (S.w ≤ p ∧ p < S.b) by omega), if_pos h1]
end Signer

section SignerIff
variable (S : Shape) (ε : Fin 2) (L : Local S.n) (r e t : ℕ → Bit)

/-- The bit at place `p` is that of the honest signer with the values `L` that reads the other signer's bits `e + t`. -/
def Fair (p : ℕ) : Prop := t p = send S L r p (shareAt S L r (fun q => e q + t q) p)

theorem closed_step {p : ℕ} (hwp : S.w ≤ p) (hpb : p < S.b) (H : Fair S L r e t p) :
    shareAt S L r (fun q => e q + t q) (p + 1) = L.step r p (e p) := by
  rw [shareAt_succ S L r _ hwp, move_honest S L r e t H, if_pos hpb]

theorem closed_top (hwb : S.w < S.b) (j : ℕ) (H : ∀ q, S.w ≤ q → q < S.b + j → Fair S L r e t q) :
    shareAt S L r (fun q => e q + t q) (S.b + j) =
      (alphaBeta S r e j).2 * L.step r (S.b - 1) (e (S.b - 1)) + L.one * (alphaBeta S r e j).1 := by
  induction j with
  | zero =>
    have e0 := closed_step S L r e t (p := S.b - 1) (by omega) (by omega) (H _ (by omega) (by omega))
    rw [show S.b - 1 + 1 = S.b by omega] at e0
    simp only [Nat.add_zero, e0, alphaBeta]; ring
  | succ j ih =>
    have ih := ih fun q h1 h2 => H q h1 (by omega)
    rw [show S.b + (j + 1) = S.b + j + 1 by omega, shareAt_succ S L r _ (by omega),
      move_honest S L r e t (H _ (by omega) (by omega)), if_neg (by omega), ih]
    simp only [Local.topCarry, alphaBeta]; ring

theorem fair_first (hS : S.Ok) (hwb : S.w < S.b) :
    Holds (firstHalves L S.w, maskAt L.half S.w) (firstCoeffs r S.w, t S.w) ↔ Fair S L r e t S.w := by
  rw [holds_first S L r t hS.1]; unfold Fair; rw [send_step S L r _ le_rfl hwb, shareAt_w]; rfl

theorem fair_step (hone : L.one = oneOf ε) (j : ℕ) (hj : S.w + j + 1 < S.b)
    (H : Fair S L r e t (S.w + j)) :
    Holds ([L.a (S.w + j), maskAt L.half (S.w + j)], prodAt L.half (S.w + j) + maskAt L.half (S.w + j + 1))
      ([r (S.w + j) + e (S.w + j), r (S.w + j)], t (S.w + j + 1) + oneOf ε * (r (S.w + j) * e (S.w + j))) ↔
      Fair S L r e t (S.w + j + 1) := by
  rw [holds_step]; unfold Fair; rw [send_step S L r _ (by omega) hj, closed_step S L r e t (by omega) (by omega) H]
  simp only [Local.step, hone]
  constructor <;> intro h <;> rw [h] <;> ring

theorem fair_top (hone : L.one = oneOf ε) (hwb : S.w < S.b) (j : ℕ)
    (H : ∀ q, S.w ≤ q → q < S.b + j → Fair S L r e t q) :
    Holds ([L.a (S.b - 1), maskAt L.half (S.b - 1), prodAt L.half (S.b - 1)], L.a (S.b + j))
      ([(alphaBeta S r e j).2 * (r (S.b - 1) + e (S.b - 1)), (alphaBeta S r e j).2 * r (S.b - 1),
        (alphaBeta S r e j).2], t (S.b + j) + oneOf ε * (r (S.b + j) + (alphaBeta S r e j).1 +
          (alphaBeta S r e j).2 * r (S.b - 1) * e (S.b - 1))) ↔ Fair S L r e t (S.b + j) := by
  rw [holds_top]; unfold Fair; rw [send_top S L r _ (by omega), closed_top S L r e t hwb j H]
  simp only [Local.top, Local.step, hone]
  constructor <;> intro h <;> rw [h] <;> ring

theorem signer_iff (hS : S.Ok) (hwb : S.w < S.b) (hone : L.one = oneOf ε) :
    List.Forall₂ Holds (signerRel₁ S ε L) (signerRel₂ S ε r e t) ↔
      ∀ p, S.w ≤ p → p < S.n → t p = sent S L r (fun q => e q + t q) p := by
  have hbn := hS.2.2
  rw [signerRel_split]
  constructor
  · rintro ⟨h0, hs, ht⟩ p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hwp hpn
      show Fair S L r e t p
      rcases Nat.lt_or_ge p S.b with hpb | hpb
      · rcases Nat.eq_or_lt_of_le hwp with hp | hp
        · subst hp; exact (fair_first S L r e t hS hwb).1 h0
        · obtain ⟨j, rfl⟩ : ∃ j, p = S.w + j + 1 := ⟨p - S.w - 1, by omega⟩
          exact (fair_step S ε L r e t hone j hpb (ih _ (by omega) (by omega) (by omega))).1 (hs j (by omega))
      · obtain ⟨j, rfl⟩ : ∃ j, p = S.b + j := ⟨p - S.b, by omega⟩
        exact (fair_top S ε L r e t hone hwb j fun q h1 h2 => ih q h2 h1 (by omega)).1 (ht j (by omega))
  · intro H
    have H' : ∀ q, S.w ≤ q → q < S.n → Fair S L r e t q := H
    refine ⟨(fair_first S L r e t hS hwb).2 (H' _ le_rfl (by omega)), fun j hj => ?_, fun j hj => ?_⟩
    · exact (fair_step S ε L r e t hone j (by omega) (H' _ (by omega) (by omega))).2 (H' _ (by omega) (by omega))
    · exact (fair_top S ε L r e t hone hwb j fun q h1 h2 => H' q h1 (by omega)).2 (H' _ (by omega) (by omega))

theorem signerFixed : SignerFixed := fun S ε L r e t hS hwb hone => signer_iff S ε L r e t hS hwb hone
end SignerIff

/-! ## Runs under the relations -/

section Pair
variable (S : Shape) (r : ℕ → Bit) (L₁ L₂ : Local S.n) (t₁ t₂ : ℕ → Bit)

/-- If the two signers' bits at the places before `p` are those of the honest run, each signer's share of the carry into
`p`, read from the other's bits, is its share in the honest run. -/
theorem shareAt_pair : ∀ p, S.w ≤ p →
    (∀ q, S.w ≤ q → q < p → t₁ q = send S L₁ r q (shares S r L₁ L₂ q).1 ∧ t₂ q = send S L₂ r q (shares S r L₁ L₂ q).2) →
    shareAt S L₁ r t₂ p = (shares S r L₁ L₂ p).1 ∧ shareAt S L₂ r t₁ p = (shares S r L₁ L₂ p).2 := by
  intro p hwp
  induction p, hwp using Nat.le_induction with
  | base => intro _; rw [shareAt_w, shareAt_w, shares_low S r L₁ L₂ le_rfl]; exact ⟨rfl, rfl⟩
  | succ p hwp ih =>
    intro H
    obtain ⟨i1, i2⟩ := ih fun q h1 h2 => H q h1 (by omega)
    obtain ⟨e1, e2⟩ := H p hwp (Nat.lt_succ_self p)
    rw [shareAt_succ S L₁ r _ hwp, shareAt_succ S L₂ r _ hwp, i1, i2, e1, e2]
    by_cases hpb : p < S.b
    · rw [shares_step S r L₁ L₂ hwp hpb]
      simp only [move, if_pos hpb, send_step S _ r _ hwp hpb]
      exact ⟨by simp, by simp [add_comm]⟩
    · rw [shares_top S r L₁ L₂ hwp (by omega)]
      simp only [move, if_neg hpb, send_top S _ r _ (show S.b ≤ p by omega)]
      exact ⟨by simp, by simp [add_comm]⟩
end Pair

theorem e_add (x y : Bit) : x + y + x = y := by revert x y; decide
theorem e_add' (x y : Bit) : x + y + y = x := by revert x y; decide

theorem honestHolds : HonestHolds := by
  intro S iA iB iC sA sB hS hwb
  set L₁ := local₁ iA sA
  set L₂ := local₂ iB sB (dealt S iA iB sA sB)
  set r := bit (iC + 1)
  have hn := hS.2.2
  have hpair := shareAt_pair S r L₁ L₂ (fun p => (honest S r L₁ L₂ p).1) (fun p => (honest S r L₁ L₂ p).2)
  have hp : ∀ p, S.w ≤ p → p ≤ S.n → shareAt S L₁ r (fun p => (honest S r L₁ L₂ p).2) p = (shares S r L₁ L₂ p).1 ∧
      shareAt S L₂ r (fun p => (honest S r L₁ L₂ p).1) p = (shares S r L₁ L₂ p).2 :=
    fun p hwp _ => hpair p hwp fun q _ _ => ⟨rfl, rfl⟩
  have ha : ∀ i < S.n, L₁.a i + L₂.a i = bit (iA + iB) i := fun i hi => ha_run S iA iB sA sB i hi
  have hm : ∀ i, maskAt L₁.half i + maskAt L₂.half i = maskAt sA i + maskAt sB i := fun i => hm_run S iA iB sA sB i
  have hd : ∀ i, S.w ≤ i → i < S.b → prodAt L₁.half i + prodAt L₂.half i = (maskAt sA i + maskAt sB i) * bit (iA + iB) i :=
    fun i h1 h2 => hd_run S iA iB sA sB i h1 h2 hn
  have hf : ∀ j : Fin 4, j.val < firstCount S.w → L₁.half (.first j) + L₂.half (.first j) = firstProducts (bit (iA + iB)) j :=
    fun j hj => hf_run S iA iB sA sB j hj
  have hc : ∀ i < S.n, carryAt L₁.half i + carryAt L₂.half i = carries (bit iA) (bit iB) i := by
    intro i hi
    rw [carryAt_local₂]
    by_cases h0 : 0 < i
    · have hl : Dealt S (.carry ⟨i, hi⟩) := h0
      simp only [carryAt, dif_pos (And.intro h0 hi), dealt_apply S iA iB sA sB _ hl, dealtValue, L₁, local₁]
      rw [add_comm, add_assoc, two_eq_zero, add_zero]
    · have : i = 0 := by omega
      subst this; simp [carryAt, carries]
  refine ⟨(dealerRel_split S L₁ L₂).2 ⟨fun j hj => ?_, ?_, fun j hj => ?_⟩, ?_, ?_⟩
  · rw [holds_carry, hc (j + 1) (by omega), hc j (by omega)]; rfl
  · rcases hS.1 with h2 | h3
    · have c0 : (0 : Fin 4).val < firstCount S.w := by rw [h2]; decide
      simp only [firstTriples, h2, if_true, List.forall₂_cons, List.Forall₂.nil, and_true]
      rw [holds_prod, hf 0 c0, ha 0 (by omega), ha 1 (by omega)]; rfl
    · have c : ∀ j : Fin 4, j.val < firstCount S.w := fun j => by rw [h3]; unfold firstCount; omega
      have h32 : S.w ≠ 2 := by omega
      simp only [firstTriples, h32, if_false, List.forall₂_cons, List.Forall₂.nil, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [holds_prod]
      · rw [hf 0 (c 0), ha 0 (by omega), ha 1 (by omega)]; rfl
      · rw [hf 1 (c 1), ha 0 (by omega), ha 2 (by omega)]; rfl
      · rw [hf 2 (c 2), ha 1 (by omega), ha 2 (by omega)]; rfl
      · rw [hf 3 (c 3), hf 0 (c 0), ha 2 (by omega)]; rfl
  · rw [holds_prod, hd _ (by omega) (by omega), hm, ha _ (by omega)]
  · refine (signer_iff S 0 L₁ r _ _ hS hwb rfl).2 fun p hwp hpn => ?_
    simp only [e_add, sent]
    rw [(hp p hwp hpn.le).1]; rfl
  · refine (signer_iff S 1 L₂ r _ _ hS hwb rfl).2 fun p hwp hpn => ?_
    simp only [e_add', sent]
    rw [(hp p hwp hpn.le).2]; rfl

theorem relRounds : RelRounds := by
  intro S iA iB iC sA sB h t₁ t₂ hS hwb hall p hbp hpn
  obtain ⟨hD, h1, h2⟩ := hall
  set L₁ := local₁ iA sA
  set L₂ := local₂ iB sB h
  set r := bit (iC + 1)
  have hn := hS.2.2
  have fixed := dealerFixed S iA iB sA sB h hS hD
  obtain ⟨hc, -, -⟩ := (dealerRel_split S _ _).1 hD
  have ha : ∀ i < S.n, L₁.a i + L₂.a i = aBits iA iB i := a_sum_of_rel S iA iB sA sB h hc
  have hm : ∀ i, S.w ≤ i → i < S.b → maskAt L₁.half i + maskAt L₂.half i = maskAt sA i + maskAt sB i :=
    fun i _ _ => by rw [maskAt_local₂]; rfl
  have hd : ∀ i, S.w ≤ i → i < S.b → prodAt L₁.half i + prodAt L₂.half i = (maskAt sA i + maskAt sB i) * aBits iA iB i := by
    intro i h1 h2
    have hl : Dealt S (.prod ⟨i, by omega⟩) := ⟨h1, h2⟩
    rw [prodAt_local₂]
    simp only [prodAt, dif_pos (show i < S.n by omega), fixed _ hl, dealt_apply S iA iB sA sB _ hl, dealtValue, L₁, local₁]
    rw [add_comm, add_assoc, two_eq_zero, add_zero]
  have hf : ∀ j : Fin 4, j.val < firstCount S.w → L₁.half (.first j) + L₂.half (.first j) = firstProducts (aBits iA iB) j := by
    intro j hj
    have hl : Dealt S (.first j) := hj
    show sA (.first j) + h (.first j) = _
    rw [fixed _ hl, dealt_apply S iA iB sA sB _ hl, dealtValue, add_comm, add_assoc, two_eq_zero, add_zero]
  have hone : L₁.one + L₂.one = 1 := by simp [L₁, L₂, local₁, local₂]
  have hsum := shares_sum S r L₁ L₂ (aBits iA iB) (fun i => maskAt sA i + maskAt sB i) hS.1 ha hm hd hf hone
  have H1 := (signer_iff S 0 L₁ r _ _ hS hwb rfl).1 h1
  have H2 := (signer_iff S 1 L₂ r _ _ hS hwb rfl).1 h2
  simp only [e_add, e_add'] at H1 H2
  have key : ∀ p, S.w ≤ p → p ≤ S.n → ∀ q, S.w ≤ q → q < p →
      t₁ q = send S L₁ r q (shares S r L₁ L₂ q).1 ∧ t₂ q = send S L₂ r q (shares S r L₁ L₂ q).2 := by
    intro p hwp
    induction p, hwp using Nat.le_induction with
    | base => intro _ q h1 h2; omega
    | succ p hwp ih =>
      intro hpn q hwq hqp
      rcases Nat.lt_or_ge q p with hq | hq
      · exact ih (by omega) q hwq hq
      · have hqe : q = p := by omega
        subst hqe
        obtain ⟨s1, s2⟩ := shareAt_pair S r L₁ L₂ t₁ t₂ q hwq (ih (by omega))
        exact ⟨by rw [H1 q hwq (by omega), sent, s1], by rw [H2 q hwq (by omega), sent, s2]⟩
  obtain ⟨k1, k2⟩ := key (p + 1) (by have := hS.2.1; omega) hpn p (by have := hS.2.1; omega) (Nat.lt_succ_self p)
  rw [k1, k2, send_top S _ r _ hbp, send_top S _ r _ hbp,
    top_sum S r L₁ L₂ (aBits iA iB) p (ha p hpn) hone, hsum p (by have := hS.2.1; omega) hpn.le, aBits_eq,
    show iA + iB + iC + 1 = (iA + iB) + (iC + 1) by ring, bit_add (iA + iB) (iC + 1)]

theorem outValue_eq (S : Shape) (T : ℕ) (o : ℕ → Bit) (ho : ∀ j < S.n - S.b, o (S.b + j) = bit T (S.b + j)) :
    outValue S o = T / 2 ^ S.b % 2 ^ (S.n - S.b) := by
  unfold outValue
  rw [Finset.sum_congr rfl fun j hj => by rw [ho j (Finset.mem_range.1 hj), bit_shift]]
  exact sum_bits _ _

theorem relDesign : RelDesign := by
  refine ⟨fun x1 x2 x3 sA sB h t₁ t₂ hall => ?_, fun x1 x2 x3 ηA ηB sA sB h t₁ t₂ hall => ?_⟩
  · have hS : Shape.Ok ⟨19, 16, 3⟩ := ⟨Or.inr rfl, by norm_num, by norm_num⟩
    have e := outValue_eq ⟨19, 16, 3⟩ (index 8 16 x1 + index 8 16 x2 + index 8 16 x3 + 1) (fun p => t₁ p + t₂ p)
      fun j hj => relRounds _ _ _ _ sA sB h t₁ t₂ hS (by norm_num) hall _ (by simp) (by simp at hj ⊢; omega)
    rw [e, rnd, ZMod.val_natCast]; rfl
  · have hS : Shape.Ok ⟨18, 14, 3⟩ := ⟨Or.inr rfl, by norm_num, by norm_num⟩
    have e := outValue_eq ⟨18, 14, 3⟩ (index 16 14 x1 + 2 ^ 14 * ηA.val + (index 16 14 x2 + 2 ^ 14 * ηB.val) +
        index 16 14 x3 + 1) (fun p => t₁ p + t₂ p)
      fun j hj => relRounds _ _ _ _ sA sB h t₁ t₂ hS (by norm_num) hall _ (by simp) (by simp at hj ⊢; omega)
    have e' : (index 16 14 x1 + 2 ^ 14 * ηA.val + (index 16 14 x2 + 2 ^ 14 * ηB.val) + index 16 14 x3 + 1) / 2 ^ 14 =
        (index 16 14 x1 + index 16 14 x2 + index 16 14 x3 + 1) / 2 ^ 14 + ηA.val + ηB.val := by omega
    rw [e, show (18 - 14 : ℕ) = 4 from rfl, e', show (2 ^ 4 : ℕ) = 16 from rfl, ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rfl
end Nunatak.Engine.Adder
