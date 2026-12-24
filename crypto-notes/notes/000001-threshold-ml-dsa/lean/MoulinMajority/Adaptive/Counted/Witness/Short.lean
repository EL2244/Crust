import MoulinMajority.Adaptive.Counted.Witness.Base
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeBounds
/-! # Vectors that end early, and the steps that send them -/
noncomputable section
namespace MoulinMajority.Adaptive.Counted
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Moulin.Engine (nth)
variable {G : Setup} {O Q α β ι : Type} {R : Q → Type} {N n : ℕ} {x y : Vals}
namespace Front.Past
theorem mono {a : α} {f : ℕ → α} (h : Past n a f) (e : n ≤ N) : Past N a f := fun i hi => h i (e.trans hi)
theorem add (h : Past N 0 x) (h' : Past N 0 y) : Past N 0 (x + y) := fun i hi => by rw [Pi.add_apply, h i hi, h' i hi, add_zero]
theorem neg (h : Past N 0 x) : Past N 0 (-x) := fun i hi => by rw [Pi.neg_apply, h i hi, neg_zero]
theorem sub (h : Past N 0 x) (h' : Past N 0 y) : Past N 0 (x - y) := fun i hi => by rw [Pi.sub_apply, h i hi, h' i hi, sub_zero]
theorem smul (c : Twin) (h : Past N 0 x) : Past N 0 (c • x) := fun i hi => by rw [Pi.smul_apply, h i hi, smul_zero]
theorem sum {s : Finset ι} {f : ι → Vals} (h : ∀ a ∈ s, Past N 0 (f a)) : Past N 0 (∑ a ∈ s, f a) := fun i hi => by
  rw [Finset.sum_apply]; exact sum_eq_zero fun a ha => h a ha i hi
theorem ite {p : Prop} [Decidable p] (h : Past N 0 x) (h' : Past N 0 y) : Past N 0 (if p then x else y) := by split_ifs <;> assumption
theorem skip (m : ℕ × ℕ) (h : Past N 0 x) : Past N 0 (skip m x) := fun i hi => by
  rw [MoulinMajority.skip, h (m.1 + i) (by omega), h (m.2 + i) (by omega)]
theorem cat {m : ℕ × ℕ} (x : Vals) (h : Past n 0 y) (h₁ : m.1 + n ≤ N) (h₂ : m.2 + n ≤ N) : Past N 0 (cat m x y) := fun i hi =>
  Prod.ext ((if_neg (by omega)).trans (congrArg Prod.fst (h (i - m.1) (by omega)))) ((if_neg (by omega)).trans (congrArg Prod.snd (h (i - m.2) (by omega))))
end Front.Past
namespace Witness
open Front
theorem past_zero [Zero α] : Past N 0 (0 : ℕ → α) := fun _ _ => rfl
theorem past_cut {m : ℕ × ℕ} (x : Vals) (h₁ : m.1 ≤ N) (h₂ : m.2 ≤ N) : Past N 0 (cut m x) := fun _ _ =>
  Prod.ext (if_neg (by omega)) (if_neg (by omega))
theorem past_nth [Zero α] (v : Fin n → α) (h : n ≤ N) : Past N 0 (nth v) := fun _ _ => dif_neg (by omega)
theorem past_ofP {x : ℕ → Moulin.Fp} (h : Past N 0 x) : Past N 0 (ofP x) := fun i hi => Prod.ext (h i hi) rfl
theorem past_ofQ {x : ℕ → Fq} (h : Past N 0 x) : Past N 0 (ofQ x) := fun i hi => Prod.ext rfl (h i hi)
theorem past_narrow (x) (h : 16 ≤ N) : Past N 0 (narrow x) := fun i hi => Prod.ext (past_nth _ (by omega) i hi) (past_nth _ h i hi)
theorem past_fitSum (m r x) (h : 16 ≤ N) : Past N 0 (fitSum m r x) := past_narrow _ h
theorem past_fitSum' (m r x) (h : 32 ≤ N) : Past N 0 (ResharingField.fitSum m r x) := fun i hi =>
  Prod.ext (past_nth _ (by omega) i hi) (past_nth _ h i hi)
theorem short_padOver (i : Party G) (s keys u) : Short (padOver i s keys u) :=
  .ite (.sum fun _ _ => .ite (past_nth _ (by norm_num)) (past_nth _ (by norm_num)).neg) past_zero

theorem mem_participants {t : Task G} {j : Party G} : j ∈ participants t ↔ j ∈ t.parties ∨ j ∈ t.receivers := by simp [participants]
theorem participants_le (hG : G.Fit) {t : Task G} (ht : t.Ok) : (participants t).length ≤ 256 := by
  have u := @Packed.card_on_le (Bad.of (G := G) ∅) G hG
  have v : #t.receivers ≤ 128 := by cases t <;> first | exact Nat.zero_le _ | exact u _
  have := (card_le_card ht.1).trans (u _)
  rw [participants, List.length_append, length_sort, length_sort]; omega
variable {t : Task G} {ok : O → Prop} {pre : Q → Prop} {ans : ∀ x, R x → Prop} {P : α → Prop} {P' : β → Prop}
/-- A message with no entry and no deal. -/
theorem said_plain (hs : (participants t).length ≤ 256) {a b c : Vals} {e} (ha : Short a) (hb : Short b) (hc : Short c) (he : Past 64 none e) :
    Said t (.sent { sum := a, toCoordinator := b, covered := c, seeds := e }) :=
  ⟨hs, ⟨ha, hb, hc, he⟩, fun _ => ⟨past_zero, fun _ => past_zero⟩, fun _ _ => .inl rfl, fun _ _ _ => rfl⟩
theorem Fine.map {f : α → β} {p : PartySteps G O Q R α} (h : Fine t ok pre ans P p) (hf : ∀ a, P a → P' (f a)) : Fine t ok pre ans P' (f <$> p) :=
  h.bind (f := fun a => .done (f a)) hf
theorem fine_exchange {m : Outgoing G O} (h : ∀ o, ok o → Said t (.sent (m.body o))) (hs : Stepped m.step := by trivial) :
    Fine t ok pre ans (fun _ => True) (exchange m : PartySteps G O Q R _) := ⟨h, hs, fun _ _ => trivial⟩
theorem fine_require (p : Prop) : Fine t ok pre ans (fun _ => p) (require p : PartySteps G O Q R _) := by
  unfold require; split_ifs with h
  exacts [h, trivial]
theorem fine_fitted (s f l) : Fine t ok pre ans (fun _ => True) (fitted s f l : PartySteps G O Q R _) := by
  unfold fitted; cases fit G.point s f l <;> trivial
theorem fine_listing (hs : (participants t).length ≤ 256) (i : Party G) (s e : Finset (Party G)) {x : O → Vals} (h : ∀ o, ok o → Short (x o)) {y : Step}
    (hy : Stepped y := by trivial) : Fine t ok pre ans (fun _ => True) (listing i s e x y : PartySteps G O Q R _) :=
  (fine_exchange (fun o ho => ⟨hs, ⟨past_zero, past_zero, past_zero, fun _ _ => rfl⟩, fun _ => ⟨.ite (h o ho) past_zero, fun _ => past_zero⟩,
    fun _ _ => .inr fun _ => rfl, fun _ _ _ => rfl⟩) hy).map fun _ _ => trivial
end Witness
end MoulinMajority.Adaptive.Counted
