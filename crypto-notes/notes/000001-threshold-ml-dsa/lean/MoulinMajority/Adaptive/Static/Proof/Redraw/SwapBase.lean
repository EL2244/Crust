-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.SwapBase`.
import MoulinMajority.Adaptive.Model.Course
import MoulinMajority.Proof.AlgVals
import MoulinMajority.Adaptive.Static.Proof.Check.Alike
import MoulinMajority.Adaptive.Static.Proof.FlowBase
import MoulinMajority.Adaptive.Static.Proof.PostPut
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

section
variable (n : ℕ × ℕ) (r : Kp × Kq) (δ : Vals)
theorem blinded_fst {k : ℕ} (h : k < n.1) : (blinded n r δ k).1 = (δ k).1 := if_pos h
theorem blinded_snd {k : ℕ} (h : k < n.2) : (blinded n r δ k).2 = (δ k).2 := if_pos h
theorem skip_cut : skip n (cut n δ) = 0 := by funext i; simp [skip, cut]
theorem fit_blinded : fitSum n r (blinded n r δ) = 0 := by
  have e1 : ∑ k ∈ range n.1, (blinded n r δ k).1 • r.1 ^ (k + 1) = ∑ k ∈ range n.1, (cut n δ k).1 • r.1 ^ (k + 1) :=
    sum_congr rfl fun k hk => by rw [blinded_fst _ _ _ (mem_range.1 hk), cut, if_pos (mem_range.1 hk)]
  have e2 : ∑ k ∈ range n.2, (blinded n r δ k).2 • r.2 ^ (k + 1) = ∑ k ∈ range n.2, (cut n δ k).2 • r.2 ^ (k + 1) :=
    sum_congr rfl fun k hk => by rw [blinded_snd _ _ _ (mem_range.1 hk), cut]; simp only [if_pos (mem_range.1 hk)]
  rw [fitSum, e1, e2, blinded, skip_cat, wide_neg, wide_fitSum, skip_cut, wide_zero, zero_add, neg_add_cancel, narrow_zero]
theorem cut_blinded : cut (n.1 + 8, n.2 + 16) (blinded n r δ) = blinded n r δ := by
  have e := cut_fitSum (m := (8, 16)) le_rfl le_rfl n r (cut n δ)
  funext i
  have e1 := congrArg (fun v : Vals => (v (i - n.1)).1) e; have e2 := congrArg (fun v : Vals => (v (i - n.2)).2) e
  simp only [cut] at e1 e2
  simp only [cut, blinded, cat, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs with a b
  any_goals rfl
  any_goals omega
  · rw [← e1, if_neg (by omega), neg_zero]
  · rw [← e2, if_neg (by omega), neg_zero]
theorem blinded_neg {δ δ' : Vals} (h : cut n δ' = -cut n δ) : blinded n r δ' = -blinded n r δ := by
  funext i
  have e := congrFun h i
  have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
  simp only [cut, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg] at e1 e2
  simp only [blinded, h, ← fitSumL_apply, map_neg, cat, Pi.neg_apply, Prod.neg_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs with a
  · simpa [a] using e1
  · rfl
  · simpa [a] using e2
  · rfl
theorem blinded_plain (N k : ℕ) : (blinded (N, 0) r δ k).2 = 0 := by
  have e : (wide (skip (N, 0) (cut (N, 0) δ))).2 = 0 := by rw [skip_cut, wide_zero]; rfl
  simp [blinded, cat, fitSum, narrow, e, nth]
end

def Agrees (n : Bool → ℕ) (u u' : Dealt) : Prop := ∀ b k, k < n b → u' b k = u b k
section
variable {n : Bool → ℕ} {l : List OpenedRelation} (hl : ∀ c ∈ l, Below n c.1.2 ∧ ∀ z ∈ c.1.1, Below n z.1 ∧ Below n z.2) {u u' : Dealt}
  (hu : Agrees n u u')
include hl hu
theorem Agrees.weighed (r₀ : Kp) : combined (read u') r₀ l = combined (read u) r₀ l := by
  have hp {k : ℕ} {z : ℕ × (Affine × Affine)} (e : (prods l)[k]? = some z) : Below n z.2.1 ∧ Below n z.2.2 := by
    obtain ⟨y, hy, hq⟩ := mem_prods (List.mem_of_getElem? e)
    exact (hl y hy).2 _ hq
  simp only [combined, InnerProduct.mk.injEq]
  refine ⟨funext fun n => ?_, funext fun n => ?_, ?_⟩
  · change (prods l)[n]?.elim 0 _ = (prods l)[n]?.elim 0 _
    cases e : (prods l)[n]? with
    | none => rfl
    | some z => simp only [Option.elim, read, (hp e).1 u u' hu]
  · change (prods l)[n]?.elim 0 _ = (prods l)[n]?.elim 0 _
    cases e : (prods l)[n]? with
    | none => rfl
    | some z => simp only [Option.elim, read, (hp e).2 u u' hu]
  · refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    simp only [read, (hl y.1 (List.fst_mem_of_mem_zipIdx hy)).1 u u' hu]
theorem Agrees.met : Met u' l ↔ Met u l := by
  refine forall₂_congr fun y hy => ?_
  have e : onPoints (read u') y.1 = onPoints (read u) y.1 := by
    simp only [onPoints, read, (hl y hy).1 u u' hu]
    exact congrArg (· + _) (congrArg List.sum (List.map_congr_left fun p hp => by
      rw [((hl y hy).2 p hp).1 u u' hu, ((hl y hy).2 p hp).2 u u' hu]))
  rw [e]
theorem Agrees.change (P : Plan) (v : Dealt) (r₀ r₁ r₂ : Kp) : P.change v l r₀ r₁ r₂ u' = P.change v l r₀ r₁ r₂ u := by
  funext i; simp only [Plan.change, Plan.pairs3, hu.weighed hl]
end

theorem live_eq (t : Task G) (r : Broadcast G) (k : ℕ) : candidateOf t r k = (lives t r).getD k 0 := rfl
theorem mem_lives {t : Task G} {r : Broadcast G} {c : ℕ} : c ∈ lives t r ↔ c < t.candidates ∧ c ∉ r.audited := by simp [lives]
theorem lives_nodup (t : Task G) (r : Broadcast G) : (lives t r).Nodup := List.nodup_range.filter _
theorem lives_length {t : Task G} {r : Broadcast G} (h : #r.audited = t.audits ∧ r.audited ⊆ range t.candidates) :
    (lives t r).length = t.attempts := by
  rw [← List.toFinset_card_of_nodup (lives_nodup t r),
    show (lives t r).toFinset = range t.candidates \ r.audited from by ext; simp [mem_lives], card_sdiff_of_subset h.2, card_range, h.1,
    Task.candidates, Nat.add_sub_cancel]
theorem tries_le {t : Task G} (ht : t.Ok) : t.attempts ≤ 32 := by
  cases t with
  | batch S k K => exact ht.2.2.2.2.1
  | _ => exact Nat.zero_le _

variable {β : Type} [Zero β] (L : List ℕ) (x : Fin 64 → β) (e : Fin 32 → β)
def swapIn : Fin 64 → β := fun c => if c.val ∈ L then nth e (L.idxOf c.val) else x c
def swapOut : Fin 32 → β := fun τ => if τ.val < L.length then nth x (L.getD τ 0) else e τ
variable {L} (hL : L.Nodup ∧ L.length ≤ 32 ∧ ∀ c ∈ L, c < 64)
theorem nth_swapIn_off {c : ℕ} (h : c ∉ L) : nth (swapIn L x e) c = nth x c := by
  simp only [nth_eq, swapIn, h, if_false]
include hL
theorem nth_swapOut {τ : ℕ} (h : τ < L.length) : nth (swapOut L x e) τ = nth x (L.getD τ 0) := by
  rw [nth_eq, dif_pos (by omega), swapOut, if_pos h]
theorem swapIn_back : swapIn L (swapIn L x e) (swapOut L x e) = x := by
  funext c
  by_cases h : c.val ∈ L
  · have lt := List.idxOf_lt_length_of_mem h
    rw [swapIn, if_pos h, nth_swapOut x e hL lt, List.getD_eq_getElem _ _ lt, List.getElem_idxOf, nth_fin]
  · rw [swapIn, if_neg h, swapIn, if_neg h]
theorem swapOut_back : swapOut L (swapIn L x e) (swapOut L x e) = e := by
  funext τ
  by_cases h : τ.val < L.length
  · have m : L[τ.val] ∈ L := List.getElem_mem h
    rw [swapOut, if_pos h, List.getD_eq_getElem _ _ h, nth_eq, dif_pos (hL.2.2 _ m), swapIn, if_pos m, hL.1.idxOf_getElem, nth_fin]
  · rw [swapOut, if_neg h, swapOut, if_neg h]
omit [Zero β] in
theorem prod_lives {M : Type} [CommMonoid M] (g : ℕ → ℕ → M) :
    ∏ c : Fin 64 with c.val ∈ L, g c (L.idxOf c.val) = ∏ τ : Fin 32 with τ.val < L.length, g (L.getD τ 0) τ := by
  have one (c : ℕ) (h : c ∈ L) : L.idxOf c % 32 = L.idxOf c :=
    Nat.mod_eq_of_lt ((List.idxOf_lt_length_of_mem h).trans_le hL.2.1)
  have two (τ : ℕ) (h : τ < L.length) : L.getD τ 0 % 64 = L[τ] := by
    rw [List.getD_eq_getElem _ _ h]; exact Nat.mod_eq_of_lt (hL.2.2 _ (List.getElem_mem h))
  refine prod_nbij' (fun c => .ofNat 32 (L.idxOf c.val)) (fun τ => .ofNat 64 (L.getD τ 0)) (fun c hc => ?_) (fun τ hτ => ?_)
    (fun c hc => ?_) (fun τ hτ => ?_) fun c hc => ?_
  all_goals simp only [mem_filter, mem_univ, true_and, Fin.val_ofNat, Fin.ext_iff] at *
  · rw [one _ hc]; exact List.idxOf_lt_length_of_mem hc
  · rw [two _ hτ]; exact List.getElem_mem hτ
  · rw [one _ hc, two _ (List.idxOf_lt_length_of_mem hc), List.getElem_idxOf]
  · rw [two _ hτ, hL.1.idxOf_getElem]; exact Nat.mod_eq_of_lt τ.2
  · rw [one _ hc, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hc), List.getElem_idxOf]
theorem prod_swap {M : Type} [CommMonoid M] (F : β → M) :
    (∏ c, F (swapIn L x e c)) * ∏ τ, F (swapOut L x e τ) = (∏ c, F (x c)) * ∏ τ, F (e τ) := by
  simp only [swapIn, swapOut, apply_ite F, prod_ite]
  rw [prod_lives hL fun _ τ => F (nth e τ), ← prod_lives hL fun c _ => F (nth x c),
    ← prod_filter_mul_prod_filter_not univ (fun c : Fin 64 => c.val ∈ L) fun c => F (x c),
    ← prod_filter_mul_prod_filter_not univ (fun τ : Fin 32 => τ.val < L.length) fun τ => F (e τ)]
  simp only [nth_fin]
  ac_rfl
end MoulinMajority.Adaptive
