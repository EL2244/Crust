import Graupel.Proof.Resharing.PlaceRename
open Common.Hop
/-! # Cells that are read under one label or under another -/
noncomputable section
namespace Graupel.Reshare.Relabel
open Classical Function Common
open Common (Tab avg lazy_ask_some lazy_ask_none)
open Graupel.Out (note)
open Graupel.Reshare.Place (put put_self put_ne lazy_new)
variable {O T X K : Type} {W : O → Type} {Y : T → Type} (moved : T → Bool) (src dst : T × X → K)

abbrev Look.Ans (W : O → Type) (Y : T → Type) (X : Type) : O ⊕ T × X → Type := Two W fun e => Y e.1
abbrev Cell.Ans (W : O → Type) (Y : T → Type) (K : Type) : O ⊕ K × T → Type := Two W fun c => Y c.2
def mark : O ⊕ T × X → Option (T × X) | .inl _ => none | .inr e => if moved e.1 then some e else none
def by' (lab : T × X → K) : (y : O ⊕ T × X) → Prog (O ⊕ K × T) (Cell.Ans W Y K) (Look.Ans W Y X y)
  | .inl z => call (Sum.inl z) | .inr e => call (Sum.inr (lab e, e.1))
/-- Reads of one input have one label on one side exactly if they have one on the other. -/
def Matched (l : List (T × X)) : Prop := ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → (src a = src b ↔ dst a = dst b)
structure Agree (l : List (T × X)) (U U' : Tab (Cell.Ans W Y K)) : Prop where
  ora : ∀ z, U (.inl z) = U' (.inl z)
  free : ∀ c t, ¬ moved t → U (.inr (c, t)) = U' (.inr (c, t))
  marked : ∀ e ∈ l, moved e.1
  read : ∀ e ∈ l, U (.inr (src e, e.1)) = U' (.inr (dst e, e.1))
  name : ∀ t c, moved t → (∀ x, (t, x) ∈ l → src (t, x) ≠ c) → U (.inr (c, t)) = none
  place : ∀ t c, moved t → (∀ x, (t, x) ∈ l → dst (t, x) ≠ c) → U' (.inr (c, t)) = none
variable (ν : (z : O ⊕ K × T) → PMF (Cell.Ans W Y K z))
abbrev tested (p : Prog (O ⊕ T × X) (Look.Ans W Y X) Bool) (l : List (T × X)) : Prog (O ⊕ K × T) (Cell.Ans W Y K) Bool :=
  ((fun r => r.1 && decide (Matched src dst r.2)) <$> p.serve (note (mark moved)) l).via (by' src)
theorem tested_lost (p : Prog (O ⊕ T × X) (Look.Ans W Y X) Bool) (l U) (h : ¬ Matched src dst l) :
    lazy ν (tested moved src dst p l) U true = 0 := by
  induction p generalizing l U with
  | ret b => exact PMF.pure_apply_of_ne _ _ (by simp [h])
  | draw q k ih => exact (bind_true ..).trans (ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero.2 (.inr (ih b l U h)))
  | ask z k ih =>
    have h' : ¬ Matched src dst ((mark moved z).toList ++ l) := fun m => h fun a x b y =>
      m a (List.mem_append_right _ x) b (List.mem_append_right _ y)
    have one (c) (f : Cell.Ans W Y K c → Look.Ans W Y X z) :
        lazy ν (.ask c fun y => tested moved src dst (k (f y)) ((mark moved z).toList ++ l)) U true = 0 := by
      cases e : U c with
      | some v => rw [lazy_ask_some _ e]; exact ih _ _ U h'
      | none => rw [lazy_ask_none _ e, bind_true]; exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero.2 (.inr (ih _ _ _ h'))
    rcases z with z | e
    exacts [one (.inl z) id, one (.inr (src e, e.1)) id]
theorem relabelled (law : ∀ c c' t, ν (.inr (c, t)) = ν (.inr (c', t))) (still : ∀ e, ¬ moved e.1 → dst e = src e)
    (p : Prog (O ⊕ T × X) (Look.Ans W Y X) Bool) (l U U') (h : Agree moved src dst l U U') :
    lazy ν (tested moved src dst p l) U true ≤ lazy ν (p.via (by' dst)) U' true := by
  induction p generalizing l U U' with
  | ret b =>
    show PMF.pure (b && _) true ≤ PMF.pure b true
    cases b; exacts [le_rfl, (PMF.coe_le_one ..).trans_eq (PMF.pure_apply_self _).symm]
  | draw q k ih => exact (bind_true ..).trans_le ((avg_le_avg fun b _ => ih b l U U' h).trans_eq (bind_true ..).symm)
  | ask z k ih =>
    have plain (c) (f : Cell.Ans W Y K c → Look.Ans W Y X z) (same : U c = U' c) (off : ∀ x t, moved t → c ≠ .inr (x, t)) :
        lazy ν (.ask c fun y => tested moved src dst (k (f y)) l) U true ≤ lazy ν (.ask c fun y => (k (f y)).via (by' dst)) U' true := by
      cases e : U c with
      | some v => rw [lazy_ask_some _ e, lazy_ask_some _ (same.symm.trans e)]; exact ih _ l U U' h
      | none =>
        rw [lazy_new _ e, lazy_new _ (same.symm.trans e)]
        have both (v) (y) (a : U y = U' y) : put U c v y = put U' c v y := by
          by_cases u : y = c
          · subst u; rw [put_self, put_self]
          · rw [put_ne u, put_ne u, a]
        refine avg_le_avg fun v _ => ih _ l _ _ ⟨fun z => both v _ (h.ora z), fun c t u => both v _ (h.free c t u), h.marked,
          fun e m => ?_, fun t n u m => ?_, fun t o u m => ?_⟩
        · rw [put_ne (off _ _ (h.marked _ m)).symm, put_ne (off _ _ (h.marked _ m)).symm, h.read e m]
        · rw [put_ne (off _ _ u).symm, h.name t n u m]
        · rw [put_ne (off _ _ u).symm, h.place t o u m]
    rcases z with z | ⟨t, x⟩
    · exact plain (.inl z) id (h.ora z) nofun
    show lazy ν (.ask (.inr (src (t, x), t)) fun y => tested moved src dst (k y)
      ((if moved t then some (t, x) else none).toList ++ l)) U true ≤ lazy ν (.ask (.inr (dst (t, x), t)) fun y => (k y).via _) U' true
    by_cases u : moved t
    swap
    · rw [if_neg u, still (t, x) u]
      exact plain (.inr (src (t, x), t)) id (h.free _ t u) fun x t' w e => u (by cases e; exact w)
    rw [if_pos u]
    by_cases ok : Matched src dst ((t, x) :: l)
    swap
    · refine le_of_eq_of_le ?_ zero_le
      cases e : U (.inr (src (t, x), t)) with
      | some v => rw [lazy_ask_some _ e]; exact tested_lost moved src dst ν _ _ _ ok
      | none =>
        rw [lazy_ask_none _ e, bind_true]
        exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero.2 (.inr (tested_lost moved src dst ν _ _ _ ok))
    have pair {x'} (m : (t, x') ∈ l) := ok _ (List.mem_cons_of_mem _ m) _ List.mem_cons_self rfl
    have same : U (.inr (src (t, x), t)) = U' (.inr (dst (t, x), t)) := by
      by_cases m : ∃ x', (t, x') ∈ l ∧ src (t, x') = src (t, x)
      · obtain ⟨x', m, e⟩ := m
        rw [← e, ← (pair m).1 e]; exact h.read _ m
      · rw [h.name t _ u fun x' a b => m ⟨x', a, b⟩, h.place t _ u fun x' a b => m ⟨x', a, (pair a).2 b⟩]
    have marked : ∀ e ∈ (t, x) :: l, moved e.1 := List.forall_mem_cons.2 ⟨u, h.marked⟩
    cases e : U (.inr (src (t, x), t)) with
    | some v =>
      rw [lazy_ask_some _ e, lazy_ask_some _ (same.symm.trans e)]
      exact ih v _ U U' ⟨h.ora, h.free, marked, List.forall_mem_cons.2 ⟨same, h.read⟩, fun t' c w m => h.name t' c w fun x' a =>
        m x' (List.mem_cons_of_mem _ a), fun t' c w m => h.place t' c w fun x' a => m x' (List.mem_cons_of_mem _ a)⟩
    | none =>
      rw [lazy_new _ e, lazy_new _ (same.symm.trans e), law (src (t, x)) (dst (t, x))]
      refine avg_le_avg fun v _ => ih v _ _ _ ⟨fun z => ?_, fun c t' w => ?_, marked, fun ⟨t', x'⟩ m => ?_, fun t' c w m => ?_,
        fun t' c w m => ?_⟩
      · rw [put_ne Sum.inl_ne_inr, put_ne Sum.inl_ne_inr, h.ora]
      · rw [put_ne fun x => w (by cases x; exact u), put_ne fun x => w (by cases x; exact u), h.free c t' w]
      · by_cases y : t' = t ∧ src (t', x') = src (t, x)
        · obtain ⟨rfl, y⟩ := y
          dsimp only
          rw [y, (ok _ m _ List.mem_cons_self rfl).1 y, put_self, put_self]
        · have off {a b : K} (z : (Sum.inr (a, t') : O ⊕ K × T) = .inr (b, t)) : t' = t ∧ a = b := by cases z; exact ⟨rfl, rfl⟩
          rw [put_ne fun z => y (off z), put_ne fun z => y ⟨(off z).1, (ok _ m _ List.mem_cons_self (off z).1).2 (off z).2⟩]
          exact h.read _ ((List.mem_cons.1 m).resolve_left fun z => y (by cases z; exact ⟨rfl, rfl⟩))
      · rw [put_ne fun y => m x (by cases y; exact List.mem_cons_self) (by cases y; rfl)]
        exact h.name t' c w fun x' a => m x' (List.mem_cons_of_mem _ a)
      · rw [put_ne fun y => m x (by cases y; exact List.mem_cons_self) (by cases y; rfl)]
        exact h.place t' c w fun x' a => m x' (List.mem_cons_of_mem _ a)
end Graupel.Reshare.Relabel
