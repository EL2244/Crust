import Graupel.Proof.Top.OutBase
open Common.Hop
/-! # Cells that are read by name or at their place -/
noncomputable section
namespace Graupel.Reshare.Place
open Classical Function Common
open Common (Tab avg lazy_ask_some lazy_ask_none)
open Graupel.Out (note)
open Common.Hop.Rename (Matched)
section
variable {Z : Type} {V : Z → Type}
def put (U : Tab V) (z : Z) (v : V z) : Tab V := update U z (some v)
theorem put_self (U : Tab V) (z : Z) (v : V z) : put U z v z = some v := update_self ..
theorem put_ne {U : Tab V} {z y : Z} {v : V z} (h : y ≠ z) : put U z v y = U y := update_of_ne h ..
theorem lazy_new {ν : (z : Z) → PMF (V z)} {U : Tab V} {z : Z} (k : V z → Prog Z V Bool) (h : U z = none) :
    lazy ν (.ask z k) U true = avg (ν z) fun v => lazy ν (k v) (put U z v) true := by rw [lazy_ask_none _ h, bind_true]; rfl
end
variable {O T N P : Type} {W : O → Type} {Y : T → Type} (placed : T → Bool)

/-- An oracle, or a read that names an input, a name and a place. -/
abbrev Look (O T N P : Type) := O ⊕ T × N × P
abbrev Look.Ans (W : O → Type) (Y : T → Type) : Look O T N P → Type := Two W fun e => Y e.1
abbrev Cell (O T N P : Type) := O ⊕ (N ⊕ P) × T
abbrev Cell.Ans (W : O → Type) (Y : T → Type) : Cell O T N P → Type := Two W fun c => Y c.2
/-- The reads whose input has a place. -/
def mark : Look O T N P → Option (T × N × P) | .inl _ => none | .inr e => if placed e.1 then some e else none
def byName : (y : Look O T N P) → Prog (Cell O T N P) (Cell.Ans W Y) (y.Ans W Y)
  | .inl z => call (Sum.inl z) | .inr e => call (Sum.inr (Sum.inl e.2.1, e.1))
def byPlace : (y : Look O T N P) → Prog (Cell O T N P) (Cell.Ans W Y) (y.Ans W Y)
  | .inl z => call (Sum.inl z) | .inr e => call (Sum.inr (if placed e.1 then Sum.inr e.2.2 else Sum.inl e.2.1, e.1))
/-- The tables agree on what was read. -/
structure Agree (l : List (T × N × P)) (U U' : Tab (Cell.Ans (N := N) (P := P) W Y)) : Prop where
  ora : ∀ z, U (.inl z) = U' (.inl z)
  free : ∀ c t, ¬ placed t → U (.inr (c, t)) = U' (.inr (c, t))
  marked : ∀ e ∈ l, placed e.1
  read : ∀ t n o, (t, n, o) ∈ l → U (.inr (.inl n, t)) = U' (.inr (.inr o, t))
  name : ∀ t n, placed t → (∀ o, (t, n, o) ∉ l) → U (.inr (.inl n, t)) = none
  place : ∀ t o, placed t → (∀ n, (t, n, o) ∉ l) → U' (.inr (.inr o, t)) = none
variable (ν : (z : Cell O T N P) → PMF (z.Ans W Y))
abbrev tested (p : Prog (Look O T N P) (Look.Ans W Y) Bool) (l : List (T × N × P)) : Prog (Cell O T N P) (Cell.Ans W Y) Bool :=
  ((fun r => r.1 && decide (Matched r.2)) <$> p.serve (note (mark placed)) l).via byName
theorem tested_lost (p : Prog (Look O T N P) (Look.Ans W Y) Bool) (l U) (h : ¬ Matched l) : lazy ν (tested placed p l) U true = 0 := by
  induction p generalizing l U with
  | ret b => exact PMF.pure_apply_of_ne _ _ (by simp [h])
  | draw q k ih => exact (bind_true ..).trans (ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero.2 (.inr (ih b l U h)))
  | ask z k ih =>
    have h' : ¬ Matched ((mark placed z).toList ++ l) := fun m => h fun a x b y =>
      m a (List.mem_append_right _ x) b (List.mem_append_right _ y)
    have one (c) (f : Cell.Ans W Y c → z.Ans W Y) :
        lazy ν (.ask c fun y => tested placed (k (f y)) ((mark placed z).toList ++ l)) U true = 0 := by
      cases e : U c with
      | some v => rw [lazy_ask_some _ e]; exact ih _ _ U h'
      | none => rw [lazy_ask_none _ e, bind_true]; exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero.2 (.inr (ih _ _ _ h'))
    rcases z with z | e
    exacts [one (.inl z) id, one (.inr (.inl e.2.1, e.1)) id]
theorem renamed (law : ∀ c c' t, ν (.inr (c, t)) = ν (.inr (c', t))) (p : Prog (Look O T N P) (Look.Ans W Y) Bool) (l U U')
    (h : Agree placed l U U') : lazy ν (tested placed p l) U true ≤ lazy ν (p.via (byPlace placed)) U' true := by
  induction p generalizing l U U' with
  | ret b =>
    show PMF.pure (b && _) true ≤ PMF.pure b true
    cases b; exacts [le_rfl, (PMF.coe_le_one ..).trans_eq (PMF.pure_apply_self _).symm]
  | draw q k ih => exact (bind_true ..).trans_le ((avg_le_avg fun b _ => ih b l U U' h).trans_eq (bind_true ..).symm)
  | ask z k ih =>
    have plain (c) (f : Cell.Ans W Y c → z.Ans W Y) (same : U c = U' c) (off : ∀ x t, placed t → c ≠ .inr (x, t)) :
        lazy ν (.ask c fun y => tested placed (k (f y)) l) U true ≤ lazy ν (.ask c fun y => (k (f y)).via (byPlace placed)) U' true := by
      cases e : U c with
      | some v => rw [lazy_ask_some _ e, lazy_ask_some _ (same.symm.trans e)]; exact ih _ l U U' h
      | none =>
        rw [lazy_new _ e, lazy_new _ (same.symm.trans e)]
        have both (v) (y) (a : U y = U' y) : put U c v y = put U' c v y := by
          by_cases u : y = c
          · subst u; rw [put_self, put_self]
          · rw [put_ne u, put_ne u, a]
        refine avg_le_avg fun v _ => ih _ l _ _ ⟨fun z => both v _ (h.ora z), fun c t u => both v _ (h.free c t u), h.marked,
          fun t n o m => ?_, fun t n u m => ?_, fun t o u m => ?_⟩
        · rw [put_ne (off (.inl n) t (h.marked _ m)).symm, put_ne (off (.inr o) t (h.marked _ m)).symm, h.read t n o m]
        · rw [put_ne (off _ _ u).symm, h.name t n u m]
        · rw [put_ne (off _ _ u).symm, h.place t o u m]
    rcases z with z | ⟨t, n, o⟩
    · exact plain (.inl z) id (h.ora z) nofun
    by_cases u : placed t
    swap
    · show lazy ν (.ask (.inr (.inl n, t)) fun y => tested placed (k y) ((if placed t then some (t, n, o) else none).toList ++ l)) U true ≤
        lazy ν (.ask (.inr (if placed t then .inr o else .inl n, t)) fun y => (k y).via _) U' true
      rw [if_neg u, if_neg u]
      exact plain (.inr (.inl n, t)) id (h.free _ t u) fun x t' w e => u (by cases e; exact w)
    show lazy ν (.ask (.inr (.inl n, t)) fun y => tested placed (k y) ((if placed t then some (t, n, o) else none).toList ++ l)) U true ≤
      lazy ν (.ask (.inr (if placed t then .inr o else .inl n, t)) fun y => (k y).via _) U' true
    rw [if_pos u, if_pos u]
    by_cases ok : Matched ((t, n, o) :: l)
    swap
    · refine le_of_eq_of_le ?_ zero_le
      cases e : U (.inr (.inl n, t)) with
      | some v => rw [lazy_ask_some _ e]; exact tested_lost placed ν _ _ _ ok
      | none =>
        rw [lazy_ask_none _ e, bind_true]
        exact ENNReal.tsum_eq_zero.2 fun b => mul_eq_zero.2 (.inr (tested_lost placed ν _ _ _ ok))
    have same : U (.inr (.inl n, t)) = U' (.inr (.inr o, t)) := by
      by_cases m : (t, n, o) ∈ l
      · exact h.read t n o m
      · rw [h.name t n u fun o' m' => m (by
            obtain rfl : o = o' := (ok _ List.mem_cons_self _ (List.mem_cons_of_mem _ m') rfl).1 rfl
            exact m'),
          h.place t o u fun n' m' => m (by
            obtain rfl : n = n' := (ok _ List.mem_cons_self _ (List.mem_cons_of_mem _ m') rfl).2 rfl
            exact m')]
    have marked : ∀ e ∈ (t, n, o) :: l, placed e.1 := List.forall_mem_cons.2 ⟨u, h.marked⟩
    cases e : U (.inr (.inl n, t)) with
    | some v =>
      rw [lazy_ask_some _ e, lazy_ask_some _ (same.symm.trans e)]
      refine ih v _ U U' ⟨h.ora, h.free, marked, fun t' n' o' m => ?_, fun t' n' w m => h.name t' n' w fun o' x =>
        m o' (List.mem_cons_of_mem _ x), fun t' o' w m => h.place t' o' w fun n' x => m n' (List.mem_cons_of_mem _ x)⟩
      rcases List.mem_cons.1 m with x | m
      exacts [by cases x; exact same, h.read _ _ _ m]
    | none =>
      rw [lazy_new _ e, lazy_new _ (same.symm.trans e), law (.inl n) (.inr o)]
      refine avg_le_avg fun v _ => ih v _ _ _ ⟨fun z => ?_, fun c t' w => ?_, marked, fun t' n' o' m => ?_, fun t' n' w m => ?_,
        fun t' o' w m => ?_⟩
      · rw [put_ne Sum.inl_ne_inr, put_ne Sum.inl_ne_inr, h.ora]
      · rw [put_ne fun x => w (by cases x; exact u), put_ne fun x => w (by cases x; exact u), h.free c t' w]
      · by_cases x : t' = t ∧ n' = n
        · obtain ⟨rfl, rfl⟩ := x
          obtain rfl : o' = o := (ok _ m _ List.mem_cons_self rfl).1 rfl
          rw [put_self, put_self]
        · rw [put_ne fun y => x (by cases y; exact ⟨rfl, rfl⟩), put_ne fun y => x (by
            cases y; exact ⟨rfl, (ok _ m _ List.mem_cons_self rfl).2 rfl⟩)]
          exact h.read _ _ _ ((List.mem_cons.1 m).resolve_left fun y => x (by cases y; exact ⟨rfl, rfl⟩))
      · rw [put_ne fun y => m o (by cases y; exact List.mem_cons_self)]
        exact h.name t' n' w fun o' x => m o' (List.mem_cons_of_mem _ x)
      · rw [put_ne fun y => m n (by cases y; exact List.mem_cons_self)]
        exact h.place t' o' w fun n' x => m n' (List.mem_cons_of_mem _ x)
end Graupel.Reshare.Place
