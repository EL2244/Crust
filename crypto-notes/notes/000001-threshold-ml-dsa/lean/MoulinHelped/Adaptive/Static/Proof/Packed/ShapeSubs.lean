-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.ShapeSubs`.
import MoulinHelped.Adaptive.Static.Proof.Packed.SizePlaces
open Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G}

variable (t) in
def plainSub (n : ℕ) : Submodule Fp Affine where
  carrier := {x | Plain t n x}
  add_mem' := fun {x y} hx hy v v' h => by show x v' + y v' = x v + y v; rw [hx v v' h, hy v v' h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c x hx v v' h => by show c • x v' = c • x v; rw [hx v v' h]
variable (t) in
def keptSub (n : ℕ) : Submodule Fp Affine where
  carrier := {x | KeptOnly t n x}
  add_mem' := fun {x y} hx hy v v' h => by show x v' + y v' = x v + y v; rw [hx v v' h, hy v v' h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c x hx v v' h => by show c • x v' = c • x v; rw [hx v v' h]

theorem one_plain (n : ℕ) : (1 : Affine) ∈ plainSub t n := fun _ _ _ => rfl
theorem one_kept (n : ℕ) : (1 : Affine) ∈ keptSub t n := fun _ _ _ => rfl
theorem plain_mono {n n' : ℕ} (h : n ≤ n') : plainSub t n ≤ plainSub t n' :=
  fun _ hx v v' e => hx v v' fun e' he' hr => e e' (he'.trans_le h) hr
theorem kept_mono {n n' : ℕ} (h : n ≤ n') : keptSub t n ≤ keptSub t n' :=
  fun _ hx v v' e => hx v v' fun e' he' hr => e e' (he'.trans_le h) hr
theorem cell_plain {e n : ℕ} (h : e < n) (h' : e < top t false ∨ (count t false).1 ≤ e) : cell false e ∈ plainSub t n :=
  fun _ _ hv => hv e h h'
theorem cell_kept {e n : ℕ} (h : e < n) (h' : e < top t true ∨ (count t true).1 ≤ e) : cell true e ∈ keptSub t n :=
  fun _ _ hv => hv e h (h'.imp_right .inr)
theorem cell_guard {e n : ℕ} (h : e < t.macCount.1) (hn : (count t true).1 ≤ n) : cell true (mid t + e) ∈ keptSub t n :=
  have := mid_eq (t := t)
  fun _ _ hv => hv _ (by omega) (.inr (.inl (by omega)))

variable (F : Facts t)
include F

omit F in
theorem a_plain {m n : ℕ} (hm : m < start t 11) (hn : rest t false + m < n) : plainValue t m ∈ plainSub t n :=
  cell_plain hn (.inl (by rw [top_false]; omega))
omit F in
theorem given_plain {n g : ℕ} (h3 : 3 ≤ n) (hg : g < gives t false n) : given t false n g ∈ plainSub t (place t false (n + 1)) := by
  refine cell_plain (by rw [place_succ]; omega) (.inr ?_)
  have := place_mono t false h3
  rw [place_3] at this; omega
omit F in
theorem out_plain {n j : ℕ} (hn : 4 ≤ n ∧ n ≤ 10) (hj : j < zeroed t n) : out t n j ∈ plainSub t (place t false (n + 1)) := by
  have hs : start t n + j < start t 11 := by
    have e := start_succ t (n := n) (by omega)
    have : start t (n + 1) ≤ start t 11 :=
      Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))
    omega
  refine Submodule.add_mem _ (a_plain hs ?_) (given_plain (by omega) ?_)
  · have := place_mono t false (show 3 ≤ n + 1 by omega)
    rw [place_3] at this
    have : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
    omega
  · rw [gives_false, if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), if_pos hn]
    split_ifs <;> omega
omit F in
theorem sign_plain {w : Fp} {m : ℕ} (hm : m < roots t) :
    (sign t w m).1 ∈ plainSub t (place t false 4) ∧ (sign t w m).2 ∈ plainSub t (place t false 4) := by
  have hr : roots t ≤ start t 11 := by rw [start_11]; unfold roots; omega
  constructor
  · refine Submodule.smul_mem _ _ (a_plain (by omega) ?_)
    have : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
    rw [place_false_4]; omega
  · have := given_plain (t := t) (n := 3) (g := roots t + m) le_rfl (by rw [gives_false]; simp; omega)
    rw [show (3 : ℕ) + 1 = 4 from rfl] at this
    exact this
theorem Facts.mixed_plain {p : ℕ} (hp : p < polysPerVector t) : mixed t p ∈ plainSub t (place t false 6) := by
  refine Submodule.add_mem _ (cell_plain ?_ (.inl ?_)) (given_plain (by norm_num) (by rw [gives_false]; simp; omega))
  · have := F.mixAt_lt hp
    have : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
    rw [place_false_6]; omega
  · have := F.mixAt_lt hp; rw [top_false]; omega

theorem Facts.tie_kept {n s m : ℕ} (hn : n < 11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (hs : s < t.slots) (hm : (count t true).1 ≤ m) :
    cell true (tieAt t n s) ∈ keptSub t m := by
  have := F.tieAt_lt hn hs
  have : top t true = rest t true + 2816 + 256 * t.attempts := rfl
  have := count_true (t := t)
  exact cell_kept (by omega) (.inl (by omega))
theorem Facts.nx_kept (r : Broadcast G) {p s : ℕ} (hp : p < polysPerVector t) (hs : s < t.slots) : nonceSlot t r p s ∈ keptSub t (place t true 7) := by
  have h6 := F.tiedOf6 r p
  refine Submodule.add_mem _ (F.tie_kept (by omega) hs (by rw [place_true_7]; omega)) (cell_kept ?_ (.inr ?_))
  · have : t.slots * p + s < t.slots * polysPerVector t := by
      have : t.slots * (p + 1) ≤ t.slots * polysPerVector t := Nat.mul_le_mul_left _ hp
      rw [Nat.mul_succ] at this; omega
    show place t true 6 + (t.slots * p + s) < place t true 7
    rw [place_true_6, place_true_7]; omega
  · show (count t true).1 ≤ place t true 6 + (t.slots * p + s)
    rw [place_true_6]; omega
omit F in
theorem kept_kept {m n : ℕ} (hm : m < 2816 + 256 * t.attempts) (hn : (count t true).1 ≤ n) : keptValue t m ∈ keptSub t n := by
  have : top t true = rest t true + 2816 + 256 * t.attempts := rfl
  have := count_true (t := t)
  exact cell_kept (by omega) (.inl (by omega))
end MoulinHelped.Adaptive.Packed
