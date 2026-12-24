import Refine.MoulinMajorityFull.Proof.PackedSumsCoordinator3
import Refine.MoulinMajorityFull.Proof.PackedSumsNewSpec
import Refine.MoulinMajorityFull.Proof.PackedSumsPoints2
import Refine.MoulinMajorityFull.Proof.PackedSumsTellDefs
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Finset

theorem tellsN_cntT (seats : List U8) (hsn : seats.Nodup) (ds : List ℕ) (dg D : ℕ) (dealer : U8) (i : ℕ)
    (hi : ds.getD i 0 = dealer.val) (s : ℕ) (hr : 0 < seats.length) :
    tellsN ds (seats.map (·.val)) dg D i s = cntT seats dg seats.length dealer s D := by
  unfold cntT tellsN
  rw [← List.countP_eq_length_filter, countP_range (fun g => seats.getD s 0#u8 ∈ tlAt seats dg seats.length dealer g),
    card_periodic hr _ (by intro g; unfold tlAt; rw [Nat.mod_mod]), List.length_map, sum_range_list]
  apply Finset.sum_congr rfl
  intro g0 hg0
  rw [Finset.mem_range] at hg0
  have e : (seats.map (·.val)).getD s 0 ∈ toldN (seats.map (·.val)) dg (ds.getD i 0) g0 ↔
      seats.getD s 0#u8 ∈ tlAt seats dg seats.length dealer g0 := by
    rw [hi, getD_val, ← mem_toldB_val _ hsn]
    unfold tlAt; rw [Nat.mod_eq_of_lt hg0]
  by_cases h : seats.getD s 0#u8 ∈ tlAt seats dg seats.length dealer g0
  · rw [if_pos (e.2 h), if_pos h]
  · rw [if_neg (fun x => h (e.1 x)), if_neg h]

def blockAt (f : ℕ → ℕ) (s : ℕ) : ℕ := ((List.range s).map f).sum

theorem blockAt_succ (f : ℕ → ℕ) (s : ℕ) : blockAt f (s + 1) = blockAt f s + f s := by
  unfold blockAt; rw [List.range_succ, List.map_append, List.sum_append]; simp

theorem blockAt_mono (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : blockAt f a ≤ blockAt f b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · rw [blockAt_succ]; have := ih (by omega); omega
    · have : a = b + 1 := by omega
      subst this; exact le_rfl

theorem block_inj (f : ℕ → ℕ) {s s' c c' : ℕ} (hc : c < f s) (hc' : c' < f s')
    (e : blockAt f s + c = blockAt f s' + c') : s = s' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h1 := blockAt_mono f (show s + 1 ≤ s' by omega)
    rw [blockAt_succ] at h1; omega
  · have h1 := blockAt_mono f (show s' + 1 ≤ s by omega)
    rw [blockAt_succ] at h1; omega

theorem count_before (P : ℕ → Bool) (D c : ℕ) (hc : c < ((List.range D).filter P).length) :
    ((List.range (((List.range D).filter P)[c])).filter P).length = c := by
  set Lf := (List.range D).filter P with hLf
  have hp : Lf.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hmem : Lf[c] ∈ Lf := List.getElem_mem hc
  have htk := filter_lt_take Lf hp c hc
  generalize hA : Lf[c] = a at hmem htk ⊢
  have hD : a < D := by rw [hLf] at hmem; exact List.mem_range.1 (List.mem_of_mem_filter hmem)
  have e1 : (List.range a).filter P = Lf.filter (fun x => decide (x < a)) := by
    rw [← range_filter_lt D _ hD.le, hLf, List.filter_filter, List.filter_filter]
    apply List.filter_congr; intro x _; rw [Bool.and_comm]
  rw [e1, htk, List.length_take]; omega

theorem block_list {β : Type} (E : List β) (r : ℕ) (cD : ℕ → ℕ) (B : ℕ → List β) (hB : ∀ s < r, (B s).length = cD s)
    (hE : E.length = blockAt cD r) (hv : ∀ s < r, ∀ c < cD s, ∀ h : blockAt cD s + c < E.length, ∀ h' : c < (B s).length,
      E[blockAt cD s + c] = (B s)[c]) :
    E = (List.range r).flatMap B := by
  have key : ∀ r' ≤ r, E.take (blockAt cD r') = (List.range r').flatMap B := by
    intro r' hr'
    induction r' with
    | zero => simp [blockAt]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ← ih (by omega), blockAt_succ]
      have hk : k < r := by omega
      rw [List.flatMap_singleton, ← List.take_append_drop (blockAt cD k) (E.take (blockAt cD k + cD k)),
        List.take_take, min_eq_left (by omega)]
      congr 1
      apply List.ext_getElem
      · have := blockAt_mono cD (show k + 1 ≤ r by omega)
        rw [blockAt_succ] at this
        simp [hB k hk]; omega
      · intro c h1 h2
        simp only [List.getElem_drop, List.getElem_take]
        exact hv k hk c (by rw [hB k hk] at h2; exact h2) _ h2
  have := key r le_rfl
  rwa [← hE, List.take_length] at this
end Refine.MoulinMajorityFull.Packed
