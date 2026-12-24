import Mathlib
open Finset Classical
set_option linter.unusedSectionVars false
/-! The error recursion of Theorem 1 at descent depth 0, with race trials drawn in advance, and the counting step of Lemma 6(a). -/
namespace Race
variable {T : Type*} [DecidableEq T]
/-- values shown strictly before trial n -/
def seen (f : ℕ → Option (T × Bool)) (n : ℕ) : Finset T :=
  (range n).biUnion fun i => match f i with | some p => {p.1} | none => ∅
/-- Race(t) ends "own": (t,true) shows while fewer than K other values were seen -/
def Own (K : ℕ) (f : ℕ → Option (T × Bool)) (t : T) : Prop :=
  ∃ n, f n = some (t, true) ∧ ((seen f n).erase t).card < K
theorem own_card (K : ℕ) (f : ℕ → Option (T × Bool)) (S : Finset T)
    (h : ∀ t ∈ S, Own K f t) : S.card ≤ K := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  choose! n hn hc using h
  obtain ⟨t, ht, hmax⟩ := S.exists_max_image n hne
  have hsub : S.erase t ⊆ (seen f (n t)).erase t := by
    intro u hu
    rw [mem_erase] at hu ⊢
    refine ⟨hu.1, ?_⟩
    have hlt : n u < n t := by
      refine lt_of_le_of_ne (hmax u hu.2) fun e => hu.1 ?_
      have h1 := hn u hu.2
      rw [e, hn t ht] at h1
      simpa using h1.symm
    simp only [seen, mem_biUnion, mem_range]
    exact ⟨n u, hlt, by rw [hn u hu.2]; simp⟩
  have := card_le_card hsub
  have h2 := hc t ht
  rw [card_erase_of_mem ht] at this
  omega
end Race

namespace RaceRecursion
/-- mass of an event under finite weights -/
noncomputable def Pr {X : Type*} [Fintype X] (m : X → ℝ) (A : X → Prop) : ℝ :=
  ∑ x, if A x then m x else 0
section basic
variable {X : Type*} [Fintype X] {m : X → ℝ}
lemma Pr_nonneg (hm : ∀ x, 0 ≤ m x) (A : X → Prop) : 0 ≤ Pr m A :=
  sum_nonneg fun x _ => by split_ifs; exacts [hm x, le_rfl]
lemma Pr_mono (hm : ∀ x, 0 ≤ m x) {A B : X → Prop} (h : ∀ x, A x → B x) : Pr m A ≤ Pr m B :=
  sum_le_sum fun x _ => by
    by_cases a : A x
    · simp [a, h x a]
    · simp only [a, ite_false]; split_ifs; exacts [hm x, le_rfl]
lemma Pr_or (hm : ∀ x, 0 ≤ m x) (A B : X → Prop) :
    Pr m (fun x => A x ∨ B x) ≤ Pr m A + Pr m B := by
  unfold Pr; rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := hm x
  by_cases a : A x <;> by_cases b : B x <;> simp [a, b, this]
lemma Pr_union {I : Type*} (hm : ∀ x, 0 ≤ m x) (S : Finset I) (A : I → X → Prop) :
    Pr m (fun x => ∃ i ∈ S, A i x) ≤ ∑ i ∈ S, Pr m (A i) := by
  unfold Pr; rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have nn : ∀ i ∈ S, 0 ≤ (if A i x then m x else 0) := fun i _ => by
    split_ifs; exacts [hm x, le_rfl]
  split_ifs with h
  · obtain ⟨i, hi, a⟩ := h
    simpa [a] using single_le_sum nn hi
  · exact sum_nonneg nn
/-- if at most D of the events hold at once, masses sum to at most D times the union -/
lemma sum_Pr_le {I : Type*} (hm : ∀ x, 0 ≤ m x) (S : Finset I) (A : I → X → Prop) (D : ℕ)
    (hD : ∀ x, (S.filter fun i => A i x).card ≤ D) :
    ∑ i ∈ S, Pr m (A i) ≤ D * Pr m (fun x => ∃ i ∈ S, A i x) := by
  unfold Pr; rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD x) (hm x)
  · have : (S.filter fun i => A i x) = ∅ := filter_eq_empty_iff.2 fun i hi a => h ⟨i, hi, a⟩
    simp [this]
lemma Pr_prod {Y : Type*} [Fintype Y] (n : Y → ℝ) (A : X → Prop) (B : Y → Prop) :
    Pr (fun p : X × Y => m p.1 * n p.2) (fun p => A p.1 ∧ B p.2) = Pr m A * Pr n B := by
  unfold Pr; rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases a : A x <;> by_cases b : B y <;> simp [a, b]
end basic

/-- pure recursion: M_j <= M_(j+1) + c M_j on lo <= j < lo+n gives M_lo <= (1/(1-c))^n M_(lo+n) -/
theorem recursion (M : ℕ → ℝ) (c : ℝ) (hc : c < 1) (lo n : ℕ)
    (h : ∀ j, lo ≤ j → j < lo + n → M j ≤ M (j+1) + c * M j) :
    M lo ≤ (1/(1-c))^n * M (lo+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : 0 < 1 - c := by linarith
    have h1 := ih fun j a b => h j a (by omega)
    have h2 : M (lo+n) ≤ 1/(1-c) * M (lo+n+1) := by
      have := h (lo+n) (by omega) (by omega)
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h0]; linarith
    calc _ ≤ _ := h1
      _ ≤ (1/(1-c))^n * (1/(1-c) * M (lo+n+1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [pow_succ, mul_assoc]; rfl

/-- The experiment. W: main run with all Reads and Y calls. Z: the pre-drawn race sequences, one
per fork state, independent of W. S: fork states (state at a node's last query). O: bodies. -/
structure Game (W Z S O : Type*) [Fintype W] [Fintype Z] (K : ℕ) where
  mW : W → ℝ
  mZ : Z → ℝ
  hW : ∀ w, 0 ≤ mW w
  hZ : ∀ z, 0 ≤ mZ z
  hZ1 : ∑ z, mZ z = 1
  /-- U s: the run passes s, the run is accepted, the node is needed and NOT top -/
  U : S → W → Prop
  /-- state of the (first) parent; none if the parent is a top -/
  par : S → W → Option S
  par_U : ∀ s w p, U s w → par s w = some p → U p w
  /-- the run is accepted and Top returns no bodies -/
  sealFail : W → Prop
  /-- Read(s) returns a valid body -/
  getOK : S → W → Prop
  /-- A = Y^Get(parent) -/
  A : S → W → Option O
  /-- values whose race at s ends own; at most K -/
  own : S → Z → Finset O
  own_card : ∀ s z, (own s z).card ≤ K

variable {W Z S O : Type*} [Fintype W] [Fintype Z] [Fintype S] [Fintype O] {K : ℕ}
namespace Game
variable (G : Game W Z S O K) (al : ℝ)
def m (p : W × Z) : ℝ := G.mW p.1 * G.mZ p.2
lemma hm (p : W × Z) : 0 ≤ G.m p := mul_nonneg (G.hW _) (G.hZ _)
/-- heavy: some pi_o >= al P -/
def heavy (s : S) : Prop :=
  ∃ o, al * Pr G.mW (G.U s) ≤ Pr G.mW (fun w => G.U s w ∧ G.A s w = some o)
def parOK (s : S) (w : W) : Prop :=
  match G.par s w with | none => ¬ G.sealFail w | some p => G.getOK p w
def E1 (p : W × Z) : Prop := G.sealFail p.1
def E2 (p : W × Z) : Prop := ∃ s, G.U s p.1 ∧ G.heavy al s ∧ ¬ G.getOK s p.1
def E3 (p : W × Z) : Prop := ∃ s, G.U s p.1 ∧ G.parOK s p.1 ∧ G.A s p.1 = none
def E4 (p : W × Z) : Prop := ∃ s o, G.U s p.1 ∧ G.A s p.1 = some o ∧ o ∉ G.own s p.2
/-- E = seal fails, or Read fails at a heavy node, or Get ok and Y fails, or a race ends many -/
def E (p : W × Z) : Prop := G.E1 p ∨ G.E2 al p ∨ G.E3 p ∨ G.E4 p
/-- some Get (Read, or Top at a top) fails -/
def Fail (p : W × Z) : Prop := G.sealFail p.1 ∨ ∃ s, G.U s p.1 ∧ ¬ G.getOK s p.1
def ownEv (s : S) (p : W × Z) : Prop := ∃ o, (G.U s p.1 ∧ G.A s p.1 = some o) ∧ o ∈ G.own s p.2

lemma marg (B : W → Prop) : Pr G.m (fun p => B p.1) = Pr G.mW B := by
  have := Pr_prod (m := G.mW) G.mZ B (fun _ => True)
  have h1 : Pr G.mZ (fun _ => True) = 1 := by simp [Pr, G.hZ1]
  rw [h1, mul_one] at this
  rw [← this]; simp only [and_true]; rfl
/-- light step: sum_o pi_o Pr[own o] <= K al P -/
theorem light_step (hal : 0 ≤ al) (s : S) (hs : ¬ G.heavy al s) :
    Pr G.m (G.ownEv s) ≤ K * al * Pr G.m (fun p => G.U s p.1) := by
  rw [marg]
  have hP := Pr_nonneg G.hW (G.U s)
  have h1 := Pr_union G.hm univ
    (fun o (p : W × Z) => (G.U s p.1 ∧ G.A s p.1 = some o) ∧ o ∈ G.own s p.2)
  have h2 := sum_Pr_le G.hZ univ (fun o z => o ∈ G.own s z) K (fun z => by
    simpa using G.own_card s z)
  have h3 : Pr G.mZ (fun z => ∃ o ∈ (univ : Finset O), o ∈ G.own s z) ≤ 1 := by
    refine (Pr_mono G.hZ (B := fun _ => True) fun _ _ => trivial).trans ?_
    simp [Pr, G.hZ1]
  calc _ ≤ _ := Pr_mono G.hm fun p ⟨o, h⟩ => ⟨o, mem_univ o, h⟩
    _ ≤ _ := h1
    _ ≤ ∑ o, al * Pr G.mW (G.U s) * Pr G.mZ (fun z => o ∈ G.own s z) := by
        refine sum_le_sum fun o _ => ?_
        refine (Pr_prod (m := G.mW) G.mZ (fun w => G.U s w ∧ G.A s w = some o)
          (fun z => o ∈ G.own s z)).le.trans ?_
        exact mul_le_mul_of_nonneg_right (le_of_lt (not_le.1 fun h => hs ⟨o, h⟩))
          (Pr_nonneg G.hZ _)
    _ = al * Pr G.mW (G.U s) * ∑ o, Pr G.mZ (fun z => o ∈ G.own s z) := by rw [mul_sum]
    _ ≤ al * Pr G.mW (G.U s) * K := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) K]
    _ = _ := by ring
/-- off E, a needed node whose parent is top or heavy has its race end own -/
lemma own_of (p : W × Z) (hE : ¬ G.E al p) (s : S) (hU : G.U s p.1)
    (hp : ∀ q, G.par s p.1 = some q → G.heavy al q) : G.ownEv s p := by
  simp only [E, E1, E2, E3, E4, not_or, not_exists, not_and, not_not] at hE
  obtain ⟨e1, e2, e3, e4⟩ := hE
  have ok : G.parOK s p.1 := by
    unfold parOK
    rcases h : G.par s p.1 with _ | q
    · exact e1
    · exact e2 q (G.par_U s _ q hU h) (hp q h)
  rcases h : G.A s p.1 with _ | o
  · exact absurd h (e3 s hU ok)
  · exact ⟨o, ⟨hU, h⟩, e4 s o hU h⟩
lemma fail_sub (p : W × Z) (h : G.Fail p) : G.E al p ∨ ∃ s, G.U s p.1 ∧ ¬ G.heavy al s := by
  rcases h with h | ⟨s, hU, h⟩
  · exact .inl (.inl h)
  · by_cases hv : G.heavy al s
    · exact .inl (.inr (.inl ⟨s, hU, hv, h⟩))
    · exact .inr ⟨s, hU, hv⟩
/-- union of own events over a set T of light states, at most D of them needed at once -/
lemma own_union (hal : 0 ≤ al) (T : Finset S) (hT : ∀ s ∈ T, ¬ G.heavy al s) (D : ℕ)
    (hD : ∀ w, (T.filter fun s => G.U s w).card ≤ D) :
    Pr G.m (fun p => ∃ s ∈ T, G.ownEv s p) ≤ K * al * D * Pr G.m (fun p => ∃ s ∈ T, G.U s p.1) := by
  calc _ ≤ _ := Pr_union G.hm T G.ownEv
    _ ≤ ∑ s ∈ T, K * al * Pr G.m (fun p => G.U s p.1) :=
        sum_le_sum fun s hs => G.light_step al hal s (hT s hs)
    _ = K * al * ∑ s ∈ T, Pr G.m (fun p => G.U s p.1) := by rw [mul_sum]
    _ ≤ K * al * (D * _) := mul_le_mul_of_nonneg_left
        (sum_Pr_le G.hm T (fun s p => G.U s p.1) D fun p => hD p.1) (by positivity)
    _ = _ := by ring

/-- M_j = Pr[E, or some needed light node has height ≥ j] -/
noncomputable def M (h : S → ℕ) (j : ℕ) : ℝ :=
  Pr G.m fun p => G.E al p ∨ ∃ s, G.U s p.1 ∧ ¬ G.heavy al s ∧ j ≤ h s
theorem step (hal : 0 ≤ al) (h : S → ℕ)
    (hpar : ∀ s w q, G.U s w → G.par s w = some q → h s < h q)
    (hdis : ∀ s t w, G.U s w → G.U t w → h s = h t → s = t) (j : ℕ) :
    G.M al h j ≤ G.M al h (j+1) + K * al * G.M al h j := by
  set T : Finset S := univ.filter fun s => ¬ G.heavy al s ∧ h s = j with hTd
  have hu := G.own_union al hal T (fun s hs => (mem_filter.1 hs).2.1) 1 (fun w => by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [hTd, mem_filter, mem_univ, true_and] at ha hb
    exact hdis a b w ha.2 hb.2 (ha.1.2.trans hb.1.2.symm))
  have hL : Pr G.m (fun p => ∃ s ∈ T, G.U s p.1) ≤ G.M al h j :=
    Pr_mono G.hm fun p ⟨s, hs, hU⟩ =>
      .inr ⟨s, hU, (mem_filter.1 hs).2.1, (mem_filter.1 hs).2.2.ge⟩
  have hsplit : G.M al h j ≤ G.M al h (j+1) + Pr G.m (fun p => ∃ s ∈ T, G.ownEv s p) := by
    refine le_trans (Pr_mono G.hm fun p hp => ?_) (Pr_or G.hm _ _)
    by_cases h1 : G.E al p ∨ ∃ s, G.U s p.1 ∧ ¬ G.heavy al s ∧ j + 1 ≤ h s
    · exact .inl h1
    · rw [not_or] at h1
      obtain ⟨s, hU, hl, hj⟩ := hp.resolve_left h1.1
      have hj' : h s = j := by
        by_contra hne; exact h1.2 ⟨s, hU, hl, by omega⟩
      refine .inr ⟨s, by simp [hTd, hl, hj'], G.own_of al p h1.1 s hU fun q hq => ?_⟩
      by_contra hq'
      exact h1.2 ⟨q, G.par_U s _ q hU hq, hq', by have := hpar s _ q hU hq; omega⟩
  have : (0:ℝ) ≤ K * al := by positivity
  simp only [Nat.cast_one, mul_one] at hu
  nlinarith
/-- Error part: path form; non-top heights lie in [lo, lo+n); n = d-1 for lo = 1 -/
theorem path_error_bound (hal : 0 ≤ al) (hK : K * al < 1) (h : S → ℕ) (lo n : ℕ)
    (hrange : ∀ s w, G.U s w → lo ≤ h s ∧ h s < lo + n)
    (hpar : ∀ s w q, G.U s w → G.par s w = some q → h s < h q)
    (hdis : ∀ s t w, G.U s w → G.U t w → h s = h t → s = t) :
    Pr G.m G.Fail ≤ (1/(1 - K * al))^n * Pr G.m (G.E al) := by
  have r := recursion (G.M al h) _ hK lo n fun j _ _ => G.step al hal h hpar hdis j
  have a : Pr G.m G.Fail ≤ G.M al h lo := Pr_mono G.hm fun p hp =>
    (G.fail_sub al p hp).imp id fun ⟨s, hU, hl⟩ => ⟨s, hU, hl, (hrange s _ hU).1⟩
  have b : G.M al h (lo+n) ≤ Pr G.m (G.E al) := Pr_mono G.hm fun p hp =>
    hp.elim id fun ⟨s, hU, _, hj⟩ => absurd (hrange s _ hU).2 (by omega)
  have : 0 < 1 - K * al := by linarith
  exact a.trans (r.trans (mul_le_mul_of_nonneg_left b (by positivity)))
theorem path_error_bound_d (hal : 0 ≤ al) (hK : K * al < 1) (h : S → ℕ) (d : ℕ)
    (hrange : ∀ s w, G.U s w → 1 ≤ h s ∧ h s < d)
    (hpar : ∀ s w q, G.U s w → G.par s w = some q → h s < h q)
    (hdis : ∀ s t w, G.U s w → G.U t w → h s = h t → s = t) :
    Pr G.m G.Fail ≤ (1/(1 - K * al))^(d-1) * Pr G.m (G.E al) :=
  G.path_error_bound al hal hK h 1 (d-1) (fun s w hU => by have := hrange s w hU; omega) hpar hdis
/-- Height-free form: at most D needed nodes per run, par acyclic (rank may depend on the
run). Bounds Pr[E or some needed node is light], hence that light event and Pr[some Get fails]. -/
theorem needed_nodes_M (hal : 0 ≤ al) (D : ℕ) (hK : K * al * D < 1) (rk : W → S → ℕ)
    (hpar : ∀ s w q, G.U s w → G.par s w = some q → rk w s < rk w q)
    (hD : ∀ w, (univ.filter fun s => G.U s w).card ≤ D) :
    Pr G.m (fun p => G.E al p ∨ ∃ s, G.U s p.1 ∧ ¬ G.heavy al s)
      ≤ Pr G.m (G.E al) / (1 - K * al * D) := by
  set T : Finset S := univ.filter fun s => ¬ G.heavy al s with hTd
  have hu := G.own_union al hal T (fun s hs => (mem_filter.1 hs).2) D (fun w =>
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hD w))
  set Mx := Pr G.m (fun p => G.E al p ∨ ∃ s, G.U s p.1 ∧ ¬ G.heavy al s)
  have hL : Pr G.m (fun p => ∃ s ∈ T, G.U s p.1) ≤ Mx :=
    Pr_mono G.hm fun p ⟨s, hs, hU⟩ => .inr ⟨s, hU, (mem_filter.1 hs).2⟩
  have hsplit : Mx ≤ Pr G.m (G.E al) + Pr G.m (fun p => ∃ s ∈ T, G.ownEv s p) := by
    refine le_trans (Pr_mono G.hm fun p hp => ?_) (Pr_or G.hm _ _)
    by_cases h1 : G.E al p
    · exact .inl h1
    · obtain ⟨s0, hU0, hl0⟩ := hp.resolve_left h1
      obtain ⟨s, hs, hmax⟩ := (T.filter fun s => G.U s p.1).exists_max_image (rk p.1)
        ⟨s0, by simp [hTd, hU0, hl0]⟩
      have hs' := mem_filter.1 hs
      refine .inr ⟨s, hs'.1, G.own_of al p h1 s hs'.2 fun q hq => ?_⟩
      by_contra hq'
      have := hmax q (by simp [hTd, hq', G.par_U s _ q hs'.2 hq])
      have := hpar s _ q hs'.2 hq
      omega
  have : (0:ℝ) ≤ K * al * D := by positivity
  rw [le_div_iff₀ (by linarith)]
  nlinarith
theorem needed_nodes (hal : 0 ≤ al) (D : ℕ) (hK : K * al * D < 1) (rk : W → S → ℕ)
    (hpar : ∀ s w q, G.U s w → G.par s w = some q → rk w s < rk w q)
    (hD : ∀ w, (univ.filter fun s => G.U s w).card ≤ D) :
    Pr G.m G.Fail ≤ Pr G.m (G.E al) / (1 - K * al * D) :=
  (Pr_mono G.hm (G.fail_sub al)).trans (G.needed_nodes_M al hal D hK rk hpar hD)
end Game

/-- the field own_card is met by real races -/
theorem race_own (F : S → Z → ℕ → Option (O × Bool)) (s : S) (z : Z) :
    (univ.filter fun o => Race.Own K (F s z) o).card ≤ K :=
  Race.own_card K _ _ fun _ h => (mem_filter.1 h).2
/-- Tightness example: K=1, D children; also shows the hypotheses of needed_nodes_M are satisfiable -/
noncomputable def tight (D : ℕ) (al : ℝ) (hal : 0 < al) : Game (Option (Fin D)) Unit (Fin D) Unit 1 where
  mW w := (if w = none then 1 else al) / (1 + D * al)
  mZ _ := 1
  hW w := by split_ifs <;> positivity
  hZ _ := zero_le_one
  hZ1 := by simp
  U s w := w = none ∨ w = some s
  par _ _ := none
  par_U := by simp
  sealFail _ := False
  getOK _ _ := False
  A _ w := w.map fun _ => ()
  own _ _ := {()}
  own_card := by simp
theorem tight_spec (D : ℕ) (hD : 0 < D) (al : ℝ) (hal : 0 < al) :
    let G := tight D al hal
    (∑ w, G.mW w = 1) ∧ (∀ s w q, G.par s w ≠ some q) ∧
    (∀ w, (univ.filter fun s => G.U s w).card ≤ D) ∧
    Pr G.m G.Fail = 1 ∧ Pr G.m (G.E al) = 1 / (1 + D * al) := by
  intro G
  have p : (0:ℝ) < 1 + D * al := by positivity
  have tot : ∑ w, G.mW w = 1 := by
    simp [G, tight, Fintype.sum_option]; field_simp
  have light : ∀ s, ¬ G.heavy al s := fun s ⟨o, h⟩ => by
    simp [G, tight, Pr, Fintype.sum_option] at h
    field_simp at h; linarith
  refine ⟨tot, by simp [G, tight], fun w => (card_le_univ _).trans (by simp), ?_, ?_⟩
  · have : G.Fail = fun p => (fun _ => True) p.1 := by
      ext ⟨w, z⟩; rcases w with _ | i
      · simpa [Game.Fail, G, tight] using ⟨⟨0, hD⟩⟩
      · simp [Game.Fail, G, tight]
    rw [this]; refine (G.marg fun _ => True).trans ?_; simpa [Pr] using tot
  · have : G.E al = fun p => (fun w => w = none) p.1 := by
      ext ⟨w, z⟩
      simp only [Game.E, Game.E2, light, false_and, and_false, exists_false, false_or]
      rcases w with _ | i
      · simpa [Game.E1, Game.E3, Game.E4, Game.parOK, G, tight] using ⟨⟨0, hD⟩⟩
      · simp [Game.E1, Game.E3, Game.E4, Game.parOK, G, tight]
    rw [this]; refine (G.marg fun w => w = none).trans ?_; simp [Pr, G, tight]
end RaceRecursion
#print axioms RaceRecursion.recursion
#print axioms RaceRecursion.Game.step
#print axioms RaceRecursion.Game.path_error_bound_d
#print axioms RaceRecursion.Game.needed_nodes
#print axioms RaceRecursion.race_own
#print axioms RaceRecursion.tight_spec
