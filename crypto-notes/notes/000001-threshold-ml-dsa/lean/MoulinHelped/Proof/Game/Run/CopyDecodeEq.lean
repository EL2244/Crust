import MoulinHelped.Proof.AlgJudgeDecode
import MoulinHelped.Proof.Game.Run.CopyDealEq
import MoulinHelped.Proof.Game.Run.CopyDecode
import MoulinHelped.Proof.Game.Run.CopyFitEq
namespace MoulinHelped
open Finset Polynomial
variable {K : Type}

variable [_root_.Field K] [DecidableEq K]
omit [DecidableEq K] in
theorem rd_tab_fun {N : ℕ} (g : ℕ → K) (h : ∀ c, N < c → g c = 0) : rd (tab (N + 1) g) = g := by
  funext c; rw [rd_tab]; split_ifs with hc
  · rfl
  · exact (h c (by omega)).symm
theorem rd_past {α : Type} [Zero α] {a : Array α} {c : ℕ} (h : a.size ≤ c) : rd a c = 0 := by
  simp [rd, Array.getD, show ¬ c < a.size by omega]
theorem solveStepC_eq (N k : ℕ) (st : List (Array K) × List (ℕ × Array K)) (h1 : ∀ r ∈ st.1, r.size ≤ N + 1)
    (h2 : ∀ d ∈ st.2, d.2.size ≤ N + 1) : let s := solveStepC (·⁻¹) N k st
    (s.1.map rd, s.2.map fun d => (d.1, rd d.2)) = Judge.solveStep k (st.1.map rd, st.2.map fun d => (d.1, rd d.2)) ∧
      (∀ r ∈ s.1, r.size ≤ N + 1) ∧ ∀ d ∈ s.2, d.2.size ≤ N + 1 := by
  have hf (p : Judge.Row K → Bool) (hp : ∀ r, p r = true ↔ r k ≠ 0) : st.1.find? (p ∘ rd) = st.1.find? fun row => rd row k ≠ 0 := by
    congr 1; funext r; rw [Bool.eq_iff_iff, Function.comp_apply, hp]; simp
  unfold solveStepC Judge.solveStep
  dsimp only
  rw [List.find?_map, hf _ fun r => by simp]
  cases e : st.1.find? fun row => rd row k ≠ 0 with
  | none => exact ⟨rfl, h1, h2⟩
  | some row0 =>
    have h0 := h1 row0 (List.mem_of_find?_eq_some e)
    have hr : rd (tab (N + 1) fun c => (rd row0 k)⁻¹ * rd row0 c) = (rd row0 k)⁻¹ • rd row0 :=
      rd_tab_fun _ fun c hc => by rw [rd_past (a := row0) (c := c) (by omega), mul_zero]
    have hl (x : Array K) (hx : x.size ≤ N + 1) : rd (tab (N + 1) fun c => rd x c - rd x k *
        rd (tab (N + 1) fun c => (rd row0 k)⁻¹ * rd row0 c) c) = rd x - rd x k • (rd row0 k)⁻¹ • rd row0 := by
      rw [hr]
      exact rd_tab_fun _ fun c hc => by
        simp [rd_past (a := row0) (c := c) (by omega), rd_past (a := x) (c := c) (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Option.map_some, List.map_map, List.map_append, List.map_singleton, Function.comp_def]
      refine congrArg₂ Prod.mk (List.map_congr_left fun x hx => hl x (h1 x hx)) (congrArg₂ (· ++ ·)
        (List.map_congr_left fun d hd => congrArg (d.1, ·) (hl d.2 (h2 d hd))) (congrArg (fun z => [(k, z)]) hr))
    · intro r hr; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr; simp
    · intro d hd
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd; simp
      · rw [List.mem_singleton.1 hd]; simp
theorem solveC_eq {N : ℕ} {rows : List (Array K)} (h : ∀ r ∈ rows, r.size ≤ N + 1) {z : ℕ → K}
    (hz : Judge.solve N (rows.map rd) = some z) : ∃ y, solveC (·⁻¹) N rows = some y ∧ ∀ k < N, rd y k = z k := by
  have hI (m : ℕ) : let s := (List.range m).foldl (fun st k => solveStepC (·⁻¹) N k st) (rows, [])
      (s.1.map rd, s.2.map fun d => (d.1, rd d.2)) = Judge.solveRun m (rows.map rd) ∧
        (∀ r ∈ s.1, r.size ≤ N + 1) ∧ ∀ d ∈ s.2, d.2.size ≤ N + 1 := by
    induction m with
    | zero => exact ⟨rfl, h, by simp⟩
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, Judge.solveRun_succ, ← ih.1]
      exact solveStepC_eq N m _ ih.2.1 ih.2.2
  have e := (hI N).1
  unfold Judge.solve at hz
  unfold solveC
  dsimp only at hz e ⊢
  rw [← e] at hz
  split_ifs at hz with hc
  obtain rfl := Option.some.inj hz
  rw [if_pos]
  · refine ⟨_, rfl, fun k hk => ?_⟩
    rw [rd_tab, if_pos hk]
    dsimp only
    rw [List.find?_map, Option.map_map]
    congr!
  · simp only [List.all_eq_true, decide_eq_true_eq]
    intro r hr c hc'
    by_contra hne
    exact hc ⟨rd r, List.mem_map_of_mem hr, c, by simpa using hc', hne⟩
theorem coefK_eq (n : ℕ) (pts : List (K × K)) {k : ℕ} (hk : k < n) : rd (coefK (·⁻¹) n pts) k = (Judge.coefficients pts).coeff k := by
  have hb (a : K) (l : List K) (c : K[X]) : l.foldl (fun c b => C (a - b)⁻¹ * ((X - C b) * c)) c =
      (l.map fun b => C (a - b)⁻¹ * (X - C b)).prod * c := by
    induction l generalizing c with
    | nil => simp
    | cons b l ih => rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]; ring
  unfold coefK Judge.coefficients
  dsimp only
  rw [rd_tab, if_pos hk, foldl_add_eq, zero_add, List.map_map, ← lcoeff_apply, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun p _ => ?_)
  simp only [Function.comp_def, lcoeff_apply, coeff_C_mul, basisC_coeff _ _ _ _ _ hk, Judge.basisPoly, hb, mul_one, id]
  congr!
theorem candidateC_eq {pts : List (K × K)} {f : ℕ} {A : K[X]} (h : Judge.decodePoints pts f = some A) :
    ∃ c, candidateC (·⁻¹) pts f = some c ∧ ∀ k ≤ f, rd c k = A.coeff k := by
  unfold Judge.decodePoints at h
  split_ifs at h with h1
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  next z hz =>
  split_ifs at h with h2
  obtain rfl := Option.some.inj h
  have hrows : (pts.map fun p => bwRowC f ((pts.length - f - 1) / 2) p.1 p.2).map rd =
      pts.map fun p => Judge.bwRow f ((pts.length - f - 1) / 2) p.1 p.2 := by
    rw [List.map_map]
    refine List.map_congr_left fun p _ => funext fun c => ?_
    simp only [Function.comp_def, bwRowC, rd_tab, Judge.bwRow]
    split_ifs <;> first | rfl | omega
  rw [← hrows] at hz
  obtain ⟨y, hy, hyz⟩ := solveC_eq (fun r hr => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hr; simp [bwRowC]) hz
  unfold candidateC
  dsimp only
  rw [hy]
  refine ⟨_, rfl, fun k hk => ?_⟩
  rw [coefK_eq _ _ (Nat.lt_succ_of_le hk)]
  congr 3
  refine congrArg _ (List.filter_congr fun p _ => ?_)
  rw [foldl_add_eq, zero_add, sum_range_list, sum_congr rfl fun r hr => by rw [hyz _ (by have := mem_range.1 hr; omega)]]
  simp [eval_finsetSum]
end MoulinHelped
