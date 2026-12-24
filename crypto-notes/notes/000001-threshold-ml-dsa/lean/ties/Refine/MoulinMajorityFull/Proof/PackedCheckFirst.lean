import Refine.MoulinMajorityFull.Proof.PackedCheckFold
open Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Finset Moulin.Proof MoulinMajority

def Run.x' (q : Run) (c : ℕ) (e : ℕ) : Kp :=
  if e < q.x.length then q.x.getD e 0 else if e = q.x.length then q.rest
  else if e ≤ q.x.length + c then q.mixes (e - q.x.length - 1) else 0
def Run.y' (q : Run) (e : ℕ) : Fp := if e < q.y.length then q.y.getD e 0 else if e = q.y.length then 1 else 0

theorem c_pos {G : Setup} {t : MoulinMajority.Task G} (hk : 0 < t.slots) : 0 < polysPerUnit t := by
  unfold polysPerUnit ceilDiv
  exact Nat.div_pos (by omega) hk

theorem sum_mod {c U i : ℕ} (hi : i < c) (g : ℕ → Kp) :
    ∑ m ∈ (range (c * U)).filter (· % c = i), g m = ∑ u ∈ range U, g (c * u + i) := by
  have hc : 0 < c := by omega
  refine (Finset.sum_nbij' (fun u => c * u + i) (fun m => m / c) ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro u hu
    have hu : u < U := Finset.mem_range.1 hu
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by nlinarith), ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  · intro m hm
    have hm := (Finset.mem_filter.1 hm).1
    exact Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hc).2 (by rw [mul_comm]; exact Finset.mem_range.1 hm))
  · intro u _
    show (c * u + i) / c = u
    rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hi, add_zero]
  · intro m hm
    have hm := (Finset.mem_filter.1 hm).2
    show c * (m / c) + i = m
    rw [← hm, Nat.div_add_mod]

section
variable {G : Setup} {t : MoulinMajority.Task G} {V : View} {v : Dealt} {l : List SlotRelation} {keeps : Bool}

theorem zip_base {β : Type} (h : Reads V t v l keeps) (g : List (Fp × Fp) × Fp → ℕ → β) :
    (V.flat t.slots).zipIdx.map (fun y => g (Cl.base y.1) y.2) = l.zipIdx.map (fun y => g (clBase v y.1) y.2) := by
  have e := congrArg (fun L => (List.zipIdx L).map fun y => g y.1 y.2) h.claims
  simpa [List.zipIdx_map, List.map_map, Function.comp_def] using e

theorem zip_low {β : Type} (h : Reads V t v l keeps) (hk : keeps = true)
    (g : List (Fp × Fp) × Fp × (ℕ → Fp) → ℕ → β) :
    (V.flat t.slots).zipIdx.map (fun y => g (Cl.low t.slots y.1) y.2) = l.zipIdx.map (fun y => g (clOf t.slots v y.1) y.2) := by
  have e := congrArg (fun L => (List.zipIdx L).map fun y => g y.1 y.2) (h.outputs hk)
  simpa [List.zipIdx_map, List.map_map, Function.comp_def] using e

variable (r σ : Kp)

theorem run_x (h : Reads V t v l keeps) : (Run.of t.slots (polysPerUnit t) r σ V).x =
    l.zipIdx.flatMap fun y => y.1.pairs.map fun p => MoulinMajority.read v p.1 • r ^ (y.2 + 1) := by
  rw [Run.of, fold_x]
  have e := zip_base h fun b j => b.1.map fun p => p.1 • r ^ (j + 1)
  simp only [Cl.base, clBase, List.map_map, Function.comp_def] at e
  simp only [Run.init, List.nil_append, List.flatMap_def]
  rw [e]

theorem run_y (h : Reads V t v l keeps) : (Run.of t.slots (polysPerUnit t) r σ V).y =
    l.flatMap fun y => y.pairs.map fun p => MoulinMajority.read v p.2 := by
  rw [Run.of, fold_y]
  have e := congrArg (fun L => L.flatMap fun b : List (Fp × Fp) × Fp => b.1.map (·.2)) h.claims
  simpa [Run.init, Cl.base, clBase, List.flatMap_map, List.map_map, Function.comp_def] using e

theorem run_rest (h : Reads V t v l keeps) : (Run.of t.slots (polysPerUnit t) r σ V).rest =
    (l.zipIdx.map fun y => MoulinMajority.read v y.1.l • r ^ (y.2 + 1)).sum := by
  rw [Run.of, fold_rest]
  have e := zip_base h fun b j => b.2 • r ^ (j + 1)
  simp only [Cl.base, clBase] at e
  simp only [Run.init, zero_add]
  rw [e]

theorem run_z (h : Reads V t v l keeps) (hk : keeps = true) : (Run.of t.slots (polysPerUnit t) r σ V).z =
    (l.zipIdx.map fun y => ∑ s ∈ range t.slots, MoulinMajority.read v (y.1.z s) • (r ^ (y.2 + 1) * σ ^ (s + 1))).sum := by
  rw [Run.of, fold_z]
  have e := zip_low h hk fun b j => r ^ (j + 1) * ∑ s ∈ range t.slots, b.2.2 s • σ ^ (s + 1)
  have e1 : ∀ y : Cl, ∑ s ∈ range t.slots, (Cl.low t.slots y).2.2 s • σ ^ (s + 1) = ∑ s ∈ range t.slots, y.z s • σ ^ (s + 1) :=
    fun y => sum_congr rfl fun s hs => by simp [Cl.low, mem_range.1 hs]
  have e2 : ∀ y : SlotRelation, ∑ s ∈ range t.slots, (clOf t.slots v y).2.2 s • σ ^ (s + 1) =
      ∑ s ∈ range t.slots, MoulinMajority.read v (y.z s) • σ ^ (s + 1) := fun y => sum_congr rfl fun s hs => by simp [clOf, mem_range.1 hs]
  simp only [e1, e2] at e
  simp only [Run.init, zero_add]
  rw [e]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by rw [mul_smul_comm]

theorem run_mixes (h : Reads V t v l keeps) (hk : 0 < t.slots) (hB : mixBase t + polysPerVector t ≤ l.length) :
    (Run.of t.slots (polysPerUnit t) r σ V).mixes = mixPart (polysPerUnit t) (mixBase t) (polysPerVector t) r fun m => MoulinMajority.read v (mixed t m) := by
  have hL : (V.flat t.slots).length = l.length := h.length
  have split : V.flat t.slots = (V.flat t.slots).take (mixBase t) ++
      (((V.flat t.slots).drop (mixBase t)).take (polysPerVector t) ++ (V.flat t.slots).drop (mixBase t + polysPerVector t)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have kind (j : ℕ) (hj : j < (V.flat t.slots).length) := h.mixed j hj
  have h1 : ∀ y ∈ (V.flat t.slots).take (mixBase t), y.kind ≠ .mixed := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [List.length_take] at hj
    rw [List.getElem_take]
    intro hm
    have := (kind j (by omega)).1 hm
    omega
  have h2 : ∀ y ∈ ((V.flat t.slots).drop (mixBase t)).take (polysPerVector t), y.kind = .mixed := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [List.length_take, List.length_drop] at hj
    rw [List.getElem_take, List.getElem_drop]
    exact (kind _ (by omega)).2 ⟨by omega, by omega⟩
  have h3 : ∀ y ∈ (V.flat t.slots).drop (mixBase t + polysPerVector t), y.kind ≠ .mixed := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [List.length_drop] at hj
    rw [List.getElem_drop]
    intro hm
    have := (kind _ (by omega)).1 hm
    omega
  unfold Run.of
  rw [split, List.foldl_append, List.foldl_append]
  obtain ⟨m1, n1, -⟩ := fold_plain (k := t.slots) (c := polysPerUnit t) (r := r) (f := fun s => σ ^ (s + 1)) _ h1 Run.init
  have c1 := fold_claims (k := t.slots) (c := polysPerUnit t) (r := r) (f := fun s => σ ^ (s + 1)) ((V.flat t.slots).take (mixBase t)) Run.init
  have hlb : ((V.flat t.slots).take (mixBase t)).length = mixBase t := by rw [List.length_take]; omega
  have hlB : (((V.flat t.slots).drop (mixBase t)).take (polysPerVector t)).length = polysPerVector t := by
    rw [List.length_take, List.length_drop]; omega
  obtain ⟨m2, n2⟩ := fold_mixed (k := t.slots) (r := r) (f := fun s => σ ^ (s + 1)) (c_pos hk) (mixBase t)
    (fun m => MoulinMajority.read v (mixed t m)) _ h2 _ 0 (by rw [n1]; rfl) (by rw [c1, hlb]; simp [Run.init])
    (by rw [m1]; funext i; simp [mixPart, Run.init]) (fun h => absurd h (lt_irrefl 0)) (fun j hj => by
      rw [hlB] at hj
      rw [List.getElem_take, List.getElem_drop, zero_add]
      have hj' : mixBase t + j < (V.flat t.slots).length := by omega
      rw [h.outs _ hj' ((kind _ hj').2 ⟨by omega, by omega⟩), Nat.add_sub_cancel_left])
  obtain ⟨m3, -, -⟩ := fold_plain (k := t.slots) (c := polysPerUnit t) (r := r) (f := fun s => σ ^ (s + 1)) _ h3
    (List.foldl (Run.step t.slots (polysPerUnit t) r fun s => σ ^ (s + 1))
      (List.foldl (Run.step t.slots (polysPerUnit t) r fun s => σ ^ (s + 1)) Run.init ((V.flat t.slots).take (mixBase t)))
      (((V.flat t.slots).drop (mixBase t)).take (polysPerVector t)))
  rw [m3, m2, hlB, zero_add]
end

theorem weighed_pairs (l : List SlotRelation) (g : ℕ × MoulinMajority.Affine × MoulinMajority.Affine → Kp) (e : ℕ) :
    ((((l.map fun y => ((y.pairs, y.l), (0 : Fp))).zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·))[e]?).elim 0 g) =
      ((l.zipIdx.flatMap fun y => y.1.pairs.map fun p => g (y.2, p)).getD e 0) := by
  have e1 : ((l.map fun y => ((y.pairs, y.l), (0 : Fp))).zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·)) =
      l.zipIdx.flatMap fun y => y.1.pairs.map (y.2, ·) := by
    rw [List.zipIdx_map, List.flatMap_map]; rfl
  have e2 : (l.zipIdx.flatMap fun y => y.1.pairs.map fun p => g (y.2, p)) =
      (l.zipIdx.flatMap fun y => y.1.pairs.map (y.2, ·)).map g := by
    rw [List.map_flatMap]; simp [List.map_map, Function.comp_def]
  rw [e1, e2, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (l.zipIdx.flatMap fun y => y.1.pairs.map (y.2, ·))[e]? <;> rfl

theorem sum_neg_map {α : Type} (L : List α) (f : α → Kp) : (L.map fun y => -f y).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, neg_add]

theorem flatMap_zipIdx_fst {α β : Type} (l : List α) (g : α → List β) : (l.zipIdx.flatMap fun y => g y.1) = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, ← ih, List.zipIdx_succ, List.flatMap_map]

theorem getD_map_zero (L : List Fp) (e : ℕ) : (L.map (algebraMap Fp Kp)).getD e 0 = algebraMap Fp Kp (L.getD e 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[e]? <;> simp

theorem sum_zipIdx_fst {α : Type} (l : List α) (f : α → ℕ) : (l.zipIdx.map fun y => f y.1).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih, List.zipIdx_succ, List.map_map]
    rfl

theorem first_run {G : Setup} {t : MoulinMajority.Task G} (hk : 0 < t.slots) {V : View} {v : Dealt} {l : List SlotRelation} {keeps : Bool}
    (h : Reads V t v l keeps) (hB : mixBase t + polysPerVector t ≤ l.length) (r σ : Kp) (x : ℕ) :
    (Run.of t.slots (polysPerUnit t) r σ V).x.length = (Run.of t.slots (polysPerUnit t) r σ V).y.length ∧
    (Run.of t.slots (polysPerUnit t) r σ V).claims = l.length ∧
    (∀ e, (Run.of t.slots (polysPerUnit t) r σ V).x' (polysPerUnit t) e = (packedPart t (MoulinMajority.read v) x r σ l).x e) ∧
    (∀ e, algebraMap Fp Kp ((Run.of t.slots (polysPerUnit t) r σ V).y' e) +
      (if (Run.of t.slots (polysPerUnit t) r σ V).y.length < e ∧ e ≤ (Run.of t.slots (polysPerUnit t) r σ V).y.length + polysPerUnit t then
        mixWeight t r σ (e - (Run.of t.slots (polysPerUnit t) r σ V).y.length - 1) x else 0) = (packedPart t (MoulinMajority.read v) x r σ l).y e) ∧
    (keeps = true → (Run.of t.slots (polysPerUnit t) r σ V).z =
      (l.zipIdx.map fun y => ∑ s ∈ range t.slots, MoulinMajority.read v (y.1.z s) • (r ^ (y.2 + 1) * σ ^ (s + 1))).sum) := by
  have hx := run_x r σ h
  have hy := run_y r σ h
  have hlx : (Run.of t.slots (polysPerUnit t) r σ V).x.length = (l.map (·.pairs.length)).sum := by
    rw [hx, List.length_flatMap]; simpa using sum_zipIdx_fst l (·.pairs.length)
  have hly : (Run.of t.slots (polysPerUnit t) r σ V).y.length = (l.map (·.pairs.length)).sum := by
    rw [hy, List.length_flatMap]; simp
  refine ⟨hlx.trans hly.symm, ?_, fun e => ?_, fun e => ?_, fun hk' => run_z r σ h hk'⟩
  · rw [Run.of, fold_claims, h.length]; simp [Run.init]
  · unfold Run.x' packedPart
    simp only [hlx]
    split_ifs with h1 h2 h3
    · rw [hx]; unfold combined; simp only; rw [weighed_pairs]
    · rw [run_rest r σ h]; unfold combined; simp only
      rw [List.zipIdx_map, List.map_map, ← sum_neg_map]
      congr 1
      refine List.map_congr_left fun y _ => ?_
      simp [neg_smul]
    · rw [run_mixes r σ h hk hB]
      have hi : e - (List.map (fun x => x.pairs.length) l).sum - 1 < polysPerUnit t := by omega
      have hBc : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by unfold polysPerVector; ring
      unfold mixPart
      rw [hBc, sum_mod hi]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      rw [Nat.mul_add_div (c_pos hk), Nat.div_eq_of_lt hi, add_zero, mixBase,
        show polysPerUnit t * u + (e - (List.map (fun x => x.pairs.length) l).sum - 1) =
          polysPerUnit t * u + e - (List.map (fun x => x.pairs.length) l).sum - 1 by omega]
    · rfl
  · unfold Run.y' packedPart
    simp only [hly]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> first | omega | skip
    · rw [add_zero, hy]; unfold combined; simp only
      rw [weighed_pairs]
      have e1 : (l.zipIdx.flatMap fun y => y.1.pairs.map fun p => algebraMap Fp Kp (MoulinMajority.read v ((y.2, p) : ℕ × MoulinMajority.Affine × MoulinMajority.Affine).2.2)) =
          (l.flatMap fun y => y.pairs.map fun p => MoulinMajority.read v p.2).map (algebraMap Fp Kp) := by
        rw [flatMap_zipIdx_fst (g := fun (y : SlotRelation) => y.pairs.map fun p => algebraMap Fp Kp (MoulinMajority.read v p.2)),
          List.map_flatMap]
        simp [List.map_map, Function.comp_def]
      rw [e1, getD_map_zero]
    · simp
    · simp
    · simp
end Refine.MoulinMajorityFull.Packed
