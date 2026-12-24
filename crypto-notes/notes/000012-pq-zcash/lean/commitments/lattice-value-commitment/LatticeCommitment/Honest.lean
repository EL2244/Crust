import LatticeCommitment.Hiding

/-! The honest algorithms: the commitments that hide are those that balance binds, and honest parties close the
verifier's tree (the last part of Lemma 1). -/
open PMF

namespace LatticeCommitment
variable {ι V : Type*} [AddCommGroup V] {q : ℕ} (K : (ι → ℤ) →+ Out V q) {σ τ : ℝ} [Fact (0 < σ)]
  (samp : ℤ → PMF (Fin 4 → ℤ))

/-- o is a possible output of Com on the value v. -/
def IsCom (v : ℤ) (o : Opened ι V q) : Prop :=
  ∃ r, ∃ x ∈ (samp v).support, o = ⟨K (bits r) + limbs V q x, bits r, x⟩

theorem exists_com (v : ℤ) (r : ι → Fin 2) : ∃ o, IsCom K samp v o ∧ o.r = bits r :=
  let ⟨x, hx⟩ := (samp v).support_nonempty; ⟨_, ⟨r, x, hx, rfl⟩, rfl⟩

/-- What a closer sees of a part is exactly a list of commitments with the sum of their openings. -/
theorem mem_partLaw [Fintype ι] [DecidableEq ι] (vs : List ℤ) (t) : t ∈ (partLaw K (vs.map samp)).support ↔
    ∃ l, List.Forall₂ (IsCom K samp) vs l ∧ t = (l.map (·.cv), sumR l, sumX l) := by
  induction vs generalizing t with
  | nil => simp [partLaw, sumR, sumX]; rfl
  | cons v vs ih =>
    simp only [List.map_cons, partLaw, mem_support_bind_iff, mem_support_map_iff, ih, List.forall₂_cons_left_iff]
    constructor
    · rintro ⟨r, -, x, hx, _, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, l, ⟨r, x, hx, rfl⟩, hl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, l, ⟨r, x, hx, rfl⟩, hl, rfl⟩, rfl⟩
      exact ⟨r, mem_support_uniformOfFintype r, x, hx, _, ⟨l, hl, rfl⟩, rfl⟩

variable {K samp}

/-- An honest commitment opens to its value. -/
theorem IsCom.opens (hs : IsSampler σ τ samp) (N : ℕ) {v : ℤ} (hv : |v| ≤ 2 ^ 67) {o} (h : IsCom K samp v o) :
    Open K (.std N) o ∧ val o.x = v := by
  obtain ⟨r, x, hx, rfl⟩ := h
  exact ⟨⟨fun c => by have := (r c).2; simp only [bits]; omega, ((hs v hv).1 x hx).2, rfl⟩, ((hs v hv).1 x hx).1⟩

/-- Consecutive groups of N, of which the last may be shorter. -/
def groups {A : Type*} (N : ℕ) (l : List A) : List (List A) :=
  if 0 < N ∧ N < l.length then l.take N :: groups N (l.drop N) else [l]
termination_by l.length
decreasing_by simp; omega

theorem groups_ten : groups 7 (List.range 10) = [[0, 1, 2, 3, 4, 5, 6], [7, 8, 9]] := by
  rw [groups, groups]; decide

theorem groups_spec {A : Type*} {N : ℕ} (hN : 2 ≤ N) (l : List A) : (groups N l).flatten = l ∧
    (∀ g ∈ groups N l, g.length ≤ N) ∧ (0 < l.length → 2 * (groups N l).length ≤ l.length + 1) := by
  fun_induction groups N l with
  | case1 l h ih =>
    simp only [List.length_drop] at ih
    refine ⟨by simp [ih.1], by simpa using ih.2.1, fun _ => ?_⟩
    have := ih.2.2 (by omega); simp only [List.length_cons]; omega
  | case2 l h => exact ⟨by simp, by simp; omega, by simp; omega⟩

/-- The verifier's tree: while a list has more than N entries it is cut into groups of N. -/
def VerifierTree (N : ℕ) : List (Opened ι V q) → List (List (Transfer ι V q)) → Prop
  | l, [] => l.length ≤ N
  | l, ts :: rest => N < l.length ∧ ts.map (·.ins) = groups N l ∧ VerifierTree N (ts.map (·.out)) rest

theorem close_own {N : ℕ} (hN : (N : ℤ) ≤ β - 2) {l : List (Opened ι V q)} (hl : ∀ o ∈ l, Open K (.std N) o)
    (hn : l.length ≤ N) {u} (hu : Bdd Xb u) (hv : val (sumX l) = val u) : ∃ k, Cl K (.std N) (sumCv l) u ⟨sumR l, k⟩ := by
  simpa using close_complete hN hl (n := 0) (C := 0) (R := 0) (x := 0) ⟨by simp [InRange], by simp [Bdd], by simp⟩ hn hu
    (by rw [val_zero, add_zero, hv])

theorem abs_sum_le (l : List (Opened ι V q)) : |val (sumX l)| ≤ (l.map fun o => |val o.x|).sum := by
  rw [val_sumX]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact (abs_add_le ..).trans (by gcongr)

theorem closes_complete {N : ℕ} (h2 : 2 ≤ N) (hN : (N : ℤ) ≤ β - 2) (hs : IsSampler σ τ samp)
    {fresh : List (Opened ι V q) → Opened ι V q} (hf : ∀ g, IsCom K samp (val (sumX g)) (fresh g)) {b : ℤ}
    (hb : |b| < 2 ^ 63) (n : ℕ) : ∀ l : List (Opened ι V q), l.length = n → (∀ o ∈ l, Open K (.std N) o) →
      (l.map fun o => |val o.x|).sum ≤ 2 ^ 67 → val (sumX l) = b →
      ∃ root levels, Closes K (.std N) b root l levels ∧ VerifierTree N l levels ∧
        (∀ t ∈ levels.flatten, t.out = fresh t.ins) ∧ ∀ y ∈ differences root l levels, y = 0 := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rintro l rfl hl hv he
  by_cases c : l.length ≤ N
  · obtain ⟨k, hk⟩ := close_own hN hl c (u := lim b) (fun j => (lim_lt b j).le.trans (by decide)) (by rw [val_lim hb, he])
    exact ⟨_, [], ⟨c, hk⟩, c, by simp, by simp [differences]⟩
  obtain ⟨g1, g2, g3⟩ := groups_spec h2 l
  have hv' : ((groups N l).map fun g => (g.map fun o => |val o.x|).sum).sum ≤ 2 ^ 67 := by
    rwa [← g1, List.map_flatten, List.sum_flatten, List.map_map] at hv
  have op : ∀ g ∈ groups N l, Open K (.std N) (fresh g) ∧ val (fresh g).x = val (sumX g) := fun g m =>
    (hf g).opens hs N ((abs_sum_le g).trans (le_trans (List.single_le_sum (by
      simp only [List.forall_mem_map]
      exact fun g _ => (abs_nonneg _).trans (abs_sum_le g)) _
        (List.mem_map_of_mem (f := fun g : List (Opened ι V q) => (g.map fun o => |val o.x|).sum) m)) hv'))
  have cl : ∀ g, ∃ k, g ∈ groups N l → Cl K (.std N) (sumCv g) (fresh g).x ⟨sumR g, k⟩ := fun g => by
    by_cases m : g ∈ groups N l
    · exact (close_own hN (fun o ho => hl o (g1 ▸ List.mem_flatten.2 ⟨g, m, ho⟩)) (g2 g m) (op g m).1.2.1
        (op g m).2.symm).imp fun _ h _ => h
    · exact ⟨0, fun h => (m h).elim⟩
  choose k hk using cl
  obtain ⟨root, levels, a1, a2, a3, a4⟩ := ih ((groups N l).map fresh).length
    (by have := g3 (by omega); simp only [List.length_map]; omega) _ rfl
    (by simp only [List.forall_mem_map]; exact fun g m => (op g m).1)
    (le_trans (by rw [List.map_map]; exact List.sum_le_sum fun g m => ((op g m).2 ▸ abs_sum_le g :)) hv')
    (by
      rw [← he, val_sumX, val_sumX, List.map_map]
      conv_rhs => rw [← g1, List.map_flatten, List.sum_flatten, List.map_map]
      exact congrArg _ (List.map_congr_left fun g m => (op g m).2.trans (val_sumX g)))
  refine ⟨root, (groups N l).map (fun g => ⟨g, ⟨sumR g, k g⟩, fresh g⟩) :: levels, ?_⟩
  simp only [Closes, VerifierTree, differences, List.map_map, Function.comp_def, List.map_id', List.flatten_cons,
    List.forall_mem_append, List.forall_mem_map, sub_self, implies_true, true_and]
  exact ⟨⟨g1, fun g m => ⟨g2 g m, hk g m, (op g m).1⟩, a1⟩, ⟨not_le.1 c, a2⟩, a3, a4⟩

/-- **Lemma 1, completeness of a bundle.** Up to 4,096 honest leaves, with a fresh honest commitment to the total of each
group, have valid closes on the verifier's tree for the balance that is the sum of their values. Every vector Σ r_i - S
is zero. -/
theorem tree_complete {N : ℕ} (h2 : 2 ≤ N) (hN : (N : ℤ) ≤ β - 2) (hs : IsSampler σ τ samp)
    {leaves : List (ℤ × Opened ι V q)} (hn : leaves.length ≤ 4096) (hl : ∀ l ∈ leaves, |l.1| < 2 ^ 55 ∧ IsCom K samp l.1 l.2)
    {fresh : List (Opened ι V q) → Opened ι V q} (hf : ∀ g, IsCom K samp (val (sumX g)) (fresh g))
    (hb : |(leaves.map (·.1)).sum| < 2 ^ 63) :
    ∃ levels root, let B : Bundle ι V q := ⟨(leaves.map (·.1)).sum, leaves, levels, root⟩
      B.Valid K (.std N) ∧ VerifierTree N (leaves.map (·.2)) levels ∧ (∀ t ∈ levels.flatten, t.out = fresh t.ins) ∧
        ∀ y ∈ B.differences, y = 0 := by
  have op : ∀ l ∈ leaves, Open K (.std N) l.2 ∧ val l.2.x = l.1 := fun l m =>
    (hl l m).2.opens hs N ((hl l m).1.le.trans (by norm_num))
  obtain ⟨root, levels, a1, a⟩ := closes_complete h2 hN hs hf hb _ (leaves.map (·.2)) rfl
    (by simp only [List.forall_mem_map]; exact fun l m => (op l m).1)
    ((List.sum_le_card_nsmul _ (2 ^ 55) (by
      simp only [List.forall_mem_map]; exact fun l m => (op l m).2 ▸ (hl l m).1.le)).trans (by simp; omega))
    (by rw [val_sumX, List.map_map]; exact congrArg _ (List.map_congr_left fun l m => (op l m).2))
  exact ⟨levels, root, ⟨hb, op, a1⟩, a⟩

#print axioms exists_com
#print axioms mem_partLaw
#print axioms groups_ten
#print axioms tree_complete
end LatticeCommitment
