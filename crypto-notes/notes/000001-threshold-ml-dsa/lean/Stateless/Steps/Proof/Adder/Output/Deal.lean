import Stateless.Steps.Proof.Adder.Output.Values
/-! # The deal

After round 0 the wires `a_i` hold the bits of `I_A + I_B`, each digit's values give the carry out of it, and `pre_i` holds the
product of the top bits below place `i`. -/
namespace Stateless.Steps.Output
open Nunatak.Adder (Bit bit carries maj bit_add)

variable {C : Circuit} {iA iB r : ℕ} {v e : ℕ → Bit} {P : Prop}

theorem snoc_all {p : ℕ → ℕ → Prop} {l : List ℕ} {lo i x : ℕ} (hl : l.length = i)
    (h : ∀ j, lo ≤ j → j < i → p j (l.getD j 0)) (hx : p i x) : ∀ j, lo ≤ j → j < i + 1 → p j ((l ++ [x]).getD j 0) := by
  intro j h1 h2
  by_cases hj : j < i
  · rw [List.getD_append _ _ _ _ (by omega)]; exact h j h1 hj
  · obtain rfl : j = l.length := by omega
    subst hl
    simpa using hx

theorem carry_step (x y k : Bit) : (x + k) * (y + k) + k = maj x y k := by revert x y k; decide

/-- The places of the digits, and the place after the last. -/
def spans (l : List ℕ) : List (ℕ × ℕ) × ℕ := l.foldl (fun s u => (s.1 ++ [(s.2, s.2 + u)], s.2 + u)) ([], 0)

theorem spans_snoc (l : List ℕ) (u : ℕ) :
    spans (l ++ [u]) = ((spans l).1 ++ [((spans l).2, (spans l).2 + u)], (spans l).2 + u) := by simp [spans]

theorem spans_end (l : List ℕ) : (spans l).2 = l.sum := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l u ih => simp [spans_snoc, ih]

theorem Spec.dealRound (h : C.Meets iA iB r v e) (L : Plan) (hd : ∀ u ∈ L.digits, u ∈ [2, 3]) (hs : L.digits.sum ≤ L.b)
    (hκ : 2 ≤ L.κ) : Spec C v P L.deal fun x => (∀ i < L.b + L.κ, v (x.1.getD i 0) = bit (iA + iB) i) ∧
      List.Forall₂ (Block C r v e (iA + iB) 0) x.2.1 (spans L.digits).1 ∧
      ∀ j, 1 ≤ j → j < L.κ → v (x.2.2.getD j 0) = ∏ l ∈ Finset.range j, bit (iA + iB) (L.b + l) := by
  unfold Plan.deal
  refine Ends.bind (Spec.foldRange (fun i (s : List ℕ × List ℕ) => s.1.length = i ∧
      (∀ j, 0 ≤ j → j < i → v (s.1.getD j 0) = bit (iA + iB) j) ∧
      (i < L.b + L.κ → (s.2.map v).sum = carries (bit iA) (bit iB) i)) 0 _ _ (Nat.zero_le _) (fun i s _ hi => ?_)
    fun _ => ⟨rfl, fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩) fun s => ?_
  · refine Ends.bind ((Spec.wire _ _).mono id fun x _ hx => h.inA hx) fun x => ?_
    refine Ends.bind ((Spec.wire _ _).mono id fun x _ hx => h.inB hx) fun y => ?_
    refine Ends.bind ((Spec.wire _ _).mono id fun x _ hx => h.sum hx) fun a => ?_
    have key : (((P ∧ s.1.length = i ∧ (∀ j, 0 ≤ j → j < i → v (s.1.getD j 0) = bit (iA + iB) j) ∧
        (i < L.b + L.κ → (s.2.map v).sum = carries (bit iA) (bit iB) i)) ∧ v x = bit iA i) ∧ v y = bit iB i) ∧
        v a = ((x :: y :: s.2).map v).sum → (s.1 ++ [a]).length = i + 1 ∧
        ∀ j, 0 ≤ j → j < i + 1 → v ((s.1 ++ [a]).getD j 0) = bit (iA + iB) j := fun ⟨⟨⟨⟨_, q1, q2, q3⟩, qx⟩, qy⟩, qa⟩ =>
      ⟨by simp [q1], snoc_all (p := fun j w => v w = bit (iA + iB) j) q1 q2 (by
        rw [qa, bit_add, ← q3 hi, ← qx, ← qy]; simp [add_assoc])⟩
    split
    · refine Ends.bind (Spec.deal h _ _ _ _) fun k => Spec.pure fun q => ⟨(key q.1).1, (key q.1).2, fun _ => ?_⟩
      obtain ⟨⟨⟨⟨⟨_, -, -, q3⟩, qx⟩, qy⟩, -⟩, qk⟩ := q
      simp only [List.map_cons, List.sum_cons, q3 hi, qx, qy] at qk
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, qk, carry_step, carries]
    · rename_i hw
      exact Spec.pure fun q => ⟨(key q).1, (key q).2, fun hw' => absurd hw' hw⟩
  obtain ⟨a, k⟩ := s
  dsimp only
  refine Ends.bind (Spec.foldlM (fun pre (s : List (Lin × Lin) × ℕ) => s.2 = (spans pre).2 ∧
      List.Forall₂ (Block C r v e (iA + iB) 0) s.1 (spans pre).1) _ _ (fun pre u s hp => ?_) fun _ => ⟨rfl, .nil⟩) fun s => ?_
  · have hu : u ∈ [2, 3] := hd u (hp.subset (by simp))
    have hle : pre.sum + u ≤ L.b := by
      obtain ⟨rest, e⟩ := hp
      rw [← e] at hs
      simp only [List.sum_append, List.sum_cons, List.sum_nil] at hs
      omega
    have h2 := Nat.two_pow_pos u
    refine Ends.bind (Spec.foldRange (fun t (m : List ℕ) => m.length = t ∧
        ∀ j, 1 ≤ j → j < t → v (m.getD j 0) = monomial ((iA + iB) / 2 ^ s.2 % 2 ^ u) j) 1 _ _ h2 (fun t m h1 ht => ?_)
      fun _ => ⟨rfl, fun _ h1 h2 => absurd h1 (by omega)⟩) fun mono => Spec.pure fun q => ?_
    · obtain ⟨m1, m2, m3⟩ := monomial_steps u hu t ht h1 _ (Nat.mod_lt ((iA + iB) / 2 ^ s.2) h2)
      split
      · rename_i ht'
        refine Spec.pure fun ⟨⟨⟨_, _, qa, _⟩, qs, _⟩, q1, q2⟩ => ⟨by simp [q1],
          snoc_all (p := fun j w => v w = monomial ((iA + iB) / 2 ^ s.2 % 2 ^ u) j) q1 q2 ?_⟩
        rw [spans_end] at qs
        rw [m2 ht', bit_digit _ _ _ _ m1]
        exact qa _ (Nat.zero_le _) (by omega)
      · rename_i ht'
        obtain ⟨m3, m4⟩ := m3 ht'
        have := Nat.two_pow_pos (((List.range u).find? t.testBit).getD 0)
        refine Ends.bind (Spec.times h _ _ _) fun x => Spec.pure fun ⟨⟨_, q1, q2⟩, qx⟩ => ⟨by simp [q1],
          snoc_all (p := fun j w => v w = monomial ((iA + iB) / 2 ^ s.2 % 2 ^ u) j) q1 q2 ?_⟩
        rw [qx, m4, q2 _ (by omega) m3, q2 _ (by omega) (by omega)]
    · obtain ⟨⟨_, qs, qf⟩, -, qm⟩ := q
      rw [spans_snoc, ← qs]
      exact ⟨rfl, List.rel_append qf (.cons (block_digit _ _ _ hu mono qm) .nil)⟩
  obtain ⟨vals, pos⟩ := s
  dsimp only
  refine Ends.bind (Spec.foldRange (fun i (p : List ℕ) => p.length = i ∧
      ∀ j, 1 ≤ j → j < i → v (p.getD j 0) = ∏ l ∈ Finset.range j, bit (iA + iB) (L.b + l)) 2 _ _ hκ (fun i p h2 hi => ?_)
    fun q => ⟨rfl, fun j h1 h2 => ?_⟩) fun pre => Spec.pure fun q => ⟨fun i => q.1.1.2.2.1 i (Nat.zero_le _), q.1.2.2, q.2.2⟩
  · refine Ends.bind (Spec.times h _ _ _) fun x => Spec.pure fun ⟨⟨⟨⟨_, _, qa, _⟩, _⟩, q1, q2⟩, qx⟩ => ⟨by simp [q1],
      snoc_all (p := fun j w => v w = ∏ l ∈ Finset.range j, bit (iA + iB) (L.b + l)) q1 q2 ?_⟩
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [qx, qa _ (Nat.zero_le _) (by omega), q2 _ (by omega) (by omega), Finset.prod_range_succ, mul_comm]
    rfl
  · obtain rfl : j = 1 := by omega
    simpa using q.1.2.2.1 L.b (Nat.zero_le _) (by omega)
end Stateless.Steps.Output
