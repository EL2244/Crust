import Refine.GlazeJoined.Proof.Relation.Has
/-! # Combinations of laws -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument

theorem mixed_nil (γ : List F) : mixed [] γ = 0 := by simp [mixed]
theorem mixed_cons (a : Law) (l : List Law) (γ : List F) : mixed (a :: l) γ = γ.getD 0 0 • a + mixed l (γ.drop 1) := by
  cases γ <;> simp [mixed]
theorem mixed_append (l m : List Law) (γ : List F) : mixed (l ++ m) γ = mixed l γ + mixed m (γ.drop l.length) := by
  induction l generalizing γ with
  | nil => simp [mixed_nil]
  | cons a l ih => rw [List.cons_append, mixed_cons, mixed_cons, ih, List.drop_drop, add_assoc, List.length_cons, Nat.add_comm 1]
theorem getD_drop (γ : List F) (k i : ℕ) : (γ.drop k).getD i 0 = γ.getD (k + i) 0 := by simp [List.getD_eq_getElem?_getD]
theorem mixed_range (n : ℕ) (f : ℕ → Law) (γ : List F) : mixed ((List.range n).map f) γ = ∑ i ∈ range n, γ.getD i 0 • f i := by
  induction n with
  | zero => simp [mixed_nil]
  | succ n ih => rw [List.range_succ, List.map_append, mixed_append, ih, sum_range_succ, List.map_singleton, mixed_cons, mixed_nil, getD_drop]; simp
theorem mixed_four (f : Fin 4 → Law) (γ : List F) : mixed (List.ofFn f) γ = ∑ j : Fin 4, γ.getD j 0 • f j := by
  simp only [List.ofFn_succ, List.ofFn_zero, mixed_cons, mixed_nil, getD_drop, List.drop_drop, Fin.sum_univ_four, add_zero, add_assoc]; rfl
theorem const_smul (a : F) : const a = a • const 1 := by simp [const]
theorem const_add (a b : F) : const (a + b) = const a + const b := by simp [const]
theorem const_neg (a : F) : const (-a) = -const a := by simp [const]

/-- The bits with the weights B. -/
def lifted (bit : ℕ → Law) (B : ℕ → F) : Law := ∑ i ∈ range 215, B i • bit i
/-- The weights of a range of bits, times g. -/
def spreadOn (first n R : ℕ) (g : F) : ℕ → F := ∑ i ∈ range n, (g * (weight R i : F)) • Pi.single (first + i) (1 : F)
theorem lifted_add (bit : ℕ → Law) (A B : ℕ → F) : lifted bit (A + B) = lifted bit A + lifted bit B := by
  simp [lifted, add_smul, sum_add_distrib]
theorem lifted_zero (bit : ℕ → Law) : lifted bit 0 = 0 := by simp [lifted]
theorem lifted_sum (bit : ℕ → Law) (first n : ℕ) (h : first + n ≤ 215) (a : ℕ → F) :
    lifted bit (∑ i ∈ range n, a i • Pi.single (first + i) (1 : F)) = ∑ i ∈ range n, a i • bit (first + i) := by
  induction n with
  | zero => simp [lifted_zero]
  | succ n ih =>
    rw [sum_range_succ, lifted_add, ih (by omega), sum_range_succ]
    refine congrArg (_ + ·) ?_
    rw [lifted, sum_eq_single (first + n)]
    · simp
    · intro j _ q; simp [q]
    · intro q; exact absurd (mem_range.2 (by omega)) q
theorem lifted_range (bit : ℕ → Law) (first n R : ℕ) (h : first + n ≤ 215) (g : F) : lifted bit (spreadOn first n R g) = g • ranged bit first n R := by
  rw [spreadOn, lifted_sum bit first n h, ranged, smul_sum]
  exact sum_congr rfl fun i _ => (smul_smul ..).symm

/-! ## Steps on the parts of a sum -/
section
variable {lin quad lin' quad' : List Fp} {t t' : Fp} {rows : ℕ} {pairs : List (ℕ × ℕ)} {g : Law}
theorem Parts.of_eq (h : Parts lin quad t rows pairs g) {g'} (e : g = g') : Parts lin quad t rows pairs g' := e ▸ h
theorem Parts.on_lin (h : Parts lin quad t rows pairs g) {a : F} {p : ℕ} (h' : Has lin' (17 * rows) (g.1 + a • Pi.single p 1)) :
    Parts lin' quad t rows pairs (g + a • entry p) := ⟨h', by simpa [entry] using h.quad, h.canon, by simpa [entry] using h.target⟩
theorem Parts.on_quad (h : Parts lin quad t rows pairs g) {a : F} {p q : ℕ}
    (h' : Has quad' (17 * pairs.length) ((g.2.1 + a • Pi.single (p, q) 1) ∘ spot pairs)) : Parts lin quad' t rows pairs (g + a • times p q) :=
  ⟨by simpa [times] using h.lin, h', h.canon, by simpa [times] using h.target⟩
theorem Parts.on_target (h : Parts lin quad t rows pairs g) {a : F} (c : Canon t') (e : fp t' = fp t + a) :
    Parts lin quad t' rows pairs (g - a • const 1) :=
  ⟨by simpa [const] using h.lin, by simpa [const] using h.quad, c, by simp [const, e, h.target]; ring⟩
theorem Parts.on_lins (h : Parts lin quad t rows pairs g) {n : ℕ} {a : ℕ → F} {p : ℕ → ℕ}
    (h' : Has lin' (17 * rows) (g.1 + ∑ i ∈ range n, a i • Pi.single (p i) 1)) : Parts lin' quad t rows pairs (g + ∑ i ∈ range n, a i • entry (p i)) :=
  ⟨by simpa [entry, Prod.fst_sum] using h', by simpa [entry, Prod.fst_sum, Prod.snd_sum] using h.quad, h.canon,
    by simpa [entry, Prod.snd_sum] using h.target⟩
end

/-- A loop that adds a i to the entry p i of a list of words. -/
theorem bump_loop {σ : Type} (view : σ → List Fp) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (N : ℕ) (f a : ℕ → F) (p : ℕ → ℕ)
    (n : Usize) (v : σ) (h : Has (view v) N f)
    (hs : ∀ (i : Usize) it it' w g, i.val < n.val → nextOf it = ok (some i, it') → Has (view w) N g →
      body (it, w) ⦃ r => ∃ w', r = cont (it', w') ∧ Has (view w') N (g + a i.val • Pi.single (p i.val) 1) ⦄)
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) ⦃ r => r = done w ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => Has (view r) N (f + ∑ i ∈ range n.val, a i • Pi.single (p i) 1) ⦄ := by
  refine index_loop body (fun k w => Has (view w) N (f + ∑ i ∈ range k, a i • Pi.single (p i) 1)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro i it it' w hi e q
    refine spec_mono (hs i it it' w _ hi e q) ?_
    rintro _ ⟨w', rfl, q'⟩
    exact ⟨w', rfl, by rwa [sum_range_succ, ← add_assoc]⟩
  · intro it it' w e q
    exact spec_mono (hd it it' w e) fun r hr => ⟨w, hr, q⟩
/-- A loop that adds the law d i to a sum. -/
theorem law_loop {σ β : Type} (Is : σ → Law → Prop) (out : σ → β) (body : Span × σ → Result (ControlFlow (Span × σ) β)) (g : Law) (d : ℕ → Law)
    (n : Usize) (v : σ) (h : Is v g)
    (hs : ∀ (i : Usize) it it' w g, i.val < n.val → nextOf it = ok (some i, it') → Is w g →
      body (it, w) ⦃ r => ∃ w', r = cont (it', w') ∧ Is w' (g + d i.val) ⦄)
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) ⦃ r => r = done (out w) ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => ∃ w, r = out w ∧ Is w (g + ∑ i ∈ range n.val, d i) ⦄ := by
  refine index_loop body (fun k w => Is w (g + ∑ i ∈ range k, d i)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro i it it' w hi e q
    refine spec_mono (hs i it it' w _ hi e q) ?_
    rintro _ ⟨w', rfl, q'⟩
    exact ⟨w', rfl, by rwa [sum_range_succ, ← add_assoc]⟩
  · intro it it' w e q
    exact spec_mono (hd it it' w e) fun r hr => ⟨_, hr, w, rfl, q⟩

end Refine.GlazeJoined.Rel
