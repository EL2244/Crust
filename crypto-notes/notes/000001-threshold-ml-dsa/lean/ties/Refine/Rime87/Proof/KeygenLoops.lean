import Refine.Rime87.Proof.Base
import Refine.Rime87.Proof.KeygenForms
/-! # Loops over lists of parties and sets -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Keygen
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust
variable {ty : UScalarTy} {inst : core.iter.range.Step (UScalar ty)} {σ β ι α : Type}

/-- A loop whose turns a, a + 1, ... follow the places of a list of length n. -/
theorem list_loop (hi : ByOne inst) (n : ℕ) (body : Stretch ty × σ → Result (ControlFlow (Stretch ty × σ) β)) (I : ℕ → σ → Prop)
    (post : β → Prop) (a b : UScalar ty) (s : σ) (hab : b.val = a.val + n) (h0 : I 0 s)
    (hs : ∀ (i : UScalar ty) it it' x k, k < n → i.val = a.val + k → core.iter.range.IteratorRange.next inst it = ok (some i, it') →
      I k x → body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ I (k + 1) x' ⦄)
    (hd : ∀ it it' x, core.iter.range.IteratorRange.next inst it = ok (none, it') → I n x → body (it, x) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine span_loop hi body (fun k x => I (k - a.val) x) post a b s (by simpa using h0) ?_ ?_
  · intro i it it' x h1 h2 e h
    refine spec_mono (hs i it it' x (i.val - a.val) (by omega) (by omega) e h) ?_
    rintro _ ⟨x', rfl, h'⟩
    exact .inl ⟨x', rfl, by rwa [show i.val + 1 - a.val = i.val - a.val + 1 by omega]⟩
  · intro it it' x e h
    exact hd it it' x e (by rwa [show max a.val b.val - a.val = n by omega] at h)
theorem flatMap_take_succ (L : List ι) (f : ι → List α) {k : ℕ} (hk : k < L.length) :
    (L.take (k + 1)).flatMap f = (L.take k).flatMap f ++ f L[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.flatMap_append]; simp
theorem flatMap_take_le (L : List ι) (f : ι → List α) (k : ℕ) : ((L.take k).flatMap f).length ≤ (L.flatMap f).length := by
  conv_rhs => rw [← List.take_append_drop k L, List.flatMap_append, List.length_append]
  omega
/-- A loop that appends f of each entry of L. -/
theorem grow_loop (hi : ByOne inst) (abs : σ → List α) (L : List ι) (f : ι → List α)
    (body : Stretch ty × σ → Result (ControlFlow (Stretch ty × σ) σ)) (a b : UScalar ty) (s : σ) (hab : b.val = a.val + L.length)
    (hs : ∀ (i : UScalar ty) it it' x k (hk : k < L.length), i.val = a.val + k →
      core.iter.range.IteratorRange.next inst it = ok (some i, it') →
      (abs x).length + (f L[k]).length ≤ (abs s).length + (L.flatMap f).length →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ abs x' = abs x ++ f L[k] ⦄)
    (hd : ∀ it it' x, core.iter.range.IteratorRange.next inst it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => abs r = abs s ++ L.flatMap f ⦄ := by
  refine list_loop hi L.length body (fun k x => abs x = abs s ++ (L.take k).flatMap f) _ a b s hab (by simp) ?_ ?_
  · intro i it it' x k hk e1 e h
    refine spec_mono (hs i it it' x k hk e1 e ?_) ?_
    · have := flatMap_take_le L f (k + 1)
      rw [flatMap_take_succ L f hk, List.length_append] at this
      rw [h, List.length_append]; omega
    · rintro _ ⟨x', rfl, h'⟩
      exact ⟨x', rfl, by rw [h', h, flatMap_take_succ L f hk, List.append_assoc]⟩
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', by simpa using h⟩
/-- A loop that pushes f of each entry of L. -/
theorem push_loop (hi : ByOne inst) (abs : σ → List α) (L : List ι) (f : ι → α)
    (body : Stretch ty × σ → Result (ControlFlow (Stretch ty × σ) σ)) (a b : UScalar ty) (s : σ) (hab : b.val = a.val + L.length)
    (hs : ∀ (i : UScalar ty) it it' x k (hk : k < L.length), i.val = a.val + k →
      core.iter.range.IteratorRange.next inst it = ok (some i, it') → (abs x).length < (abs s).length + L.length →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ abs x' = abs x ++ [f L[k]] ⦄)
    (hd : ∀ it it' x, core.iter.range.IteratorRange.next inst it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => abs r = abs s ++ L.map f ⦄ := by
  rw [List.map_eq_flatMap]
  exact grow_loop hi abs L (fun j => [f j]) body a b s hab (fun i it it' x k hk e1 e h => hs i it it' x k hk e1 e (by
    simpa [← List.map_eq_flatMap, Nat.succ_le_iff] using h)) hd

/-! ## The first party that fails -/
variable {n : ℕ}
/-- The number of the first party of l that fails, or 0. -/
def leastIn (l : List (Fin n)) (fails : Fin n → Prop) : ℕ := (l.find? fun j => decide (fails j)).elim 0 (·.val + 1)
theorem leastIn_take (l : List (Fin n)) (fails : Fin n → Prop) {k : ℕ} (hk : k < l.length) : leastIn (l.take (k + 1)) fails =
    if leastIn (l.take k) fails = 0 ∧ fails l[k] then l[k].val + 1 else leastIn (l.take k) fails := by
  rw [leastIn, leastIn, List.take_succ_eq_append_getElem hk, List.find?_append]
  cases (l.take k).find? fun j => decide (fails j) with
  | none => by_cases h : fails l[k] <;> simp [h]
  | some j => simp
/-- The places of the list are the numbers of its parties. -/
def Rising (l : List (Fin n)) : Prop := ∀ k (h : k < l.length), l[k].val = k
theorem rising_parties {G : Setting} : Rising (parties G) := fun k h => by simp [parties]
theorem rising_below {G : Setting} (i : Party G) : Rising (below i) := fun k h => by
  have hk : k < i.val := by simpa using h
  have := below_get i ⟨k, hk.trans i.2⟩ hk
  rw [List.getElem?_eq_getElem h] at this
  rw [Option.some.inj this]
theorem above_val {G : Setting} (i : Party G) (k : ℕ) (h : k < (above i).length) : (above i)[k].val = i.val + 1 + k := by
  have hk : k < G.n - 1 - i.val := by simpa using h
  have := above_get i ⟨i.val + 1 + k, by omega⟩ (by show i.val < i.val + 1 + k; omega)
  rw [show i.val + 1 + k - i.val - 1 = k by omega, List.getElem?_eq_getElem h] at this
  rw [Option.some.inj this]
theorem first_loop (l : List (Fin n)) (fails : Fin n → Prop) (body : Span × U16 → Result (ControlFlow (Span × U16) U16))
    (b : Usize) (hb : b.val = l.length)
    (hs : ∀ (i : Usize) it it' (x : U16) (hk : i.val < l.length), nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ x'.val = if x.val = 0 ∧ fails l[i.val] then l[i.val].val + 1 else x.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, 0#u16) ⦃ r => r.val = leastIn l fails ⦄ := by
  refine list_loop stepsSize l.length body (fun k x => x.val = leastIn (l.take k) fails) _ _ b _ (by simpa using hb) (by simp [leastIn]) ?_ ?_
  · intro i it it' x k hk e1 e h
    obtain rfl : k = i.val := by simpa using e1.symm
    refine spec_mono (hs i it it' x hk e) ?_
    rintro _ ⟨x', rfl, h'⟩
    exact ⟨x', rfl, by rw [h', leastIn_take l fails hk, h]⟩
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', by simpa using h⟩
end Rime.Mldsa87.MaskedForm.Tie.Keygen
