import Refine.RimeEarned.Proof.Math.Names
import Rust.Std.Spec
import Fips204.Proof.Forms
/-! # How a sample of the key check reads its bytes -/
noncomputable section
namespace Refine.RimeEarned.Drawn
open Classical Aeneas Rust Fips204 Finset
section
variable {T : Type} [Inhabited T]
theorem lset (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with e
  · rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]; rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD]
theorem get_drop (l : List T) (n j : ℕ) : (l.drop n)[j]! = l[n + j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
theorem get_take (l : List T) {n j : ℕ} (h : j < n) : (l.take n)[j]! = l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos h]
theorem get_slice (l : List T) (a b : ℕ) {j : ℕ} (h : j < b - a) : (List.slice a b l)[j]! = l[a + j]! := by
  rw [List.slice, get_take _ h, get_drop]
theorem get_append (a b : List T) (j : ℕ) : (a ++ b)[j]! = if j < a.length then a[j]! else b[j - a.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl
theorem setSlice_eq (l s : List T) (i : ℕ) (h : i + s.length ≤ l.length) :
    l.setSlice! i s = l.take i ++ s ++ l.drop (i + s.length) := by
  rw [List.setSlice!, min_eq_left (by omega), List.take_of_length_le le_rfl]
theorem get_setSlice (l s : List T) (i j : ℕ) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s)[j]! = if i ≤ j ∧ j < i + s.length then s[j - i]! else l[j]! := by
  have hl : (l.take i).length = i := by simp; omega
  rw [setSlice_eq l s i h, get_append, get_append, List.length_append, hl, get_drop]
  split_ifs with a b c <;> first | omega | rfl | skip
  · exact get_take _ b
  · congr 1; omega
end

/-- The reading o of n bytes has failed if a is past the end, and else it stands at a with a value that meets P. -/
def Stands {α : Type} (n : ℕ) (B : Bytes) (o : Option (α × Bytes)) (a : ℕ) (P : α → Prop) : Prop :=
  match o with | none => n < a | some y => a ≤ n ∧ y.2 = B.drop a ∧ P y.1
variable {α β : Type} {n : ℕ} {B : Bytes} {o : Option (α × Bytes)} {a : ℕ} {P Q : α → Prop}
theorem Stands.fail (h : Stands n B o a P) {f : α × Bytes → Option (β × Bytes)} {r Q} (hr : n < r)
    (hf : ∀ y, f (y, B.drop a) = none) : Stands n B (o.bind f) r Q := by
  rcases o with _ | ⟨y, s⟩
  · exact hr
  · obtain ⟨-, rfl, -⟩ : a ≤ n ∧ s = B.drop a ∧ P y := h
    rw [Option.bind_some, hf]; exact hr
theorem Stands.mono (h : Stands n B o a P) (hP : ∀ y, P y → Q y) : Stands n B o a Q := by
  rcases o with _ | y
  exacts [h, ⟨h.1, h.2.1, hP _ h.2.2⟩]
theorem Stands.some (h : Stands n B o a P) (ha : a ≤ n) : ∃ y, o = some (y, B.drop a) ∧ P y := by
  rcases o with _ | ⟨y, s⟩
  · exact absurd h (by simpa [Stands] using ha)
  · obtain ⟨-, rfl, p⟩ : a ≤ n ∧ s = B.drop a ∧ P y := h
    exact ⟨y, rfl, p⟩
theorem Stands.none (h : Stands n B o a P) (ha : ¬ a ≤ n) : o = none := by
  rcases o with _ | y
  exacts [rfl, absurd h.1 ha]
theorem fold_succ (f : α → ℕ → StateT Bytes Option α) (x : α) (a k : ℕ) (s : Bytes) :
    ((List.range' a (k + 1)).foldlM f x).run s = (((List.range' a k).foldlM f x).run s).bind fun y => (f y.1 (a + k)).run y.2 := by
  rw [List.range'_concat, List.foldlM_append, StateT.run_bind]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, one_mul]; rfl

/-! ## The terms -/
def termStep (t : ℕ) (B : Bytes) (c : R) (n : ℕ) : StateT Bytes Option R := do
  let x ← upTo (255 - t + n)
  pure ((c.setIfInBounds (256 - t + n) (co c (1 + x))).setIfInBounds (1 + x) (if (bytesToBits B)[n]! then -1 else 1))
theorem terms_eq (t : ℕ) (B : Bytes) :
    terms t B = (((List.range' 0 t).foldlM (termStep t B) (.replicate _ 0)).run (B.drop 8)).map (·.1) := by
  unfold terms
  rw [List.range_eq_range' (n := t), StateT.run'_eq]
  rfl
/-- After k of t turns. -/
def Partly (t k : ℕ) (z : R) : Prop := (∀ i < 256, co z i = -1 ∨ co z i = 0 ∨ co z i = 1) ∧ (∀ i < 256, 256 - t + k ≤ i → co z i = 0) ∧
  ∑ i ∈ range 256, (co z i).natAbs = k
theorem co_set (z : R) (j : ℕ) (v : ℤ) {i : ℕ} (hi : i < 256) : co (z.setIfInBounds j v) i = if i = j then v else co z i := by
  unfold co
  rw [getElem!_pos (z.setIfInBounds j v) i hi, getElem!_pos z i hi, Vector.getElem_setIfInBounds]
  exact if_congr eq_comm rfl rfl
theorem co_zero (i) (hi : i < 256) : co (.replicate _ 0) i = 0 := by simp [co, hi]
theorem Partly.zero {t : ℕ} : Partly t 0 (.replicate _ 0) :=
  ⟨fun i hi => .inr (.inl (co_zero i hi)), fun i hi _ => co_zero i hi, sum_eq_zero fun i hi => by rw [co_zero i (mem_range.1 hi)]; rfl⟩
theorem Partly.step {t k j : ℕ} {z : R} (h : Partly t k z) (hk : k < t ∧ t ≤ 64) (hj : j ≤ 256 - t + k) {v : ℤ} (hv : v = -1 ∨ v = 1) :
    Partly t (k + 1) ((z.setIfInBounds (256 - t + k) (co z j)).setIfInBounds j v) := by
  have e0 := h.2.1 (256 - t + k) (by omega) le_rfl
  refine ⟨fun i hi => ?_, fun i hi hi' => ?_, ?_⟩
  · rw [co_set _ _ _ hi, co_set _ _ _ hi]; have := h.1 i hi; have := h.1 j (by omega); split_ifs <;> omega
  · rw [co_set _ _ _ hi, co_set _ _ _ hi, if_neg (by omega), if_neg (by omega), h.2.1 i hi (by omega)]
  · have e : ∑ i ∈ range 256, ((co ((z.setIfInBounds (256 - t + k) (co z j)).setIfInBounds j v) i).natAbs + if i = j then (co z j).natAbs else 0) =
        ∑ i ∈ range 256, ((co z i).natAbs + (if i = j then 1 else 0) + if i = 256 - t + k then (co z j).natAbs else 0) :=
      sum_congr rfl fun i hi => by
        rw [co_set _ _ _ (mem_range.1 hi), co_set _ _ _ (mem_range.1 hi)]
        split_ifs with a b c <;> first | omega | (subst_vars; omega)
    simp only [sum_add_distrib, sum_ite_eq', mem_range, if_pos (show j < 256 by omega), if_pos (show 256 - t + k < 256 by omega), h.2.2] at e
    omega
theorem bit_at (B : Bytes) (n : ℕ) (h : n < 8 * B.length) : (bytesToBits B)[n]! = decide (B[n / 8]!.val / 2 ^ (n % 8) % 2 = 1) := by
  induction B generalizing n with
  | nil => simp at h
  | cons x B ih =>
    have l : (integerToBits x 8).length = 8 := by simp [integerToBits]
    rw [bytesToBits, List.flatMap_cons, get_append, l]
    split_ifs with c
    · rw [show n / 8 = 0 by omega, show n % 8 = n by omega, getElem!_pos (integerToBits x 8) n (c.trans_eq l.symm)]; simp [integerToBits]
    · rw [← bytesToBits, ih _ (by simp at h; omega), show n / 8 = (n - 8) / 8 + 1 by omega, show (n - 8) % 8 = n % 8 by omega]; simp

/-! ## The places -/
def setStep (I : List ℕ) (i : ℕ) : StateT Bytes Option (List ℕ) := do let x ← upTo i; pure (I ++ [if x ∈ I then i else x])
def rowSet (m r : ℕ) : StateT Bytes Option (List ℕ) := List.map (256 * r + ·) <$> (List.range' (256 - m) m).foldlM setStep []
theorem sets_eq (ρ : Row) (B : Bytes) : sets ρ B = (((List.range' 1 (ρ.k - 1)).mapM (rowSet ρ.m)).run B).map (·.1.flatten) := by
  unfold sets
  rw [StateT.run'_eq, StateT.run_map]
  change (Prod.fst : List ℕ × Bytes → List ℕ) <$> ((fun p : List (List ℕ) × Bytes => (p.1.flatten, p.2)) <$>
    StateT.run (List.mapM (rowSet ρ.m) _) B) = _
  generalize StateT.run (List.mapM (rowSet ρ.m) _) _ = o
  rcases o with _ | L <;> rfl

/-! ## The tries -/
/-- c' of one try, if it passes. -/
def passing (ρ : Row) (b : Bytes) : Option R := (terms (ρ.P.tau - 1) b).filter (Passes ρ)
variable (φ : Fns) (ρ : Row) (key label : Bytes) (s : ℕ)
/-- The first c' that passes in the first k tries. -/
def tried (k : ℕ) : Option R := (List.range k).findSome? fun r => passing ρ (φ.block key 19 (256 * s + r) label)
/-- The sample at place s under its label. -/
def placed : Option (R × List ℕ) := (tried φ ρ key label s 256).bind fun c =>
  (sets ρ ((List.range 3).flatMap fun a => φ.block key 16 (3 * s + a) label)).map (c, ·)
theorem sample_eq : sample φ ρ key label s = placed φ ρ key (φ.H "part" [label, le 8 (s / 2 ^ 20)]) (s % 2 ^ 20) := by
  unfold sample placed
  change (tried φ ρ key _ _ 256 >>= _) = _
  generalize tried φ ρ key _ _ 256 = o
  generalize sets ρ _ = u
  rcases o with _ | c <;> rcases u with _ | I <;> rfl
theorem tried_succ (k : ℕ) : tried φ ρ key label s (k + 1) =
    (tried φ ρ key label s k).or (passing ρ (φ.block key 19 (256 * s + k) label)) := by
  rw [tried, List.range_succ, List.findSome?_append, List.findSome?_singleton]
  rfl
theorem tried_stays {k j : ℕ} {z : R} (h : tried φ ρ key label s k = some z) (hj : k ≤ j) : tried φ ρ key label s j = some z := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [tried_succ, ih]; rfl
end Refine.RimeEarned.Drawn
