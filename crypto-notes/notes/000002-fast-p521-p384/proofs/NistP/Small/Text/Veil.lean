import NistP.Small.Check.Veil
import Isa.Sym.OpLemmas
import NistP.Word.NormSound
/-! # Taking the alternating-bit mask off keeps the function -/
namespace NistP.Small.Text
open Isa
variable {F : Calls} {v : W} {b : Nat → Bool} {σ : Nat → W}

def value (F : Calls) (σ : Nat → W) (j : Nat) : Stmt → W
  | .op o a b c => o.eval (a.eval σ) (b.eval σ) (c.eval σ)
  | .cat l => catEval σ l
  | .sel x l => (l.getD (x.eval σ).toNat (.c 0)).eval σ
  | .app f l _ => (F.fn f (l.map (·.eval σ))).getD j 0
  | .assert _ => 0

theorem sat_value {i} {s : Stmt} : s.Sat F σ i ↔ ∀ j, j < s.width → σ (i + j) = value F σ j s := by
  cases s <;> simp [Stmt.Sat, Stmt.width, value]

theorem value_congr {τ : Nat → W} {j} : ∀ {s : Stmt}, (∀ a ∈ s.atoms, a.eval τ = a.eval σ) → value F τ j s = value F σ j s
  | .op .., h => by simp only [Stmt.atoms, List.forall_mem_cons] at h; simp only [value, h]
  | .cat l, h => by
    have : catNat τ l = catNat σ l := by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [Stmt.atoms, List.map_cons, List.forall_mem_cons] at h; simp only [catNat, h.1, ih h.2]
    simp only [value, catEval, this]
  | .sel x l, h => by
    simp only [Stmt.atoms, List.forall_mem_cons] at h
    simp only [value, h.1, List.getD_eq_getElem?_getD]
    cases q : l[(x.eval σ).toNat]? with
    | none => rfl
    | some a => exact h.2 a (List.mem_of_getElem? q)
  | .app _ l _, h => by simp only [value, List.map_congr_left (l := l) h]
  | .assert _, _ => rfl

theorem atoms_congr {τ : Nat → W} {i} {s : Stmt} (h : ∀ a ∈ s.atoms, a.eval τ = a.eval σ) (k : ∀ j, j < s.width → τ (i + j) = σ (i + j)) (e : s.Sat F σ i) : s.Sat F τ i :=
  sat_value.2 fun j hj => by rw [k j hj, sat_value.1 e j hj, value_congr h]

theorem sat_unique {τ : Nat → W} : ∀ (l : List Stmt) (i : Nat), wfBody i l = true → Sat F σ i l → Sat F τ i l → (∀ j, j < i → τ j = σ j) → ∀ j, j < i + (l.map (·.width)).sum → τ j = σ j
  | [], _, _, _, _, h => h
  | s :: l, i, w, a, c, h => fun j hj => by
    simp only [wfBody, Bool.and_eq_true, List.all_eq_true] at w
    have e (x) (hx : x ∈ s.atoms) : x.eval τ = x.eval σ := by
      cases x with
      | c => rfl
      | n j => exact h j (by simpa [Atom.lt] using w.1 _ hx)
    refine sat_unique l _ w.2 a.2 c.2 (fun j hj => ?_) j (by simpa [Nat.add_assoc] using hj)
    by_cases q : j < i
    · exact h j q
    · rw [show j = i + (j - i) by omega, sat_value.1 c.1 _ (by omega), sat_value.1 a.1 _ (by omega), value_congr e]

theorem bare_eval {a : Atom} (h : bare b a = true) : a.eval (fun i => σ i ^^^ under v b i) = a.eval σ := by
  cases a with
  | c => rfl
  | n j => simp only [bare, Bool.not_eq_true'] at h; simp [Atom.eval, under, h]

theorem branch_eval {i a a'} (h : branch v b i a = some a') : a'.eval (fun i => σ i ^^^ under v b i) = a.eval σ ^^^ under v b i := by
  cases a with
  | c => cases h; rfl
  | n j => simp only [branch] at h; split at h <;> cases h; rename_i e; simp [Atom.eval, under, beq_iff_eq.1 e]

theorem lifted_sat {i s t} (h : lifted v b i s = some t) (e : s.Sat F σ i) : t.Sat F (fun i => σ i ^^^ under v b i) i ∧ t.width = s.width := by
  unfold lifted at h
  split at h
  iterate 2
    cases h
    refine ⟨?_, rfl⟩
    simp only [Stmt.Sat, Op.eval, Atom.eval] at e ⊢
    rw [e]; generalize under v b _ = p; generalize under v b _ = q; ext; simp; grind
  · split at h <;> rename_i c
    case isFalse => cases h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    refine ⟨?_, rfl⟩
    simp only [Stmt.Sat, bare_eval c, branch_eval hx, branch_eval hy] at e ⊢
    rw [e]; simp only [Op.eval]; split <;> rfl
  · split at h <;> cases h
    rename_i c
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at c
    exact ⟨atoms_congr (fun a ha => bare_eval (c.1 a ha)) (fun j hj => by simp [under, c.2 j hj]) e, rfl⟩

theorem liftAll_sat : ∀ {l i t}, liftAll v b i l = some t → Sat F σ i l → Sat F (fun i => σ i ^^^ under v b i) i t
  | [], _, _, h, _ => by cases h; trivial
  | s :: l, i, _, h, e => by
    simp only [liftAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨p, q⟩ := lifted_sat hx e.1
    exact ⟨p, q ▸ liftAll_sat hy e.2⟩

theorem liftsTo_all {b} : ∀ {i l l'}, liftsTo v b i l l' = true → liftAll v b i l = some l'
  | _, [], [], _ => rfl
  | i, s :: r, s' :: r', h => by
    simp only [liftsTo, Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨⟨a, e, k⟩, h⟩ := h
    simp [liftAll, e, liftsTo_all h, Sym.Stmt.eq_of_same k]

theorem unveils_sound {t} {f : Fn} {body} (c : unveils v t f body = true) (x : List W) : Fn.eval F { f with body } x = f.eval F x := by
  simp only [unveils, Bool.and_eq_true, List.all_eq_true, and_assoc] at c
  have hb := liftsTo_all c.1
  replace c := c.2
  simp only [← and_assoc] at c
  have u := sat_unique body f.nIn c.1.1.2 (liftAll_sat hb (f.nodes_sat F x c.1.1.1)) (Fn.nodes_sat F { f with body } x c.1.1.2) fun j hj => by
    rw [Fn.nodes_in F f x j hj, Fn.nodes_in F { f with body } x j hj]; simp [under, Nat.not_le.2 hj, Nat.ble_eq]
  refine List.map_congr_left fun a ha => .trans ?_ (bare_eval (v := v) (c.1.2 a ha))
  cases a with
  | c => rfl
  | n j => exact u j (by simpa [Atom.lt] using c.2 _ ha)

end NistP.Small.Text
