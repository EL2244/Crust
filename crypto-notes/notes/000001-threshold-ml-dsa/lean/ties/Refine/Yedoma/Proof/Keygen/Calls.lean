import Refine.Yedoma.Statement.Keygen
import Refine.Yedoma.Proof.Basics
/-! # The calls of the engine in the program of key generation -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust yedoma
open yedoma.seed_engine.program
open _root_.seed_engine.program (Wire Public Place Tie Picks Early Check Ring Form View Dot Family Factors Parties)
open Builder (on)
variable [X : Engine] {c : gates.Builder} {b : Builder} {α : Type}

omit X in
theorem word_eq {i : Usize} {n : ℕ} (h : i.val = n) : word n = i := by subst h; simp
theorem on_answers {fits : Prop} {f : X.Program → Result (α × X.Program)} {a : α}
    (h : on (answers fits f) (.of c) = some (a, b)) : fits ∧ f c.program ⦃ a' p => a' = a ∧ b = .of { c with program := p } ⦄ := by
  simp only [on, answers, Option.map_eq_some_iff] at h
  obtain ⟨⟨a', p⟩, h, e⟩ := h
  split at h
  · cases e
    exact ⟨‹_›, spec_of_eq (returns_eq_some.1 h) ⟨rfl, rfl⟩⟩
  · cases h
omit X in
theorem run_get {σ : Type} {s : σ} {r : σ × σ} : (get : Does σ σ) s = some r ↔ r = (s, s) := by
  show some (s, s) = some r ↔ _
  simp [eq_comm]
omit X in
theorem vec_nil : vec ([] : List α) = alloc.vec.Vec.new α := vec_ext (by simp [vec_val])
omit X in
theorem linear_eq (a : Wire) : Form.impl.linear a = ok (form [] (some a)) := by simp [Form.impl.linear, form, vec_nil]
omit X in
theorem product_spec (a b : Wire) : layout.product a b ⦃ f => f = form [(a, b)] none ⦄ := by
  unfold layout.product
  step as ⟨y, hy⟩
  simp only [form, Form.mk.injEq, and_true]
  exact vec_ext (by rw [vec_val (by have := usize_big; simp; omega)]; simp [hy, alloc.slice.Slice.into_vec])

theorem source_call {fam ring n a} (h : on (Build.source fam ring n) (.of c) = some (a, b)) (i : Usize) (hi : i.val = n) :
    Program.source c.program fam ring i ⦃ a' p => a' = a ∧ b = .of { c with program := p } ⦄ := by
  have := (on_answers h).2; rwa [word_eq hi] at this
theorem given_call {ring n r a} (h : on (Build.given ring n r) (.of c) = some (a, b)) (i j : Usize) (hi : i.val = n) (hj : j.val = r) :
    Program.given c.program ring i j 0#u32 ⦃ a' p => a' = a ∧ b = .of { c with program := p } ⦄ := by
  have := (on_answers h).2; rwa [word_eq hi, word_eq hj] at this
theorem picks_call {n r a} (h : on (Build.picks n r) (.of c) = some (a, b)) (i j : Usize) (hi : i.val = n) (hj : j.val = r) :
    Program.picks c.program i j ⦃ a' p => a' = a ∧ b = .of { c with program := p } ⦄ := by
  have := (on_answers h).2; rwa [word_eq hi, word_eq hj] at this
theorem pick_call {l u a} (h : on (Build.pick l u) (.of c) = some (a, b)) (s : Slice Wire) (hs : s.val = l) :
    Program.pick c.program s u ⦃ a' p => a' = a ∧ b = .of { c with program := p } ⦄ := by
  have := (on_answers h).2; subst hs; rwa [slice_of_val] at this
theorem keep_call {l x U a} (h : on (Build.keep l x U) (.of c) = some (a, b)) :
    Program.keep c.program (form l x) U 0#usize ⦃ a' p => a' = a ∧ b = .of { c with program := p } ⦄ := (on_answers h).2
theorem open_call {l x U r a} (h : on (Build.open l x U r) (.of c) = some (a, b)) (j : Usize) (hj : j.val = r) :
    Program.open c.program (form l x) U j ⦃ a' p => a' = a ∧ b = .of { c with program := p } ⦄ := by
  have := (on_answers h).2; rwa [word_eq hj] at this
theorem keepIn_call {l x U slots a} (h : on (Build.keepIn l x U slots) (.of c) = some (a, b)) :
    Program.keep_in c.program (form l x) U 0#usize slots ⦃ a' p => a'.val = a ∧ b = .of { c with program := p } ⦄ := by
  simp only [on, Build.keepIn, Option.map_eq_some_iff] at h
  obtain ⟨⟨a', p⟩, h, e⟩ := h
  obtain ⟨v, p', h, e'⟩ := run_map.1 h
  cases e'; cases e
  simp only [answers] at h
  split at h
  · exact spec_of_eq (returns_eq_some.1 h) ⟨rfl, rfl⟩
  · cases h

omit X in
theorem groups_spec (n : Usize) (h : n.val ≤ 2816) : keygen.groups_of_five n ⦃ r => r.val = groups n.val ⦄ := by
  have hs : n.val.sqrt ≤ n.val := Nat.sqrt_le_self _
  have e : core.num.Usize.isqrt n ⦃ r => r.val = n.val.sqrt ⦄ := by
    simp only [core.num.Usize.isqrt, spec_ok]; exact usize_mk_val _ (by scalar_tac)
  unfold keygen.groups_of_five
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with e as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨r, hr⟩
  simp only [groups, upTo]
  scalar_tac

end Refine.Yedoma.Keygen
