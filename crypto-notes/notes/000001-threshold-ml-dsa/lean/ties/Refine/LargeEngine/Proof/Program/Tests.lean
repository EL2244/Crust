import Refine.LargeEngine.Proof.Program.Built
import Refine.LargeEngine.Proof.Layout
/-! # What the check draws keeps the rules -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {c d e : Program} {P Q : Plan} {ρ : Ring}

/-- From c to d only vectors of the ring ρ and words are added. -/
structure Adds (ρ : Ring) (c d : Program) (m : ℕ) : Prop where
  shaped : Shaped d.plan
  grows : Grows c.plan d.plan
  same : d.plan.steps = c.plan.steps ∧ d.plan.last = c.plan.last ∧ d.plan.groups = c.plan.groups ∧ d.plan.values = c.plan.values ∧
    d.plan.tests = c.plan.tests
  mass : mass d.plan ≤ mass c.plan + m
  new : ∀ n ∈ d.plan.nodes.val, n ∈ c.plan.nodes.val ∨ n.ring = ρ
theorem Adds.refl (h : Shaped c.plan) : Adds ρ c c 0 := ⟨h, .refl _, ⟨rfl, rfl, rfl, rfl, rfl⟩, le_rfl, fun _ h => Or.inl h⟩
theorem Adds.trans {m n} (a : Adds ρ c d m) (b : Adds ρ d e n) : Adds ρ c e (m + n) :=
  ⟨b.shaped, a.grows.trans b.grows, ⟨b.same.1.trans a.same.1, b.same.2.1.trans a.same.2.1, b.same.2.2.1.trans a.same.2.2.1,
    b.same.2.2.2.1.trans a.same.2.2.2.1, b.same.2.2.2.2.trans a.same.2.2.2.2⟩, by have := a.mass; have := b.mass; omega,
    fun x hx => (b.new x hx).elim (a.new x) Or.inr⟩
theorem out_lt (hs : Shaped P) {s : Step} (h : s ∈ P.steps.val) : s.out.val < P.nodes.val.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have := (hs.steps i hi).2.2.2.2
  rw [stepAt_lt hi] at this
  revert this
  cases P.steps.val[i].kind <;> dsimp only
  · exact fun h => h.2.2.1.1
  · exact fun h => h.2.2.2.2.2.2.2.2.2.1.1
  · exact fun h => h.2.1.1
theorem masks_iff (hs : Shaped P) (g : Grows P Q) (e : Q.steps = P.steps) : (MasksOnly Q → MasksOnly P) ∧
    (MasksOnly P → (∀ n ∈ Q.nodes.val, n ∈ P.nodes.val ∨ n.ring ≠ .Wide ∨ n.shape = .Whole) → MasksOnly Q) := by
  have a : (∃ s ∈ Q.steps.val, s.ring = .Small ∧ (nodeAt Q s.out.val).ring = .Wide) ↔ ∃ s ∈ P.steps.val, s.ring = .Small ∧ (nodeAt P s.out.val).ring = .Wide := by
    rw [e]; exact exists_congr fun s => and_congr_right fun h => by rw [g.node (out_lt hs h)]
  refine ⟨fun h => ⟨a.1 h.1, e ▸ h.2.1, fun n hn => h.2.2 n (g.nodes.subset hn)⟩, fun h k => ⟨a.2 h.1, e ▸ h.2.1, fun n hn r => ?_⟩⟩
  rcases k n hn with k | k | k
  exacts [h.2.2 n k r, absurd r k, Or.inl k]
theorem testOk_more (hs : Shaped P) (g : Grows P Q) (e : Q.steps = P.steps) {T : Test}
    (hw : T.ring = .Wide → ∀ n ∈ Q.nodes.val, n ∈ P.nodes.val ∨ n.ring ≠ .Wide) (h : TestOk P T) : TestOk Q T := by
  obtain ⟨ρ, form, rows⟩ := T
  refine ⟨g.sourced h.1, ?_⟩
  cases rows with
  | none => exact h.2.imp id fun a => ⟨a.1, (masks_iff hs g e).2 a.2 fun n hn => (hw a.1 n hn).imp id Or.inl⟩
  | some R =>
    obtain ⟨-, a, b, d, f, i, j, k, l, m⟩ := h
    exact ⟨a, fun x => b ⟨x.1, (masks_iff hs g e).1 x.2⟩, e ▸ d, g.sourced f, g.sourced i, g.terms ▸ j.imp fun _ _ => g.sourced, g.sourced k,
      g.sourced l, g.spare m⟩
theorem mapM_snoc {α β : Type} (f : α → Makes β) (l : List α) (a : α) (c : Program) :
    (l ++ [a]).mapM f c = ((l.mapM f c).1 ++ [(f a (l.mapM f c).2).1], (f a (l.mapM f c).2).2) := by
  simp only [List.mapM_append, List.mapM_cons, List.mapM_nil, bind_run, pure_run]

variable [W : Fact Words64]
theorem adds_source (h : mass c.plan < 2 ^ 40) (hs : Shaped c.plan) {s k} (hk : k < 2 ^ 20) (h0 : 0 < k) (a : Admits c.plan.terms.slots.val ρ s) :
    Adds ρ c (source ρ s k c).2 (2 * (k + 1)) ∧ Sourced (source ρ s k c).2.plan (source ρ s k c).1 ρ k s ∧
      ∀ n ∈ (source ρ s k c).2.plan.nodes.val, n ∈ c.plan.nodes.val ∨ n.shape = s := by
  have m := moves_source (by omega) hs.last (ready_last hs) ρ s k (by omega)
  have e : (source ρ s k c).2.plan = withDrawn c.plan (.Source ρ s) ρ k s := rfl
  have e1 : (source ρ s k c).1 = word c.plan.nodes.val.length := rfl
  obtain ⟨b1, b2, -⟩ := drawn_new (P := c.plan) (by omega) (.Source ρ s) ρ k s (by omega) (.refl _)
  have := mass_withWords (P := c.plan) (.Source ρ s) k (by omega) (by omega)
  have n : ∀ n ∈ (source ρ s k c).2.plan.nodes.val, n ∈ c.plan.nodes.val ∨ n.ring = ρ ∧ n.shape = s := fun n hn => by
    rw [e, withDrawn, withNode_nodes _ (by omega), List.mem_append, List.mem_singleton] at hn
    exact hn.imp id fun x => by rw [x]; exact ⟨rfl, rfl⟩
  have v := len_val (P := c.plan) (by omega)
  refine ⟨⟨e ▸ shaped_source (by omega) hs (by omega) h0 a, m.grows, ⟨rfl, rfl, rfl, rfl, rfl⟩, m.mass, fun x hx => (n x hx).imp id (·.1)⟩, ?_,
    fun x hx => (n x hx).imp id (·.2)⟩
  rw [e, e1]
  exact ⟨⟨by rwa [v], by rw [v, b2], by rw [countAt, v, b2]; exact word_val (by omega), by rw [v, b2]⟩, _, by rw [v, b2]⟩
theorem adds_words (h : mass c.plan < 2 ^ 40) (hs : Shaped c.plan) {k} (hk : k < 2 ^ 20) (h0 : 0 < k) (hρ : ρ ≠ .Huge) :
    Adds ρ c (takeWords (.Zero ρ true) k c).2 (k + 1) ∧ Spare (takeWords (.Zero ρ true) k c).2.plan (takeWords (.Zero ρ true) k c).1 (.Zero ρ true) k :=
  ⟨⟨shaped_of hs (grows_words (by omega) _ _ (by omega)) rfl (pooled_words (by omega) (pooled_of hs) _ _ (by omega) h0 hρ (by simp))
    (fun i a b => absurd b (not_lt.2 a)) fun i a b => absurd b (not_lt.2 a), grows_words (by omega) _ _ (by omega), ⟨rfl, rfl, rfl, rfl, rfl⟩,
    takeWords_mass _ _ (by omega) (by omega), fun _ h => Or.inl h⟩, spare_words (by omega) (pooled_of hs) _ _ (by omega)⟩
omit W in
theorem mask_size {whole b slots : ℕ} (hw : 1 ≤ whole ∧ whole ≤ 32) (hb : 2 ≤ b ∧ b ≤ 8) (hs : 1 ≤ slots) :
    0 < whole * upTo (2 * b - 2) slots ∧ whole * upTo (2 * b - 2) slots ≤ 448 := by
  have a : 1 ≤ upTo (2 * b - 2) slots := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have d : upTo (2 * b - 2) slots ≤ 14 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
  exact ⟨Nat.mul_pos (by omega) a, (Nat.mul_le_mul hw.2 d).trans (by omega)⟩
theorem adds_masks (h : mass c.plan < 2 ^ 39) (hs : Shaped c.plan) {whole slots : ℕ} (hw : 1 ≤ whole ∧ whole ≤ 32) (h1 : 1 ≤ slots) (hρ : ρ ≠ .Huge)
    (l : List ℕ) (hl : l.length ≤ 20) (hb : ∀ b ∈ l, 2 ≤ b ∧ b ≤ 8) :
    Adds ρ c (l.mapM (fun b => source ρ .Whole (whole * upTo (2 * b - 2) slots)) c).2 (900 * l.length) ∧
      List.Forall₂ (fun w b => Sourced (l.mapM (fun b => source ρ .Whole (whole * upTo (2 * b - 2) slots)) c).2.plan w ρ (whole * upTo (2 * b - 2) slots) .Whole)
        (l.mapM (fun b => source ρ .Whole (whole * upTo (2 * b - 2) slots)) c).1 l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨.refl hs, .nil⟩
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton] at hl
    obtain ⟨a1, a2⟩ := ih (by omega) fun x hx => hb x (by simp [hx])
    obtain ⟨s1, s2⟩ := mask_size hw (hb b (by simp)) h1
    have := a1.mass
    obtain ⟨b1, b2, -⟩ := adds_source (ρ := ρ) (s := .Whole) (by omega) a1.shaped (by omega) s1 (by simp [Admits, hρ])
    rw [mapM_snoc]
    have t := a1.trans b1
    refine ⟨⟨t.shaped, t.grows, t.same, t.mass.trans (by simp only [List.length_append, List.length_singleton]; omega), t.new⟩, ?_⟩
    exact List.rel_append (a2.imp fun _ _ => b1.grows.sourced) (.cons b2 .nil)

end Refine.LargeEngine.Build
