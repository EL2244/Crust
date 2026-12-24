import Refine.SeedEngine.Statement.HonestTable
import Refine.SeedEngine.Proof.Honest.Table
/-! # The values of a true table -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Exists
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan}

/-- Equations that read earlier entries alone have a solution. -/
theorem fixed {ι α : Type} [Inhabited α] {r : ι → ι → Prop} (wf : WellFounded r) (F : ι → (ι → α) → α)
    (h : ∀ i x y, (∀ a, r a i → x a = y a) → F i x = F i y) : ∃ x, ∀ i, x i = F i x :=
  ⟨wf.fix fun i ih => F i fun a => if h : r a i then ih a h else default, fun i => by
    rw [wf.fix_eq]; exact h _ _ _ fun a ha => dif_pos ha⟩

theorem foldl_congr {α β : Type} {f g : β → α → β} (l : List α) (h : ∀ a ∈ l, ∀ b, f b a = g b a) (b : β) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, List.foldl_cons, h a (by simp), ih fun c hc => h c (by simp [hc])]
theorem linear_congr {n : Node} {x y u v : ℕ → Vec} (h : ∀ a ∈ operands n.op, x a = y a) (h' : ∀ p ∈ coefficients n.op, u p = v p) :
    linear n x u = linear n y v := by
  unfold linear
  split <;> rename_i e <;> (try simp only [e, operands, coefficients] at h h')
  · rw [h _ (by simp), h _ (by simp)]
  · rw [h _ (by simp)]
  · rw [h _ (by simp), h' _ (by simp)]
  · rw [h _ (by simp), h' _ (by simp)]
  · exact foldl_congr _ (fun a ha b => by rw [h _ (List.mem_map_of_mem ha)]) _
  · exact congrArg _ (List.flatMap_congr fun a ha => by rw [h _ (List.mem_map_of_mem (f := (·.1.val)) ha)])
  · rw [h _ (by simp)]
  · rw [h' _ (by simp), List.flatMap_congr fun a ha => by rw [h _ (List.mem_map_of_mem ha)]]
  · rfl
theorem evaluate_congr {x y : ℕ → Vec} (ring c) {f : Form} (hs : f.star = none) (h : ∀ a ∈ formWires f, x a = y a) :
    evaluate x ring c f = evaluate y ring c f := by
  rw [Terms.evaluate_plain hs, Terms.evaluate_plain hs]
  rw [foldl_congr (g := fun sum p => sum.add ((y p.1.val).mul (y p.2.val))) _ fun p hp b => by
    rw [h p.1.val (by simp only [formWires, List.mem_append, List.mem_flatMap]; exact .inl ⟨p, hp, by simp⟩),
      h p.2.val (by simp only [formWires, List.mem_append, List.mem_flatMap]; exact .inl ⟨p, hp, by simp⟩)]]
  congr 1
  cases e : f.linear with
  | none => rfl
  | some a => exact h _ (by simp [formWires, e])
theorem place_once {f : Step → List ℕ} (h : (P.steps.val.flatMap f).Nodup) {p p' w : ℕ} (hp : p < P.steps.val.length)
    (hp' : p' < P.steps.val.length) (a : w ∈ f (step P p)) (b : w ∈ f (step P p')) : p = p' := by
  have := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 h).2
  rw [← step_eq hp] at a
  rw [← step_eq hp'] at b
  rcases lt_trichotomy p p' with c | c | c
  · exact absurd b (List.disjoint_left.1 (this p p' hp hp' c) a)
  · exact c
  · exact absurd a (List.disjoint_left.1 (this p' p hp' hp c) b)
theorem out_once (pl : Placed P) {p p' : ℕ} (hp : p < P.steps.val.length) (hp' : p' < P.steps.val.length) {w : ℕ}
    (a : (step P p).out.map (·.val) = some w) (b : (step P p').out.map (·.val) = some w) : p = p' := by
  obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.1 a
  obtain ⟨o', e', b⟩ := Option.map_eq_some_iff.1 b
  exact place_once pl.apart.1 hp hp' (w := o.val) (by simp [e]) (by simp [e', b])
theorem public_once (pl : Placed P) {p p' : ℕ} (hp : p < P.steps.val.length) (hp' : p' < P.steps.val.length) {w : ℕ}
    (a : (step P p).public.map (·.val) = some w) (b : (step P p').public.map (·.val) = some w) : p = p' := by
  obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.1 a
  obtain ⟨o', e', b⟩ := Option.map_eq_some_iff.1 b
  exact place_once pl.apart.2 hp hp' (w := o.val) (by simp [e]) (by simp [e', b])

/-- Wires and public vectors, in the order in which they stand. -/
def rank (P : Plan) : ℕ ⊕ ℕ → ℕ × ℕ
  | .inl w => (2 * (node P w).ready.val + 1, w)
  | .inr u => (2 * (shown P u).ready.val, 0)
def Before (P : Plan) (a b : ℕ ⊕ ℕ) : Prop := Prod.Lex (· < ·) (· < ·) (rank P a) (rank P b)
theorem before_wf : WellFounded (Before P) := InvImage.wf (rank P) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

def KeptAt (P : Plan) (w p : ℕ) : Prop := p < P.steps.val.length ∧ (step P p).kind = .Kept ∧ (step P p).out.map (·.val) = some w
def ShownAt (P : Plan) (u p : ℕ) : Prop := p < P.steps.val.length ∧ Showing (step P p) ∧ (step P p).public.map (·.val) = some u
/-- The value of a form, or what is handed in. -/
def formValue (P : Plan) (handed x : ℕ → Vec) (p : ℕ) : Vec :=
  (step P p).form.elim (handed p) (evaluate x (step P p).ring (step P p).count.val)
/-- What place p shows, where an input has the chosen values. -/
def reply (P : Plan) (values handed x : ℕ → Vec) (p : ℕ) : Vec := match (step P p).kind with
  | .Input _ => ((step P p).out.elim .none fun a => values a.val).sub ((step P p).mask.elim .none fun a => x a.val)
  | _ => masked x (step P p) (handed p)
/-- The equations of the values. -/
def rule (P : Plan) (drawnAs : ℕ → Vec) (values publics handed : ℕ → Vec) : ℕ ⊕ ℕ → (ℕ ⊕ ℕ → Vec) → Vec
  | .inl w, x => if w < P.nodes.val.length then match (node P w).op with
      | .Drawn .. => drawnAs w
      | .Given | .OfSet _ => values w
      | .Shown => if h : ∃ p, KeptAt P w p then formValue P handed (x ∘ .inl) h.choose else values w
      | _ => linear (node P w) (x ∘ .inl) (x ∘ .inr)
    else .none
  | .inr u, x => if h : ∃ p, ShownAt P u p then reply P values handed (x ∘ .inl) h.choose else publics u

theorem wire_before {a r : ℕ} {b} (h : (node P a).ready.val < r) (e : 2 * r ≤ (rank P b).1) : Before P (.inl a) b :=
  Prod.lex_def.2 (.inl (by simp only [rank] at *; omega))
/-- What a place reads stands before its round. -/
theorem reads_before (h : OnFields P) {p : ℕ} (hp : p < P.steps.val.length) :
    (∀ f ∈ (step P p).form, ∀ w ∈ formWires f, (node P w).ready.val < (step P p).round.val) ∧
    ∀ a ∈ (step P p).mask, (node P a.val).ready.val < (step P p).round.val := by
  obtain ⟨-, -, -, r1, -, -, -, -, -, -, -, -, hm, -, -, hf, -⟩ := h.stepsF p hp
  refine ⟨fun f e => (hf f e).2.2, fun a e => ?_⟩
  obtain ⟨w, r, i, d⟩ := hm a e
  obtain ⟨-, -, -, -, n⟩ := h.nodesF _ w.1
  simp only [d] at n
  omega
theorem formValue_congr (h : OnFields P) {p : ℕ} (hp : p < P.steps.val.length) (handed : ℕ → Vec) {x y : ℕ → Vec}
    (e : ∀ a, (node P a).ready.val < (step P p).round.val → x a = y a) : formValue P handed x p = formValue P handed y p := by
  unfold formValue
  cases c : (step P p).form with
  | none => rw [Option.elim_none, Option.elim_none]
  | some f =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hf, -⟩ := h.stepsF p hp
    exact evaluate_congr _ _ (hf f c).1.1 fun a ha => e a ((reads_before h hp).1 f c a ha)
theorem reply_congr (h : OnFields P) {p : ℕ} (hp : p < P.steps.val.length) (values handed : ℕ → Vec) {x y : ℕ → Vec}
    (e : ∀ a, (node P a).ready.val < (step P p).round.val → x a = y a) : reply P values handed x p = reply P values handed y p := by
  have f := formValue_congr h hp handed e
  unfold formValue at f
  unfold reply masked
  simp only [show ∀ y, pointsAt y (step P p) = _ from fun y => funext (h.pointsAt hp y)]
  cases c : (step P p).mask with
  | none => split; exacts [rfl, f]
  | some a => simp only [Option.elim, e _ ((reads_before h hp).2 a c)] at f ⊢; rw [f]
theorem kept_rank (h : OnFields P) {w p : ℕ} (k : KeptAt P w p) : 2 * (step P p).round.val ≤ (rank P (.inl w)).1 := by
  obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.1 k.2.2
  simp [rank, (Safe.out_facts (h.steps p k.1) e).2.2.2]
theorem shown_rank (h : OnFields P) {u p : ℕ} (k : ShownAt P u p) : 2 * (step P p).round.val ≤ (rank P (.inr u)).1 := by
  obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.1 k.2.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hu, -⟩ := h.stepsF p k.1
  simp [rank, (hu o e).2]
theorem local_before (h : OnFields P) {w : ℕ} (hw : w < P.nodes.val.length) (l : Local (node P w).op) :
    (∀ a ∈ operands (node P w).op, Before P (.inl a) (.inl w)) ∧ ∀ p ∈ coefficients (node P w).op, Before P (.inr p) (.inl w) := by
  obtain ⟨-, a, b⟩ := local_more (h.nodesF w hw) l
  refine ⟨fun c hc => Prod.lex_def.2 ?_, fun c hc => Prod.lex_def.2 (.inl ?_)⟩
  · have := (a c hc).1; have := (a c hc).2.2.1; simp only [rank]; omega
  · have := (b c hc).2; simp only [rank]; omega

theorem local_of (h : OnFields P) {w : ℕ} (hw : w < P.nodes.val.length) (c1 : ∀ r a, (node P w).op = .Drawn r a → False)
    (c2 : (node P w).op = .Given → False) (c3 : (node P w).op = .Shown → False) : Local (node P w).op := by
  have := (h.nodesF w hw).2.2.2.2
  cases e : (node P w).op <;> first | trivial | exact c1 _ _ e | exact c2 e | exact c3 e | simpa only [e] using this
theorem rule_congr (h : OnFields P) (drawnAs values publics handed : ℕ → Vec) (i x y) (e : ∀ a, Before P a i → x a = y a) :
    rule P drawnAs values publics handed i x = rule P drawnAs values publics handed i y := by
  cases i with
  | inr u =>
    simp only [rule]
    split
    · rename_i c
      exact reply_congr h c.choose_spec.1 _ _ fun a ha => e _ (wire_before ha (shown_rank h c.choose_spec))
    · rfl
  | inl w =>
    simp only [rule]
    split
    swap; · rfl
    rename_i hw
    have l := fun l => local_before h hw l
    split
    · rfl
    · rfl
    · rfl
    · split
      · rename_i c
        exact formValue_congr h c.choose_spec.1 _ fun a ha => e _ (wire_before ha (kept_rank h c.choose_spec))
      · rfl
    · rename_i c1 c2 c3 c4
      have l := l (local_of h hw c1 c2 c4)
      exact linear_congr (fun a ha => e _ (l.1 a ha)) fun a ha => e _ (l.2 a ha)

end Refine.SeedEngine.Batch.Proof.Exists
