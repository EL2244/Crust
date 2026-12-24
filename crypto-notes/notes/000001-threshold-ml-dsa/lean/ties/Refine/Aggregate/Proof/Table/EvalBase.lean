import Refine.Aggregate.Proof.Field.Eq
import Refine.Aggregate.Proof.Table.MathEval
import Refine.Aggregate.Proof.Table.MathPoints
import Refine.Aggregate.Statement.Systems
import Rust.AggregateVerify.Funs.TableEval
open Refine.Aggregate.Field aggregate_verify.table aggregate_verify.table.eval

namespace Refine.Aggregate.Table.Eval
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Terms hiding pt

theorem range_loop {σ β : Type}
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range Usize) (s : σ)
    (hn : it.end.val = n) (hz : it.start.val = 0) (h0 : I 0 s)
    (hs : ∀ (i : Usize) it it' s, i.val < n →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it s, core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) → I n s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (it, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.1.start.val)
    (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨hn, by simp [hz], hz ▸ h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    refine spec_mono (hs _ it it' s hi e h3) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨by rw [← h1, ← e2], by dsimp only; omega, by rw [← e1] at h; exact h⟩, by dsimp only; omega⟩
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ :=
      spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    refine spec_mono (hd _ s e (by rwa [show n = it'.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) = ok (.Continue v) := rfl

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

abbrev El := field.E 4#usize
abbrev Wd := field.Wide 4#usize

def Each {α : Type} (R : α → E4 → Prop) (a : List α) (f : ℕ → E4) : Prop := ∀ k (h : k < a.length), R a[k] (f k)

def IsW (w : Wd) (x : E4) : Prop := WOk w ∧ toW w = x
def IsE (e : El) (x : E4) : Prop := toE4 e = x
abbrev Holds := Each IsW
abbrev Reads := Each IsE

def upTo (i : ℕ) (f g : ℕ → E4) (k : ℕ) : E4 := if k < i then g k else f k

section
variable {α : Type} {R : α → E4 → Prop} {a : List α} {f g : ℕ → E4}

theorem Each.start (h : Each R a f) : Each R a (upTo 0 f g) := fun k hk => by simpa [upTo] using h k hk

theorem Each.here {i : ℕ} (h : Each R a (upTo i f g)) (hi : i < a.length) : R a[i] (f i) := by
  simpa [upTo] using h i hi

theorem Each.next {i : ℕ} (h : Each R a (upTo i f g)) {x : α} (hx : R x (g i)) :
    Each R (a.set i x) (upTo (i + 1) f g) := by
  intro k hk
  rw [List.getElem_set]
  split_ifs with e
  · subst e; simpa [upTo] using hx
  · have := h k (by simpa using hk)
    have e2 : k < i + 1 ↔ k < i := by omega
    simpa only [upTo, e2] using this

theorem Each.done {n : ℕ} (h : Each R a (upTo n f g)) (hn : a.length = n) : Each R a g :=
  fun k hk => by simpa [upTo, hn ▸ hk] using h k hk

theorem Each.congr (h : Each R a f) (e : ∀ k < a.length, f k = g k) : Each R a g :=
  fun k hk => e k hk ▸ h k hk

theorem Each.replicate {x : α} {y : E4} (n : ℕ) (h : R x y) : Each R (List.replicate n x) fun _ => y :=
  fun k hk => by simpa using h
end

theorem pt4_lt {l : List El} {i : ℕ} (h : i < l.length) : pt4 l i = toE4 l[i] := by
  simp [pt4, Aggregate.Reader.pt, h]

def Tab (v : List El) (n : ℕ) (f : ℕ → E4) : Prop := v.length = n ∧ ∀ i < n, pt4 v i = f i

theorem Tab.get {v : List El} {n : ℕ} {f : ℕ → E4} (h : Tab v n f) {i : ℕ} (hi : i < v.length) :
    toE4 v[i] = f i := by rw [← pt4_lt hi, h.2 i (h.1 ▸ hi)]

def OuterOk (L : TermList E4) (P : ℕ → E4) (rb : ℕ) (v : List El) : Prop :=
  v.length = 4 * (2 ^ rb * 64) ∧
    ∀ s < 4, ∀ r < 2 ^ rb, ∀ c < 64, pt4 v ((s * 2 ^ rb + r) * 64 + c) = L.low P rb s r c

structure TabOk (L : TermList E4) (P : ℕ → E4) (t : Tables 4#usize) : Prop where
  col : Tab t.col_hi.val (2 ^ (L.MU - 6)) (L.colHi P)
  row : ∀ j (h : j < t.row_hi.val.length), Tab t.row_hi.val[j].val (2 ^ (L.M - (5 + j))) (L.rowHi P (5 + j))
  outer : ∀ j (h : j < t.outer.val.length), OuterOk L P (5 + j) t.outer.val[j].val
  ty : Tab t.ty_eq.val L.types.length (L.tyEq P)

def TabsOk {N : Usize} (L : TermList E4) (P : ℕ → ℕ → E4) (tb : Array (Tables 4#usize) N) : Prop :=
  0 < N.val ∧ ∀ k (h : k < tb.val.length), TabOk L (P k) tb.val[k]

def absRun (r : terms.Run) : Run := ⟨r.r0.val, r.sr.val, r.c0.val, r.sc.val, r.len.val⟩
noncomputable def absTerm (x : terms.Term 4#usize) : Term E4 := ⟨x.ty.val, x.tpl.val, absRun x.run, toE4 x.coef⟩
noncomputable def absTpl (p : terms.Template 4#usize) : Template E4 :=
  ⟨p.rb.val, p.entries.val.map fun x => (x.1.val, x.2.1.val, x.2.2.1.val, toE4 x.2.2.2)⟩

theorem absTerms_terms (t : terms.Terms 4#usize) : (absTerms t).terms = t.terms.val.map absTerm := rfl
theorem absTerms_tpls (t : terms.Terms 4#usize) : (absTerms t).tpls = t.templates.val.map absTpl := rfl

variable {N : Usize}

@[step] theorem reduced_spec (w : Array Wd N) (f : ℕ → E4) (h : Holds w.val f) :
    reduced w ⦃ v => Reads v.val f ⦄ := by
  unfold reduced reduced_loop
  step as ⟨z, hz, _⟩
  refine range_loop _ N.val (fun i (v : Array El N) => Reads v.val (upTo i (fun _ => 0) f)) _ _ _ rfl rfl
    (Each.start (by rw [Array.repeat_val]; exact Each.replicate _ hz)) ?_ ?_
  · intro i it it' v hi e hv
    unfold reduced_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨x, hx⟩
    have := h i.val (by simpa using hi)
    rw [← hx] at this
    step with Wide_reduce_spec _ this.1 as ⟨y, hy⟩
    step as ⟨a, ha⟩
    exact ⟨_, rfl, by rw [ha, Array.set_val_eq]; exact hv.next (hy.trans this.2)⟩
  · intro it v e hv
    unfold reduced_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv.done (by simp)⟩

@[step] theorem add_elements_spec (acc : Array Wd N) (x : Array El N) (f g : ℕ → E4) (h : Holds acc.val f)
    (hx : Reads x.val g) : add_elements acc x ⦃ a => Holds a.val fun k => f k + g k ⦄ := by
  unfold add_elements add_elements_loop
  refine range_loop _ N.val (fun i (v : Array Wd N) => Holds v.val (upTo i f fun k => f k + g k)) _ _ _ rfl rfl
    h.start ?_ ?_
  · intro i it it' v hi e hv
    unfold add_elements_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨w, back, hw, hback⟩
    step as ⟨y, hy⟩
    have h1 := hv.here (by simpa using hi)
    have h2 := hx i.val (by simpa using hi)
    rw [← hw] at h1
    rw [← hy] at h2
    step with Wide_add_e_spec _ _ h1.1 as ⟨w', hw1, hw2⟩
    exact ⟨_, rfl, by rw [hback, Array.set_val_eq]; exact hv.next ⟨hw1, by rw [hw2, h1.2, h2]⟩⟩
  · intro it v e hv
    unfold add_elements_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv.done (by simp)⟩

end Refine.Aggregate.Table.Eval
