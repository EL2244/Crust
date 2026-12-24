import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.Polynomial.Basic
import NistP.Formulas.Rounds

/-!
# What a schedule in rounds means

The model: values lie in a commutative algebra `R` over a ring `k` of constants. Linear combinations with coefficients
in `k` are free, whatever their size and number. A round makes at most `width` multiplications or squarings of values that are
known from the rounds before (`IsRun`). `fits_sound` and `fits_loop_sound` say that a program accepted by
`Schedule.fits` can be computed in this model with the stated depth (for a loop: rounds a turn), width and counts.

The theorems hold for every `k` and `R`. For `R = k` every value is known at once and they say next to nothing. The
case with content is the ring of polynomials in the inputs over `k = ℤ[1/2]`; the one run that they give there maps to a
run on any inputs (`IsRun.map`, `known_map`). The last example shows, for one variable, that depth matters.

A schedule may declare its last inputs constant. The theorems then speak only of runs in which these inputs lie in `k`.
In `Schedules.lean` this is the input 1/2 of the programs; the generator takes it from the names, and Lean does not check it.
-/
namespace NistP
namespace Rounds
universe u v

/-- What one multiplier does in a round. -/
inductive Op (R : Type v) where
  | mul (a b : R)
  | sq (a : R)

variable {k : Type u} {R : Type v} [CommRing k] [CommRing R] [Algebra k R]

def Op.val : Op R → R
  | .mul a b => a * b
  | .sq a => a * a

def Op.args : Op R → List R
  | .mul a b => [a, b]
  | .sq a => [a]

def Op.isMul : Op R → Bool
  | .mul .. => true
  | .sq _ => false

variable (k) in
/-- The values that are known from the inputs `S` after the rounds `rs`: the linear combinations of 1, the inputs and
the results of all operations made. -/
def known (S : Set R) (rs : List (List (Op R))) : Submodule k R :=
  Submodule.span k (insert 1 S ∪ {x | ∃ op ∈ rs.flatten, op.val = x})

variable (k) in
/-- The rounds `rs` are a computation from the inputs `S` with `width` multipliers: each round has at most `width`
operations, whose operands are known from the earlier rounds; there are `m` products and `q` squares in all. -/
structure IsRun (width m q : ℕ) (S : Set R) (rs : List (List (Op R))) : Prop where
  width : ∀ r ∈ rs, r.length ≤ width
  ready : ∀ (i : ℕ) (h : i < rs.length), ∀ op ∈ rs[i], ∀ a ∈ op.args, a ∈ known k S (rs.take i)
  muls : rs.flatten.countP Op.isMul = m
  sqs : rs.flatten.countP (!·.isMul) = q

section Map
variable {R' : Type*} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R')

def Op.map : Op R → Op R'
  | .mul a b => .mul (φ a) (φ b)
  | .sq a => .sq (φ a)

/-- What is known stays known under a homomorphism, such as the evaluation of polynomials at given inputs. -/
theorem known_map {S : Set R} {rs : List (List (Op R))} {x : R} (h : x ∈ known k S rs) :
    φ x ∈ known k (φ '' S) (rs.map (·.map (Op.map φ))) := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem y hy =>
    refine Submodule.subset_span ?_
    rcases hy with (rfl | hy) | ⟨op, hop, rfl⟩
    · exact .inl (.inl (map_one φ))
    · exact .inl (.inr ⟨y, hy, rfl⟩)
    · refine .inr ⟨op.map φ, by rw [← List.map_flatten]; exact List.mem_map_of_mem hop, ?_⟩
      cases op <;> simp [Op.map, Op.val]

/-- A run maps to a run of the same shape. -/
theorem IsRun.map {w m q : ℕ} {S : Set R} {rs : List (List (Op R))} (h : IsRun k w m q S rs) :
    IsRun k w m q (φ '' S) (rs.map (·.map (Op.map φ))) := by
  have e : ∀ op : Op R, (op.map φ).isMul = op.isMul := fun op => by cases op <;> rfl
  refine ⟨by simpa using h.width, fun i hi op hop a ha => ?_, ?_, ?_⟩
  · rw [List.getElem_map] at hop
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hop
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ o.args, φ b = a := by cases o <;> simp_all [Op.map, Op.args, eq_comm]
    rw [← List.map_take]
    exact known_map φ (h.ready i (by simpa using hi) o ho b hb)
  · rw [← List.map_flatten, List.countP_map, ← h.muls]; exact List.countP_congr fun op _ => by simp [e]
  · rw [← List.map_flatten, List.countP_map, ← h.sqs]; exact List.countP_congr fun op _ => by simp [e]

end Map

/-! ## From operations with times to rounds -/

variable (k) in
/-- What is known at time `t`, given operations with their times. -/
def upTo (S : Set R) (J : List (ℤ × Op R)) (t : ℤ) : Submodule k R :=
  Submodule.span k (insert 1 S ∪ {x | ∃ j ∈ J, j.1 ≤ t ∧ j.2.val = x})

theorem upTo_mono (S : Set R) (J : List (ℤ × Op R)) : Monotone (upTo k S J) := by
  intro t t' h
  refine Submodule.span_mono (Set.union_subset_union_right _ ?_)
  rintro x ⟨j, hj, h1, h2⟩
  exact ⟨j, hj, h1.trans h, h2⟩

/-- The operations sorted into the rounds `lo + 1 .. lo + N`. -/
def sortRounds (J : List (ℤ × Op R)) (lo : ℤ) (N : ℕ) : List (List (Op R)) :=
  (List.range N).map fun (i : ℕ) => (J.filter fun j => j.1 = lo + i + 1).map (·.2)

omit [CommRing R] in
theorem countP_sortRounds (P : Op R → Bool) (J : List (ℤ × Op R)) (lo : ℤ) (N : ℕ) :
    (sortRounds J lo N).flatten.countP P = J.countP fun j => P j.2 && decide (lo < j.1 ∧ j.1 ≤ lo + N) := by
  induction N with
  | zero =>
    simp only [sortRounds, List.range_zero, List.map_nil, List.flatten_nil, List.countP_nil]
    symm; rw [List.countP_eq_zero]; intro j _; simp
  | succ N ih =>
    unfold sortRounds at ih ⊢
    rw [List.range_succ, List.map_append, List.flatten_append, List.countP_append, ih]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.countP_map,
      List.countP_filter]
    clear ih
    induction J with
    | nil => simp
    | cons j J ih =>
      simp only [List.countP_cons, ← ih, Function.comp]
      by_cases hp : P j.2 = true <;> simp only [hp, Bool.true_and, Bool.false_and, decide_eq_true_eq] <;>
        push_cast <;> (try split_ifs) <;> omega

omit [CommRing R] in
theorem take_sortRounds (J : List (ℤ × Op R)) (lo : ℤ) {i N : ℕ} (h : i ≤ N) :
    (sortRounds J lo N).take i = sortRounds J lo i := by
  simp [sortRounds, ← List.map_take, List.take_range, h]

theorem upTo_le_known (S : Set R) (J : List (ℤ × Op R)) (lo : ℤ) (N : ℕ) (hlo : ∀ j ∈ J, lo < j.1) :
    upTo k S J (lo + N) ≤ known k S (sortRounds J lo N) := by
  refine Submodule.span_mono (Set.union_subset_union_right _ ?_)
  rintro x ⟨j, hj, h1, h2⟩
  refine ⟨j.2, ?_, h2⟩
  have := hlo j hj
  simp only [sortRounds, List.mem_flatten, List.mem_map, List.mem_range]
  refine ⟨_, ⟨(j.1 - lo - 1).toNat, by omega, rfl⟩, ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨j, ⟨hj, by omega⟩, rfl⟩

theorem isRun_sortRounds {w : ℕ} (S : Set R) (J : List (ℤ × Op R)) (lo : ℤ) (N : ℕ)
    (hr : ∀ j ∈ J, lo < j.1 ∧ j.1 ≤ lo + N) (hw : ∀ t, J.countP (fun j => j.1 = t) ≤ w)
    (ha : ∀ j ∈ J, ∀ a ∈ j.2.args, a ∈ upTo k S J (j.1 - 1)) :
    IsRun k w (J.countP (·.2.isMul)) (J.countP (!·.2.isMul)) S (sortRounds J lo N) := by
  have hc : ∀ P : Op R → Bool, (sortRounds J lo N).flatten.countP P = J.countP fun j => P j.2 := fun P => by
    rw [countP_sortRounds]
    exact List.countP_congr fun j hj => by simp [hr j hj]
  refine ⟨?_, ?_, hc _, hc _⟩
  · intro r hr
    simp only [sortRounds, List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    rw [List.length_map, ← List.countP_eq_length_filter]
    exact hw _
  · intro i h op hop a haa
    have hi : i < N := by simpa [sortRounds] using h
    rw [take_sortRounds J lo hi.le]
    simp only [sortRounds, List.getElem_map, List.getElem_range, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hop
    obtain ⟨j, ⟨hj, ht⟩, rfl⟩ := hop
    refine upTo_le_known S J lo i (fun j hj => (hr j hj).1) ?_
    have := ha j hj a haa
    rwa [show j.1 - 1 = lo + i by omega] at this

/-! ## The operations of one expression -/

/-- The multiplications and squarings of an expression, with their operands. -/
def ops (free : List ℕ) (env : List R) : Expr → List (Op R)
  | .var _ | .const _ => []
  | .add a b | .sub a b => ops free env a ++ ops free env b
  | .neg a | .smul _ a => ops free env a
  | .mul a b => ops free env a ++ ops free env b ++
      if a.isConst free || b.isConst free then [] else [.mul (a.eval env) (b.eval env)]
  | .sq a => ops free env a ++ if a.isConst free then [] else [.sq (a.eval env)]

theorem countP_ops (free : List ℕ) (env : List R) (e : Expr) :
    (ops free env e).countP Op.isMul = e.muls free ∧ (ops free env e).countP (!·.isMul) = e.sqs free := by
  induction e with
  | mul a b ha hb => simp only [ops, Expr.muls, Expr.sqs, List.countP_append, ha, hb]; split_ifs <;> simp [Op.isMul]
  | sq a ha => simp only [ops, Expr.muls, Expr.sqs, List.countP_append, ha]; split_ifs <;> simp [Op.isMul]
  | _ => simp_all [ops, Expr.muls, Expr.sqs]

theorem length_ops (free : List ℕ) (env : List R) (e : Expr) : (ops free env e).length = e.places free := by
  rw [Expr.places, ← (countP_ops free env e).1, ← (countP_ops free env e).2,
    List.length_eq_countP_add_countP Op.isMul]
  simp

theorem ops_eq_nil (free : List ℕ) (env : List R) (e : Expr) (h : e.nesting free = 0) : ops free env e = [] := by
  induction e with
  | mul a b ha hb =>
    simp only [Expr.nesting] at h
    split_ifs at h with hc
    simp only [ops, hc, ite_true, ha (by omega), hb (by omega), List.append_nil]
  | sq a ha =>
    simp only [Expr.nesting] at h
    split_ifs at h with hc
    simp only [ops, hc, ite_true, ha (by omega), List.append_nil]
  | _ => simp_all [ops, Expr.nesting]

theorem eval_const {free : List ℕ} {env : List R}
    (hf : ∀ i ∈ free, env.getD i ((0 : ℤ) : R) ∈ (algebraMap k R).range) (e : Expr) (h : e.isConst free = true) :
    e.eval env ∈ (algebraMap k R).range := by
  induction e with
  | var i => exact hf i (by simpa [Expr.isConst] using h)
  | const c => exact intCast_mem _ c
  | add a b ha hb => simp only [Expr.isConst, Bool.and_eq_true] at h; exact add_mem (ha h.1) (hb h.2)
  | sub a b ha hb => simp only [Expr.isConst, Bool.and_eq_true] at h; exact sub_mem (ha h.1) (hb h.2)
  | mul a b ha hb => simp only [Expr.isConst, Bool.and_eq_true] at h; exact mul_mem (ha h.1) (hb h.2)
  | neg a ha => exact neg_mem (ha h)
  | smul c a ha => exact mul_mem (intCast_mem _ c) (ha h)
  | sq a ha => exact mul_mem (ha h) (ha h)

theorem const_mul_mem {U : Submodule k R} {c x : R} (hc : c ∈ (algebraMap k R).range) (hx : x ∈ U) : c * x ∈ U := by
  obtain ⟨c, rfl⟩ := hc
  rw [← Algebra.smul_def]; exact U.smul_mem c hx

/-- An expression is known once the variables that it reads and the results of its operations are. -/
theorem eval_mem {free : List ℕ} {env : List R} {U : Submodule k R} (h1 : (1 : R) ∈ U)
    (hf : ∀ i ∈ free, env.getD i ((0 : ℤ) : R) ∈ (algebraMap k R).range) (e : Expr)
    (hr : ∀ i ∈ e.reads, env.getD i ((0 : ℤ) : R) ∈ U) (ho : ∀ op ∈ ops free env e, op.val ∈ U) :
    e.eval env ∈ U := by
  induction e with
  | var i => exact hr i (by simp [Expr.reads])
  | const c => simpa [Expr.eval] using const_mul_mem (intCast_mem (algebraMap k R).range c) h1
  | add a b ha hb =>
    simp only [Expr.reads, ops, List.mem_append, or_imp, forall_and] at hr ho
    exact add_mem (ha hr.1 ho.1) (hb hr.2 ho.2)
  | sub a b ha hb =>
    simp only [Expr.reads, ops, List.mem_append, or_imp, forall_and] at hr ho
    exact sub_mem (ha hr.1 ho.1) (hb hr.2 ho.2)
  | neg a ha => exact neg_mem (ha hr ho)
  | smul c a ha => exact const_mul_mem (intCast_mem _ c) (ha hr ho)
  | mul a b ha hb =>
    simp only [Expr.reads, ops, List.mem_append, or_imp, forall_and] at hr ho
    by_cases hca : a.isConst free = true
    · exact const_mul_mem (eval_const hf a hca) (hb hr.2 ho.1.2)
    by_cases hcb : b.isConst free = true
    · rw [Expr.eval, mul_comm]; exact const_mul_mem (eval_const hf b hcb) (ha hr.1 ho.1.1)
    exact ho.2 (.mul _ _) (by simp [hca, hcb])
  | sq a ha =>
    simp only [Expr.reads, ops, List.mem_append, or_imp, forall_and] at hr ho
    by_cases hca : a.isConst free = true
    · exact const_mul_mem (eval_const hf a hca) (ha hr ho.1)
    exact ho.2 (.sq _) (by simp [hca])

/-- If no product of an expression depends on another, all operands are known from the variables read. -/
theorem args_mem {free : List ℕ} {env : List R} {U : Submodule k R} (h1 : (1 : R) ∈ U)
    (hf : ∀ i ∈ free, env.getD i ((0 : ℤ) : R) ∈ (algebraMap k R).range) (e : Expr) (hn : e.nesting free ≤ 1)
    (hr : ∀ i ∈ e.reads, env.getD i ((0 : ℤ) : R) ∈ U) : ∀ op ∈ ops free env e, ∀ x ∈ op.args, x ∈ U := by
  have lin : ∀ a : Expr, a.nesting free = 0 → (∀ i ∈ a.reads, env.getD i ((0 : ℤ) : R) ∈ U) → a.eval env ∈ U :=
    fun a h0 hr => eval_mem h1 hf a hr (by simp [ops_eq_nil free env a h0])
  induction e with
  | var i => simp [ops]
  | const c => simp [ops]
  | add a b ha hb =>
    simp only [Expr.reads, ops, Expr.nesting, List.mem_append, or_imp, forall_and] at hr hn ⊢
    exact ⟨ha (by omega) hr.1, hb (by omega) hr.2⟩
  | sub a b ha hb =>
    simp only [Expr.reads, ops, Expr.nesting, List.mem_append, or_imp, forall_and] at hr hn ⊢
    exact ⟨ha (by omega) hr.1, hb (by omega) hr.2⟩
  | neg a ha => exact ha hn hr
  | smul c a ha => exact ha hn hr
  | mul a b ha hb =>
    simp only [Expr.reads, ops, Expr.nesting, List.mem_append, or_imp, forall_and] at hr hn ⊢
    refine ⟨⟨ha (by omega) hr.1, hb (by omega) hr.2⟩, ?_⟩
    split_ifs at hn ⊢
    · simp
    · simpa [Op.args] using ⟨lin a (by omega) hr.1, lin b (by omega) hr.2⟩
  | sq a ha =>
    simp only [Expr.reads, ops, Expr.nesting, List.mem_append, or_imp, forall_and] at hr hn ⊢
    refine ⟨ha (by omega) hr, ?_⟩
    split_ifs at hn ⊢
    · simp
    · simpa [Op.args] using lin a (by omega) hr

/-! ## The lines of one program -/

/-- The operations of the lines, each with its round, counted from `o`. -/
def lineOps (free : List ℕ) (o : ℤ) : List R → List Expr → List ℤ → List (ℤ × Op R)
  | env, e :: es, r :: rs => (ops free env e).map (o + r, ·) ++ lineOps free o (env ++ [e.eval env]) es rs
  | _, _, _ => []

theorem countP_lineOps_time (free : List ℕ) (o : ℤ) (P : ℤ → Prop) [DecidablePred P] (es : List Expr) :
    ∀ (env : List R) (rs : List ℤ), (lineOps free o env es rs).countP (fun j => P j.1) =
      ((es.zip rs).map fun er => if P (o + er.2) then er.1.places free else 0).sum := by
  induction es with
  | nil => simp [lineOps]
  | cons e es ih =>
    rintro env (_ | ⟨r, rs⟩)
    · simp [lineOps]
    · simp only [lineOps, List.countP_append, ih, List.zip_cons_cons, List.map_cons, List.sum_cons, List.countP_map]
      congr 1
      by_cases h : P (o + r) <;> simp [Function.comp_def, h, length_ops]

theorem countP_lineOps (free : List ℕ) (o : ℤ) (es : List Expr) :
    ∀ (env : List R) (rs : List ℤ), es.length = rs.length →
      (lineOps free o env es rs).countP (·.2.isMul) = (es.map (·.muls free)).sum ∧
      (lineOps free o env es rs).countP (!·.2.isMul) = (es.map (·.sqs free)).sum := by
  induction es with
  | nil => simp [lineOps]
  | cons e es ih =>
    rintro env (_ | ⟨r, rs⟩) h
    · simp at h
    · have := ih (env ++ [e.eval env]) rs (by simpa using h)
      simp only [lineOps, List.countP_append, this, List.map_cons, List.sum_cons, List.countP_map,
        ← (countP_ops free env e).1, ← (countP_ops free env e).2]
      exact ⟨rfl, rfl⟩

theorem mem_lineOps {free : List ℕ} {o : ℤ} {j : ℤ × Op R} (es : List Expr) :
    ∀ (env : List R) (rs : List ℤ), j ∈ lineOps free o env es rs →
      ∃ er ∈ es.zip rs, er.1.places free ≠ 0 ∧ j.1 = o + er.2 := by
  induction es with
  | nil => simp [lineOps]
  | cons e es ih =>
    rintro env (_ | ⟨r, rs⟩) h
    · simp [lineOps] at h
    · simp only [lineOps, List.mem_append, List.mem_map] at h
      rcases h with ⟨op, hop, rfl⟩ | h
      · exact ⟨(e, r), by simp, by rw [← length_ops free env]; exact (List.length_pos_of_mem hop).ne', rfl⟩
      · obtain ⟨er, h1, h2⟩ := ih _ _ h
        exact ⟨er, by simp [h1], h2⟩

/-- `x` is known from the time `o + τ` on. -/
def At (K : ℤ → Submodule k R) (o : ℤ) (τ : Option ℤ) (x : R) : Prop := ∀ t, (∀ a ∈ τ, o + a ≤ t) → x ∈ K t

theorem le_foldl_later {t : ℤ} (l : List (Option ℤ)) :
    ∀ τ₀ : Option ℤ, (∀ a ∈ l.foldl later τ₀, a ≤ t) → (∀ a ∈ τ₀, a ≤ t) ∧ ∀ τ ∈ l, ∀ a ∈ τ, a ≤ t := by
  induction l with
  | nil => simp
  | cons τ l ih =>
    intro τ₀ h
    obtain ⟨h1, h2⟩ := ih _ h
    have : (∀ a ∈ τ₀, a ≤ t) ∧ ∀ a ∈ τ, a ≤ t := by
      cases τ₀ <;> cases τ <;> simp_all [later]
    exact ⟨this.1, by simpa using ⟨by simpa using this.2, by simpa using h2⟩⟩

theorem getD_snoc {α : Type*} (l : List α) (x d : α) (i : ℕ) :
    (l ++ [x]).getD i d = if i = l.length then x else l.getD i d := by
  rcases lt_trichotomy i l.length with h | h | h
  · simp [List.getD, List.getElem?_append_left h, h.ne]
  · simp [List.getD, h]
  · simp [List.getD, h.ne', List.getElem?_eq_none h.le, List.getElem?_eq_none (l := l ++ [x]) (i := i) (by simp; omega)]

theorem times_sound {K : ℤ → Submodule k R} (mono : Monotone K) (h1 : ∀ t, (1 : R) ∈ K t) {free : List ℕ} {o : ℤ}
    {ts' : List (Option ℤ)} (es : List Expr) :
    ∀ (env : List R) (ts : List (Option ℤ)) (rs : List ℤ), Schedule.times free ts es rs = some ts' →
      env.length = ts.length → (∀ i ∈ free, i < env.length ∧ env.getD i ((0 : ℤ) : R) ∈ (algebraMap k R).range) →
      (∀ i, At K o (ts.getD i none) (env.getD i ((0 : ℤ) : R))) →
      (∀ j ∈ lineOps free o env es rs, j.2.val ∈ K j.1) →
      es.length = rs.length ∧ (∀ i, At K o (ts'.getD i none) ((Slp.runLines env es).getD i ((0 : ℤ) : R))) ∧
        ∀ j ∈ lineOps free o env es rs, ∀ a ∈ j.2.args, a ∈ K (j.1 - 1) := by
  induction es with
  | nil =>
    rintro env ts (_ | ⟨r, rs⟩) h _ _ hat _
    · obtain rfl : ts = ts' := by simpa [Schedule.times] using h
      exact ⟨rfl, hat, by simp [lineOps]⟩
    · simp [Schedule.times] at h
  | cons e es ih =>
    rintro env ts (_ | ⟨r, rs⟩) h hlen hf hat hops
    · simp [Schedule.times] at h
    simp only [lineOps, List.mem_append, List.mem_map, or_imp, forall_and] at hops ⊢
    have hf' := fun i hi => (hf i hi).2
    have reads : ∀ t, (∀ a ∈ (e.reads.map fun i => ts.getD i none).foldl later none, o + a ≤ t) →
        ∀ i ∈ e.reads, env.getD i ((0 : ℤ) : R) ∈ K t := fun t ht i hi =>
      hat i t fun a ha => by
        have := (le_foldl_later (t := t - o) _ none fun a ha => by have := ht a ha; omega).2 _
          (List.mem_map_of_mem hi) a ha
        omega
    have step : ∀ τ, Schedule.times free (ts ++ [τ]) es rs = some ts' → At K o τ (e.eval env) → _ := fun τ h hτ =>
      ih (env ++ [e.eval env]) (ts ++ [τ]) rs h (by simp [hlen])
        (fun i hi => ⟨by have := (hf i hi).1; simp; omega, by rw [getD_snoc, ite_eq_right (hf i hi).1.ne]; exact hf' i hi⟩)
        (fun i => by rw [getD_snoc, getD_snoc, hlen]; split_ifs; exacts [hτ, hat i]) hops.2
    simp only [Schedule.times] at h
    split_ifs at h with _ h0 hn
    · obtain ⟨a, b, c⟩ := step _ h fun t ht => eval_mem (h1 t) hf' e (reads t ht) (by simp [ops_eq_nil free env e h0])
      exact ⟨by simp [a], b, by simp [ops_eq_nil free env e h0], c⟩
    · have hr := reads (o + r - 1) fun a ha => by
        have := hn.2; rw [Option.mem_def.mp ha] at this; simp at this; omega
      obtain ⟨a, b, c⟩ := step _ h fun t ht => by
        have ht : o + r ≤ t := ht r rfl
        exact eval_mem (h1 t) hf' e (fun i hi => mono (by omega) (hr i hi))
          fun op hop => mono ht (hops.1 _ ⟨op, hop, rfl⟩)
      refine ⟨by simp [a], b, ?_, c⟩
      rintro _ ⟨op, hop, rfl⟩
      exact args_mem (h1 _) hf' e hn.1.le hr op hop

/-! ## Soundness of `Schedule.fits` -/

theorem fill_le {s : Schedule} {p : Slp} (hd : 0 < s.depth) (h : ∀ i < s.depth, s.fill p (i : ℕ) ≤ s.width) (t : ℤ) :
    s.fill p t ≤ s.width := by
  have h0 : (0 : ℤ) < s.depth := by exact_mod_cast hd
  have h1 := Int.emod_nonneg t h0.ne'
  have h2 := Int.emod_lt_of_pos t h0
  have := h (t % s.depth).toNat (by omega)
  rw [Int.toNat_of_nonneg h1] at this
  simpa only [Schedule.fill, Int.sub_emod_emod] using this

/-- At most one of the turns puts a given line into a given round. -/
theorem sum_turns_le {d : ℕ} (hd : 0 < d) (n : ℕ) (t : ℤ) {α : Type*} (c : α → ℕ) (L : List (α × ℤ)) :
    ∑ j ∈ Finset.range n, (L.map fun x => if (j : ℤ) * d + x.2 = t then c x.1 else 0).sum ≤
      (L.map fun x => if (x.2 - t) % d = 0 then c x.1 else 0).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    refine add_le_add ?_ ih
    by_cases h : ∃ j : ℕ, (j : ℤ) * d + x.2 = t
    · obtain ⟨j, rfl⟩ := h
      have e : ∀ i : ℕ, (i : ℤ) * d + x.2 = j * d + x.2 ↔ i = j := fun i => by simp [hd.ne']
      simp only [e, Finset.sum_ite_eq']
      split_ifs <;> simp_all
    · simp [not_exists.mp h]

theorem mem_upTo_of_mem {S : Set R} {J : List (ℤ × Op R)} {t : ℤ} {x : R} (h : x ∈ S) : x ∈ upTo k S J t :=
  Submodule.subset_span (.inl (.inr h))

theorem getD_mem {U : Submodule k R} {l : List R} (h : ∀ x ∈ l, x ∈ U) (i : ℕ) : l.getD i ((0 : ℤ) : R) ∈ U := by
  rcases lt_or_ge i l.length with hi | hi
  · simpa [List.getD, hi] using h _ (List.getElem_mem hi)
  · simp [List.getD, List.getElem?_eq_none hi]

theorem free_const {s : Schedule} {nIn : ℕ} {xs : List R} {cs : List k} (hx : xs.length + s.consts = nIn)
    (hc : cs.length = s.consts) : ∀ i ∈ s.free nIn, i < (xs ++ cs.map (algebraMap k R)).length ∧
      (xs ++ cs.map (algebraMap k R)).getD i ((0 : ℤ) : R) ∈ (algebraMap k R).range := by
  intro i hi
  simp only [Schedule.free, List.mem_range'_1] at hi
  have : i - xs.length < cs.length := by omega
  refine ⟨by simp; omega, ?_⟩
  simp [List.getD, List.getElem?_append_right (show xs.length ≤ i by omega), this]

theorem known_of_at {S : Set R} {J : List (ℤ × Op R)} {lo o : ℤ} {N : ℕ} {τ : Option ℤ} {x : R}
    (hr : ∀ j ∈ J, lo < j.1 ∧ j.1 ≤ lo + N) (h : At (upTo k S J) o τ x) : x ∈ known k S (sortRounds J lo N) := by
  refine upTo_le_known S J lo N (fun j hj => (hr j hj).1) ?_
  refine Submodule.span_mono (Set.union_subset_union_right _ ?_) (h (o + τ.getD 0) fun a ha => by simp_all)
  rintro x ⟨j, hj, -, h2⟩
  exact ⟨j, hj, (hr j hj).2, h2⟩

/-- The state after `n` turns of a loop. Turn `j` reads the state after `j` turns (at first `st`), followed by its
fresh inputs `fresh j`; its results are the next state. -/
def turns (p : Slp) (st : List R) (fresh : ℕ → List R) : ℕ → List R
  | 0 => st
  | j + 1 => p.eval (turns p st fresh j ++ fresh j)

/-- STATUS: if `Schedule.fits` accepts a program that stands alone, then its results are linear combinations of 1, the
inputs and the results of `m` products and `q` squares made in `depth` rounds of at most `width`, each from values known
after the rounds before. The last `consts` inputs are constants. To be read in a ring of polynomials in the inputs. -/
theorem fits_sound {s : Schedule} {p : Slp} {m q : ℕ} (h : s.fits p m q = true) (hl : s.loop = none)
    (xs : List R) (cs : List k) (hx : xs.length + s.consts = p.nIn) (hc : cs.length = s.consts) :
    ∃ rs : List (List (Op R)), rs.length = s.depth ∧ IsRun k s.width m q {x | x ∈ xs} rs ∧
      ∀ y ∈ p.eval (xs ++ cs.map (algebraMap k R)), y ∈ known k {x | x ∈ xs} rs := by
  unfold Schedule.fits at h
  split at h
  · simp at h
  rename_i ts hts
  simp only [Schedule.closes, hl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hd, -⟩, -⟩, hr⟩, hw⟩, hm⟩, hq⟩ := h
  set env := xs ++ cs.map (algebraMap k R) with henv
  set J := lineOps (s.free p.nIn) 0 env p.lines s.marks
  have one : ∀ t, (1 : R) ∈ upTo k {x | x ∈ xs} J t := fun t => Submodule.subset_span (.inl (.inl rfl))
  obtain ⟨hlen, hat, hargs⟩ := times_sound (o := 0) (upTo_mono (k := k) {x | x ∈ xs} J) one p.lines env _ _ hts
    (by simp [henv, Schedule.start]; omega) (free_const hx hc)
    (fun i t _ => getD_mem (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact mem_upTo_of_mem hx
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
        simpa using const_mul_mem ⟨c, rfl⟩ (one t)) i)
    fun j hj => Submodule.subset_span (.inr ⟨j, hj, le_rfl, rfl⟩)
  have hrange : ∀ j ∈ J, (0 : ℤ) < j.1 ∧ j.1 ≤ 0 + s.depth := fun j hj => by
    obtain ⟨er, h1, h2, h3⟩ := mem_lineOps _ _ _ hj
    have := (hr er h1).resolve_left h2
    omega
  refine ⟨sortRounds J 0 s.depth, by simp [sortRounds], ?_, ?_⟩
  · have := isRun_sortRounds (w := s.width) _ J 0 s.depth hrange (fun t => ?_) hargs
    · rwa [(countP_lineOps _ _ _ _ _ hlen).1, (countP_lineOps _ _ _ _ _ hlen).2, hm, hq] at this
    · rw [countP_lineOps_time _ _ (· = t)]
      simpa [Schedule.fill] using (sum_turns_le hd 1 t _ _).trans (fill_le hd hw t)
  · intro y hy
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hy
    exact known_of_at (fun j hj => hrange j hj) (hat v)

/-- STATUS: let `Schedule.fits` accept a program as the body of a loop, and let the marks of its multiplications lie in
`depth + c` consecutive rounds. Then the state after `n` turns, each of which takes all results of the turn before as
its first inputs, is known after `n * depth + c` rounds of at most `width`, with `n * m` multiplications and `n * q` squarings.
The first state and the fresh inputs of all turns (table entries) are known at the start; `cs` are the constants. -/
theorem fits_loop_sound {s : Schedule} {p : Slp} {m q : ℕ} (h : s.fits p m q = true) (hl : s.loop ≠ none)
    {lo : ℤ} {c : ℕ} (hB : ∀ er ∈ p.lines.zip s.marks, er.1.places (s.free p.nIn) ≠ 0 →
      lo < er.2 ∧ er.2 ≤ lo + s.depth + c)
    (st : List R) (fresh : ℕ → List R) (cs : List k) (hst : st.length = p.outs.length)
    (hfr : ∀ j, st.length + (fresh j).length + s.consts = p.nIn) (hc : cs.length = s.consts) (n : ℕ) :
    ∃ rs : List (List (Op R)), rs.length = n * s.depth + c ∧
      IsRun k s.width (n * m) (n * q) {x | x ∈ st ∨ ∃ j < n, x ∈ fresh j} rs ∧
      ∀ y ∈ turns p st (fun j => fresh j ++ cs.map (algebraMap k R)) n,
        y ∈ known k {x | x ∈ st ∨ ∃ j < n, x ∈ fresh j} rs := by
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hl
  unfold Schedule.fits at h
  split at h
  · simp at h
  rename_i ts hts
  simp only [Schedule.closes, hl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq,
    Option.getD_some] at h
  obtain ⟨⟨⟨⟨⟨⟨hd, -⟩, -⟩, hll, hr⟩, hw⟩, hm⟩, hq⟩ := h
  set T := turns p st fun j => fresh j ++ cs.map (algebraMap k R) with hT
  set S : Set R := {x | x ∈ st ∨ ∃ j < n, x ∈ fresh j}
  set env := fun j => T j ++ (fresh j ++ cs.map (algebraMap k R)) with henv
  set Jt := fun j : ℕ => lineOps (s.free p.nIn) ((j : ℤ) * s.depth) (env j) p.lines s.marks with hJt
  set J := (List.range n).flatMap Jt with hJ
  have one : ∀ t, (1 : R) ∈ upTo k S J t := fun t => Submodule.subset_span (.inl (.inl rfl))
  have Tlen : ∀ j, (T j).length = p.outs.length := fun j => by cases j <;> simp [hT, turns, hst, Slp.eval]
  have turn : ∀ j < n, (∀ i, At (upTo k S J) (j * s.depth) l[i]? ((T j).getD i ((0 : ℤ) : R))) → _ := fun j hj hin =>
    times_sound (o := j * s.depth) (upTo_mono (k := k) S J) one p.lines (env j) _ _ hts
      (by have := hfr j; simp [henv, Schedule.start, Tlen]; omega)
      (by
        have := free_const (s := s) (xs := T j ++ fresh j) (cs := cs) (nIn := p.nIn)
          (by have := hfr j; simp [Tlen]; omega) hc
        simpa only [henv, List.append_assoc] using this)
      (fun i => by
        rcases lt_or_ge i (T j).length with hi | hi
        · have h2 : i < p.nIn := by have := hfr j; have := Tlen j; omega
          simpa [henv, Schedule.start, hl, List.getD, List.getElem?_append_left hi, h2] using hin i
        · intro t _
          have := getD_mem (U := upTo k S J t) (l := fresh j ++ cs.map (algebraMap k R)) (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact mem_upTo_of_mem (.inr ⟨j, hj, hx⟩)
            · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
              simpa using const_mul_mem ⟨c, rfl⟩ (one t)) (i - (T j).length)
          simpa only [henv, List.getD, List.getElem?_append_right hi] using this)
      fun x hx => Submodule.subset_span (.inr ⟨x, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hx⟩, le_rfl, rfl⟩)
  have state : ∀ j ≤ n, ∀ i, At (upTo k S J) (j * s.depth) l[i]? ((T j).getD i ((0 : ℤ) : R)) := by
    intro j
    induction j with
    | zero => exact fun _ i t _ => getD_mem (fun x hx => mem_upTo_of_mem (.inl hx)) i
    | succ j ih =>
      intro hj i t ht
      rcases lt_or_ge i p.outs.length with hi | hi
      · have hi' : i < l.length := by omega
        have h1 := (turn j hj (ih (by omega))).2.1 p.outs[i] t fun a ha => by
          have h2 := hr (p.outs[i], l[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
          have h3 := ht l[i] (by simp [hi'])
          rw [Option.mem_def.mp ha] at h2
          simp at h2
          push_cast at h3
          rw [add_mul, one_mul] at h3
          omega
        simpa [hT, henv, turns, Slp.eval, List.getD, hi] using h1
      · simp [List.getD, List.getElem?_eq_none (Tlen (j + 1) ▸ hi)]
  have hrange : ∀ x ∈ J, lo < x.1 ∧ x.1 ≤ lo + (n * s.depth + c : ℕ) := fun x hx => by
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨er, h1, h2, h3⟩ := mem_lineOps _ _ _ hx
    have := hB _ h1 h2
    have h4 : j * s.depth + s.depth ≤ n * s.depth := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (List.mem_range.mp hj)
    have h5 : (j : ℤ) * s.depth = (j * s.depth : ℕ) := by push_cast; rfl
    omega
  have count : ∀ P : ℤ × Op R → Bool, J.countP P = ∑ j ∈ Finset.range n, (Jt j).countP P := fun P => by
    rw [hJ]
    generalize n = n
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, List.flatMap_append, ih]
  refine ⟨sortRounds J lo (n * s.depth + c), by simp [sortRounds], ?_, ?_⟩
  · have := isRun_sortRounds (k := k) (w := s.width) S J _ _ hrange (fun t => ?_) fun x hx => ?_
    · rwa [count, count, Finset.sum_congr rfl fun j hj => ((countP_lineOps _ _ _ _ _
          (turn j (Finset.mem_range.mp hj) (state j (Finset.mem_range.mp hj).le)).1).1).trans hm,
        Finset.sum_congr rfl fun j hj => ((countP_lineOps _ _ _ _ _
          (turn j (Finset.mem_range.mp hj) (state j (Finset.mem_range.mp hj).le)).1).2).trans hq,
        Finset.sum_const, Finset.sum_const, Finset.card_range, smul_eq_mul, smul_eq_mul] at this
    · rw [count, Finset.sum_congr rfl fun j _ => countP_lineOps_time _ _ (· = t) _ _ _]
      exact (sum_turns_le hd n t _ _).trans (fill_le hd hw t)
    · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
      exact (turn j (List.mem_range.mp hj) (state j (List.mem_range.mp hj).le)).2.2 x hx
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    simpa [List.getD, hi] using known_of_at hrange (state n le_rfl i)

/-- `x² y²` in two rounds of two. -/
example (x y : R) : ∃ rs : List (List (Op R)), rs.length = 2 ∧ IsRun k 2 1 2 {z | z ∈ [x, y]} rs ∧
    x * x * (y * y) ∈ known k {z | z ∈ [x, y]} rs := by
  obtain ⟨rs, h1, h2, h3⟩ := fits_sound (k := k) (s := { width := 2, depth := 2, marks := [1, 1, 2] })
    (p := ⟨2, [.sq (.var 0), .sq (.var 1), .mul (.var 2) (.var 3)], [4]⟩) (m := 1) (q := 2) (by decide) rfl [x, y] [] rfl rfl
  exact ⟨rs, h1, h2, h3 _ (by simp [Slp.eval, Slp.runLines, Expr.eval])⟩

/-- The loop `x ← x² yⱼ²`, with `yⱼ²` made a round early: `n` turns in `2 n + 1` rounds. -/
example (x : R) (y : ℕ → R) (n : ℕ) : ∃ rs : List (List (Op R)), rs.length = n * 2 + 1 ∧
    IsRun k 2 (n * 1) (n * 2) {z | z ∈ [x] ∨ ∃ j < n, z ∈ [y j]} rs := by
  obtain ⟨rs, h1, h2, -⟩ := fits_loop_sound (k := k)
    (s := { width := 2, depth := 2, marks := [1, 0, 2], loop := some [0] })
    (p := ⟨2, [.sq (.var 0), .sq (.var 1), .mul (.var 2) (.var 3)], [4]⟩) (m := 1) (q := 2) (by decide) (by simp)
    (lo := -1) (c := 1) (by decide) [x] (fun j => [y j]) [] rfl (fun _ => rfl) rfl n
  exact ⟨rs, h1, h2⟩

open Polynomial in
/-- The model is not trivial: from `X`, `t` rounds of any width reach degree `2 ^ t` at most. -/
example {w m q : ℕ} {rs : List (List (Op k[X]))} (h : IsRun k w m q {X} rs) :
    known k {X} rs ≤ degreeLE k (2 ^ rs.length : ℕ) := by
  suffices ∀ i ≤ rs.length, known k {X} (rs.take i) ≤ degreeLE k (2 ^ i : ℕ) by simpa using this _ le_rfl
  have base : ∀ i : ℕ, (insert 1 {X} : Set k[X]) ⊆ (degreeLE k (2 ^ i : ℕ) : Submodule k k[X]) := fun i x hx => by
    have : (1 : WithBot ℕ) ≤ (2 ^ i : ℕ) := by exact_mod_cast Nat.one_le_two_pow
    rcases hx with rfl | rfl
    · exact mem_degreeLE.mpr (degree_one_le.trans (zero_le_one.trans this))
    · exact mem_degreeLE.mpr (degree_X_le.trans this)
  intro i
  induction i with
  | zero => exact fun _ => Submodule.span_le.mpr (Set.union_subset (base 0) (by simp))
  | succ i ih =>
    intro hi
    refine Submodule.span_le.mpr (Set.union_subset (base _) ?_)
    rintro _ ⟨op, hop, rfl⟩
    have e : ((2 ^ (i + 1) : ℕ) : WithBot ℕ) = (2 ^ i : ℕ) + (2 ^ i : ℕ) := by rw [pow_succ, mul_two, Nat.cast_add]
    rw [List.take_succ_eq_append_getElem hi, List.flatten_append, List.mem_append] at hop
    refine mem_degreeLE.mpr ?_
    rcases hop with hop | hop
    · exact (mem_degreeLE.mp (ih (by omega) (Submodule.subset_span (.inr ⟨op, hop, rfl⟩)))).trans
        (by exact_mod_cast Nat.pow_le_pow_right two_pos i.le_succ)
    · have := fun a ha => mem_degreeLE.mp (ih (by omega) (h.ready i hi op (by simpa using hop) a ha))
      rw [e]
      cases op <;> exact (degree_mul_le _ _).trans (add_le_add (this _ (by simp [Op.args])) (this _ (by simp [Op.args])))

end Rounds
end NistP
