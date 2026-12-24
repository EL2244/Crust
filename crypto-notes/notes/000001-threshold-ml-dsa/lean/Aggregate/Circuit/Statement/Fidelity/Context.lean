import Mathlib
import Aggregate.Circuit.Statement.Fidelity.Recorder
/-! # What the recorded rows force

This module gives a meaning to the rows that the circuit builder records for the outer proof's constraint system
(section 5 of specs/aggregate-proof-system.md). Over a field `K` of words and an extension `R` that holds the matrix
entries, a `Model` fixes the builder's operations and two functions that stand for the AND of words and for one call
of the permutation. `Good` says that the builder raised no failure, that statement word 0 is 1, and that an assignment
of words meets every recorded row, pending linear form, call of the permutation and AND slot. `Spec` says that an
assignment that is `Good` for the recording after a builder step is `Good` for the recording before it, and that a
given property holds of the step's result. The theorems apply this to the basic steps: linear, product and Boolean
rows, hints, AND slots and sequences of steps. -/

open Finset

namespace Aggregate.Iop.Fidelity

variable {K R : Type} [Field K] [Field R] [Algebra K R]

/-- The value in `R` of the linear form `l` when `σ` gives each variable a word of `K`. Each term adds its coefficient
times the image of its variable's word under `algebraMap K R`. -/
def ev (σ : ℕ → K) (l : Lc R) : R := (l.map fun t => t.2 * algebraMap K R (σ t.1)).sum

/-- The operations and facts that give the recorded rows their meaning, over a field `K` of words and an extension `R` for
coefficients. `O` holds the builder's operations on `R`, `wd` reads a number as a word, `band` stands for the AND of
two words, and `U` stands for the map from the 24 input columns of one call of the permutation to its output columns
(item 5 of the constraint system); no field constrains `band` or `U`. The other fields state that 2 = 0 in `R`
(`two`), that `O.isZero` accepts only zero (`zero`), that `O.isK` accepts only images of words (`isK`), that `O.ck n`
is the image of `wd n` in `R` (`ck`), that `wd 1 = 1` (`one`), that `O.y 0` to `O.y 3` are linearly independent over
`K` (`free`), and that every word has a square root (`roots`). -/
structure Model (K R : Type) [Field K] [Field R] [Algebra K R] where
  O : Ops R
  wd : ℕ → K
  band : K → K → K
  U : (ℕ → K) → ℕ → K
  two : (2 : R) = 0
  zero : ∀ c, O.isZero c = true → c = 0
  isK : ∀ c, O.isK c = true → ∃ k, c = algebraMap K R k
  ck : ∀ n, O.ck n = algebraMap K R (wd n)
  one : wd 1 = 1
  free : ∀ f : ℕ → K, ∑ p ∈ range 4, algebraMap K R (f p) * O.y p = 0 → ∀ p < 4, f p = 0
  roots : ∀ k : K, ∃ s, s * s = k

variable (X : Model K R) (σ : ℕ → K)

/-- The output columns of call instance `id` agree with `X.U` under `σ`. For each column `c` from 49 to 63, the word at
`unitCol id c` equals `X.U` at `c`, applied to the function that gives the word at `unitCol id i` for `i` below 24 and
zero elsewhere. Columns 24 to 48 carry no condition. -/
def UnitRel (id : ℕ) : Prop :=
  ∀ c, 49 ≤ c → c < 64 → σ (unitCol id c) = X.U (fun i => if i < 24 then σ (unitCol id i) else 0) c

/-- The assignment `σ` meets the recording `s`. The builder raised no error (`ok`), and statement word 0 is 1 (`one`).
Each product row, grouped sum of products, linear row and pending linear form holds (`plain`, `grp`, `lin`, `pend`),
each recorded call instance satisfies `UnitRel` (`ran`), and each AND slot holds the AND of its two inputs in its
third column (`ands`). -/
structure Good (s : Sh R) : Prop where
  ok : s.bad = false
  one : σ (stmt 0) = 1
  plain : ∀ r ∈ s.plain, ev σ r.2.1 * ev σ r.2.2.1 = ev σ r.2.2.2
  grp : ∀ r ∈ s.grp, (r.2.1.map fun p => ev σ p.1 * ev σ p.2).sum = ev σ r.2.2
  lin : ∀ r ∈ s.lin, ev σ r.2 = 0
  pend : ∀ a ∈ s.pend, ev σ a = 0
  ran : ∀ id ∈ s.ran, UnitRel X σ id
  ands : ∀ n ∈ s.ands, σ (andCol n 2) = X.band (σ (andCol n 0)) (σ (andCol n 1))

/-- The builder step `p` forces `Φ` under `σ`. For every starting recording `s`, if `σ` meets the recording that `p`
leaves, then `σ` also meets `s` and `Φ` holds of the value that `p` returns. -/
def Spec {α : Type} (p : M R α) (Φ : α → Prop) : Prop :=
  ∀ s, Good X σ (p s).2 → Good X σ s ∧ Φ (p s).1

variable {X σ}

theorem Spec.pure {α} {a : α} {Φ : α → Prop} (h : σ (stmt 0) = 1 → Φ a) : Spec X σ (Pure.pure a) Φ :=
  fun _ g => ⟨g, h g.one⟩

theorem Spec.bind {α β} {p : M R α} {f : α → M R β} {Φ : α → Prop} {Ψ : β → Prop}
    (hp : Spec X σ p Φ) (hf : ∀ a, Spec X σ (f a) fun b => Φ a → Ψ b) : Spec X σ (p >>= f) Ψ := by
  intro s g
  have h1 := hf (p s).1 (p s).2 g
  have h2 := hp s h1.1
  exact ⟨h2.1, h1.2 h2.2⟩

theorem Spec.mono {α} {p : M R α} {Φ Ψ : α → Prop} (hp : Spec X σ p Φ)
    (h : ∀ a, σ (stmt 0) = 1 → Φ a → Ψ a) : Spec X σ p Ψ :=
  fun s g => ⟨(hp s g).1, h _ g.one (hp s g).2⟩

@[simp] theorem ev_nil : ev σ ([] : Lc R) = 0 := rfl
@[simp] theorem ev_cons (t : ℕ × R) (l : Lc R) :
    ev σ (t :: l) = t.2 * algebraMap K R (σ t.1) + ev σ l := by simp [ev]

theorem ev_add (a b : Lc R) : ev σ (add X.O a b) = ev σ a + ev σ b := by
  fun_induction add X.O a b with
  | case1 b => simp
  | case2 a _ => simp
  | case3 x a z b h ih => simp only [ev_cons] at *; rw [ih]; ring
  | case4 x a z b h h' ih => simp only [ev_cons] at *; rw [ih]; ring
  | case5 x a z b h h' h0 ih =>
    have e : x.1 = z.1 := by omega
    have := X.zero _ h0
    simp only [ev_cons]; rw [ih, ← e]
    linear_combination (-algebraMap K R (σ x.1)) * this
  | case6 x a z b h h' h0 ih =>
    have e : x.1 = z.1 := by omega
    simp only [ev_cons]; rw [ih, ← e]; ring

theorem ev_scale (a : Lc R) (e : R) : ev σ (scale X.O a e) = ev σ a * e := by
  induction a with
  | nil => simp [scale]
  | cons t a ih =>
    unfold scale at *
    rw [List.map_cons, List.filter_cons]
    split_ifs with h
    · simp only [ev_cons]; rw [ih]; ring
    · have : t.2 * e = 0 := X.zero _ (by simpa using h)
      simp only [ev_cons]; rw [ih]
      linear_combination (-algebraMap K R (σ t.1)) * this

@[simp] theorem ev_var (v : ℕ) : ev σ (var X.O v) = algebraMap K R (σ v) := by
  simp [var, X.ck, X.one]

theorem ev_const (h : σ (stmt 0) = 1) (k : ℕ) : ev σ (const X.O k) = algebraMap K R (X.wd k) := by
  unfold const; split_ifs with h0
  · rw [← X.ck, X.zero _ h0]; rfl
  · simp [h, X.ck]

theorem ev_kv (a : Lc R) (h : kv X.O a = true) : ∃ k, ev σ a = algebraMap K R k := by
  induction a with
  | nil => exact ⟨0, by simp⟩
  | cons t a ih =>
    simp only [kv, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨k, hk⟩ := ih h.2
    obtain ⟨c, hc⟩ := X.isK _ h.1
    exact ⟨c * σ t.1 + k, by simp [hk, hc]⟩

/-- The value under `σ` of the form at position `p` of the list `l` of optional forms. It is zero when that position is
empty or lies past the end of `l`. -/
def at' (σ : ℕ → K) (l : List (Option (Lc R))) (p : ℕ) : R := ((l.getD p none).map (ev σ)).getD 0

theorem ev_joinAt (w : ℕ → R) (l : List (Option (Lc R))) (p : ℕ) (s : Lc R) :
    ev σ (joinAt X.O w l p s) = ev σ s + ∑ i ∈ range l.length, at' σ l i * w (p + i) := by
  induction l generalizing p s with
  | nil => simp [joinAt]
  | cons x l ih =>
    have e : ∀ i, p + 1 + i = p + (i + 1) := fun i => by omega
    cases x <;> simp only [joinAt, ih, List.length_cons, sum_range_succ', e, ev_add, ev_scale] <;>
      simp [at'] <;> ring

theorem fits_vals (l : List (Option (Lc R))) (h : fits X.O l = true) :
    ∃ f : ℕ → K, (∀ p, at' σ l p = algebraMap K R (f p)) ∧
      ∀ w : ℕ → R, ev σ (joinAt X.O w l 0 []) = ∑ p ∈ range 4, algebraMap K R (f p) * w p := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hk : ∀ p, ∃ k, at' σ l p = algebraMap K R k := by
    intro p
    unfold at'
    rcases hp : l.getD p none with _ | a
    · exact ⟨0, by simp⟩
    · have hm : some a ∈ l := by
        rw [List.getD_eq_getElem?_getD] at hp
        rcases hq : l[p]? with _ | b
        · simp [hq] at hp
        · rw [hq] at hp; exact hp ▸ List.mem_of_getElem? hq
      exact ev_kv a (by simpa using h.2 _ hm)
  choose f hf using hk
  refine ⟨f, hf, fun w => ?_⟩
  rw [ev_joinAt, ev_nil, zero_add]
  simp only [zero_add, ← hf]
  refine sum_subset (range_mono h.1) fun p _ hp => ?_
  have : l[p]? = none := by simpa using hp
  simp [at', this]

theorem spec_linRow (l : List (Option (Lc R))) :
    Spec X σ (linRow X.O l) fun _ => ∀ a, some a ∈ l → ev σ a = 0 := by
  intro s g
  by_cases hn : l.all Option.isNone = true
  · have e : (linRow X.O l s).2 = s := by simp [linRow, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, hn]; rfl
    rw [e] at g
    exact ⟨g, fun a ha => by simpa using List.all_eq_true.1 hn _ ha⟩
  · have e : (linRow X.O l s).2 = { s with lin := (s.nL, joinAt X.O X.O.y l 0 []) :: s.lin, nL := s.nL + 1, bad := s.bad || !fits X.O l } := by
      simp only [linRow, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, hn]; rfl
    rw [e] at g
    have hb := g.ok
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
    refine ⟨⟨hb.1, g.one, g.plain, g.grp, fun r hr => g.lin r (List.mem_cons_of_mem _ hr), g.pend,
      g.ran, g.ands⟩, fun a ha => ?_⟩
    obtain ⟨f, hf, hw⟩ := fits_vals (σ := σ) l hb.2
    have h0 := g.lin _ List.mem_cons_self
    rw [hw] at h0
    obtain ⟨p, hp, hpa⟩ := List.getElem_of_mem ha
    have hl : l.length ≤ 4 := by
      have := hb.2; simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
    have := hf p
    rw [X.free f h0 p (by omega)] at this
    simpa [at', hp, hpa] using this

theorem spec_flush : Spec X σ (flush X.O) fun _ => True := by
  intro s g
  have h := spec_linRow (X := X) (σ := σ) (s.pend.map some) { s with pend := [] } g
  exact ⟨⟨h.1.ok, h.1.one, h.1.plain, h.1.grp, h.1.lin,
    fun a ha => h.2 a (List.mem_map_of_mem ha), h.1.ran, h.1.ands⟩, trivial⟩

theorem spec_zeroK (a : Lc R) : Spec X σ (zeroK X.O a) fun _ => ev σ a = 0 := by
  intro s g
  have h : Good X σ { s with pend := s.pend ++ [a] } := by
    unfold zeroK at g
    dsimp only at g
    split_ifs at g
    · exact (spec_flush _ g).1
    · exact g
  exact ⟨⟨h.ok, h.one, h.plain, h.grp, h.lin, fun b hb => h.pend b (List.mem_append_left _ hb),
    h.ran, h.ands⟩, h.pend a (by simp)⟩

theorem spec_eqK (a b : Lc R) : Spec X σ (eqK X.O a b) fun _ => ev σ a = ev σ b :=
  (spec_zeroK _).mono fun _ _ h => by
    rw [ev_add] at h; linear_combination h - ev σ b * X.two

theorem spec_hintK : Spec X σ (hintK X.O) fun a => ∃ v, a = var X.O v :=
  fun _ g => ⟨⟨g.ok, g.one, g.plain, g.grp, g.lin, g.pend, g.ran, g.ands⟩, _, rfl⟩

theorem spec_assertMul (a b c : Lc R) :
    Spec X σ (assertMul a b c) fun _ => ev σ a * ev σ b = ev σ c :=
  fun _ g => ⟨⟨g.ok, g.one, fun r hr => g.plain r (List.mem_cons_of_mem _ hr), g.grp, g.lin, g.pend,
    g.ran, g.ands⟩, g.plain _ List.mem_cons_self⟩

theorem spec_group (ab : List (Lc R × Lc R)) (c : Lc R) :
    Spec X σ (group ab c) fun _ => (ab.map fun p => ev σ p.1 * ev σ p.2).sum = ev σ c :=
  fun _ g => ⟨⟨(Bool.or_eq_false_iff.1 g.ok).1, g.one, g.plain,
    fun r hr => g.grp r (List.mem_cons_of_mem _ hr), g.lin, g.pend, g.ran, g.ands⟩,
    g.grp _ List.mem_cons_self⟩

theorem spec_mulKK (a b : Lc R) : Spec X σ (mulKK X.O a b) fun c => ev σ c = ev σ a * ev σ b :=
  spec_hintK.bind fun c => (spec_assertMul a b c).bind fun _ => .pure fun _ h _ => h.symm

theorem spec_assertBits (b : List (Lc R)) :
    Spec X σ (assertBits X.O b) fun _ => ∀ a ∈ b, ev σ a * ev σ a = ev σ a := by
  unfold assertBits
  split_ifs with he
  · exact .pure fun _ a ha => by simp [List.isEmpty_iff.1 he] at ha
  intro s g
  have h := spec_assertMul (X := X) (σ := σ) _ _ _ _ g
  have hb := h.1.ok
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
  refine ⟨⟨hb.1, h.1.one, h.1.plain, h.1.grp, h.1.lin, h.1.pend, h.1.ran, h.1.ands⟩, fun a ha => ?_⟩
  obtain ⟨f, hf, hw⟩ := fits_vals (σ := σ) _ hb.2
  have h0 := h.2
  simp only [hw] at h0
  choose r hr using fun p => X.roots (f p * f p - f p)
  have hr' : ∀ p, algebraMap K R (r p) * algebraMap K R (r p) =
      algebraMap K R (f p) * algebraMap K R (f p) - algebraMap K R (f p) := fun p => by
    rw [← map_mul, hr, map_sub, map_mul]
  have hs : ∑ p ∈ range 4, algebraMap K R (r p) * X.O.y p = 0 := by
    apply mul_self_eq_zero.1
    simp only [sum_range_succ, sum_range_zero, zero_add] at h0 ⊢
    have t := X.two
    generalize X.O.y 0 = y0, X.O.y 1 = y1, X.O.y 2 = y2, X.O.y 3 = y3 at *
    have a0 := hr' 0; have a1 := hr' 1; have a2 := hr' 2; have a3 := hr' 3
    generalize algebraMap K R (r 0) = r0, algebraMap K R (r 1) = r1, algebraMap K R (r 2) = r2,
      algebraMap K R (r 3) = r3, algebraMap K R (f 0) = f0, algebraMap K R (f 1) = f1,
      algebraMap K R (f 2) = f2, algebraMap K R (f 3) = f3 at *
    linear_combination h0 + y0 ^ 2 * a0 + y1 ^ 2 * a1 + y2 ^ 2 * a2 + y3 ^ 2 * a3 +
      ((r0 * r1 - f0 * f1) * y0 * y1 + (r0 * r2 - f0 * f2) * y0 * y2 + (r0 * r3 - f0 * f3) * y0 * y3 +
      (r1 * r2 - f1 * f2) * y1 * y2 + (r1 * r3 - f1 * f3) * y1 * y3 + (r2 * r3 - f2 * f3) * y2 * y3) * t
  obtain ⟨p, hp, hpa⟩ := List.getElem_of_mem ha
  have hl : b.length ≤ 4 := by
    have := hb.2; simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.length_map] at this
    exact this.1
  have e : ev σ a = algebraMap K R (f p) := by simpa [at', hp, hpa] using hf p
  have := hr' p
  rw [X.free r hs p (by omega)] at this
  rw [e]; simp at this; linear_combination -this

theorem spec_andSlot : Spec X σ (andSlot (R := R)) fun n =>
    σ (andCol n 2) = X.band (σ (andCol n 0)) (σ (andCol n 1)) :=
  fun _ g => ⟨⟨g.ok, g.one, g.plain, g.grp, g.lin, g.pend, g.ran,
    fun n hn => g.ands n (List.mem_cons_of_mem _ hn)⟩, g.ands _ List.mem_cons_self⟩

/-- The word of `K` that the linear form `a` takes under `σ`. It is the preimage of `ev σ a` under `algebraMap K R`, and
an arbitrary word if `ev σ a` lies outside the image of `K`. -/
noncomputable def vk (σ : ℕ → K) (a : Lc R) : K := Function.invFun (algebraMap K R) (ev σ a)

theorem vk_eq {a : Lc R} {k : K} (h : ev σ a = algebraMap K R k) : vk σ a = k := by
  rw [vk, h]; exact Function.leftInverse_invFun (algebraMap K R).injective k

theorem spec_seq {ι α : Type} (f : ι → M R α) (Φ : ι → α → Prop) (l : List ι)
    (h : ∀ i ∈ l, Spec X σ (f i) (Φ i)) : Spec X σ (seq f l) (List.Forall₂ Φ l) := by
  induction l with
  | nil => exact .pure fun _ => .nil
  | cons i l ih =>
    exact (h i List.mem_cons_self).bind fun a =>
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj)).bind fun r => .pure fun _ hr ha => .cons ha hr

theorem spec_each {ι α : Type} (f : ι → M R α) (Φ : ι → α → Prop) (l : List ι)
    (h : ∀ i ∈ l, Spec X σ (f i) (Φ i)) : Spec X σ (each X.O l f) (List.Forall₂ Φ l) :=
  (spec_seq _ Φ l fun i hi => spec_flush.bind fun _ => (h i hi).mono fun _ _ a _ => a).bind fun _ =>
    spec_flush.bind fun _ => .pure fun _ _ h => h

theorem forall_of {ι α : Type} {P : ι → Prop} {l : List ι} {r : List α}
    (h : List.Forall₂ (fun i _ => P i) l r) : ∀ i ∈ l, P i := by
  induction h with
  | nil => simp
  | cons a _ ih => simpa using ⟨a, ih⟩

end Aggregate.Iop.Fidelity
