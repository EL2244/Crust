import NistP.Small.Aeneas.Extra.WeighRuns
/-! # Keys, weights and signs of a group -/
namespace NistP.Small.Aeneas.Weigh
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Finset Batch Expect.Batch
set_option exponentiation.threshold 600
section
variable [Routines] {C : Curve} {K : Kit C} {L : Usize} {p : curve.public.Plan} {ws : Slice U64}

omit [Routines] in
theorem key_among_spec (claims : Slice (curve.public.Claim L)) (first : Slice Usize) (i : Usize) (hi : i.val < claims.length) (l : 1 ≤ first.length) (h : ∀ j (hj : j < first.val.length), first.val[j].val < claims.length) :
    curve.public.key_among claims first i ⦃ j => 1 ≤ j.val ∧ j.val ≤ first.length ∧ (∀ hj : j.val < first.val.length, (claims.val[first.val[j.val].val]'(h _ hj)).key = claims.val[i.val].key) ⦄ := by
  unfold curve.public.key_among curve.public.key_among_loop
  apply loop.spec_decr_nat (fun j => first.length - j.val) (fun j => 1 ≤ j.val ∧ j.val ≤ first.length)
  · rintro j ⟨h1, h2⟩
    unfold curve.public.key_among_loop.body
    simp only
    split <;> rename_i c
    · have lt : j.val < first.val.length := by scalar_tac
      step as ⟨f, hf⟩
      have := h _ lt
      step as ⟨a, ha⟩; step as ⟨b, hb⟩
      rw [show core.cmp.PartialEq.ne.trait_default (curve.Point.Insts.CoreCmpPartialEqPoint L) a.key b.key = ok (!decide (a.key = b.key)) by
        show (curve.Point.Insts.CoreCmpPartialEqPoint.eq a.key b.key >>= _) = _; rw [same_point]; simp, bind_tc_ok]
      by_cases e : a.key = b.key
      · simp only [e, decide_true, Bool.not_true, Bool.false_eq_true, if_false, spec_ok]
        exact ⟨h1, h2, fun _ => by rw [← hb, ← e, ha]; simp [hf]⟩
      · simp only [e, decide_false, Bool.not_false, if_true]
        step as ⟨j1, hj⟩
        exact ⟨by omega, by scalar_tac, by scalar_tac⟩
    · exact (spec_ok _).2 ⟨h1, h2, fun hj => absurd hj (by scalar_tac)⟩
  · exact ⟨le_rfl, l⟩

abbrev Row := Std.Array Usize 84#usize
def at' (a : Row) (j : ℕ) : ℕ := (a.val[j]!).val
omit [Routines] in
theorem at_set (a : Row) (i v : Usize) (hi : i.val < 84) (j) : at' (a.set i v) j = if j = i.val then v.val else at' a j := by
  have := a.property
  simp only [at', Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD]
  split <;> rename_i c
  · rw [c, List.getElem?_set_self (by simpa using hi)]; rfl
  · rw [List.getElem?_set_ne (Ne.symm c)]
omit [Routines] in
theorem at_get (a : Row) {j} (h : j < a.val.length) : a.val[j].val = at' a j := by rw [at', getElem!_pos a.val j h]

/-- The keys of the first i claims are sorted. -/
structure Sorted (claims : List (curve.public.Claim L)) (i keys : ℕ) (first key : Row) : Prop where
  range : 1 ≤ keys ∧ keys ≤ i + 1
  own : ∀ t < i, 0 < at' key t ∧ at' key t < keys ∧ at' first (at' key t) ≤ t ∧ (claims[at' first (at' key t)]?).map (·.key) = (claims[t]?).map (·.key)
  seen : ∀ j < keys, j ≠ 0 → at' first j < i ∧ at' key (at' first j) = j
  zero : at' first 0 = 0
  rest : ∀ t, i ≤ t → at' key t = 0

@[step] theorem RANGE_val : curve.public.RANGE ⦃ r => r.val = 7 ⦄ := by unfold curve.public.RANGE; step*
@[step] theorem WEIGH_val : curve.public.WEIGH ⦃ r => r.val = 8 ⦄ := by unfold curve.public.WEIGH; step*
@[step] theorem BY_val : curve.public.BY ⦃ r => r.val = 21 ⦄ := by unfold curve.public.BY machine.WORK; refine spec_bind CONSTANTS_spec fun _ _ => ?_; step*

theorem sorting (k : Kitted K L p ws) {m} (hc : Constant K.D m K.free) (claims : Slice (curve.public.Claim L)) (few : claims.length ≤ 83) :
    curve.public.Plan.impl.weigh_loop0 { start := 0#usize, «end» := claims.len } p ws m claims true 1#usize (Array.repeat _ 0#usize) (Array.repeat _ 0#usize) ⦃ y =>
      Constant K.D y.1 K.free ∧ (y.2.1 = true ↔ ∀ a ∈ claims.val, InRange C a) ∧ Sorted claims.val claims.length y.2.2.1.val y.2.2.2.1 y.2.2.2.2 ⦄ := by
  have z (j) : at' (Array.repeat _ 0#usize) j = 0 := by
    simp only [at', Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  unfold curve.public.Plan.impl.weigh_loop0
  apply range_loop (fun i (s : machine.Memory × Bool × Usize × Row × Row) => Constant K.D s.1 K.free ∧ (s.2.1 = true ↔ ∀ a ∈ claims.val.take i, InRange C a) ∧ Sorted claims.val i s.2.2.1.val s.2.2.2.1 s.2.2.2.2)
    (by simp) ⟨hc, by simp, ⟨le_rfl, le_rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun j hj n => by simp at hj; omega, z _, fun _ _ => z _⟩
  · rintro i r ⟨m, good, keys, first, key⟩ _ hi e ⟨c, g, s⟩
    have hi : i.val < claims.length := hi
    simp only [curve.public.Plan.impl.weigh_loop0.body, e, bind_tc_ok] at c g s ⊢
    have ks := s.range
    have lf := first.property
    step as ⟨f, hf, lf'⟩
    have fj (j) (hj : j < f.val.length) : f.val[j].val = at' first j := by rw [← at_get first (by scalar_tac)]; simp [hf]
    have fl (j) (hj : j < f.val.length) : f.val[j].val < claims.length := by
      rw [fj j hj]
      by_cases j0 : j = 0
      · rw [j0, s.zero]; omega
      · have := (s.seen j (by scalar_tac) j0).1; omega
    refine spec_bind (key_among_spec claims f i hi (by scalar_tac) fl) fun j ⟨j1, j2, j3⟩ => ?_
    step as ⟨a, ha⟩
    simp only [Std.lift, bind_tc_ok]
    step as ⟨n, hn⟩
    refine spec_bind (range_run k hn c a _) fun ⟨b, m1⟩ ⟨c1, rb⟩ => ?_
    have gd : (good && b) = true ↔ ∀ a ∈ claims.val.take (i.val + 1), InRange C a := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, List.forall_mem_append, Bool.and_eq_true, g, rb, ha]; simp
    refine spec_bind (Pₘ := fun y : Usize × Row => Sorted claims.val (i.val + 1) y.1.val y.2 (key.set i j)) ?_ fun ⟨keys1, first1⟩ s1 => ?_
    · have ky := at_set key i j (by omega)
      split <;> rename_i q
      · subst q
        step as ⟨k2, h2⟩; step as ⟨f2, e2⟩
        have fy := e2 ▸ at_set first j i (by omega)
        refine ⟨by omega, fun t ht => ?_, fun u hu u0 => ?_, by rw [fy, if_neg (by omega), s.zero], fun t ht => by rw [ky, if_neg (by omega), s.rest t (by omega)]⟩
        · rw [ky]; split <;> rename_i d
          · rw [fy, if_pos rfl, d]; exact ⟨j1, by omega, le_rfl, rfl⟩
          · obtain ⟨o1, o2, o3, o4⟩ := s.own t (by omega)
            rw [fy, if_neg o2.ne]; exact ⟨o1, by omega, o3, o4⟩
        · rw [fy]; split <;> rename_i d
          · rw [ky, if_pos rfl]; exact ⟨by omega, d.symm⟩
          · obtain ⟨o1, o2⟩ := s.seen u (by omega) u0
            rw [ky, if_neg o1.ne]; exact ⟨by omega, o2⟩
      · have lt : j.val < keys.val := by have : j.val ≠ keys.val := fun z => q (UScalar.eq_of_val_eq z); scalar_tac
        refine (spec_ok _).2 ⟨by simp only; omega, fun t ht => ?_, fun u hu u0 => ?_, s.zero, fun t ht => by rw [ky, if_neg (by omega), s.rest t (by omega)]⟩
        · rw [ky]; split <;> rename_i d
          · have o := (s.seen _ lt (by omega)).1
            have := j3 (by scalar_tac)
            simp only [fj] at this
            exact ⟨j1, lt, by simp only; omega, by rw [d, List.getElem?_eq_getElem (by scalar_tac), List.getElem?_eq_getElem hi]; exact congrArg some this⟩
          · exact s.own t (by omega)
        · obtain ⟨o1, o2⟩ := s.seen u hu u0
          rw [ky, if_neg o1.ne]; exact ⟨by simp only at o1 ⊢; omega, o2⟩
    step as ⟨k1, hk⟩
    exact ⟨_, rfl, c1, gd, hk ▸ s1⟩
  · rintro r ⟨m, good, keys, first, key⟩ e ⟨c, g, s⟩
    simp only [curve.public.Plan.impl.weigh_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, c, by simpa using g, s⟩

def caseOf (n : ℕ) (key : Row) : Case := ⟨(List.range n).map (at' key)⟩
def numbersOf {L : Usize} (claims : List (curve.public.Claim L)) (y : ℕ → ℕ → ℕ) (h : ℕ) : ℕ :=
  if h < 4000 then ((claims[(h - 2000) / 6]?).map fun a => beNat (strings a ((h - 2000) % 6))).getD 0 else y ((h - 4000) / 6) ((h - 4000) % 6)

end

section
variable {C : Curve} {L : Usize} {claims : List (curve.public.Claim L)} {keys : ℕ} {first key : Row} (s : Sorted claims claims.length keys first key) (few : claims.length ≤ 83) {y : ℕ → ℕ → ℕ}

theorem count_eq (n) : (caseOf n key).count = n := by simp [caseOf, Case.count]
theorem spare_at {v q} (hq : q < 6) : numbersOf claims y (4000 + 6 * v + q) = y v q := by
  rw [numbersOf, if_neg (by omega), show (4000 + 6 * v + q - 4000) / 6 = v by omega, show (4000 + 6 * v + q - 4000) % 6 = q by omega]
include few in
theorem claim_at {i q} (hi : i < claims.length) (hq : q < 6) : numbersOf claims y (2000 + 6 * i + q) = beNat (strings claims[i] q) := by
  rw [numbersOf, if_pos (by omega), show (2000 + 6 * i + q - 2000) / 6 = i by omega, show (2000 + 6 * i + q - 2000) % 6 = q by omega, List.getElem?_eq_getElem hi]; rfl
include s
theorem keyOf_eq (i) : (caseOf claims.length key).keyOf i = at' key i := by
  by_cases h : i < claims.length
  · simp [caseOf, Case.keyOf, h]
  · rw [s.rest i (by omega)]; simp [caseOf, Case.keyOf, h]
theorem seen_mem {j} (hj : j < keys) (j0 : j ≠ 0) : j ∈ (caseOf claims.length key).key := List.mem_map.2 ⟨_, List.mem_range.2 (s.seen j hj j0).1, (s.seen j hj j0).2⟩
theorem keys_eq : (caseOf claims.length key).keys = keys := by
  have up : ∀ (l : List ℕ) a, a < keys → (∀ x ∈ l, x < keys) → l.foldl max a < keys := fun l => by
    induction l with
    | nil => exact fun _ h _ => h
    | cons b l ih => exact fun a h g => ih _ (max_lt h (g b (.head _))) fun x hx => g x (.tail _ hx)
  have a := up (caseOf claims.length key).key 0 s.range.1 (List.forall_mem_map.2 fun t ht => (s.own t (List.mem_range.1 ht)).2.1)
  have b : keys - 1 < (caseOf claims.length key).keys := by
    by_cases z : keys - 1 = 0
    · rw [z]; exact Nat.succ_pos _
    · rw [← (s.seen _ (by omega) z).2, ← keyOf_eq s]; exact keyOf_lt ..
  unfold Case.keys at b ⊢; omega
theorem idx_eq {j} (hj : j < keys) (j0 : j ≠ 0) : (caseOf claims.length key).key.idxOf j = at' first j := by
  have lt := List.idxOf_lt_length_of_mem (seen_mem s hj j0)
  have e := List.getElem_idxOf lt
  obtain ⟨o1, o2⟩ := s.seen j hj j0
  have le : (caseOf claims.length key).key.idxOf j ≤ at' first j := by
    by_contra c
    have := List.not_of_lt_findIdx (p := fun x : ℕ => x == j) (xs := (caseOf claims.length key).key) (i := at' first j) (not_le.1 c)
    simp [caseOf, o2] at this
  generalize List.idxOf j (caseOf claims.length key).key = t at lt e le
  simp only [caseOf, List.length_map, List.length_range, List.getElem_map, List.getElem_range] at lt e
  have := (s.own t lt).2.2.1
  rw [e] at this; omega
include few
theorem source_eq {i q} (hi : i < claims.length) (hq : q < 6) : numbersOf claims y ((caseOf claims.length key).source i q) = beNat (strings claims[i] q) := by
  obtain ⟨o1, o2, o3, o4⟩ := s.own i hi
  rw [Case.source, count_eq, if_pos hi]
  split <;> rename_i c
  · rw [keyOf_eq s, idx_eq s o2 o1.ne', claim_at few (by omega) hq]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at o4
    have := Option.some.inj o4
    interval_cases q <;> simp only [strings, List.getD_cons_zero, List.getD_cons_succ, this]
  · exact claim_at few hi hq
end

theorem toothed {C : Curve} {L : Usize} {first key y} {claims : Slice (curve.public.Claim L)} {keys rows : Usize} (s : Sorted claims.val claims.val.length keys.val first key) (few : claims.val.length ≤ 83) (sp : Spared C L y) (ok : ∀ a ∈ claims.val, InRange C a)
    (hr : rows.val = (keys.val + 6) / 7) : Toothed C (caseOf claims.val.length key) (numbersOf claims.val y) claims ⟨keys, rows, first⟩ := by
  have ks := s.range
  have er : (caseOf claims.val.length key).rows = rows.val := by rw [Case.rows, keys_eq s, hr]
  have spare (v : Usize) (hv : v.val < 8) : curve.public.spare L v ⦃ a => beNat (half a.r 0) = numbersOf claims.val y (4002 + 6 * v.val) ∧ beNat (half a.r 1) = numbersOf claims.val y (4002 + 6 * v.val + 1) ∧
      numbersOf claims.val y (4002 + 6 * v.val) < C.p ∧ numbersOf claims.val y (4002 + 6 * v.val + 1) < C.p ⦄ := by
    rw [show 4002 + 6 * v.val + 1 = 4000 + 6 * v.val + 3 by omega, show 4002 + 6 * v.val = 4000 + 6 * v.val + 2 by omega, spare_at (by decide), spare_at (by decide)]
    obtain ⟨P, a⟩ : ∃ P : C.Point, Batch.At (y v.val) 2 P := by
      by_cases z : v.val = 0
      exacts [⟨_, z ▸ sp.2.1⟩, ⟨_, (sp.2.2 _ hv z).2.2⟩]
    exact spec_mono (sp.1 v hv) fun _ h => ⟨h 2 (by decide), h 3 (by decide), a.1, a.2.1⟩
  refine ⟨count_eq _, by rw [Case.all, er, count_eq]; omega, fun i h q hq => source_eq s few h hq, fun i hi => ?_, er.symm, fun q hq => ?_⟩
  · rw [count_eq] at hi
    have := ok _ (List.getElem_mem hi)
    exact ⟨fun q hq => by rw [source_eq s few hi (by omega)]; exact this.1 q hq, by rw [source_eq s few hi (by decide), source_eq s few hi (by decide)]; exact this.2⟩
  unfold curve.public.Teeth.point Case.tooth
  rw [er, keys_eq s]
  split <;> rename_i q0
  · subst q0
    rw [if_neg (by simp; omega), if_pos (by rfl)]
    exact spec_bind (spare _ (by decide)) fun _ h => (spec_ok _).2 h
  have q0 : q.val ≠ 0 := fun z => q0 (UScalar.eq_of_val_eq z)
  split <;> rename_i q1
  · have q1 : q.val < keys.val := q1
    have o := (s.seen _ q1 q0).1
    rw [if_neg (show ¬ 7 * rows.val ≤ q.val by omega), if_pos q1, idx_eq s q1 q0]
    step as ⟨f, hf⟩
    rw [← at_get first (by simp; omega), ← hf] at o ⊢
    step as ⟨a, ha⟩
    have := ok _ (List.getElem_mem o)
    rw [claim_at few o (q := 1) (by decide), ← Nat.add_zero (2000 + _), claim_at few o (q := 0) (by decide), ha]
    exact ⟨rfl, rfl, this.1 0 (by decide), this.1 1 (by decide)⟩
  have q1 : ¬ q.val < keys.val := q1
  step as ⟨i1, h1⟩
  split <;> rename_i q2
  · have q2 : 7 * rows.val ≤ q.val := by scalar_tac
    rw [if_pos q2, Case.source, count_eq]
    step as ⟨i2, h2⟩
    split <;> rename_i q3
    · have q3 : q.val - 7 * rows.val < claims.val.length := by scalar_tac
      step as ⟨i4, h4⟩; step as ⟨a, ha⟩
      have := ok _ (List.getElem_mem q3)
      rw [if_pos q3, if_neg (by decide), Nat.add_assoc _ 2 1, claim_at few q3 (q := 2) (by decide), claim_at few q3 (q := 2 + 1) (by decide), ha]
      simp only [h4, h1]
      exact ⟨rfl, rfl, this.1 2 (by decide), this.1 3 (by decide)⟩
    · step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
      rw [if_neg (by scalar_tac), show 4000 + 6 * ((q.val - 7 * rows.val) % 7 + 1) + 2 = 4002 + 6 * i5.val by omega]
      exact spec_bind (spare _ (by omega)) fun _ h => (spec_ok _).2 h
  · step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
    rw [if_neg (show ¬ 7 * rows.val ≤ q.val by scalar_tac), show q.val % 7 + 1 = i5.val by omega]
    exact spec_bind (spare _ (by omega)) fun _ h => (spec_ok _).2 h

variable [Routines] {C : Curve} {K : Kit C} {L : Usize} {p : curve.public.Plan} {ws : Slice U64}
abbrev Halves := Std.Array Nine 84#usize
def halfAt (h : Halves) (q : ℕ) : ℕ := ((h.val[q]?).map (num ·.val)).getD 0
omit [Routines] in
theorem half_set (h : Halves) (i : Usize) (v : Nine) (hi : i.val < 84) (q) : halfAt (h.set i v) q = if q = i.val then num v.val else halfAt h q := by
  have := h.property
  simp only [halfAt, Std.Array.set_val_eq]
  split <;> rename_i c
  · rw [c, List.getElem?_set_self (by simpa using hi)]; rfl
  · rw [List.getElem?_set_ne (Ne.symm c)]
omit [Routines] in
theorem half_get (h : Halves) {j} (hj : j < h.val.length) : num h.val[j].val = halfAt h j := by rw [halfAt, List.getElem?_eq_getElem hj]; rfl

/-- The strings from a on, i of them, have the numbers f; the others are zero. -/
def Drawn (signs : List (Std.Array U8 L)) (a i : ℕ) (f : ℕ → ℕ) : Prop :=
  signs.length = 168 ∧ ∀ q (h : q < signs.length), if a ≤ q ∧ q < a + i then beNat (bl signs[q].val) = f (q - a) else signs[q] = Array.repeat L 0#u8

/-- After i claims: t is minus half the scalar of G, and half has the halves for the keys. -/
def Gathered (C : Curve) (c : Case) (x : ℕ → ℕ) (w : ℕ → ℤ) (i t : ℕ) (half : Halves) : Prop := t < C.n ∧ 2 * (t : C.S) = -∑ j ∈ range i, (w j : C.S) * x (c.source j 4) ∧
  ∀ q, halfAt half q < C.n ∧ 2 * (halfAt half q : C.S) = -∑ j ∈ range i with c.keyOf j = q, (w j : C.S) * x (c.source j 5)
def Taken (C : Curve) (a a' : ℕ) (w : ℤ) (x : ℕ) : Prop := a' < C.n ∧ 2 * (a' : C.S) = 2 * a - w * x
def Halved (C : Curve) (u r : ℕ) : Prop := u < C.n ∧ 2 * (u : C.S) = r
omit [Routines] in
theorem Gathered.step {c x w i t half t'} {j : Usize} {v : Nine} (g : Gathered C c x w i t half) (hj : j.val < 84) (e : j.val = c.keyOf i) (h1 : Taken C (halfAt half j.val) (num v.val) (w i) (x (c.source i 5)))
    (h2 : Taken C t t' (w i) (x (c.source i 4))) : Gathered C c x w (i + 1) t' (half.set j v) := by
  refine ⟨h2.1, by rw [h2.2, g.2.1, sum_range_succ]; ring, fun q => ?_⟩
  rw [half_set _ _ _ hj, range_add_one, filter_insert]
  by_cases d : q = j.val
  · rw [if_pos d, if_pos (d ▸ e.symm), sum_insert (by simp), h1.2, (g.2.2 _).2, d]; exact ⟨h1.1, by ring⟩
  · rw [if_neg d, if_neg (fun z => d (by rw [← z, e]))]; exact g.2.2 q

omit [Routines] in
theorem lead (l : List U8) : ∀ n : ℕ, beNat (bl (List.replicate n 0#u8 ++ l)) = beNat (bl l)
  | 0 => rfl
  | n + 1 => lead l n

theorem weighing (k : Kitted K L p ws) {y} (sp : Spared C L y) {claims : Slice (curve.public.Claim L)} {keys first key} (s : Sorted claims.val claims.val.length keys first key) (few : claims.val.length ≤ 83)
    (ok : ∀ a ∈ claims.val, InRange C a) (random : Slice (Std.Array U8 16#usize)) (lr : random.length = claims.length) (rows n : Usize) (hr : rows.val ≤ 12) (hn : n.val ≤ 84) {m} (hc : Constant K.D m K.free) (signs : Slice (Std.Array U8 L))
    (hs : signs.val = .replicate 168 (Array.repeat L 0#u8)) (h2 : slotOf m 19 = 0) (h3 : slotOf m 20 = C.n + 1 - 2 ^ (2 * strip K.D.consts)) (h4 : Halved C (slotOf m 21) K.D.consts.rr) :
    let c := caseOf claims.val.length key; let x := numbersOf claims.val y; let w := weightOf K.D.consts c (drawnOf random)
    curve.public.Plan.impl.weigh_loop1 { start := 0#usize, «end» := n } p.f p.b p.start p.weigh p.end p.ahead ws m claims random signs claims.len (Array.repeat _ (Array.repeat _ 0#u64)) key rows ⦃ z =>
      Constant K.D z.1 K.free ∧ Drawn z.2.1.val (7 * rows.val) n.val (drawn c (drawnOf random)) ∧ Gathered C c x w n.val (slotOf z.1 19) z.2.2 ⦄ := by
  intro c x w
  have n0 := C.n_prime.pos
  have sz : 16 ≤ L.val ∧ L.val ≤ 72 := by have := k.size; have := k.curve; omega
  have z (q) : halfAt (Array.repeat _ (Array.repeat _ 0#u64)) q = 0 := by
    simp only [halfAt, Array.repeat_val, List.getElem?_replicate]; split <;> rfl
  unfold curve.public.Plan.impl.weigh_loop1
  apply range_loop (fun i (z : machine.Memory × Slice (Std.Array U8 L) × Halves) => Constant K.D z.1 K.free ∧ slotOf z.1 20 = slotOf m 20 ∧ slotOf z.1 21 = slotOf m 21 ∧
      Drawn z.2.1.val (7 * rows.val) i (drawn c (drawnOf random)) ∧ Gathered C c x w i (slotOf z.1 19) z.2.2) (by simp)
    (by exact ⟨hc, rfl, rfl, ⟨hs ▸ List.length_replicate, fun q h => by rw [if_neg (by simp)]; exact List.eq_of_mem_replicate (n := 168) (by rw [← hs]; exact List.getElem_mem h)⟩, by rw [h2]; exact n0, by rw [h2, Nat.cast_zero, mul_zero]; exact neg_zero.symm,
      fun q => by rw [z q, Nat.cast_zero, mul_zero, show range (0#usize).val = ∅ from rfl, filter_empty, sum_empty, neg_zero]; exact ⟨n0, rfl⟩⟩)
  · rintro i r ⟨m0, sg, half⟩ _ hi e ⟨c0, s3, s4, dr, hh⟩
    simp only [curve.public.Plan.impl.weigh_loop1.body, e, bind_tc_ok] at c0 s3 s4 dr hh ⊢
    refine spec_bind (Pₘ := fun z : curve.public.Claim L × Std.Array U8 16#usize => beNat (strings z.1 4) = x (c.source i.val 4) ∧ beNat (strings z.1 5) = x (c.source i.val 5) ∧ x (c.source i.val 4) < C.n ∧
      x (c.source i.val 5) < C.n ∧ beNat (bl z.2.val) = drawn c (drawnOf random) i.val) ?_ fun ⟨a, bits⟩ ⟨a4, a5, r4, r5, db⟩ => ?_
    · split <;> rename_i q
      · have q : i.val < claims.val.length := by scalar_tac
        step as ⟨a, ha⟩; step as ⟨b, hb⟩
        have := ok _ (List.getElem_mem q)
        simp only [x, c, source_eq s few q (show 4 < 6 by decide), source_eq s few q (show 5 < 6 by decide), ha, drawn, count_eq, if_pos q, drawnOf, hb]
        exact ⟨trivial, trivial, this.2.1, this.2.2, by simp [show i.val < random.val.length by scalar_tac]⟩
      · have q : ¬ i.val < claims.val.length := by scalar_tac
        step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
        refine spec_bind (sp.1 i2 (by omega)) fun a ha => (spec_ok _).2 ?_
        obtain ⟨b4, b5, -⟩ := sp.2.2 i2.val (by omega) (by omega)
        simp only [x, c, Case.source, count_eq, if_neg q, drawn, show i.val % 7 + 1 = i2.val by omega, spare_at (show 4 < 6 by decide), spare_at (show 5 < 6 by decide)]
        exact ⟨ha 4 (by decide), ha 5 (by decide), b4, b5 ▸ n0, by decide⟩
    have ki : at' key i.val < 84 := by rw [← keyOf_eq s]; have := keyOf_lt (caseOf claims.val.length key) i.val; rw [keys_eq s] at this; have := s.range; omega
    step as ⟨j, hj⟩
    have ej : j.val = c.keyOf i.val := by rw [keyOf_eq s, hj, at_get]
    have j84 : j.val < 84 := by rw [hj, at_get]; exact ki
    step as ⟨h0, e0⟩; step as ⟨t1, e1⟩
    refine spec_bind (set_slot_spec m0 t1 h0 (by omega)) fun m1 ⟨s1, o1, _⟩ => ?_
    rw [e1] at s1 o1
    rw [e0, half_get] at s1
    simp only [Std.lift, bind_tc_ok]
    step as ⟨wj, ew⟩
    have b (t) (h : 19 ≤ t) : slotOf m1 t = slotOf m0 t := o1.slot (by omega)
    refine spec_bind (weigh_run k ew (o1.constant k.fine (by omega) c0) a bits.to_slice (by simp) (l := 2 * strip K.D.consts) (by unfold strip stripOf; split <;> decide) (a4 ▸ r4) (a5 ▸ r5) (by rw [s1]; exact (hh.2.2 _).1)
      (by rw [b 19 le_rfl]; exact hh.1) (by rw [b 20 (by decide), s3, h3]) (by rw [b 21 (by decide), s4]; exact h4)) fun ⟨_, m2⟩ ⟨c2, k3, k4, l1, l2, x1, x2⟩ => ?_
    dsimp only at k3 k4 l1 l2 x1 x2 c2 a4 a5 db
    rw [Std.Array.val_to_slice, db, a5, s1] at x1
    rw [Std.Array.val_to_slice, db, a4, b 19 le_rfl] at x2
    replace x1 : Taken C (halfAt half j.val) (slotOf m2 18) (w i.val) (x (c.source i.val 5)) := ⟨l1, x1⟩
    replace x2 : Taken C (slotOf m0 19) (slotOf m2 19) (w i.val) (x (c.source i.val 4)) := ⟨l2, x2⟩
    replace k3 : slotOf m2 20 = slotOf m0 20 := k3.trans (b 20 (by decide))
    replace k4 : slotOf m2 21 = slotOf m0 21 := k4.trans (b 21 (by decide))
    step as ⟨a5', e5⟩; step as ⟨half', eh⟩; step as ⟨i4, h4'⟩; step as ⟨i5, h5⟩
    have ls := dr.1
    step as ⟨z, back, hz, hb⟩; step as ⟨i6, h6⟩
    have lz := z.property
    step as ⟨u, back1, hu, _, hb1⟩
    step as ⟨u2, hu2⟩
    refine ⟨_, rfl, c2, k3.trans s3, k4.trans s4, ⟨by simp [hb, ls], fun q hq => ?_⟩, by rw [eh]; exact hh.step j84 ej (by rw [e5, e1]; exact x1) x2⟩
    · simp only [hb, Slice.set_val_eq, List.length_set] at hq ⊢
      by_cases d : q = i5.val
      · subst d
        have zz := dr.2 _ hq
        rw [if_neg (by omega), ← hz] at zz
        rw [if_pos (by omega), List.getElem_set_self, show i5.val - 7 * rows.val = i.val by omega, ← db]
        rw [hb1, hu2, zz, ← lead bits.val i6.val]
        simp [List.setSlice!, h6, show L.val - (L.val - 16 + 16) = 0 by omega, show min 16 (L.val - (L.val - 16)) = 16 by omega, List.take_of_length_le (i := 16) bits.property.le]
      · rw [List.getElem_set_ne (Ne.symm d)]
        have := dr.2 q hq
        rwa [if_congr (show _ ↔ 7 * rows.val ≤ q ∧ q < 7 * rows.val + (i.val + 1) by omega) rfl rfl] at this
  · rintro r ⟨m0, sg, half⟩ e ⟨c0, -, -, dr, hh⟩
    simp only [curve.public.Plan.impl.weigh_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, c0, dr, hh⟩

theorem signing (k : Kitted K L p ws) (half : Halves) (hh : ∀ q, halfAt half q < C.n) (n : Usize) (hn : n.val ≤ 84) {m} (hc : Constant K.D m K.free) (h1 : slotOf m 18 = shift K.D.consts) (signs : Slice (Std.Array U8 L)) (ls : signs.val.length = 168) :
    curve.public.Plan.impl.weigh_loop2 { start := 0#usize, «end» := n } p.f p.b p.start p.weigh p.end p.ahead ws m signs half ⦃ z => Constant K.D z.1 K.free ∧ z.2.val.length = 168 ∧
      (∀ q, n.val ≤ q → z.2.val[q]? = signs.val[q]?) ∧ ∀ q < n.val, ∀ h : q < z.2.val.length, beNat (bl z.2.val[q].val) = halfAt half q + shift K.D.consts ⦄ := by
  have o := k.good.ok.of false
  have big (q) : halfAt half q + shift K.D.consts < 256 ^ C.bytes := by
    have := hh q; have := C.n_lt_bytes
    rw [shift, o.size, o.n, pow_mul, show 2 ^ 8 = 256 from rfl]; omega
  have le : 256 ^ C.bytes ≤ 2 ^ 576 := by rcases k.curve with h | h <;> rw [h.2] <;> decide
  unfold curve.public.Plan.impl.weigh_loop2
  apply range_loop (fun i (z : machine.Memory × Slice (Std.Array U8 L)) => Constant K.D z.1 K.free ∧ slotOf z.1 18 = shift K.D.consts ∧ z.2.val.length = 168 ∧
      (∀ q, i ≤ q → z.2.val[q]? = signs.val[q]?) ∧ ∀ q < i, ∀ h : q < z.2.val.length, beNat (bl z.2.val[q].val) = halfAt half q + shift K.D.consts) (by simp) (by exact ⟨hc, h1, ls, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  · rintro i r ⟨m0, sg⟩ _ hi e ⟨c0, s1, l, a, b⟩
    simp only [curve.public.Plan.impl.weigh_loop2.body, e, bind_tc_ok] at c0 s1 l a b ⊢
    step as ⟨h, eh⟩; step as ⟨z, back, hz, hb⟩
    simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
    have nh : num h.val = halfAt half i.val := by rw [eh, half_get]
    refine spec_bind (signs_run k c0 h z.to_slice (by simp) (by rw [nh, s1]; exact (big _).trans_le le)) fun ⟨m1, o⟩ ⟨c1, k1, lo, eo⟩ => (spec_ok _).2 ⟨_, rfl, c1, k1.trans s1, by simp [hb, l], fun q hq => ?_, fun q hq lq => ?_⟩
    · simp only [hb, Slice.set_val_eq]; rw [List.getElem?_set_ne (by omega), a q (by omega)]
    · simp only [hb, Slice.set_val_eq, List.length_set] at lq ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with d | rfl
      · rw [List.getElem_set_ne d.ne']; exact b q d lq
      · rw [List.getElem_set_self, Std.Array.from_slice_val _ _ lo, eo, nh, s1, beNat_beBytes (big _)]
  · rintro r ⟨m0, sg⟩ e ⟨c0, -, l, a, b⟩
    simp only [curve.public.Plan.impl.weigh_loop2.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, c0, l, a, b⟩

omit [Routines] in
theorem sevens (x : Usize) (h : x.val ≤ 83) : core.num.Usize.next_multiple_of x 7#usize ⦃ u => u.val = (x.val + 6) / 7 * 7 ⦄ := by
  have b : UScalar.check_bounds .Usize ((x.val + 6) / 7 * 7) := by simp only [UScalar.check_bounds_eq_inBounds, UScalar.inBounds]; have := Usize.bounds_eq; scalar_tac
  show UScalar.tryMk .Usize ((x.val + 6) / 7 * 7) ⦃ _ ⦄
  simp only [UScalar.tryMk, UScalar.tryMkOpt, dif_pos b, Result.ofOption, spec_ok]; simp

/-- STATUS: weigh refuses only if a claim is not true, and else leaves the teeth, and the signs of the halves and of the weights. -/
theorem weighs (k : Kitted K L p ws) (rr : K.D.consts.rr = 2 ^ (128 * ((C.bytes + 7) / 8)) % C.n) {y} (sp : Spared C L y) : Weighs K L p ws := by
  intro m claims random signs hc few lr hs
  have o := k.good.ok.of false
  have n0 := C.n_prime.pos
  have sm := o.small.1
  have sz : 48 ≤ L.val ∧ L.val ≤ 66 := by have := k.size; have := k.curve; omega
  unfold curve.public.Plan.impl.weigh machine.N modulus.plus
  step as ⟨n, hn⟩
  rw [hc.slot k.fine (by decide), show K.D.constant 4 = C.n from o.n] at hn
  refine spec_bind (sorting k hc claims few) fun ⟨m1, good, keys, first, key⟩ ⟨c1, g, s⟩ => ?_
  step as ⟨r, hr⟩
  cases good
  · simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, Bool.false_eq_true, if_false, spec_ok, true_and]
    by_contra c
    refine absurd (g.2 fun a ha => ?_) nofun
    obtain ⟨A, R, x, z, h⟩ : True' C a := by_contra fun d => c ⟨a, ha, d⟩
    exact ⟨fun q hq => by interval_cases q; exacts [x.1, x.2.1, z.1, z.2.1], h.1, h.2.1⟩
  have ok := g.1 rfl
  have ks := s.range
  simp only [hr, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_true] at ks ⊢
  step as ⟨rows, er⟩; step as ⟨t2, e2⟩
  refine spec_bind (set_slot_spec m1 t2 _ (by omega)) fun m2 ⟨s2, o2, _⟩ => ?_
  obtain ⟨w0, w1, ew⟩ := List.length_eq_two.1 p.weigh.property
  have pw := k.plan.weigh
  simp only [ew, List.map_cons, List.map_nil, List.cons.injEq, and_true] at pw
  step as ⟨a2, ea2⟩; step as ⟨t3, e3⟩
  refine spec_bind (set_slot_spec m2 t3 _ (by omega)) fun m3 ⟨s3, o3, _⟩ => ?_
  step as ⟨a3, ea3⟩; step as ⟨t4, e4⟩
  refine spec_bind (set_slot_spec m3 t4 _ (by omega)) fun m4 ⟨s4, o4, _⟩ => ?_
  rw [e2] at s2 o2; rw [e3] at s3 o3; rw [e4] at s4 o4
  rw [show a2 = w0 by simp [ea2, ew], pw.1] at s3
  rw [show a3 = w1 by simp [ea3, ew], pw.2] at s4
  refine spec_bind (Pₘ := fun u : Usize => u.val = (claims.val.length + 6) / 7 * 7) (sevens _ few) fun u eu => ?_
  have r12 : rows.val ≤ 12 := by have : claims.length = claims.val.length := rfl; omega
  have tt := toothed (y := y) s few sp ok (rows := rows) (by simpa using er)
  have ea : 7 * ((caseOf claims.val.length key).all - (caseOf claims.val.length key).rows) = u.val := by rw [Case.all, count_eq, Nat.add_sub_cancel_left, eu, mul_comm]
  refine spec_bind (weighing k sp s few ok random lr rows u r12 (by scalar_tac) (o4.constant k.fine (by omega) (o3.constant k.fine (by omega) (o2.constant k.fine (by omega) c1))) signs hs
    (by rw [o4.slot (by omega), o3.slot (by omega), s2]; rfl) (by rw [o4.slot (by omega), s3, strip, stripOf, o.bits]; split <;> rfl)
    ⟨s4 ▸ Nat.mod_lt _ n0, by rw [s4, rr, ZMod.natCast_mod, ZMod.natCast_mod]; push_cast; rw [← pow_succ', Nat.sub_add_cancel (by have := k.size; omega)]⟩) fun ⟨m5, sg, half⟩ ⟨c5, dr, ga⟩ => ?_
  step as ⟨a4, ea4⟩
  rw [e2] at ea4
  step as ⟨a5, b5, hb5, ea5⟩; step as ⟨a6, ea6⟩; step as ⟨a7, ea7⟩; step as ⟨half', eh⟩; step as ⟨i4, h4⟩
  refine spec_bind (power_val i4 (by omega)) fun a9 e9 => ?_
  step as ⟨a10, b10, hb10, e10⟩; step as ⟨a11, e11⟩; step as ⟨t1, e1⟩
  refine spec_bind (set_slot_spec m5 t1 _ (by omega)) fun m6 ⟨s6, o6, _⟩ => ?_
  rw [e1] at s6 o6
  step as ⟨i6, h6⟩
  have pe := k.plan.last
  obtain ⟨l2, x2, hh⟩ := ga
  simp only at l2 x2 dr hh ea4
  rw [hn, ea4, if_neg (by omega)] at hb5
  rw [hn, ea4, hb5] at ea5
  rw [show num a5.val = C.n - slotOf m5 19 by omega, Nat.mod_eq_of_lt (by omega)] at ea6
  rw [hn, ea6] at ea7
  have nb := C.n_lt_bytes
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul] at nb
  rw [h4, k.size] at e9
  rw [hn, e9, if_neg (by omega)] at hb10
  rw [hn, e9, hb10] at e10
  have v0 : num a7.val < C.n ∧ (num a7.val : C.S) = -(slotOf m5 19 : C.S) + num p.end.val := by
    rw [ea7]; split
    · exact ⟨‹_›, by rw [Nat.cast_add, Nat.cast_sub l2.le, ZMod.natCast_self, zero_sub]⟩
    · exact ⟨by omega, by rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub l2.le, ZMod.natCast_self, zero_sub, sub_zero]⟩
  have hy := eh ▸ half_set half 0#usize a7 (by decide)
  have lt (q) : halfAt half' q < C.n := by rw [hy]; split; exacts [v0.1, (hh q).1]
  refine spec_bind (signing k half' lt i6 (by omega) (o6.constant k.fine (by omega) c5) (by rw [s6, e11, shift, o.size, o.n, pow_one]; omega) sg dr.1) fun ⟨m7, sg'⟩ ⟨c7, l7, same, b7⟩ => (spec_ok _).2 ?_
  refine ⟨l7.trans (by rw [Slice.length, hs, List.length_replicate]), c7, caseOf claims.val.length key, numbersOf claims.val y, halfAt half', ⟨k.curve, ⟨fun i hi => ?_, fun j hj j0 => seen_mem s (keys_eq s ▸ hj) j0⟩, fun i hi => ?_, ?_, fun v hv v0 => ?_⟩, tt, ⟨l7, fun q hq h => ?_⟩, lt, fun q => ?_⟩
  · rw [keyOf_eq s]; exact (s.own i (by rwa [count_eq] at hi)).1
  · rw [count_eq] at hi; simp [drawnOf, bl, show i < random.val.length by scalar_tac]
  · exact sp.2.1
  · rw [Batch.At, show 4002 + 6 * v + 1 = 4000 + 6 * v + 3 by omega, show 4002 + 6 * v = 4000 + 6 * v + 2 by omega, show 4004 + 6 * v = 4000 + 6 * v + 4 by omega, show 4005 + 6 * v = 4000 + 6 * v + 5 by omega,
      spare_at (by decide), spare_at (by decide), spare_at (by decide), spare_at (by decide)]
    exact sp.2.2 v hv v0
  · rw [Batch.bitsOf, ← tt.rows]
    split <;> rename_i d
    · exact b7 q (h6 ▸ d) h
    · have a := same q (h6 ▸ not_lt.1 d)
      have lq : q < sg.val.length := by rw [dr.1, ← l7]; exact h
      rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem lq] at a
      have := dr.2 q lq
      rw [if_pos (by have := tt.rows; have : (caseOf claims.val.length key).rows ≤ (caseOf claims.val.length key).all := Nat.le_add_right ..; simp only at *; omega)] at this
      rw [Option.some.inj a, this]
  · rw [hy, ea]
    split <;> rename_i d
    · obtain rfl : q = 0 := d
      rw [if_pos rfl, v0.2, sum_eq_zero (s := filter _ _) fun i hi => ?_]
      · linear_combination pe.2 - x2
      have z := (mem_filter.1 hi).2
      have q : ¬ i < claims.val.length := fun q => (s.own i q).1.ne' (keyOf_eq s i ▸ z)
      rw [Case.source, count_eq, if_neg q, spare_at (by decide), (sp.2.2 _ (by omega) (by omega)).2.1, Nat.cast_zero, mul_zero]
    · rw [if_neg (by simpa using d), (hh q).2, zero_sub]

end NistP.Small.Aeneas.Weigh
