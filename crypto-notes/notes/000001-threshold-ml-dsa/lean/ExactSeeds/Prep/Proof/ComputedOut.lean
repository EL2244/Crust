import ExactSeeds.Prep.Proof.ComputedTies
/-! # The sums, ties and outputs of a whole run -/
noncomputable section
namespace ExactSeeds.Prep.Proof
open Classical Finset Function Batch Lines Design
open Common hiding shown
open ExactSeeds.Proof ExactSeeds.Proof.Batch
open SeedEngine.Setting (known)
open scoped BigOperators

variable {N : ℕ} {D : Design N}
namespace Scene
variable {c : Scene D} (k : c.Ok)
include k
/-- The honest terms of a sum and its wire. -/
theorem Ok.sum_honest {l : Fin D.n} (a : l < 1536 * c.y.r.gates) (y : D.setting.Entry) :
    ∑ j ∈ insert (c.y.further l) (univ.map (c.y.leader l)) \ D.base.corrupt,
      c.P.privately j (c.P.own j c.h (c.x j)) c.run y (.sum l) + c.P.summed c.h c.run (.sum l) =
    D.toQ (c.X.sum (l / 1536) (spot l) - ∑ d with c.y.leader l d ∈ D.base.corrupt,
      ((c.p.gates.summand (l / 1536) (spot l) (some d)).val : Fq)) := by
  have e₁ (j) : c.P.privately j (c.P.own j c.h (c.x j)) c.run y (.sum l) =
      ∑ d with c.y.leader l d = j, D.toQ (c.X.summand (l / 1536) (spot l) (some d)).val := by
    simp only [SeedEngine.Setting.Program.privately, role_sum a]
    exact sum_congr rfl fun d hd => by
      rw [map_natCast, ← k.leader_eq a d, (mem_filter.1 hd).2]
      exact congrArg (fun z => ((bits 10 z : ℕ) : D.base.Res D.large)) (funext fun i => own_eq ..)
  have e₂ : c.P.summed c.h c.run (.sum l) = -D.toQ (c.ξ.drawn (l / 1536) (spot l)) := by
    simp only [SeedEngine.Setting.Program.summed, role_sum a, SeedEngine.Setting.Program.linear, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Pi.one_apply, one_mul]
    exact ((val_times ..).trans (congrArg _ (k.drawn_eq a _))).trans (neg_one_mul _)
  have e₃ (d) (m : c.y.leader l d ∈ D.base.corrupt) :
      c.p.gates.summand (l / 1536) (spot l) (some d) = c.X.summand (l / 1536) (spot l) (some d) :=
    (update_of_ne (fun e => lacks_some ((gates_at l).1.symm.trans e.symm) (k.design.setting.within m)) ..).symm
  have e₄ : ∑ d with c.y.leader l d ∈ D.base.corrupt, ((c.p.gates.summand (l / 1536) (spot l) (some d)).val : Fq) =
      ∑ d with c.y.leader l d ∈ D.base.corrupt, ((c.X.summand (l / 1536) (spot l) (some d)).val : Fq) :=
    sum_congr rfl fun d hd => by rw [e₃ d (mem_filter.1 hd).2]
  rw [sum_congr rfl fun j _ => e₁ j, e₂, sum_fiberwise_eq_sum_filter, sum_at a, e₄,
    ← sum_filter_add_sum_filter_not univ (c.y.leader l · ∈ D.base.corrupt),
    filter_congr (q := fun d => c.y.leader l d ∉ D.base.corrupt) fun d _ => by simp]
  exact (congrArg₂ (· + ·) (map_sum D.toQ ..).symm (map_neg D.toQ _).symm).trans ((map_add D.toQ ..).symm.trans
    (congrArg _ (by ring)))
theorem Ok.seen_last (H : c.δ = c.X.diff) {ρ : ℕ} (lt : D.times.tied < ρ) (le : ρ ≤ c.r + 1)
    (a : Col D.n D.ι) : shift (seen c.y (c.P.before ρ c.run)) a = shift { Opened.blank with diff := c.δ } a := by
  rw [k.seen_eq (k.until (fun _ => H) le)]
  refine shift_congr a fun _ => (before_diff c.X k.fits ?_).trans H.symm
  have := k.design.times.2.2.2.1
  have := (k.design.times.1 .round).2
  omega
omit k in
theorem value_inside {a : Col D.n D.ι} (d : c.p.inside a.2.2) (z z') : c.p.value z a = c.p.value z' a := by
  simp only [Pieces.value, if_pos d]
/-- The tie of a column of a dealer in `C⁺`, as a gap. -/
theorem Ok.gap_inside (done : D.times.depth ≤ c.r) {a : Col D.n D.ι} (u : D.Used c.y.r a) (d : c.p.inside a.2.2) {δ}
    (e : shift (seen c.y (c.P.before (D.times.tied + 1) c.run)) a = shift { Opened.blank with diff := δ } a) :
    c.P.gap c.h c.run ⟨_, .inl a, rfl⟩ = 0 ↔
      ((bits a.1.width fun i => named c.y (known c.h.t) c.e a.1.family (a, i) : ℕ) : D.base.Res _) = c.p.due 0 δ a := by
  have le : D.times.enter a.1.family ≤ c.r := ((k.design.times.1 _).2.trans k.design.times.2.2.2.2.2.2.2.2.2.1).trans done
  rw [k.gap_column, if_pos u, k.num_column u fun i hi => k.right_named (if_pos ⟨u, hi⟩) le d, e, sub_eq_zero,
    value_inside d _ 0]
  simp only [v, entered, if_pos d, names, if_pos le, Option.getD_some]; rfl
theorem Ok.gap_outside (H : c.δ = c.X.diff) (done : D.times.depth ≤ c.r) {a : Col D.n D.ι} (d : ¬ c.p.inside a.2.2) :
    c.P.gap c.h c.run ⟨_, .inl a, rfl⟩ = 0 := by
  have t := k.design.times.2.2.2.2.2.2.2.2.2.1
  rw [k.gap_column]
  split_ifs with u
  · rw [k.num_column u fun i hi => ?_, k.seen_last H (Nat.lt_succ_self _) (by omega), sub_eq_zero]
    · simp only [v, entered, if_neg d]; exact cast_bits _
    · have s := k.since_pos (i := (a, i)) (if_pos ⟨u, hi⟩)
      have := (k.design.times.1 a.1.family).2
      exact k.until (fun _ => H) le_rfl _ (s.2.1.trans s.2.2.ge) (s.2.2.trans_lt (by show D.times.enter a.1.family < _; omega))
  · rfl

theorem Ok.whole : c.P.before (D.times.depth + 1) c.run = c.run := funext fun p => before_at (Nat.lt_succ_of_le (k.late p))
theorem Ok.last : let o := D.before c.y.r c.X.opened (D.times.depth + 1)
    o.digit = c.X.shown ∧ o.theta = c.X.opened.theta ∧ o.Gives D.batch 0 c.y.r = c.X.opened.Gives D.batch 0 c.y.r := by
  obtain ⟨t₀, t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, t, t'⟩ := k.design.times
  have := (t₀ .round).2
  have a := before_top c.X k.fits (ρ := D.times.depth + 1) (by omega)
  have b := before_digit c.X k.fits (ρ := D.times.depth + 1) (by omega)
  refine ⟨b, before_theta c.X k.fits (by omega) (by omega), ?_⟩
  funext P i
  unfold Opened.Gives
  rw [fills_congr (o := D.before c.y.r c.X.opened (D.times.depth + 1)) (o' := c.X.opened) c.y.r a b]
variable (u : c.Until (D.times.depth + 1))
include u
theorem Ok.seen_run : seen c.y c.run = D.before c.y.r c.X.opened (D.times.depth + 1) := k.whole ▸ k.seen_eq u
theorem Ok.val_given {m} (P i) (w : D.setting.Wire (D.base.residue m)) : val c.y c.h c.run (given c.y P i w) =
    if c.X.opened.Gives D.batch 0 c.y.r P i then val c.y c.h c.run w else 0 := by
  refine (val_times ..).trans ?_
  rw [k.seen_run u, k.last.2.2]
  split_ifs
  exacts [one_mul _, zero_mul _]
theorem Ok.val_vector {s : Use} {i j : ℕ} (n : Fin 64) : val c.y c.h c.run
    (linear (fun x : {x : Fin D.n × Fin 64 // x.1 < D.digits c.y.r s} => powerWire c.y s x.1.1 x.1.2)
      (fun e x => res (if n < s.length ∧ x.1.2.val < 2 ^ s.bits ∧ digitAt D.batch c.y.r (seen c.y e).digit s i j = some x.1.1.val then
        D.toP ((Lagrange.basis (range (2 ^ s.bits)) (fun i : ℕ => (i : Fp)) (n ^^^ ((seen c.y e).theta s i j).getD 0)).coeff x.1.2)
        else 0)) 0) = D.toP (c.X.vector s i j n) := by
  have t := k.design.times.2.2.2.2.2.2.2.2.2.2.2
  have pw (x : {x : Fin D.n × Fin 64 // x.1 < D.digits c.y.r s}) : val c.y c.h c.run (powerWire c.y s x.1.1 x.1.2) =
      D.toP (c.digit s x.1.1 ^ x.1.2.val) := k.whole ▸ k.val_power u x.2 _ (by omega) (by have := x.1.2.2; omega)
  rw [val_linear _ _ _ fun _ => slot_power .., k.seen_run u, k.last.1, k.last.2.1, Run.vector]
  simp only [pw, Pi.zero_apply, ZeroMemClass.coe_zero, add_zero]
  by_cases hn : n < s.length
  swap
  · rw [if_neg hn, map_zero]; exact sum_eq_zero fun _ _ => by rw [if_neg fun a => hn a.1, zero_mul]
  rw [if_pos hn]
  have th : c.X.opened.theta s i j = (digitAt D.batch c.y.r c.X.shown s i j).map (c.X.link s i j) := rfl
  cases a : digitAt D.batch c.y.r c.X.shown s i j with
  | none =>
    rw [show digitAt D.batch c.X.r _ _ _ _ = _ from a]
    refine (sum_eq_zero fun _ _ => ?_).trans (map_zero _).symm
    rw [if_neg (fun b => nomatch b.2.2), zero_mul]
  | some l =>
    obtain ⟨-, -, hl, sh⟩ := digitAt_some a
    have lt : l < D.n := hl.trans_le (k.fits (.digit s))
    have e : (c.X.shown s l).getD 0 = c.X.ten s l / 2 ^ s.bits := by
      unfold Run.shown Lines.shown at sh ⊢
      split_ifs at sh ⊢
      exacts [(sh rfl).elim, rfl, (sh rfl).elim]
    rw [show digitAt D.batch c.X.r _ _ _ _ = _ from a, th, a, Option.elim_some, oneHot, map_sum, Option.map_some, Option.getD_some,
      ← sum_filter_of_ne (p := fun x => x.1.1.val = l ∧ x.1.2.val < 2 ^ s.bits) fun x _ ne => by
        by_contra b; exact ne (by rw [if_neg fun d => b ⟨(Option.some.inj d.2.2).symm, d.2.1⟩, zero_mul])]
    have pow : 2 ^ s.bits ≤ 64 := Nat.pow_le_pow_right two_pos (bits_le s)
    refine sum_bij' (fun x _ => x.1.2.val) (fun e he => ⟨(⟨l, lt⟩, ⟨e, (mem_range.1 he).trans_le pow⟩), hl⟩)
      (fun x hx => mem_range.2 (mem_filter.1 hx).2.2) (fun e he => mem_filter.2 ⟨mem_univ _, rfl, mem_range.1 he⟩)
      (fun x hx => Subtype.ext (Prod.ext (Fin.ext (mem_filter.1 hx).2.1.symm) rfl)) (fun _ _ => rfl) fun x hx => ?_
    obtain ⟨b, d⟩ := (mem_filter.1 hx).2
    rw [if_pos ⟨hn, d, congrArg some b.symm⟩, ← map_mul, b, digit, e]; rfl
/-- The outputs are the wires of the batch on values. -/
theorem Ok.outputs (done : D.times.depth ≤ c.r) (exact : ∀ l : Fin D.n, l < 1536 * c.y.r.gates →
    c.e (.sum l) = D.toQ (c.X.sum (l / 1536) (spot l))) (s : Ring) (o : Out D.n) {w} (a : outWire c.y s o = some w) :
    val c.y c.h c.run w =
      (D.kind s).up (D.value ((computed c.X).cut D.batch c.y.r (c.X.opened.Gives D.batch 0 c.y.r)) s o) := by
  obtain ⟨t₀, t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, t, t'⟩ := k.design.times
  replace a := (Option.ite_none_right_eq_some.1 a).2
  have := (t₀ .round).2
  have part (P i t) : val c.y c.h c.run (partWire c.y P i t) = D.toQ (c.X.part c.X.wire P i t) :=
    k.whole ▸ k.val_partWire u (by omega) P i t
  have bit (x) : val c.y c.h c.run (bitWire c.y (D.times.depth + 1) (D.gives c.y.r x)) = _ := (k.whole ▸ k.val_sum u _ :
    val c.y c.h c.run _ = _).trans (congrArg (up D) ((k.design.computes c.X.toStart c.ξ c.v rfl k.fits).2 x))
  cases s <;> rcases o with ⟨_ | _, i, t⟩ | l | ⟨l, e⟩ | ⟨s, l, n⟩ | ⟨P, l⟩ | ⟨P, l, b, n⟩ | ⟨P, l⟩ <;>
    simp only [outForm, reduceCtorEq, Option.some.injEq] at a
  any_goals subst a
  any_goals exact bit _
  · rw [k.val_given u, part]
    show _ = D.toQ ((if _ then _ else 0 : Vec 3 Fq) t)
    split_ifs
    exacts [rfl, (map_zero _).symm]
  · rw [k.val_given u, part]
    show _ = if h : t.val < 512 then D.toQ ((if c.X.opened.Gives D.batch 0 c.y.r .fresh i then
      (computed c.X).fresh i else 0) ⟨t, h⟩) else 0
    split_ifs with b d
    · rfl
    · rw [Run.part, lineAt, if_neg fun x => d x.2]; exact map_zero _
    exacts [(map_zero _).symm, rfl]
  · split_ifs at a with b
    obtain rfl := Option.some.inj a
    rw [val_add _ _ _ (by rfl), val_add _ _ _ (by rfl), k.drawn_eq b, val_public, val_set, k.set_eq b]
    have := k.pub_sum done b (ρ := D.times.depth + 1) (by omega)
    rw [k.whole] at this
    show _ + pub c.y c.run (.sum l) + _ = D.toQ ((if l / 1536 < c.y.r.gates then c.X.gate (l / 1536) else 0) (spot l))
    rw [this, exact l b, if_pos (by omega), ← map_add]
    exact (congrArg _ (map_natCast D.toQ _).symm).trans (map_add ..).symm
  · have j := Nat.mod_lt l (D.lay s.1).pos
    rw [k.val_given u, k.val_vector u]
    obtain ⟨P, _ | _⟩ := s <;> simp only [value, Handed.cut, j, and_true] <;> split_ifs <;>
      first | rfl | exact (map_zero _).symm | contradiction
  · have j := Nat.mod_lt l (D.lay P).pos
    rw [k.val_given u, val_one, one_mul, Pi.zero_apply, add_zero]
    simp only [value, Handed.cut, j, and_true]
    split_ifs with b
    · exact k.row_eq ((Nat.div_add_mod l _).symm.trans_lt (slot_lt c.X b.1.1 j))
    · exact (map_zero _).symm
end Scene
end ExactSeeds.Prep.Proof
