import Refine.Frazil.Proof.Profile.Calls
import Refine.SeedEngine.Proof.Name
/-! # The rows of the tables -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile Form)
open frazil.items (Order)
open Refine.SeedEngine.Proof
open Refine.SeedEngine.Large (P)
variable {p : Profile}

/-- A row is fixed by its form, T, N, f, the signers and the options. -/
theorem tabled_ext {p p' : Profile} (h : Tabled p) (h' : Tabled p') (a : p.form = p'.form) (b : p.t = p'.t) (c : p.n = p'.n) (d : p.f = p'.f)
    (g : p.signers.val = p'.signers.val) (l : p.late = p'.late) (fm : p.firm = p'.firm) (gd : p.guards = p'.guards) (lv : p.levers.val = p'.levers.val) :
    p = p' := by
  obtain ⟨x, hx, s, k⟩ := h.row
  obtain ⟨x', hx', s', k'⟩ := h'.row
  have e3 : Three p ↔ Three p' := by unfold Three; rw [a]
  rw [← b, ← c, ← d, ← fm, Option.mem_def, hx] at hx'
  obtain rfl := Option.some.inj hx'
  have kk : constants p = constants p' := by unfold constants; rw [k, k']; simp only [e3]
  have q := h.kind
  have q' := h'.kind
  simp only [← e3, ← c, ← b] at q'
  have u := h.seeds
  have u' := h'.seeds
  rw [← b, ← c, ← d, ← u] at u'
  obtain ⟨u1, u2⟩ := Prod.mk.inj u'
  rw [← q'] at q
  obtain ⟨q1, q2⟩ := Prod.mk.inj q
  rw [const_eq, const_eq] at kk
  simp only [List.cons.injEq] at kk
  have pp : p.panels = p'.panels := by
    apply Aeneas.Std.Array.ext
    apply List.map_injective_iff.2 (fun x y e => UScalar.eq_of_val_eq e : Function.Injective fun x : Usize => x.val)
    exact (panels_eq p).trans (by rw [kk.1, kk.2.1]; exact (panels_eq p').symm)
  cases p; cases p'
  simp only [Profile.mk.injEq] at *
  exact ⟨a, b, c, d, UScalar.eq_of_val_eq (by omega), pp, UScalar.eq_of_val_eq kk.2.2.1, q1, UScalar.eq_of_val_eq q2, UScalar.eq_of_val_eq kk.2.2.2.1,
    l, u1.symm, UScalar.eq_of_val_eq u2.symm, UScalar.eq_of_val_eq g, fm, gd, UScalar.eq_of_val_eq lv⟩
theorem listed_ext {p p' : Profile} (h : Tabled p) (h' : Tabled p') (a : p.form = p'.form) (b : p.t = p'.t) (c : p.n = p'.n) (d : p.f = p'.f)
    (g : p.signers.val = p'.signers.val) (l : p.late = p'.late) (x : Bare p) (x' : Bare p') : p = p' :=
  tabled_ext h h' a b c d g l (x.1.trans x'.1.symm) (x.2.1.trans x'.2.1.symm) (x.2.2.trans x'.2.2.symm)
theorem row_some {form : Form} {t n f : Usize} {r : Profile} (h : Tabled r) (z : r.signers.val = 0) (a : r.form = form) (b : r.t.val = t.val) (c : r.n.val = n.val)
    (d : r.f.val = f.val) (l : r.late = false) (x : Bare r) (p : Profile) :
    some r = some p ↔ Tabled p ∧ p.signers.val = 0 ∧ p.form = form ∧ p.t = t ∧ p.n = n ∧ p.f = f ∧ p.late = false ∧ Bare p := by
  have b := UScalar.eq_of_val_eq b
  have c := UScalar.eq_of_val_eq c
  have d := UScalar.eq_of_val_eq d
  constructor
  · rintro ⟨rfl⟩; exact ⟨h, z, a, b, c, d, l, x⟩
  · rintro ⟨h', z', a', b', c', d', l', x'⟩
    rw [listed_ext h h' (a.trans a'.symm) (b.trans b'.symm) (c.trans c'.symm) (d.trans d'.symm) (z.trans z'.symm) (l.trans l'.symm) x x']
theorem row_none {form : Form} {t n f : Usize} (h : table t.val n.val f.val = none) (p : Profile) :
    none = some p ↔ Tabled p ∧ p.signers.val = 0 ∧ p.form = form ∧ p.t = t ∧ p.n = n ∧ p.f = f ∧ p.late = false ∧ Bare p := by
  refine ⟨nofun, ?_⟩
  rintro ⟨h', -, -, rfl, rfl, rfl, -, e, -⟩
  obtain ⟨x, hx, -⟩ := h'.row
  rw [e, if_neg Bool.false_ne_true, h] at hx; cases hx
theorem at3 (a b c : Usize) (h) : (Array.make 3#usize [a, b, c] h).index_usize 0#usize = ok a ∧
    (Array.make 3#usize [a, b, c] h).index_usize 1#usize = ok b ∧ (Array.make 3#usize [a, b, c] h).index_usize 2#usize = ok c := by
  simp [Array.index_usize, Array.make]
theorem at2 (a b : U64) (h) : (Array.make 2#usize [a, b] h).index_usize (UScalar.cast_fromBool .Usize false) = ok a ∧
    (Array.make 2#usize [a, b] h).index_usize (UScalar.cast_fromBool .Usize true) = ok b := by
  simp [Array.index_usize, Array.make]
theorem table_none {t n f : ℕ} (h : ¬ (t = 3 ∧ n = 3 ∧ f = 1 ∨ t = 3 ∧ n = 4 ∧ f = 1 ∨ t = 5 ∧ n = 5 ∧ f = 2 ∨ t = 5 ∧ n = 7 ∧ f = 2 ∨ t = 7 ∧ n = 10 ∧ f = 3 ∨ t = 9 ∧ n = 9 ∧ f = 4 ∨
    t = 9 ∧ n = 13 ∧ f = 4 ∨ t = 13 ∧ n = 13 ∧ f = 6 ∨ t = 13 ∧ n = 19 ∧ f = 6 ∨ t = 17 ∧ n = 17 ∧ f = 8 ∨ t = 17 ∧ n = 25 ∧ f = 8 ∨
    t = 5 ∧ n = 6 ∧ f = 2 ∨ t = 17 ∧ n = 19 ∧ f = 8 ∨ t = 17 ∧ n = 21 ∧ f = 8 ∨ t = 17 ∧ n = 23 ∧ f = 8 ∨ t = 7 ∧ n = 9 ∧ f = 3 ∨
    t = 21 ∧ n = 25 ∧ f = 10 ∨ t = 5 ∧ n = 9 ∧ f = 3 ∨ t = 17 ∧ n = 25 ∧ f = 10)) :
    table t n f = none := by
  unfold table
  split <;> first | rfl | exact absurd (by decide) h
theorem bare_row {r : Profile} (row : ∃ x ∈ table r.t.val r.n.val r.f.val, r.slots.val = x.1 ∧
      nats r.panels.val ++ [r.digits.val, r.level.val] = if Three r then x.2.1 else x.2.2)
    (kind : (r.row, r.last.val) = if Three r then (.Three, 0) else if 17 < r.n.val then
      (.Two, if (r.t.val, r.n.val) ∈ [(17, 19), (17, 21), (21, 25)] then 151 else 101) else (.Small, 151))
    (seeds : (r.seeds, r.cheaters.val) = seedsOf r.t.val r.n.val r.f.val) (z : r.signers.val = 0) (l : r.late = false) (x : Bare r) : Tabled r :=
  ⟨by rwa [x.1, if_neg Bool.false_ne_true], kind, seeds, .inl z, by simp [l], by simp [x.1], fun c => absurd c x.guarded, fun c => absurd x.2.2 c⟩
set_option maxHeartbeats 1600000 in
theorem row_both (form : Form) (t n f : Usize) : Profile.impl.row form t n f ⦃ r => (r = none → table t.val n.val f.val = none) ∧
    ∀ p, r = some p ↔ Tabled p ∧ p.signers.val = 0 ∧ p.form = form ∧ p.t = t ∧ p.n = n ∧ p.f = f ∧ p.late = false ∧ Bare p ⦄ := by
  unfold Profile.impl.row
  rw [form_eq, bind_tc_ok]
  have no : table t.val n.val f.val = none → (ok none : Result (Option Profile)) ⦃ r => (r = none → table t.val n.val f.val = none) ∧
      ∀ p, r = some p ↔ Tabled p ∧ p.signers.val = 0 ∧ p.form = form ∧ p.t = t ∧ p.n = n ∧ p.f = f ∧ p.late = false ∧ Bare p ⦄ := fun h => (spec_ok _).2 ⟨fun _ => h, row_none h⟩
  have yes : ∀ r, Tabled r → r.signers.val = 0 → r.form = form → r.t.val = t.val → r.n.val = n.val → r.f.val = f.val → r.late = false → Bare r →
      (ok (some r) : Result (Option Profile)) ⦃ r => (r = none → table t.val n.val f.val = none) ∧
      ∀ p, r = some p ↔ Tabled p ∧ p.signers.val = 0 ∧ p.form = form ∧ p.t = t ∧ p.n = n ∧ p.f = f ∧ p.late = false ∧ Bare p ⦄ :=
    fun r h z a b c d l x => (spec_ok _).2 ⟨nofun, row_some h z a b c d l x⟩
  cases form <;> simp only [reduceCtorEq, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> split <;> (try split) <;> (try split)
  all_goals first
    | (refine no (table_none ?_); clear no yes; (try simp only [imp_false] at *); omega)
    | (simp only [bind_tc_ok, at3, at2, lift, not_true_eq_false, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true]
       split
       all_goals first
         | (exfalso; scalar_tac)
         | (simp only [bind_tc_ok]
            refine yes _ (bare_row ⟨_, rfl, rfl, ?_⟩ ?_ rfl rfl rfl ⟨rfl, rfl, rfl⟩) rfl rfl (Eq.symm ‹_›) (Eq.symm ‹_›) (Eq.symm ‹_›) rfl ⟨rfl, rfl, rfl⟩ <;> simp [Three, nats, Array.make]))
    | (simp only [bind_tc_ok, at3, at2, lift, not_true_eq_false, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true]
       refine yes _ (bare_row ⟨_, rfl, rfl, ?_⟩ ?_ rfl rfl rfl ⟨rfl, rfl, rfl⟩) rfl rfl (Eq.symm ‹_›) (Eq.symm ‹_›) (Eq.symm ‹_›) rfl ⟨rfl, rfl, rfl⟩ <;> simp [Three, nats, Array.make])
    | (exfalso; scalar_tac)
@[step] theorem row_spec (form : Form) (t n f : Usize) : Profile.impl.row form t n f ⦃ r =>
    ∀ p, r = some p ↔ Tabled p ∧ p.signers.val = 0 ∧ p.form = form ∧ p.t = t ∧ p.n = n ∧ p.f = f ∧ p.late = false ∧ Bare p ⦄ :=
  spec_mono (row_both form t n f) fun _ e => e.2

/-! ## The robust form -/
theorem firm_row {r : Profile} (m : (true, r.t.val, r.n.val, r.f.val, r.slots.val, constants r) ∈ firmRows) (a : r.form = .Three) (b : r.row = .Three)
    (c : r.last.val = 0) (l : r.late = false) (s : r.seeds = .All) (d : r.cheaters.val = r.f.val) (z : r.signers.val = 0) (e : r.firm = true)
    (g : r.guards = .None) (v : r.levers.val = 0) : Tabled r := by
  have k := (by decide : ∀ x ∈ firmRows, firmTable x.2.1 x.2.2.1 x.2.2.2.1 = some (x.2.2.2.2.1, x.2.2.2.2.2, []) ∧
    seedsOf x.2.1 x.2.2.1 x.2.2.2.1 = (.All, x.2.2.2.1)) _ m
  refine ⟨?_, by rw [if_pos (show Three r from a), b, c], by rw [k.2, s, d], .inl z, fun _ => s, fun _ => ⟨l, g, v⟩, fun x => absurd g x, fun x => absurd v x⟩
  rw [e, if_pos rfl]
  exact ⟨_, k.1, rfl, (if_pos a).symm⟩
theorem _root_.Refine.Frazil.Tabled.firm_facts (h : Tabled p) (e : p.firm = true) : Three p ∧ p.t.val = 2 * p.f.val + 1 ∧ p.n.val = 3 * p.f.val + 1 ∧
    p.seeds = .All ∧ p.signers.val = 0 ∧ 1 ≤ p.f.val ∧ p.f.val ≤ 8 := by
  obtain ⟨a, m⟩ := h.mem_firm e
  have k := (by decide : ∀ x ∈ firmRows, x.2.1 = 2 * x.2.2.2.1 + 1 ∧ x.2.2.1 = 3 * x.2.2.2.1 + 1 ∧ (seedsOf x.2.1 x.2.2.1 x.2.2.2.1).1 = .All ∧
    1 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ 8) _ m
  have s := h.seeds_eq.trans k.2.2.1
  exact ⟨a, k.1, k.2.1, s, h.signers.resolve_right fun c => by have := c.1; simp [Fixed, s] at this, k.2.2.2⟩
@[step] theorem robust_spec (f : Usize) : Profile.robust f ⦃ r => ∀ p, r = some p ↔ Tabled p ∧ p.firm = true ∧ p.f = f ⦄ := by
  have big := usize_big
  have yes : ∀ r : Profile, Tabled r → r.firm = true → r.f.val = f.val → (ok (some r) : Result (Option Profile)) ⦃ r => ∀ p, r = some p ↔ Tabled p ∧ p.firm = true ∧ p.f = f ⦄ := by
    refine fun r h e d => (spec_ok _).2 fun p => ⟨by rintro ⟨rfl⟩; exact ⟨h, e, UScalar.eq_of_val_eq d⟩, ?_⟩
    rintro ⟨h', e', rfl⟩
    have a := h.firm_facts e
    have a' := h'.firm_facts e'
    have b := h.firm e
    have b' := h'.firm e'
    rw [tabled_ext h h' (a.1.trans a'.1.symm) (UScalar.eq_of_val_eq (by omega)) (UScalar.eq_of_val_eq (by omega)) (UScalar.eq_of_val_eq d) (by omega)
      (b.1.trans b'.1.symm) (e.trans e'.symm) (b.2.1.trans b'.2.1.symm) (b.2.2.trans b'.2.2.symm)]
  have m9 := Nat.mod_lt f.val (show 0 < 9 by omega)
  unfold Profile.robust
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨t, ht⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨n, hn⟩
  step with row_both as ⟨o, no, ho⟩
  rcases o with _ | q
  · have no := no rfl
    rw [ht, h1, hi, hn, h4, h3] at no
    dsimp only
    split
    iterate 2
      rename_i e
      step as ⟨a, ha⟩
      step as ⟨t, ht⟩
      step as ⟨b, hb⟩
      step as ⟨n, hn⟩
      step as ⟨s, hs⟩
      rw [if_neg (by decide)]
      refine yes _ (firm_row ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl e.symm
      simp only [constants, nats, Array.make, Array.from_val, List.map, ht, hn, hs, ha, hb]
      decide
    refine (spec_ok _).2 fun p => ⟨nofun, ?_⟩
    rintro ⟨h, e, rfl⟩
    obtain ⟨-, -, -, -, -, a, b⟩ := h.firm_facts e
    exfalso
    generalize p.f.val = k at *
    interval_cases k <;> first | (revert no; decide) | contradiction
  · obtain ⟨h, -, a, rfl, rfl, rfl, -, x⟩ := (ho q).1 rfl
    have m := h.mem_loose x.1
    rw [decide_eq_true (show Three q from a), const_eq] at m
    have k := (by decide : ∀ x ∈ allRows ++ newRows, x.1 = true → x.2.1 = 2 * (x.2.2.2.1 % 9) + 1 → x.2.2.1 = 3 * (x.2.2.2.1 % 9) + 1 → x.2.2.2.1 ≤ 8 ∧
      (true, 2 * x.2.2.2.1 + 1, 3 * x.2.2.2.1 + 1, x.2.2.2.1, x.2.2.2.1 + 1,
        [x.2.2.2.2.2[0]!, 2 * x.2.2.2.1 + 1, if x.2.2.2.1 = 1 then 11 else 12, x.2.2.2.2.2[3]!]) ∈ firmRows) _ m rfl (by dsimp only; omega) (by dsimp only; omega)
    dsimp only at k ⊢
    step as ⟨c, hc⟩
    have hc : c.val = panelSize q 0 := by
      have := q.panels.property
      rw [hc, panelSize]; simp [nats, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < q.panels.val.length by scalar_tac)]
    step as ⟨a, ha⟩
    step as ⟨t, ht⟩
    step as ⟨b, hb⟩
    step as ⟨n, hn⟩
    step as ⟨s, hs⟩
    split <;> refine yes _ (firm_row ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl rfl <;>
      simp only [constants, nats, Array.make, Array.from_val, List.map, ht, hn, hs, ha, hb, hc]
    · rw [if_pos (by scalar_tac)] at k; exact k.2
    · rw [if_neg (by scalar_tac)] at k; exact k.2

/-! ## Tests of equality, and sets of T holders -/
theorem sizes_eq {N : Usize} (a b : Array Usize N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
theorem profile_eq (a b : Profile) : Profile.Insts.CoreCmpPartialEqProfile.eq a b = ok (decide (a = b)) := by
  by_cases e : a = b
  · subst e
    simp only [Profile.Insts.CoreCmpPartialEqProfile.eq, form_eq, row_eq, seeds_eq, sizes_eq, guards_eq, bind_tc_ok, decide_true, if_true]
  rw [decide_eq_false e]
  simp only [Profile.Insts.CoreCmpPartialEqProfile.eq, form_eq, row_eq, seeds_eq, sizes_eq, guards_eq, bind_tc_ok, decide_eq_true_eq]
  iterate 16 (refine ite_eq_right_iff.2 fun _ => ?_)
  rw [decide_eq_false fun c : a.guards = b.guards => e ?_]
  cases a; cases b
  simp only [Profile.mk.injEq] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
theorem quorum_on (h : p.n.val ≤ 25) (S : U32) : sealed.Profile.quorum p S ⦃ r => (r = true ↔ Quorum p S.val) ⦄ := by
  have b : 2 ^ p.n.val ≤ 2 ^ 25 := Nat.pow_le_pow_right two_pos h
  have := Nat.two_pow_pos p.n.val
  unfold sealed.Profile.quorum Quorum Profile.all
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ p.n.val := by rw [hi, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
  step as ⟨a, ha⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have key : y = 0#u32 ↔ S.val < 2 ^ p.n.val := by
    have bit : ∀ j, y.val.testBit j = (S.val.testBit j && decide (p.n.val ≤ j)) := fun j => by
      have ex : x.val = 2 ^ 32 - (a.val + 1) := by rw [hx]; exact BitVec.toNat_not.trans (by simp)
      rw [hy, UScalar.val_and, Nat.testBit_and, ex, Nat.testBit_two_pow_sub_succ (by scalar_tac), ha, hi, Nat.testBit_two_pow_sub_one]
      by_cases j32 : j < 32
      · by_cases jn : j < p.n.val <;> simp [j32, jn] <;> omega
      · rw [Nat.testBit_lt_two_pow (i := j) (x := S.val) (lt_of_lt_of_le (by scalar_tac) (Nat.pow_le_pow_right two_pos (by omega : 32 ≤ j)))]; simp
    rw [UScalar.eq_equiv]
    refine ⟨fun e => Nat.lt_pow_two_of_testBit _ fun j hj => ?_, fun e => Nat.eq_of_testBit_eq fun j => ?_⟩
    · have := bit j; rw [e] at this; simpa [hj] using this.symm
    · rw [bit]
      by_cases jn : p.n.val ≤ j
      · simp [Nat.testBit_lt_two_pow (e.trans_le (Nat.pow_le_pow_right two_pos jn))]
      · simp [jn]
  split
  · step with count_members_spec as ⟨k, hk⟩
    step as ⟨m, hm⟩
    have : m.val = k.val := by have := usize_big; scalar_tac
    rw [decide_eq_true_eq, UScalar.eq_equiv, this, hk]
    exact ⟨fun e => ⟨key.1 ‹_›, e⟩, fun e => e.2⟩
  · simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
    exact fun e => absurd (key.2 e) ‹_›
theorem serves_on (h : p.n.val ≤ 25) (S : U32) : Profile.serves p S ⦃ r => (r = true ↔ Serving p S.val) ⦄ := by
  unfold Profile.serves Serving
  rw [fixed_eq, bind_tc_ok]
  by_cases c : Fixed p
  · simp only [c, decide_true, if_true, true_and]
    exact quorum_on h S
  · simp [c]

end Refine.Frazil.Proof
