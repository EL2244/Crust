import Refine.GlazeKeygen.Proof.Class.Table
import Refine.GlazeKeygen.Proof.Class.Names
/-! # The class of a list -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
namespace Cl

theorem widths_le {r} (h : IsListed r) : ∀ w ∈ ints r.widths.val, 0 ≤ w ∧ w ≤ 7200 := by
  obtain ⟨a, ea, ma⟩ := h
  have t := Glaze.Wide.tabled
  rw [Glaze.Wide.Tabled, ea, spec_ok] at t
  have : ∀ c ∈ a.val.map Glaze.Wide.shown, ∀ w ∈ c.1.2, 0 ≤ w ∧ w ≤ 7200 := by rw [t]; decide +kernel
  exact this _ (List.mem_map_of_mem ma)
theorem alphas_le (k : ℕ × ℕ) : ∀ v ∈ alphas k, v ≤ 2 ^ 21 := by unfold alphas; split <;> decide
theorem derived {r} (h : IsListed r) : ∃ d, glaze.params.derive r = ok d ∧ Glaze.Sized r d := by
  obtain ⟨d, e, -, s⟩ := spec_imp_exists (Glaze.numbered.2.1.1 r h); exact ⟨d, e, s⟩
theorem listed_inj {r r'} (h : IsListed r) (h' : IsListed r') (e : r.number.val = r'.number.val) : r = r' := by
  obtain ⟨o, -, ho⟩ := spec_imp_exists (Glaze.Wide.row_spec r.number)
  exact Option.some.inj (((ho r).2 ⟨h, rfl⟩).symm.trans ((ho r').2 ⟨h', by scalar_tac⟩))
theorem rowOf_listed {r d} (h : IsListed r) (e : glaze.params.derive r = ok d) : rowOf r.number.val = some (r, d) := by
  have x : ∃ x : glaze.params.Row × glaze.params.Derived, IsListed x.1 ∧ x.1.number.val = r.number.val ∧ glaze.params.derive x.1 = ok x.2 :=
    ⟨(r, d), h, rfl, e⟩
  obtain ⟨a, b, c⟩ := x.choose_spec
  rw [rowOf, dif_pos x]
  generalize x.choose = y at a b c
  obtain ⟨y, z⟩ := y
  obtain rfl : y = r := listed_inj a h b
  rw [e, ok.injEq] at c
  rw [c]
theorem rowOf_none {n : U8} (h : ∀ r, IsListed r → r.number ≠ n) : rowOf n.val = none :=
  dif_neg fun ⟨x, a, b, _⟩ => h x.1 a (by scalar_tac)
theorem rowOf_some {n x} (h : rowOf n = some x) : IsListed x.1 ∧ x.1.number.val = n := by
  unfold rowOf at h
  split at h
  · rename_i y; cases h; exact ⟨y.choose_spec.1, y.choose_spec.2.1⟩
  · cases h
theorem mapM_head {n : ℕ} {l : List ℕ} {xs} (h : (n :: l).mapM rowOf = some xs) : ∃ x ys, xs = x :: ys ∧ rowOf n = some x ∧ l.mapM rowOf = some ys := by
  rw [List.mapM_cons] at h
  cases e : rowOf n <;> cases f : l.mapM rowOf <;> rw [e, f] at h <;> cases h
  exact ⟨_, _, rfl, rfl, rfl⟩
theorem mapM_mem : ∀ {l : List ℕ} {xs}, l.mapM rowOf = some xs → ∀ x ∈ xs, IsListed x.1 ∧ x.1.number.val ∈ l
  | [], _, h, x, m => by cases h; cases m
  | n :: l, _, h, x, m => by
    obtain ⟨y, ys, rfl, a, b⟩ := mapM_head h
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨(rowOf_some a).1, (rowOf_some a).2 ▸ List.mem_cons_self⟩
    · exact ⟨(mapM_mem b x m).1, List.mem_cons_of_mem _ (mapM_mem b x m).2⟩
theorem classOf_cons {n l sets x ys} (h : (n :: l).mapM rowOf = some (x :: ys)) : classOf (n :: l) sets =
    if Glaze.Listed.CheckList x.1 (n :: l) sets ∧ x.1.t.val < x.1.n.val then some ⟨x.1, x :: ys, sets⟩ else none := by
  unfold classOf
  rw [h]
  split <;> simp_all [guard]

variable [pingo.Keys]
theorem numerators_spec (r : glaze.params.Row) (h : IsListed r) (v parts : U64) (hv : v.val ≤ 2 ^ 21) (hp : 1 ≤ parts.val ∧ parts.val ≤ 9) (c : Class)
    (e : c.first = r) : class.numerators r v parts ⦃ a => nats a.val = [(c.variance v.val parts.val).1, (c.variance v.val parts.val).2] ⦄ := by
  let num (w : ℤ) := (2 * v.val * w.toNat ^ 2 * 2 ^ 16 + 10 ^ 9 * parts.val) / (2 * (10 ^ 9 * parts.val))
  unfold class.numerators class.numerators_loop
  refine spec_mono (fill_loop _ (fun p (y : U64) => y.val = num (ints r.widths.val)[p]!) 0#usize 2#usize _ (by simp) (by simp) ?_ ?_) fun a ha => ?_
  · intro p it it' o _ hp e _ _
    have hp : p.val < 2 := hp
    simp only [class.numerators_loop.body, e, unit_eq, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i, ei⟩
    have ew : (ints r.widths.val)[p.val]! = i.val := by rw [Pingo.ints_get _ _ (by simpa using hp), ei]
    have bw := widths_le h i.val (by rw [ei]; exact List.mem_map_of_mem (List.getElem_mem _))
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le bw.1
    have e0 : (IScalar.hcast .U128 i).val = w := by
      have := IScalar.hcast_val_eq .U128 i
      simp only [UScalarTy.numBits] at this; omega
    have e1 : (UScalar.cast .U128 parts).val = parts.val := by scalar_tac
    have e2 : (UScalar.cast .U128 v).val = v.val := by scalar_tac
    have e3 : (UScalar.cast .U128 65536#u64).val = 65536 := by scalar_tac
    have w1 : w ≤ 7200 := by omega
    have b1 : 2 * v.val * w ≤ 2 * 2 ^ 21 * 7200 := Nat.mul_le_mul (by omega) w1
    have b2 : 2 * v.val * w * w ≤ 2 * 2 ^ 21 * 7200 * 7200 := Nat.mul_le_mul b1 w1
    have top : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
    generalize IScalar.hcast .U128 i = W at e0
    generalize UScalar.cast .U128 parts = p1 at e1
    generalize UScalar.cast .U128 v = v1 at e2
    generalize UScalar.cast .U128 65536#u64 = u at e3
    subst e0
    step as ⟨den, ed⟩
    step as ⟨i3, e3'⟩
    have : i3.val * W.val ≤ U128.max := by rw [e3', e2]; omega
    step as ⟨i4, e4⟩
    have : i4.val * W.val ≤ U128.max := by rw [e4, e3', e2]; omega
    step as ⟨i5, e5⟩
    have e5 : i5.val = 2 * v.val * W.val * W.val := by rw [e5, e4, e3', e2]
    have : i5.val * u.val ≤ U128.max := by rw [e3]; omega
    step as ⟨i8, e8⟩
    rw [e3] at e8
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    have : i11.val ≤ i9.val := e11 ▸ Nat.div_le_self ..
    step as ⟨o', eo⟩
    refine ⟨_, ?_, by rw [eo]⟩
    rw [UScalar.cast_val_eq, show UScalarTy.U64.numBits = 64 from rfl, Nat.mod_eq_of_lt (show i11.val < 2 ^ 64 by omega), ew, hw, e11, e10, e9, e8, e5, ed, e1]
    simp only [num, Int.toNat_natCast]
    rw [pow_two, mul_assoc (2 * v.val)]; norm_num
  · intro it it' o e
    simp only [class.numerators_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · obtain ⟨a0, a1, ea⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
    have x0 := ha.1 0 (by simp) (by simp)
    have x1 := ha.1 1 (by simp) (by simp)
    rw [ea] at x0 x1 ⊢
    subst e
    exact congrArg₂ (fun a b => [a, b]) x0 x1
theorem rows_of_spec (l : glaze.list.List) (h : ∀ n ∈ nats l.rows.val, ∃ r, IsListed r ∧ r.number.val = n) : class.rows_of l ⦃ o =>
    ∃ v xs, o = some v ∧ (nats l.rows.val).mapM rowOf = some xs ∧ v.val = xs.map (·.1) ⦄ := by
  simp only [class.rows_of, class.rows_of_loop, glaze.list.List.impl.rows, bind_tc_ok]
  refine index_loop _ (fun k (v : Vec glaze.params.Row) => v.val.length = k ∧ ∃ xs, ((nats l.rows.val).take k).mapM rowOf = some xs ∧ v.val = xs.map (·.1))
    _ _ _ _ (by simp) ⟨rfl, [], rfl, rfl⟩ ?_ ?_
  · rintro i it it' v hi e ⟨lv, xs, q, ev⟩
    have hi : i.val < l.rows.val.length := by simpa using hi
    have : i.val < (alloc.vec.Vec.deref l.rows).val.length := by simpa using hi
    simp only [class.rows_of_loop.body, e, glaze.list.List.impl.rows, bind_tc_ok, uncurry_apply_pair]
    step as ⟨n, en⟩
    have en : n.val = (nats l.rows.val)[i.val]! := by rw [nats_at _ _ hi, en]; simp
    obtain ⟨r, hr, er⟩ := h n.val (by rw [en, getElem!_pos _ _ (by simpa using hi)]; exact List.getElem_mem _)
    obtain ⟨d, ed, -⟩ := derived hr
    step with Glaze.Wide.row_spec n as ⟨o, ho⟩
    rw [(ho r).2 ⟨hr, by scalar_tac⟩]
    simp only [branch_some, bind_tc_ok]
    step as ⟨v', ev'⟩
    refine ⟨_, rfl, by simp [ev', lv], xs ++ [(r, d)], ?_, by simp [ev', ev]⟩
    rw [take_snoc _ _ (by simpa using hi), List.mapM_append, q, ← en, ← er]
    simp [rowOf_listed hr ed]
  · rintro it it' v e ⟨-, xs, q, ev⟩
    simp only [class.rows_of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, v, xs, rfl, by rwa [List.take_of_length_le (by simp)] at q, ev⟩
theorem sized_spec (rows : Slice glaze.params.Row) (s : Usize) : class.sized rows s ⦃ b => (b = true ↔ ∃ r ∈ rows.val, r.signers.val = s.val) ⦄ := by
  unfold class.sized class.sized_loop
  refine index_loop _ (fun k (b : Bool) => (b = true ↔ ∃ r ∈ rows.val.take k, r.signers.val = s.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b hi e q
    have hi : i.val < rows.val.length := by simpa using hi
    simp only [class.sized_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨r, er⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, ← er, Bool.or_eq_true, q]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, decide_eq_true_eq, UScalar.eq_equiv]
  · intro it it' b e q
    simp only [class.sized_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at q⟩
theorem sizes_spec (v : Vec glaze.params.Row) (t n : Usize) (hn : n.val ≤ 26) (ht : t.val ≤ n.val) (h : ∀ r ∈ v.val, t.val ≤ r.signers.val) :
    class.Class.new_loop0 ⟨t, n⟩ v (alloc.vec.Vec.new Usize) ⦃ s => nats s.val = (range n.val).filter fun s => ∃ r ∈ v.val, r.signers.val = s ⦄ := by
  have big := usize_big
  unfold class.Class.new_loop0
  refine index_loop _ (fun k (s : Vec Usize) => nats s.val = (range k).filter fun s => ∃ r ∈ v.val, r.signers.val = s) _ _ _ _ ht ?_ ?_ ?_
  · refine (List.filter_eq_nil_iff.2 fun a ha => ?_).symm
    have := List.mem_range.1 ha
    simp only [decide_eq_true_eq, not_exists, not_and]
    intro r m e; have := h r m; omega
  · intro i it it' s hi e q
    have : s.val.length ≤ i.val := by rw [← nats_length, q]; exact (List.length_filter_le ..).trans (by simp)
    simp only [class.Class.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with sized_spec as ⟨b, hb⟩
    rw [deref_val] at hb
    rw [List.range_succ, List.filter_append, ← q]
    split
    · rename_i c
      step as ⟨s', es⟩
      exact ⟨_, rfl, by rw [es, List.filter_cons_of_pos (by simpa using hb.1 c)]; simp [nats]⟩
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by simpa using mt hb.2 c)]; simp⟩
  · intro it it' s e q
    simp only [class.Class.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
theorem tabled_spec (r : glaze.params.Row) (s : Slice Usize) (h : ∀ x ∈ s.val, weights (r.t.val, r.n.val, x.val) ≠ []) : class.tabled r s ⦃ b => b = true ⦄ := by
  unfold class.tabled class.tabled_loop
  refine index_loop _ (fun _ (b : Bool) => b = true) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' b hi e rfl
    have hi : i.val < s.val.length := by simpa using hi
    simp only [class.tabled_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, ex⟩
    obtain ⟨_, eo, v, rfl, -⟩ := spec_imp_exists (weights_some r.t r.n x (h x (ex ▸ List.getElem_mem hi)))
    rw [eo, bind_tc_ok]
    simp
  · intro it it' b e q
    simp only [class.tabled_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
theorem levels_spec (c : Class) (h : IsListed c.first) (g : Vec U64) (hg : nats g.val = alphas (c.T, c.N)) (v : Vec (Std.Array U64 2#usize)) (hv : v.val = [])
    (hl : g.val.length ≤ 9) : let r := c.first
    class.Class.new_loop1 ⟨0#usize, g.len⟩ r.format r.t r.n r.signers r.widths r.dev1 r.dev2 r.b r.level r.chain r.cell_bits r.per_block r.number
      r.dev0 r.bar g v ⦃ w => w.val.map (nats ·.val) = (List.range' 1 g.val.length).map fun s => [(c.level s).1, (c.level s).2] ⦄ := by
  have big := usize_big
  unfold class.Class.new_loop1
  refine index_loop _ (fun k (w : Vec (Std.Array U64 2#usize)) => w.val.map (nats ·.val) = (List.range' 1 k).map fun s => [(c.level s).1, (c.level s).2])
    _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · intro i it it' w hi e q
    have hi : i.val < g.val.length := by simpa using hi
    have : w.val.length = i.val := by simpa using congrArg List.length q
    simp only [class.Class.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, ey⟩
    have ey' : y.val = (alphas (c.T, c.N))[i.val]! := by rw [← hg, nats_at _ _ hi, ey]
    step with numerators_spec c.first h y 1#u64 (alphas_le _ _ (by rw [← hg, ey]; exact List.mem_map_of_mem (List.getElem_mem hi))) (by simp) c rfl as ⟨a, ea⟩
    step as ⟨w', ew⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range'_concat, List.map_append, ← q, ew, List.map_append, List.map_singleton, List.map_singleton, ea, ey', Class.level]
    simp
  · intro it it' w e q
    simp only [class.Class.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using q⟩
theorem _root_.Refine.GlazeKeygen.new_spec (l : glaze.list.List) (c) (h : Glaze.Listed.CheckList c (nats l.rows.val) (nats l.sets.val)) : class.Class.new l ⦃ o =>
    Option.Rel IsClass o (classOf (nats l.rows.val) (nats l.sets.val)) ⦄ := by
  obtain ⟨_, e0, v, xs, rfl, hx, hv⟩ := spec_imp_exists (rows_of_spec l fun n m => (h.2.2.1 n m).imp fun _ a => ⟨a.1, a.2.1⟩)
  have same : ∀ y ∈ xs, IsListed y.1 ∧ y.1.format = c.format ∧ y.1.widths = c.widths ∧ y.1.t = c.t ∧ y.1.n = c.n := fun y m => by
    obtain ⟨a, b⟩ := mapM_mem hx y m
    obtain ⟨r, r1, r2, r3⟩ := h.2.2.1 _ b
    exact listed_inj r1 a r2 ▸ ⟨r1, r3⟩
  obtain ⟨n, ns, en⟩ : ∃ n ns, nats l.rows.val = n :: ns := by
    obtain ⟨r, -, m, -⟩ := h.2.2.2.1
    exact List.exists_cons_of_ne_nil (List.ne_nil_of_mem m)
  obtain ⟨x, ys, rfl, -⟩ := mapM_head (en ▸ hx)
  obtain ⟨x1, x2, x3, x4, x5⟩ := same x List.mem_cons_self
  have chk : Glaze.Listed.CheckList x.1 (nats l.rows.val) (nats l.sets.val) := by
    unfold Glaze.Listed.CheckList at h ⊢; rwa [x2, x3, x4, x5]
  have cls := classOf_cons (sets := nats l.sets.val) (en ▸ hx)
  rw [← en] at cls
  obtain ⟨_, -, sz⟩ := derived x1
  have sz := sz.signers
  have big := usize_big
  have lv : 0 < v.val.length := by rw [hv]; simp
  unfold class.Class.new
  simp only [e0, branch_some, bind_tc_ok, lift]
  step as ⟨b, hb⟩
  rw [if_neg (by rw [hb]; simpa using List.ne_nil_of_length_pos lv)]
  step as ⟨r, er⟩
  obtain rfl : r = x.1 := by simp [er, hv]
  step as ⟨i, ei⟩
  step with sizes_spec v x.1.t i (by omega) (by omega) (fun r m => by
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 (hv ▸ m : r ∈ (x :: ys).map (·.1))
    obtain ⟨y1, -, -, y4, -⟩ := same y my
    obtain ⟨_, -, s⟩ := derived y1
    rw [x4, ← y4]; exact s.signers.2.1) as ⟨s, hs⟩
  by_cases lt : x.1.t.val < x.1.n.val
  swap
  · rw [cls, if_neg fun z => lt z.2, variances_none _ _ (by omega)]
    simp only [bind_tc_ok, branch_none, from_residual_eq]
    exact (spec_ok _).2 .none
  rw [if_pos ⟨chk, lt⟩] at cls
  generalize ek : (⟨x.1, x :: ys, nats l.sets.val⟩ : Class) = k at cls
  obtain ⟨k1, k2⟩ : k.first = x.1 ∧ k.rows = x :: ys := ek ▸ ⟨rfl, rfl⟩
  have f := facts cls
  have m2 : 2 ≤ k.m ∧ k.m ≤ 9 := by have := f.sizes; unfold Class.m at *; omega
  rw [← k1] at x1 ei ⊢
  have es : nats s.val = k.sizes := by rw [hs, ei, Class.sizes, k2, hv]; simp [Class.N]
  obtain ⟨_, e1, g, rfl, hg⟩ := spec_imp_exists (variances_some k.first.t k.first.n fun z => by
    have := f.tables.1; rw [show alphas (k.T, k.N) = [] from z] at this; simp at this; omega)
  have lg : g.val.length = k.m := by rw [← nats_length, hg]; exact f.tables.1
  simp only [e1, branch_some, bind_tc_ok, clone_list]
  step with levels_spec k x1 g hg (alloc.vec.Vec.with_capacity _ g.len) rfl (by omega) as ⟨w, ew⟩
  have rc : glaze.params.Row.recentred k.first = ok (decide k.Recentred) := by
    unfold glaze.params.Row.recentred
    rw [if_pos (by have := f.sizes.2.1; unfold Class.T Class.N at this; scalar_tac)]
    exact congrArg ok (decide_eq_decide.2 (by unfold Class.Recentred Class.T; scalar_tac))
  rw [rc, bind_tc_ok]
  refine spec_bind (Pₘ := fun o : Option (Std.Array U64 2#usize) => o.map (nats ·.val) = if k.Recentred then some [k.own.1, k.own.2] else none) ?_ fun o ho => ?_
  · split
    · rename_i z
      have c9 : (UScalar.cast .U64 g.len).val = k.m := by rw [usize_cast_u64]; simpa using lg
      step with numerators_spec k.first x1 class.CENTRE _ (by simp [class.CENTRE]) (by rw [c9]; omega) k rfl as ⟨a, ea⟩
      rw [if_pos (by simpa using z), Option.map_some, ea, c9, Class.own]; simp [class.CENTRE]
    · rename_i z
      exact (spec_ok _).2 (if_neg (by simpa using z)).symm
  step with tabled_spec k.first (alloc.vec.Vec.deref s) (fun y m => f.weighted (by
    rw [← es]; exact List.mem_map_of_mem (by simpa using m))) as ⟨b, hb⟩
  rw [if_pos hb, cls]
  exact (spec_ok _).2 (.some ⟨cls, ⟨k2 ▸ hv, es⟩, lg ▸ ew, ho⟩)
theorem _root_.Refine.GlazeKeygen.class_of_spec (rows : Slice U8) (sets : Slice U32) : store.class_of rows sets ⦃ o =>
    Option.Rel IsClass o (classOf (nats rows.val) (nats sets.val)) ⦄ := by
  unfold store.class_of
  cases er : rows.val with
  | nil =>
    simp only [core.slice.Slice.first, er, List.head?_nil, bind_tc_ok, branch_none, from_residual_eq]
    exact (spec_ok _).2 .none
  | cons n ns =>
    have no (h : ∀ x, rowOf n.val = some x → ¬ Glaze.Listed.CheckList x.1 (nats (n :: ns)) (nats sets.val)) : classOf (nats (n :: ns)) (nats sets.val) = none := by
      cases e : (nats (n :: ns)).mapM rowOf with
      | none => simp [classOf, e]
      | some xs =>
        obtain ⟨x, ys, rfl, a, -⟩ := mapM_head e
        exact (classOf_cons e).trans (if_neg fun z => h x a z.1)
    simp only [core.slice.Slice.first, er, List.head?_cons, bind_tc_ok, branch_some]
    step with Glaze.Wide.row_spec n as ⟨o, ho⟩
    cases o with
    | none =>
      rw [no fun x a => by rw [rowOf_none fun r h e => by simpa using (ho r).2 ⟨h, e⟩] at a; cases a]
      simp only [bind_tc_ok, branch_none, from_residual_eq]
      exact (spec_ok _).2 .none
    | some r =>
      obtain ⟨h, e⟩ := (ho r).1 rfl
      simp only [bind_tc_ok, branch_some]
      step with Glaze.Listed.lists r rows sets as ⟨o, ho⟩
      rw [er] at ho
      cases o with
      | none =>
        rw [no fun x a z => by
          obtain ⟨a1, a2⟩ := rowOf_some a
          rw [listed_inj a1 h (by rw [a2, e])] at z
          rw [if_pos z] at ho; cases ho]
        simp only [bind_tc_ok, branch_none, from_residual_eq]
        exact (spec_ok _).2 .none
      | some l =>
        simp only [bind_tc_ok, branch_some]
        split at ho
        · rename_i z
          obtain ⟨e1, e2⟩ : l.rows.val = n :: ns ∧ l.sets.val = sets.val := by simpa using ho
          rw [← e1, ← e2] at z ⊢
          exact new_spec l r z
        · cases ho
end Cl
end Refine.GlazeKeygen
