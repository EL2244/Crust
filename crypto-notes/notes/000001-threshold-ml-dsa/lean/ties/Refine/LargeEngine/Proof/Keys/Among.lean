import Refine.LargeEngine.Proof.Keys.Stored
/-! # Keys on a part -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem _root_.Refine.LargeEngine.PartOf.tail {T t : Terms} (P : PartOf T t) : Whole t ∨ ∀ i < 256, t.n.val ≤ i → numberAt t i = 0 := by
  by_cases c : t.n = T.n ∧ t.slots = T.slots
  · refine .inl ⟨by rw [P.same.2, P.valid.1.1, c.2], fun j hj => ?_⟩
    by_cases h : t.n.val ≤ j
    · rw [P.rest j hj h, if_pos c]
    · have up (i : ℕ) : i < t.n.val → i ≤ numberAt t i := by
        induction i with
        | zero => omega
        | succ i ih => exact fun hi => lt_of_le_of_lt (ih (by omega)) (P.valid.2.2.rising i hi)
      have down (d : ℕ) : ∀ i, i + d + 1 = t.n.val → numberAt t i ≤ i := by
        induction d with
        | zero => intro i e; have := P.inside i (by omega); rw [← c.1] at this; omega
        | succ d ih => intro i e; have := ih (i + 1) (by omega); have := P.valid.2.2.rising i (by omega); omega
      exact le_antisymm (down (t.n.val - j - 1) j (by omega)) (up j (by omega))
  · exact .inr fun i hi h => by rw [P.rest i hi h, if_neg c]
theorem number_gap {t : Terms} (h : Valid t) {i j : ℕ} (hi : i ≤ j) (hj : j < t.n.val) : numberAt t i + (j - i) ≤ numberAt t j := by
  induction hi with
  | refl => omega
  | step c ih => have := ih (by omega); have := h.rising _ hj; have : i ≤ _ := c; simp only [Nat.succ_eq_add_one] at *; omega
/-- The numbers of the members. -/
def members (t : Terms) : List ℕ := (List.range t.n.val).map (numberAt t)
theorem part_iff {T t r : Terms} (h : Valid t) (b : r.base = T.base) (n : r.n.val = t.n.val) (s : r.slots = t.slots)
    (c : if Whole T ∧ Valid T ∧ Rising T.n.val (members t) then r.f = T.f ∧
      ∀ j < 256, numberAt r j = if t.n.val = T.n.val ∧ t.slots = T.slots then j else (members t).getD j 0 else r.f.val = 0) :
    r = t ↔ PartOf T t := by
  have en : t.n = T.n ↔ t.n.val = T.n.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩
  constructor
  · rintro rfl
    split at c
    · rename_i k
      refine ⟨⟨k.1, k.2.1, h⟩, ⟨c.1, b⟩, fun i hi => k.2.2.2 _ (List.mem_map_of_mem (List.mem_range.2 hi)), fun i hi hn => ?_⟩
      rw [c.2 i hi, List.getD_eq_default _ _ (by simpa [members] using hn)]; simp only [en]
    · have := h.corrupt; omega
  · intro P
    have rising : Rising T.n.val (members t) := ⟨List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {a b} _ hb c => by
      have := number_gap h c.le (List.mem_range.1 hb); omega), fun j hj => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
        exact P.inside i (List.mem_range.1 hi)⟩
    rw [if_pos ⟨P.valid.1, P.valid.2.1, rising⟩] at c
    refine terms_ext n (by rw [c.1, P.same.1]) (by rw [s]) (b.trans P.same.2.symm) fun j hj => ?_
    rw [c.2 j hj]
    rcases Nat.lt_or_ge j t.n.val with k | k
    · split <;> rename_i e
      · have := number_gap h (Nat.zero_le j) k
        have := number_gap h (show j ≤ t.n.val - 1 by omega) (by omega)
        have := P.inside (t.n.val - 1) (by omega)
        omega
      · simp [members, k]
    · rw [P.rest j hj k, List.getD_eq_default _ _ (by simpa [members] using k)]; simp only [en]
/-- A group on the part, by the numbers of its members. -/
theorem triple_numbers {t : Terms} (h : Valid t) {a b j : ℕ} (hab : a < b) (hb : b < t.n.val) (hj : j < t.n.val) (ha : a ≠ j) (hb' : b ≠ j) :
    numberAt t a < numberAt t b ∧ numberAt t a ≠ numberAt t j ∧ numberAt t b ≠ numberAt t j ∧ (∀ x ∈ triple3 a b j, x < t.n.val) ∧
      (triple3 a b j).map (numberAt t) = triple3 (numberAt t a) (numberAt t b) (numberAt t j) := by
  have := number_gap h hab.le hb
  rcases Nat.lt_or_gt_of_ne ha with c | c
  · have := number_gap h c.le hj
    rcases Nat.lt_or_gt_of_ne hb' with c' | c'
    · have := number_gap h c'.le hj
      rw [show triple3 a b j = [a, b, j] by simp [triple3]; omega]
      refine ⟨by omega, by omega, by omega, by simp; omega, by simp [triple3]; omega⟩
    · have := number_gap h c'.le hb
      rw [show triple3 a b j = [a, j, b] by simp [triple3]; omega]
      refine ⟨by omega, by omega, by omega, by simp; omega, by simp [triple3]; omega⟩
  · have := number_gap h c.le (hab.trans hb)
    rw [show triple3 a b j = [j, a, b] by simp [triple3]; omega]
    refine ⟨by omega, by omega, by omega, by simp; omega, by simp [triple3]; omega⟩
theorem triple_filter {a b j : ℕ} (hab : a < b) (ha : a ≠ j) (hb : b ≠ j) : (triple3 a b j).filter (· ≠ j) = [a, b] := by
  rcases Nat.lt_or_gt_of_ne ha with c | c
  · rcases Nat.lt_or_gt_of_ne hb with c' | c'
    · rw [show triple3 a b j = [a, b, j] by simp [triple3]; omega]; simp [ha, hb]
    · rw [show triple3 a b j = [a, j, b] by simp [triple3]; omega]; simp [ha, hb]
  · rw [show triple3 a b j = [j, a, b] by simp [triple3]; omega]; simp [ha, hb]

variable [W : Fact Words64]
theorem members_spec (k : Keys) (t : Terms) (e : Usize) (v : alloc.vec.Vec Usize) (hv : v.val = []) (he : e.val = min t.n.val 256) :
    Keys.among_loop0 ⟨0#usize, e⟩ k t.n t.f t.slots t.base t.numbers v t.n ⦃ k' m me => k' = k ∧ nats m.val = (List.range e.val).map (numberAt t) ∧
      (me = t.n ∧ (∀ i < e.val, numberAt t i ≠ k.me.val) ∨ me.val < e.val ∧ numberAt t me.val = k.me.val) ⦄ := by
  have := umax
  unfold Keys.among_loop0
  refine index_loop _ (fun j (x : alloc.vec.Vec Usize × Usize) => nats x.1.val = (List.range j).map (numberAt t) ∧
    (x.2 = t.n ∧ (∀ i < j, numberAt t i ≠ k.me.val) ∨ x.2.val < j ∧ numberAt t x.2.val = k.me.val)) _ _ _ _ (by simp)
    ⟨by simp [hv, nats], .inl ⟨rfl, by simp⟩⟩ ?_ ?_
  · rintro j it it' ⟨m, me⟩ hj e' ⟨h1, h2⟩
    dsimp only at h1 h2
    have lm : m.val.length = j.val := by simpa using congrArg List.length h1
    simp only [Keys.among_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    step with Calls.Terms.number_spec t j as ⟨a, ha⟩
    step as ⟨y, hy⟩
    step with Calls.Terms.number_spec t j as ⟨b, hb⟩
    have ey : nats y.val = (List.range (j.val + 1)).map (numberAt t) := by
      rw [hy, nats_append, h1, List.range_succ, List.map_append, List.map_singleton, ← ha]; rfl
    split <;> rename_i c
    · exact (spec_ok _).2 ⟨_, rfl, ey, .inr ⟨by simp, by rw [← hb, c]⟩⟩
    · refine (spec_ok _).2 ⟨_, rfl, ey, h2.imp (fun h => ⟨h.1, ?_⟩) fun h => ⟨by dsimp only; omega, h.2⟩⟩
      exact Nat.forall_lt_succ_right.2 ⟨h.2, by scalar_tac⟩
  · rintro it it' ⟨m, me⟩ e' h
    simp only [Keys.among_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
theorem member_at {m : alloc.vec.Vec Usize} {t : Terms} (hm : nats m.val = members t) {i : ℕ} (h : i < m.val.length) : m.val[i].val = numberAt t i := by
  have := congrArg (·[i]?) hm
  have l : m.val.length = t.n.val := by simpa [members] using congrArg List.length hm
  simpa [nats, members, h, l ▸ h] using this
theorem pairs_spec (k : Keys) (t : Terms) (m : alloc.vec.Vec Usize) (v : alloc.vec.Vec (Array U8 32#usize)) (hk : Fit k) (P : PartOf k.terms t)
    (hm : nats m.val = members t) (hv : v.val.length = t.n.val) : Keys.among_loop1 ⟨0#usize, t.n⟩ k.pairs m v ⦃ r =>
      keyList r = (List.range t.n.val).map fun i => pairAt k (numberAt t i) ⦄ := by
  have lm : m.val.length = t.n.val := by simpa [members] using congrArg List.length hm
  unfold Keys.among_loop1
  refine index_loop _ (fun i (y : alloc.vec.Vec (Array U8 32#usize)) => keyList y =
    (List.range t.n.val).map fun l => if l < i then pairAt k (numberAt t l) else (keyList v).getD l []) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact List.ext_getElem (by simp [keyList, hv]) fun i a b => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a]
  · intro l it it' y hl e hy
    have ly : y.val.length = t.n.val := by simpa [keyList] using congrArg List.length hy
    simp only [Keys.among_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    have ea : a.val = numberAt t l.val := by rw [ha, member_at hm]
    have := P.inside _ hl
    have := hk.pairs
    step as ⟨p, hp⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, keyList_set hy]
    refine List.map_congr_left fun j _ => ?_
    by_cases c : j = l.val
    · subst c; rw [Function.update_self, if_pos (by omega), hp, pair_at, ea]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' y e hy
    simp only [Keys.among_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy.trans (List.map_congr_left fun i hi => if_pos (List.mem_range.1 hi))⟩
theorem ranks_spec (t : Terms) (j i : Usize) (m : alloc.vec.Vec Usize) (g : alloc.vec.Vec (Array U8 3#usize)) (hm : nats m.val = members t)
    (hi : i.val < g.val.length) (inside : ∀ x ∈ nats g.val[i.val].val, x < t.n.val) {a b : ℕ}
    (e : ((nats g.val[i.val].val).map (numberAt t)).filter (· ≠ j.val) = [a, b]) :
    Keys.among_loop2_loop0 ⟨0#usize, 3#usize⟩ j m g i (Array.repeat 2#usize 0#usize) 0#usize ⦃ r => nats r.val = [rank j.val a, rank j.val b] ⦄ := by
  have := umax
  have lm : m.val.length = t.n.val := by simpa [members] using congrArg List.length hm
  obtain ⟨l, hl⟩ : ∃ l, l = (nats g.val[i.val].val).map (numberAt t) := ⟨_, rfl⟩
  have ll : l.length = 3 := by simp [hl]
  rw [← hl] at e
  unfold Keys.among_loop2_loop0
  refine index_loop _ (fun k (x : Array Usize 2#usize × Usize) => x.2.val = ((l.take k).filter (· ≠ j.val)).length ∧
    (nats x.1.val).take x.2.val = ((l.take k).filter (· ≠ j.val)).map (rank j.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨o, p⟩ hk e' ⟨h1, h2⟩
    dsimp only at h1 h2
    have hk : k.val < 3 := by simpa using hk
    have room : ((l.take (k.val + 1)).filter (· ≠ j.val)).length ≤ 2 := by
      have := ((List.take_sublist (k.val + 1) l).filter (· ≠ j.val)).length_le
      rwa [e] at this
    simp only [Keys.among_loop2_loop0.body, e', bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨x, hx⟩
    subst hx
    step as ⟨y, hy⟩
    have := inside y.val (by rw [hy]; exact List.mem_map_of_mem (List.getElem_mem _))
    step as ⟨z, hz⟩
    have ez : z.val = l[k.val] := by rw [hz, member_at hm]; simp [hl, nats, hy]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), ← ez, List.filter_append] at room ⊢
    split <;> rename_i c
    · have c : z.val ≠ j.val := by scalar_tac
      have one : (UScalar.cast_fromBool .Usize (decide (z > j))).val = if j.val < z.val then 1 else 0 := by
        split <;> rename_i c <;> simp [c]
      simp only [Option.toList_some, List.filter_cons, c, ne_eq, not_false_eq_true, decide_true, if_true, List.filter_nil, List.length_append,
        List.length_singleton, List.map_append, List.map_singleton] at room ⊢
      simp only [ne_eq] at h1 h2
      step with Usize.sub_spec (x := z) (y := UScalar.cast_fromBool .Usize (decide (z > j))) (by rw [one]; split <;> omega) as ⟨u, hu⟩
      have hu : u.val = rank j.val z.val := by rw [hu, one, rank]; split <;> rfl
      step as ⟨o', ho⟩
      step as ⟨p', hp⟩
      refine ⟨_, rfl, by dsimp only; omega, ?_⟩
      have lo : p.val < (nats o.val).length := by simp; omega
      dsimp only
      rw [← h2, ← hu, hp, ho, Array.set_val_eq, nats, List.map_set, ← nats, List.take_add_one, List.take_set_of_le le_rfl,
        List.getElem?_set_self lo]; rfl
    · have c : z.val = j.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simpa [c] using h1, by simpa [c] using h2⟩
  · rintro it it' ⟨o, p⟩ e' ⟨h1, h2⟩
    simp only [Keys.among_loop2_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    dsimp only at h1 h2
    rw [show l.take (3#usize).val = l from List.take_of_length_le (by simp [ll]), e] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [h1])] at h2⟩
theorem held_spec (k : Keys) (t : Terms) (me : ℕ) (m : alloc.vec.Vec Usize) (g : alloc.vec.Vec (Array U8 3#usize))
    (v : alloc.vec.Vec (Array U8 32#usize)) (hk : Fit k) (P : PartOf k.terms t) (hm : nats m.val = members t) (lt : me < t.n.val)
    (own : numberAt t me = k.me.val) (hg : g.val.map (fun x => nats x.val) = if k.groups.val = [] then [] else groupsOf t.n.val me)
    (hv : v.val.length = g.val.length) : Keys.among_loop2 ⟨0#usize, g.len⟩ k.me k.groups m g v ⦃ r =>
      keyList r = (g.val.map fun x => nats x.val).map fun G => groupAt k (G.map (numberAt t)) ⦄ := by
  have := umax; have := groups_small hk
  let f (l : ℕ) := groupAt k (((g.val.map fun x => nats x.val).getD l []).map (numberAt t))
  unfold Keys.among_loop2
  refine index_loop _ (fun i (y : alloc.vec.Vec (Array U8 32#usize)) => keyList y =
    (List.range g.val.length).map fun l => if l < i then f l else (keyList v).getD l []) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact List.ext_getElem (by simp [keyList, hv]) fun i a b => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a]
  · intro l it it' y hl e hy
    have hl : l.val < g.val.length := by simpa using hl
    have ly : y.val.length = g.val.length := by simpa [keyList] using congrArg List.length hy
    have mem : nats g.val[l.val].val ∈ g.val.map fun x => nats x.val := List.mem_map_of_mem (List.getElem_mem hl)
    rw [hg] at mem
    split at mem
    · cases mem
    rename_i some
    obtain ⟨a, b, hab, hb, ha, hb', eg⟩ := mem_groups.1 mem
    obtain ⟨n1, n2, n3, n4, n5⟩ := triple_numbers P.valid.2.2 hab hb lt ha hb'
    rw [own] at n2 n3 n5
    have place := groups_place n1 (P.inside b hb) n2 n3
    have lt' : (groupsOf k.terms.n.val k.me.val).idxOf (triple3 (numberAt t a) (numberAt t b) k.me.val) < k.groups.val.length := by
      rw [hk.groups.resolve_left some]
      exact List.idxOf_lt_length_iff.2 (mem_groups.2 ⟨_, _, n1, P.inside b hb, n2, n3, rfl⟩)
    have pos : 1 ≤ rank k.me.val (numberAt t b) := by unfold rank; split <;> omega
    simp only [Keys.among_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    step with ranks_spec t k.me l m g hm hl (eg ▸ n4) (by rw [eg, n5]; exact triple_filter n1 n2 n3) as ⟨o, ho⟩
    obtain ⟨x0, x1, eo⟩ := List.length_eq_two.1 o.property
    simp only [eo, nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ho
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have h2 : i2.val = rank k.me.val (numberAt t b) := by simp [h2, eo, ho]
    have h3 : i3.val = rank k.me.val (numberAt t b) := by simp [h3, eo, ho]
    step as ⟨i4, h4⟩
    step with Usize.mul_spec (x := i2) (y := i4) (by rw [h4, h3, h2]; scalar_tac) as ⟨i5, h5⟩
    rw [h4, h3, h2] at h5
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    have h7 : i7.val = rank k.me.val (numberAt t a) := by simp [h7, eo, ho]
    step as ⟨i8, h8⟩
    have h8 : i8.val = (groupsOf k.terms.n.val k.me.val).idxOf (triple3 (numberAt t a) (numberAt t b) k.me.val) := by omega
    step as ⟨p, hp⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, keyList_set hy]
    refine List.map_congr_left fun j _ => ?_
    by_cases c : j = l.val
    · subst c
      rw [Function.update_self, if_pos (by omega), hp]
      simp [f, hl, eg, n5, groupAt, keyList, ← h8, h8 ▸ lt']
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' y e hy
    simp only [Keys.among_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hy.trans (List.ext_getElem (by simp) fun i a b => ?_)⟩
    have : i < g.val.length := by simpa using a
    simp [f, this]
theorem among_spec (k : Keys) (t : Terms) (hk : Fit k) (h : t.base.val < 2 ^ 63) : Keys.among k t ⦃ r => match r with
    | some k' => PartOf k.terms t ∧ Among k t k'
    | none => ¬ (PartOf k.terms t ∧ ∃ i < t.n.val, numberAt t i = k.me.val) ⦄ := by
  unfold Keys.among
  step as ⟨e, he⟩
  have he : e.val = min t.n.val 256 := by rw [he]; simp
  step with members_spec k t e (.with_capacity _ t.n) rfl he as ⟨k', m, me, ek, hm, hme⟩
  subst ek
  step as ⟨b, hb⟩
  split <;> rename_i c
  swap
  · exact (spec_ok _).2 fun P => c (hb.2 P.1.valid.2.2)
  have valid := hb.1 c
  have := valid.small
  rw [show e.val = t.n.val by omega] at hm hme
  split <;> rename_i c
  · exact (spec_ok _).2 fun ⟨_, i, hi, e⟩ => hme.elim (fun x => x.2 i hi e) fun x => by scalar_tac
  obtain ⟨lt, own⟩ := hme.resolve_left fun x => c x.1
  have lm : m.val.length = t.n.val := by simpa using congrArg List.length hm
  step as ⟨r, r1, r2, r3, r4⟩
  rw [deref_val, lm] at r2
  rw [deref_val, lm, hm] at r4
  have iff := part_iff valid r1 r2 r3 r4
  step as ⟨b1, hb1⟩
  split <;> rename_i c
  · exact (spec_ok _).2 fun P => hb1.1 c (iff.2 P.1)
  have P := iff.1 (not_not.1 (mt hb1.2 c))
  step with has_groups_spec as ⟨b2, hb2⟩
  have G : (if b2 = true then groups.of t.n me else ok (alloc.vec.Vec.new (Array U8 3#usize))) ⦃ g =>
      g.val.map (fun x => nats x.val) = if k'.groups.val = [] then [] else groupsOf t.n.val me.val ⦄ := by
    split <;> rename_i c
    · exact spec_mono (of_spec t.n me (by omega) (by omega) lt) fun g hg => by rw [if_neg (hb2.1 c), hg.1]
    · rw [if_pos (not_not.1 (mt hb2.2 c))]; simp
  step with G as ⟨g, hg⟩
  step with zero_arrays as ⟨p, _, lp⟩
  step with zero_arrays as ⟨q, _, lq⟩
  step with pairs_spec k' t m p hk P hm lp as ⟨p', hp⟩
  step with held_spec k' t me.val m g q hk P hm lt own hg (by simpa using lq) as ⟨q', hq⟩
  rw [hg] at hq
  have l := congrArg List.length hq
  refine ⟨P, ⟨valid, lt, by simpa [keyList] using congrArg List.length hp, ?_, P.tail⟩, ⟨rfl, own, rfl, rfl⟩, hp, ?_⟩
  · split at l
    · exact .inl (by simpa [keyList] using l)
    · exact .inr (by simpa [keyList] using l)
  · rw [hq]; split <;> rfl

end Refine.LargeEngine.Proof.Pairs
