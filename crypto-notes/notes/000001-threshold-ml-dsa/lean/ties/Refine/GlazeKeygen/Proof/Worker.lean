import Refine.GlazeKeygen.Proof.Worker.Sums
/-! # The sums that both programs form -/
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
open ControlFlow
open Refine.Pingo.Sto (uget)

theorem Summed.perm {t k L L' n} (h : Summed t k L n) (p : L.Perm L') : Summed t k L' n := by
  have a : k.dealtOf L' = k.dealtOf L := (p.map _).sum_eq.symm
  have b : k.weighedOf L' = k.weighedOf L := funext fun _ => (p.map _).sum_eq.symm
  have c : k.commonOf L' = k.commonOf L := funext fun _ => (p.map _).sum_eq.symm
  exact ⟨by rw [a, b]; exact h.carried, by rw [c]; exact h.common⟩
theorem Summed.mono {t k L n n'} (h : Summed t k L n) (p : n ≤ n') : Summed t k L n' :=
  ⟨⟨h.carried.1, fun e he => let ⟨a, b, c, d⟩ := h.carried.2 e he
    ⟨a, b, c.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast p) (by positivity)), d⟩⟩, h.common⟩
theorem flat_range {α β : Type} [Inhabited α] (l : List α) (n : ℕ) (hn : 0 < n) (g : α → ℕ → β) :
    (l.flatMap fun x => (range n).map (g x)) = (range (n * l.length)).map fun E => g l[E / n]! (E % n) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.flatMap_append, ih, List.length_append, List.length_singleton, mul_add, mul_one, List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun E hE => ?_
      have : E / n < l.length := Nat.div_lt_of_lt_mul (List.mem_range.1 hE)
      rw [getElem!_pos l _ this, getElem!_pos _ _ (by simp; omega), List.getElem_append_left this]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine List.map_congr_left fun E hE => ?_
      have := List.mem_range.1 hE
      simp [Nat.mul_add_div hn, Nat.div_eq_of_lt this, Nat.mul_add_mod, Nat.mod_eq_of_lt this]
theorem ints_range (a : Short) : ints a.val = (range 256).map fun c => (a.val[c]!).val := by
  have l : a.val.length = 256 := a.property
  refine List.ext_getElem (by simp [ints]) fun i h1 h2 => ?_
  have : i < a.val.length := by simpa [ints] using h1
  simp [ints, List.getElem?_eq_getElem this]
theorem polysOf_append (p : ℕ) (f g : V) : polysOf p f ++ polysOf p g = polysOf (2 * p) fun e => if e < 256 * p then f e else g (e - 256 * p) := by
  rw [two_mul, polysOf, polysOf, polysOf, List.range_add, List.map_append, List.map_map]
  refine congrArg₂ _ (List.map_congr_left fun j hj => congrArg Vector.ofFn (funext fun i => ?_))
    (List.map_congr_left fun j hj => congrArg Vector.ofFn (funext fun i => ?_)) <;> have := List.mem_range.1 hj <;> have := i.2
  · rw [if_pos (by omega)]
  · dsimp only; rw [if_neg (by omega)]; exact congrArg g (by omega)
theorem zero_at {ty} (z : IScalar ty) (hz : z.val = 0) {n e : ℕ} (he : e < 256 * n) : (at' (List.replicate n (Array.repeat 256#usize z)) e).val = 0 := by
  rw [at', getElem!_pos (List.replicate n _) _ (by rw [List.length_replicate]; omega), List.getElem_replicate, Array.repeat_val,
    getElem!_pos (List.replicate _ z) _ (by rw [List.length_replicate]; exact Nat.mod_lt _ (by norm_num)), List.getElem_replicate, hz]
theorem clone_row {T : Type} (c : core.clone.Clone T) (h : ∀ x, c.clone x = ok x) (a : Std.Array T 256#usize) : (core.clone.CloneArray 256#usize c).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec c a fun y _ => h y)
  exact e
variable [pingo.Keys]
theorem totals_new {x} {k : Held} (h : IsClass x k.c) : rests.Totals.new x ⦃ r => ∃ t, r = .Ok t ∧ Summed t k [] 0 ⦄ := by
  have hz := h.facts.sizes
  have pp := polys_le h.facts
  unfold rests.Totals.new
  step with IsClass.polys h as ⟨p, hp⟩
  step as ⟨n, hn⟩
  step with room_spec _ _ n _ (clone_row core.clone.CloneI64 (fun _ => rfl) _) as ⟨r, v, hr, hv⟩
  simp only [hr, Pingo.branch_ok, bind_tc_ok]
  step with IsClass.n h as ⟨a, ha⟩
  step with IsClass.polys h as ⟨b, hb⟩
  have : a.val * b.val ≤ 25 * 15 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨m, hm⟩
  step with room_spec _ _ m _ (clone_row core.clone.CloneI32 (fun _ => rfl) _) as ⟨r', v', hr', hv'⟩
  simp only [hr', Pingo.branch_ok, bind_tc_ok, spec_ok]
  rw [hp] at hn; rw [ha, hb] at hm
  refine ⟨_, rfl, ⟨by simp [hv, hn], fun e he => ?_⟩, by simp [hv', hm], fun e he => ?_⟩
  · simp only [hv, zero_at 0#i64 rfl (show e < 256 * n.val by omega), zero_at 0#i64 rfl (show 256 * k.c.polys + e < 256 * n.val by omega)]
    simp [Held.dealtOf, Held.weighedOf]
  · simp only [hv', zero_at 0#i32 rfl (show e < 256 * m.val by omega)]
    simp [stack, Held.commonOf]
theorem totals_add {t t' k L L' n n'} (h : Summed t k L n) (h' : Summed t' k L' n') (hn : n + n' ≤ 2 ^ 21) : t.add t' ⦃ r => Summed r k (L ++ L') (n + n') ⦄ := by
  have l1 : t.carried.val.val.length = 2 * k.c.polys := h.carried.1
  have l2 : t'.carried.val.val.length = 2 * k.c.polys := h'.carried.1
  have qv : (q : ℤ) = 8380417 := rfl
  unfold rests.Totals.add
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair]
  step with lent t.carried.val as ⟨s, back, e1, e2⟩
  step with add_long_spec s (alloc.vec.Vec.deref t'.carried.val) (by simp [Slice.length, e1, l1, l2]) as ⟨a, a1, a2⟩
  step with lent t.common.val as ⟨s', back', e3, e4⟩
  step with add_short_spec s' (alloc.vec.Vec.deref t'.common.val) (by simp [Slice.length, e3, h.common.1, h'.common.1]) as ⟨b, b1, b2⟩
  simp only [Slice.length, e1, e3, deref_val, l1, h.common.1] at a1 a2 b1 b2
  refine ⟨⟨by simp [e2, a1], fun e he => ?_⟩, by simp [e4, b1], fun e he => ?_⟩
  · obtain ⟨c1, c2, c3, c4⟩ := h.carried.2 e he
    obtain ⟨d1, d2, d3, d4⟩ := h'.carried.2 e he
    have : ((n : ℤ) + n') * q ≤ 2 ^ 21 * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    simp only [e2]
    rw [a2 e (by omega), a2 _ (by omega), Held.dealtOf_append, Held.weighedOf_append, ← c4, ← d4,
      Int.bmod_eq_of_le (n := (at' t.carried.val.val (256 * k.c.polys + e)).val + _) (by push_cast; omega) (by push_cast; nlinarith)]
    exact ⟨(bmod_mod _ 64).trans (c1.add d1), by omega, by push_cast; nlinarith, by push_cast; rfl⟩
  · simp only [e4]
    rw [b2 e he, stack, Held.commonOf_append]
    exact (bmod_mod _ 32).trans ((h.common.2 e he).add (h'.common.2 e he))
omit [pingo.Keys] in
/-- Once f is reduced, the sums over all levels are the totals. -/
theorem Summed.settled {t k n} {x} (hx : IsClass x k.c) (hi : k.i < k.c.N) (h : Summed t k k.levels n) (hn : n ≤ 2 ^ 21) (v : Vec Ints) (hl : v.length = 2 * k.c.polys)
    (hv : ∀ e < 256 * k.c.polys, at' v.val e = at' t.carried.val.val e ∧ (at' v.val (256 * k.c.polys + e)).val =
      (((at' t.carried.val.val (256 * k.c.polys + e)).val : Fq).val : ℤ)) : IsTotals { t with carried := ⟨v⟩ } k := by
  obtain ⟨s1, s2, s3, s4⟩ := sums_eq hx.listed hi
  have pp := polys_le hx.facts
  refine ⟨?_, ?_⟩
  · rw [polysOf_append, polysOf_iff]
    refine ⟨hl, fun e he => ?_⟩
    dsimp only
    split
    · rename_i c
      obtain ⟨y, hy⟩ := (h.carried.2 e c).1.dvd
      have := s3 e
      have b : -2 ^ 63 ≤ (at' t.carried.val.val e).val ∧ (at' t.carried.val.val e).val < 2 ^ 63 := by scalar_tac
      rw [s1] at hy; rw [abs_lt] at this
      show (at' v.val e).val = _
      rw [(hv e c).1]; omega
    · have := (hv (e - 256 * k.c.polys) (by omega)).2
      rw [(h.carried.2 _ (by omega)).2.2.2, s2, show 256 * k.c.polys + (e - 256 * k.c.polys) = e by omega] at this
      exact this
  · have lo : (k.others ++ [k.i]).length = k.c.N := by rw [others_eq hx.facts.sizes.2.2.1 hi]; simp; omega
    show t.common.val.val.flatMap _ = _
    rw [List.flatMap_congr fun a _ => ints_range a, flat_range _ _ (by norm_num), flat_range _ _ (by omega), h.common.1, lo,
      show 256 * k.c.polys * k.c.N = 256 * (k.c.N * k.c.polys) by ring]
    refine List.map_congr_left fun E hE => ?_
    have hE := List.mem_range.1 hE
    obtain ⟨y, hy⟩ := (h.common.2 E hE).dvd
    have b : -2 ^ 31 ≤ (at' t.common.val.val E).val ∧ (at' t.common.val.val E).val < 2 ^ 31 := by scalar_tac
    rw [stack, s4 _ (Nat.div_lt_of_lt_mul (by rw [mul_assoc, mul_comm k.c.polys]; exact hE))] at hy
    show (at' t.common.val.val E).val = _
    simp only [Int.bmod]
    split <;> push_cast at * <;> omega
section
variable (hw : Words64) {s k} (h : IsSource s k)
include hw h
theorem plan_new (parts : Usize) (hp : 1 ≤ parts.val ∧ parts.val ≤ 2 ^ 20) : rests.Plan.new s parts ⦃ p => IsPlan p k ∧ p.parts = parts ⦄ := by
  have hz := h.cls.facts.sizes
  unfold rests.Plan.new
  step with IsClass.m h.cls as ⟨m, hm⟩
  step with IsClass.m h.cls as ⟨m', hm'⟩
  have : rests.Plan.new_loop ⟨0#usize, m'⟩ s.class (alloc.vec.Vec.with_capacity (Vec U32) m) ⦃ v => v.val.map (nats ·.val) = (range k.c.m).map k.level ⦄ := by
    unfold rests.Plan.new_loop
    refine index_loop _ (fun a (v : Vec (Vec U32)) => v.val.map (nats ·.val) = (range a).map k.level) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro a it it' v ha e g
      simp only [rests.Plan.new_loop.body, e, bind_tc_ok]
      step with IsClass.n h.cls as ⟨n, hn⟩
      step as ⟨n1, e1, _⟩
      step with subsets_spec hw n1 a (by omega) (by omega) as ⟨u, hu⟩
      have l : v.val.length = a.val := by simpa using congrArg List.length g
      step as ⟨w, hw'⟩
      exact ⟨_, rfl, by rw [hw', List.range_succ, List.map_append, List.map_append, g, List.map_singleton, List.map_singleton, hu, e1, hn]; rfl⟩
    · intro it it' v e g
      simp only [rests.Plan.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hm' ▸ g⟩
  step with this as ⟨v, hv⟩
  step with IsClass.n h.cls as ⟨n, hn⟩
  step with factors_spec n s.i (by omega) (by have := h.i; omega) as ⟨f, f1, f2⟩
  rw [hn] at f1 f2; rw [h.i.1] at f2
  exact ⟨hv, ⟨f1, f2⟩, hp⟩
theorem plan_sets {p} (hp : IsPlan p k) (a w : Usize) (ha : a.val < k.c.m) (h1 : w.val < p.parts.val) : p.sets a w ⦃ r => nats r.val = k.cut p.parts.val w.val a.val ⦄ := by
  have l : p.levels.val.length = k.c.m := by simpa using congrArg List.length hp.levels
  have g : nats (p.levels.val[a.val]!).val = k.level a.val := by
    have := congrArg (·[a.val]?) hp.levels
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show a.val < p.levels.val.length by omega), List.getElem?_range ha, Option.map_some,
      Option.some.injEq] at this
    rwa [getElem!_pos _ _ (by omega)]
  have n : (p.levels.val[a.val]!).val.length = (k.level a.val).length := by rw [← g]; simp [nats]
  have b := h.cls.facts.counts.1 _ ha
  rw [← lex_length] at b
  unfold rests.Plan.sets
  step with uget p.levels a (by omega) as ⟨v, ev⟩
  have lv : v.len.val = (k.level a.val).length := by rw [← n, ← ev]; rfl
  step with part_spec hw v.len w p.parts (by rw [lv]; exact b.trans (by norm_num)) h1 hp.parts.2 as ⟨x, y, x1, y1, c1, c2⟩
  step with uget p.levels a (by omega) as ⟨v', ev'⟩
  obtain rfl : v' = v := ev'.trans ev.symm
  step as ⟨r, r1, _⟩
  rw [r1, Held.cut, ← lv, ← x1, ← y1, ← g, ← ev, List.slice, nats, nats, List.map_take, List.map_drop]
theorem plan_count {p} (hp : IsPlan p k) (w : Usize) (h1 : w.val < p.parts.val) : p.count w ⦃ r => r.val = (k.upTo p.parts.val w.val k.c.m).length ⦄ := by
  have l : p.levels.val.length = k.c.m := by simpa using congrArg List.length hp.levels
  have hz := h.cls.facts.sizes
  have big := Pingo.Words64.max hw
  unfold rests.Plan.count rests.Plan.count_loop
  refine index_loop _ (fun a (c : Usize) => c.val = (k.upTo p.parts.val w.val a).length ∧ c.val ≤ a * 2 ^ 20) _ _ _ _ (by simp) (by simp [Held.upTo]) ?_ ?_
  · intro a it it' c ha e ⟨g1, g2⟩
    have ha : a.val < k.c.m := l ▸ ha
    simp only [rests.Plan.count_loop.body, e, bind_tc_ok]
    step with plan_sets hw h hp a w ha h1 as ⟨r, hr⟩
    have lr : r.len.val = (k.cut p.parts.val w.val a.val).length := by rw [← hr]; simp [nats]
    have b := h.cls.facts.counts.1 _ ha
    rw [← lex_length] at b
    have : (k.cut p.parts.val w.val a.val).length ≤ 2 ^ 20 := ((List.take_sublist ..).trans (List.drop_sublist ..)).length_le.trans b
    step as ⟨c', hc⟩
    exact ⟨_, rfl, by rw [hc, g1, lr, Held.upTo, Held.upTo, List.range_succ, List.flatMap_append]; simp, by omega⟩
  · intro it it' c e ⟨g1, _⟩
    simp only [rests.Plan.count_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [g1]; exact congrArg _ (congrArg _ l)⟩
theorem worker_new : rests.Worker.new s ⦃ r => ∃ x, r = .Ok x ∧ IsWorker x k [] ⦄ := by
  have pp := polys_le h.cls.facts
  have b : rests.BATCH.val = 16 := by simp [rests.BATCH]
  unfold rests.Worker.new
  step with IsClass.polys h.cls as ⟨p, hp⟩
  step as ⟨n, hn⟩
  step with room_spec _ _ n _ (clone_row core.clone.CloneI32 (fun _ => rfl) _) as ⟨r, v, hr, hv⟩
  simp only [hr, Pingo.branch_ok, bind_tc_ok]
  step with scratch_spec h as ⟨r1, y, hr1, hy⟩
  simp only [hr1, Pingo.branch_ok, bind_tc_ok]
  step with totals_new h.cls as ⟨r2, t, hr2, ht⟩
  simp only [hr2, Pingo.branch_ok, bind_tc_ok, spec_ok]
  exact ⟨_, rfl, ⟨by simp [hv, hn, hp, b], hy⟩, ht.mono (by norm_num)⟩
theorem worker_make {x L} (hx : IsWorker x k L) (seeds : Slice U8) (hd : Seeded seeds.val k)
    (a : Usize) (ha : a.val < k.c.m) (batch : Slice U32) (hb : ∀ w ∈ nats batch.val, w ∈ k.level a.val) (hl : batch.length ≤ 16) :
    x.make s seeds a batch ⦃ r y => if k.Fine (nats batch.val) then r = .Ok () ∧ IsWorker y k L ∧ ∀ n < batch.length,
      ∀ e < 256 * k.c.polys, (at' y.batch.val.val (256 * k.c.polys * n + e)).val = k.val (nats batch.val)[n]! e else r = .Err .Own ⦄ := by
  have lb : x.batch.val.val.length = 16 * k.c.polys := hx.room.1
  have b1 : k.c.polys * batch.length ≤ 16 * k.c.polys := by rw [mul_comm 16]; exact Nat.mul_le_mul_left _ hl
  unfold rests.Worker.make
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step with lent x.batch.val as ⟨o, back, e1, e2⟩
  step with draw_spec hw h seeds hd a ha batch hb hl x.scratch hx.room.2 o (show _ ≤ o.val.length by rw [e1, lb]; exact b1) as ⟨g, room, o', r1, r2, r3, r4⟩
  have lo : o'.val.length = 16 * k.c.polys := r2.trans (show o.val.length = _ by rw [e1, lb])
  split
  · rename_i c
    refine (spec_ok _).2 ?_
    dsimp only [uncurry']
    rw [if_pos (r3.1 c)]
    exact ⟨rfl, ⟨⟨by simp [e2, lo], r1⟩, hx.totals⟩, by simpa only [e2] using r4 c⟩
  · rename_i c
    refine (spec_ok _).2 ?_
    dsimp only [uncurry']
    rw [if_neg fun q => c (r3.2 q)]
theorem worker_count {p} (hp : IsPlan p k) {x L} (hx : IsWorker x k L) (f : Slice U32) (hf : f.val = p.factors.val)
    (a : Usize) (ha : a.val < k.c.m) (batch : Slice U32) (hb : ∀ w ∈ nats batch.val, w ∈ k.level a.val) (hl : batch.length ≤ 16)
    (hv : ∀ n < batch.length, ∀ e < 256 * k.c.polys, (at' x.batch.val.val (256 * k.c.polys * n + e)).val = k.val (nats batch.val)[n]! e) :
    x.count s f a batch ⦃ y => IsWorker y k (L ++ nats batch.val) ∧ y.batch = x.batch ⦄ := by
  have hz := h.cls.facts.sizes
  have lb : x.batch.val.val.length = 16 * k.c.polys := hx.room.1
  have b1 : k.c.polys * batch.length ≤ 16 * k.c.polys := by rw [mul_comm 16]; exact Nat.mul_le_mul_left _ hl
  have lv := fun w hw' => (mem_lex_range (n := k.c.N - 1) (by omega)).1 (hb w hw')
  have vals : k.c.polys * batch.length ≤ (alloc.vec.Vec.deref x.batch.val).length ∧ ∀ n < batch.length, ∀ e < 256 * k.c.polys,
      (at' (alloc.vec.Vec.deref x.batch.val).val (256 * k.c.polys * n + e)).val = k.val (nats batch.val)[n]! e := by
    simp only [Slice.length, deref_val, lb]; exact ⟨b1, hv⟩
  unfold rests.Worker.count
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair]
  step as ⟨a1, ea⟩
  step with IsClass.m h.cls as ⟨m, hm⟩
  refine spec_bind (show _ ⦃ (y : rests.Worker) => y.batch = x.batch ∧ y.scratch = x.scratch ∧ y.totals.common = x.totals.common ∧
    y.totals.carried.val.length = 2 * k.c.polys ∧ ∀ e < 256 * k.c.polys, (at' y.totals.carried.val.val e).val ≡ k.dealtOf (L ++ nats batch.val) e [ZMOD 2 ^ 64] ∧
      let f := (at' y.totals.carried.val.val (256 * k.c.polys + e)).val; 0 ≤ f ∧ f ≤ (1 : ℕ) * q ∧ (f : Fq) = k.weighedOf (L ++ nats batch.val) e ⦄ from ?_) ?_
  · split
    · rename_i d
      have d : a.val = k.c.m - 1 := by rw [d] at ea; omega
      obtain ⟨n, -, hn⟩ := spec_imp_exists (IsClass.polys h.cls)
      step with lent x.totals.carried.val as ⟨z, back2, e5, e6⟩
      step with carry_spec hw h.cls.facts n hn batch hl _ vals L h hp f hf (d ▸ hb) z (e5 ▸ hx.totals.carried) as ⟨z', z1, z2⟩
      exact ⟨by simp [e6, z1], by simpa only [e6] using z2⟩
    · rename_i d
      have d : a.val + 1 ≠ k.c.m := fun q => d (UScalar.eq_of_val_eq (by omega))
      obtain ⟨q1, q2⟩ := k.early L (nats batch.val) fun w hw' => by rw [(lv w hw').2]; exact d
      exact (spec_ok _).2 ⟨rfl, rfl, rfl, by rw [q1, q2]; exact hx.totals.carried⟩
  rintro y ⟨y1, y2, y3, y4⟩
  rw [y1, y2, y3]
  step with IsClass.polys h.cls as ⟨n, hn⟩
  step with lent x.totals.common.val as ⟨u, back1, e3, e4⟩
  step with tally_spec hw h.cls.facts n hn batch hl _ vals L (fun w hw' => (lv w hw').1) u (e3 ▸ hx.totals.common) as ⟨u', hu⟩
  exact ⟨hx.room, y4, by simpa only [e4] using hu⟩
theorem worker_draw {p} (hp : IsPlan p k) {x L} (hx : IsWorker x k L) (seeds : Slice U8) (hd : Seeded seeds.val k) (f : Slice U32) (hf : f.val = p.factors.val)
    (a : Usize) (ha : a.val < k.c.m) (batch : Slice U32) (hb : ∀ w ∈ nats batch.val, w ∈ k.level a.val) (hl : batch.length ≤ 16) :
    x.draw s seeds f a batch ⦃ r y => if k.Fine (nats batch.val) then r = .Ok () ∧ IsWorker y k (L ++ nats batch.val) ∧ ∀ n < batch.length,
      ∀ e < 256 * k.c.polys, (at' y.batch.val.val (256 * k.c.polys * n + e)).val = k.val (nats batch.val)[n]! e else r = .Err .Own ⦄ := by
  unfold rests.Worker.draw
  step with worker_make hw h hx seeds hd a ha batch hb hl as ⟨r, y, hr⟩
  split at hr
  · rename_i c
    obtain ⟨rfl, r2, r3⟩ := hr
    simp only [Pingo.branch_ok, bind_tc_ok]
    step with worker_count hw h hp r2 f hf a ha batch hb hl r3 as ⟨z, z1, z2⟩
    rw [if_pos c]
    exact ⟨z1, z2 ▸ r3⟩
  · rename_i c
    subst hr
    simp only [Pingo.branch_err, Pingo.residual_err, bind_tc_ok, spec_ok]
    dsimp only [uncurry']
    rw [if_neg c]
end

end Refine.GlazeKeygen
