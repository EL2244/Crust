import Refine.LargeEngine.Proof.CheckFields.Placed
import Refine.LargeEngine.Proof.Calls.Points
import Refine.LargeEngine.Proof.Laws.Turns
import Refine.SeedEngine.Proof.Fq
/-! # The check ring of residues -/
noncomputable section
namespace Refine.LargeEngine.Proof.Fields
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open seed_engine (fq.F)
open OnRings base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32

theorem notHuge : Ring.Q ≠ .Huge := by simp
theorem lane_Q (l : List U32) (i : ℕ) : LargeEngine.lane .Q l i = (l[i]!).val := Turns.nats_getD l i
theorem see_Q (l : List U32) (i : ℕ) : see .Q l i = (l[i]!).val := congrArg Nat.cast (lane_Q l i)
theorem reduced_Q {l : List U32} : Reduced .Q l ↔ Red l :=
  ⟨fun h => Residue.red_of fun i _ => lane_Q l i ▸ h i, fun h i => lane_Q l i ▸ Residue.red_get h i⟩
/-- The words a are the element y. -/
abbrev OneQ (a : fq.F) (y : Chk .Q) : Prop := IsChk .Q 11 a.val y
theorem oneQ {a : fq.F} {y : Chk .Q} : OneQ a y ↔ IsF a y := by
  refine and_congr reduced_Q (Eq.congr_left ?_)
  rw [Residue.elF_eq, along]
  simp only [lane_Q]
  rfl
theorem zero_Q : OneQ seed_engine.fq.F.ZERO 0 := oneQ.2 isF_zero
theorem default_Q : seed_engine.fq.F.Insts.CoreDefaultDefault.default = ok seed_engine.fq.F.ZERO := by
  simp only [seed_engine.fq.F.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, bind_tc_ok, seed_engine.fq.F.ZERO]
  rfl
theorem plus_Q (a b : fq.F) (x y : Chk .Q) (ha : OneQ a x) (hb : OneQ b y) : seed_engine.fq.F.plus a b ⦃ r => OneQ r (x + y) ⦄ := by
  obtain ⟨ra, rfl⟩ := oneQ.1 ha
  obtain ⟨rb, rfl⟩ := oneQ.1 hb
  exact spec_mono (plusF_spec a b ra rb) fun _ => oneQ.2
theorem times_Q (a b : fq.F) (x y : Chk .Q) (ha : OneQ a x) (hb : OneQ b y) : seed_engine.fq.F.times a b ⦃ r => OneQ r (x * y) ⦄ := by
  obtain ⟨ra, rfl⟩ := oneQ.1 ha
  obtain ⟨rb, rfl⟩ := oneQ.1 hb
  exact spec_mono (timesF_spec a b ra rb) fun _ => oneQ.2
theorem embed_Q (c : U32) (hc : c.val < q) : seed_engine.fq.F.embed c ⦃ r => OneQ r c.val ⦄ :=
  spec_mono (embedF_spec c hc) fun _ h => oneQ.2 (by rwa [Residue.inF_res] at h)
theorem narrow {s : U64} (h : s.val < q) : (UScalar.cast .U32 s).val = s.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (h.trans (by decide))
theorem scale_Q (a : fq.F) (x : Chk .Q) (s : U64) (v : ℤ) (ha : OneQ a x) (hs : IsValue .Q s v) :
    seed_engine.fq.F.scale a (UScalar.cast .U32 s) ⦃ r => OneQ r (x * v) ⦄ := by
  obtain ⟨ra, rfl⟩ := oneQ.1 ha
  refine spec_mono (scaleF_spec a _ ra ((narrow (hs.1 rfl)).trans_lt (hs.1 rfl))) fun _ h => oneQ.2 ?_
  rw [Residue.inF_res, narrow (hs.1 rfl)] at h
  rw [← value_chk notHuge hs]
  exact h
theorem add_times_Q (s a b : fq.F) (e x y : Chk .Q) (hs : OneQ s e) (ha : OneQ a x) (hb : OneQ b y) :
    add_lanewise s a b () ⦃ r _ => OneQ r (e + x * y) ∧ True ⦄ := by
  unfold add_lanewise
  step with times_Q a b x y ha hb as ⟨f, hf⟩
  step with plus_Q s f _ _ hs hf as ⟨r, hr⟩
  exact hr
theorem add_value_Q (a b : fq.F) (x y : Chk .Q) (s : U64) (v : ℤ) (ha : OneQ a x) (hb : OneQ b y) (hs : IsValue .Q s v) :
    add_value a b s ⦃ r => OneQ r (x + y * v) ⦄ := by
  simp only [add_value, lift, bind_tc_ok]
  exact spec_bind (scale_Q b y s v hb hs) fun f hf => plus_Q a f _ _ ha hf
theorem add_outer_Q (a b : fq.F) (p : Element) (x y : Chk .Q) (v : ℤ) (ha : OneQ a x) (hb : OneQ b y) (hp : IsValue .Q p.val[0]! v) :
    add_outer a b p ⦃ r => OneQ r (x + y * v) ⦄ := by
  unfold add_outer
  refine spec_bind (Turns.array_at p 0#usize (by simp)) fun s hs => ?_
  exact add_value_Q a b x y s v ha hb (hs ▸ hp)
/-- The first word of an integer. -/
theorem first_Q {a : fq.F} {v : ℤ} (ha : OneQ a v) : (((a.val[0]!).val : ℕ) : ZMod (size .Q)) = v := by
  rw [← see_Q, see_of_isChk notHuge ha (by decide), coef_int notHuge, if_pos rfl]
theorem invert_Q (a : fq.F) (v : ℤ) (ha : OneQ a v) : invert a ⦃ r => OneQ r (Ring.inverse (v : Chk .Q)) ⦄ := by
  unfold invert
  refine spec_bind (Turns.array_at a 0#usize (by simp)) fun i hi => ?_
  have hi : i = a.val[0]! := hi
  refine spec_bind (inverseQ_spec i (hi ▸ Residue.red_get (reduced_Q.1 ha.1) 0)) fun j hj => spec_mono (embedF_spec j hj.1) fun r hr => ?_
  rw [hj.2, Ring.inverse_eq_inv, Residue.inF_inv, Residue.inF_res] at hr
  rw [← chk_cast_nat notHuge (first_Q ha), ← hi]
  exact oneQ.2 hr
theorem draw_Q (st : mldsa.keccak.Stream) (s : Source) (y : Chk .Q) (s' : Source) (hs : From st s) (e : drawChk .Q s = some (y, s')) :
    draw_one st ⦃ r st' => OneQ r y ∧ From st' s' ⦄ := by
  simp only [drawChk, drawPlane, Option.map_map, Option.map_eq_some_iff, Function.comp, Prod.mk.injEq] at e
  obtain ⟨⟨l, j⟩, e, rfl, rfl⟩ := e
  refine spec_mono (drawF_spec st hs e) ?_
  rintro ⟨r, st'⟩ ⟨rfl, h⟩
  exact ⟨isChk_of notHuge (reduced_Q.2 fun x hx => (manyBelowQ_facts e).2.1 _ (List.mem_map_of_mem hx)) fun i _ => (Int.cast_natCast _).symm, h⟩
theorem node_Q (m : Usize) (h : m.val < 16) : node m ⦃ r => OneQ r (knot .Q m.val) ⦄ := by
  have e : (UScalar.cast .U32 m).val = m.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (h.trans (by decide))
  simp only [node, lift, bind_tc_ok]
  exact spec_mono (embed_Q _ (e.trans_lt (h.trans (by decide)))) fun r hr => by rwa [e] at hr
theorem meets_F (x : F) : (∃ m < 16, ¬ IsUnit (x - (m : ℕ))) ↔ ∃ m < 16, x = (m : ℕ) := by
  let _ := isField_F.toField
  simp only [isUnit_iff_ne_zero, not_not, sub_eq_zero]
theorem meets_Q (x : Chk .Q) : MeetsNode .Q x ↔ ∃ m < 16, x = (m : ℕ) := meets_F x
theorem is_node_Q (a : fq.F) (x : Chk .Q) (ha : OneQ a x) : is_node a ⦃ r => (r = true ↔ MeetsNode .Q x) ⦄ := by
  have red := reduced_Q.1 ha.1
  have key (m : ℕ) (hm : m < 16) (e : x = m) : (a.val[0]!).val = m :=
    Rings.cast_q_inj (Residue.red_get red 0) (hm.trans (by decide)) ((first_Q (v := m) (by rwa [Int.cast_natCast, ← e])).trans (Int.cast_natCast _))
  unfold is_node
  refine spec_bind (Turns.array_at a 0#usize (by simp)) fun u eu => ?_
  have eu : u = a.val[0]! := eu
  rw [meets_Q]
  split <;> rename_i c
  · have c : u.val < 16 := c
    refine spec_bind (Turns.array_at a 0#usize (by simp)) fun v ev => ?_
    obtain rfl : v = u := ev.trans eu.symm
    refine spec_bind (embed_Q v (c.trans (by decide))) fun f hf => spec_mono (Residue.eqF_spec a f) fun r hr => hr.trans ?_
    refine ⟨fun e => ⟨v.val, c, isChk_unique ha (e ▸ hf)⟩, fun ⟨m, hm, e⟩ => Rings.elF_inj red (reduced_Q.1 hf.1) ?_⟩
    rw [(oneQ.1 ha).2, (oneQ.1 hf).2, eu, key m hm e]
    exact e
  · refine (spec_ok _).2 ⟨fun h => absurd h (by simp), fun ⟨m, hm, e⟩ => absurd ?_ c⟩
    show u.val < 16
    rwa [eu, key m hm e]
theorem shift_Q (a : fq.F) (x : Chk .Q) (t : Usize) (ha : OneQ a x) (h : t.val < 11) : shift a t ⦃ r => OneQ r (x * ex .Q ^ t.val) ⦄ := by
  unfold shift
  refine spec_bind (Turns.array_put _ t 1#u32 h) fun b hb => times_Q a b _ _ ha ?_
  have get (i : ℕ) : (b.val[i]!).val = if i = t.val then 1 else 0 := by
    rw [hb, Turns.get_set _ _ _ (by simpa using h), Residue.zero_val]
    split
    · rfl
    · exact Residue.replicate_zero rfl _ _
  have := isChk_of notHuge (l := b.val) (f := fun i => if i = t.val then 1 else 0)
    (fun i => by rw [lane_Q, get]; split <;> decide) fun i _ => by rw [see_Q, get]; split <;> simp
  rwa [ofCoefs_single (ρ := .Q) 1 h, Int.cast_one, one_mul] at this
theorem take_Q (s : fq.F) (e : Chk .Q) (hs : OneQ s e) : take s ⦃ r s' => OneQ r e ∧ OneQ s' 0 ⦄ := by
  simp only [take, core.mem.take, default_Q, bind_tc_ok, spec_ok]
  exact ⟨hs, zero_Q⟩
theorem whole_Q {a : fq.F} {g : Grid} (h : Shows .Q g.count a.val (g.val 0)) : OneQ a (tensor .Q g 0) :=
  isChk_of_shows notHuge h (by simp [degreeOf, per])
theorem product_Q (a b o : fq.F) (g h : Grid) (ha : Shows .Q g.count a.val (g.val 0)) (hb : Shows .Q g.count b.val (h.val 0)) :
    product a b o ⦃ r => Shows .Q g.count r.val ((g.mul .Q h).val 0) ⦄ := by
  unfold product product_loop
  refine spec_bind (Residue.fill_with _ (fun x => (a, b, x)) id (fun i v => IsQ v (res a.val[i]! * res b.val[i]!)) 0 _ _
    (by simp [Residue.degree_val]) ?_ ?_) ?_
  · intro i it it' x hi e
    rw [Residue.degree_val] at hi
    simp only [product_loop.body, e, bind_tc_ok]
    refine spec_bind (Turns.array_at a i hi) fun u eu => spec_bind (Turns.array_at b i hi) fun v ev => ?_
    subst eu ev
    refine spec_bind (mulQ_spec _ _ (Residue.isQ_self (Residue.red_get (reduced_Q.1 ha.1) _))
      (Residue.isQ_self (Residue.red_get (reduced_Q.1 hb.1) _))) fun w hw => ?_
    step as ⟨y, ey⟩
    exact ⟨i, w, by simp, hw, by rw [ey]⟩
  · intro it it' x e
    simp [product_loop.body, e]
  · rintro x ⟨_, rfl, h', -⟩
    simp only [Residue.degree_val, zero_add] at h'
    refine (spec_ok _).2 ⟨reduced_Q.2 (Residue.red_of fun i hi => (h' i (by simpa using hi)).1), fun t ht => ?_⟩
    have ht : t < 11 := by simpa [per] using ht
    have e : see .Q x.val t = see .Q a.val t * see .Q b.val t := by simp only [see_Q]; exact (h' t ht).2
    rw [e, ha.2 t (by simpa [per] using ht), hb.2 t (by simpa [per] using ht)]
    split
    · simp only [Grid.mul, Grid.ofPoints, point_zero, elem_Q]
      rw [← Int.cast_mul (α := Pt .Q), coord_int, if_pos rfl, Int.cast_mul]
    · exact zero_mul _

theorem read_Q (p : Slice U32) (a : Usize) (h : a.val + 11 ≤ p.val.length) (hp : Reduced .Q p.val) :
    base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.read p a ⦃ r => OneQ r (ofCoefs .Q fun i => (LargeEngine.lane .Q p.val (a.val + i) : ℕ)) ⦄ := by
  have d := Residue.degree_val
  unfold base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32.read
  step as ⟨s, back, hs, hback⟩
  step as ⟨i, hi⟩
  step as ⟨s1, hs1, hl⟩
  have l : s1.val.length = 11 := by scalar_tac
  have l' : s.length = s1.length := by simp [Slice.length, hs, l]
  step as ⟨s2, hs2⟩
  rw [hs2]
  have get (k : ℕ) (hk : k < 11) : (back s1).val[k]! = p.val[a.val + k]! := by
    rw [hback, Array.from_slice_val _ _ l, hs1, List.slice, Turns.chunk_get _ _ _ _ (by omega)]
  refine isChk_of notHuge (f := fun i => (LargeEngine.lane .Q p.val (a.val + i) : ℕ)) (reduced_Q.2 (Residue.red_of fun k hk => ?_))
    fun k hk => by rw [see_Q, get k hk, lane_Q, Int.cast_natCast]
  rw [get k (by simpa using hk)]
  exact Residue.red_get (reduced_Q.1 hp) _
variable [Fact Words64]
theorem write_Q (p : Slice U32) (a : Usize) (b : fq.F) (y : Chk .Q) (h : a.val + 11 ≤ per .Q * p.val.length) (ha : a.val < 2 ^ 62)
    (hp : Reduced .Q p.val) (hb : OneQ b y) : write p a b ⦃ r => Became .Q p.val r.val fun i =>
      see .Q p.val i + if a.val ≤ i ∧ i < a.val + 11 then (coef .Q y (i - a.val) : ZMod (size .Q)) else 0 ⦄ := by
  have d := Residue.degree_val
  simp only [write, lift, bind_tc_ok]
  refine spec_mono (Calls.Base.add_lanes_spec base.Q.Insts.Large_engineBaseBaseU32 p b.to_slice a 0#usize seed_engine.fq.DEGREE (d ▸ h)
    (by simp [d, per]) (by omega) (by simp [d]) hp (by simpa using hb.1)) fun r hr => ⟨hr.1, hr.2.1, fun i hi => (hr.2.2 i hi).trans ?_⟩
  simp only [d]
  split
  · rw [← see_of_isChk notHuge hb (show i - a.val < 11 by omega)]; simp
  · rfl
theorem point_Q (a : fq.F) (g : Grid) (t : Usize) (hc : g.count ≤ 11) (ha : Shows .Q g.count a.val (g.val 0)) (h : t.val < g.count) :
    point a t ⦃ r => AreValues .Q r (g.val · t.val) ⦄ := by
  unfold point
  refine spec_bind (Turns.array_at a t (h.trans_le hc)) fun i hi => ?_
  simp only [lift, bind_tc_ok]
  have e : (UScalar.cast .U64 i).val = i.val := by simp
  refine spec_mono (Calls.points.constant_spec _ _ (scalar_Q (e.trans_lt (hi ▸ Residue.red_get (reduced_Q.1 ha.1) _)))) fun r hr =>
    values_congr (values_of_elem notHuge hr) fun c hc' => ?_
  obtain rfl : c = 0 := Nat.lt_one_iff.1 hc'
  rw [coord_int, if_pos rfl, e, hi, Int.cast_natCast, ← see_Q, shows_at ha h (by simpa [per] using hc)]
omit [Fact Words64] in
theorem group_Q (x : Planes base.Q U32) (g : Grid) (a count first step width : Usize) (hx : Holds .Q x g) (hp : g.planes = 1)
    (ha : a.val + count.val ≤ g.count) (hs : 1 ≤ step.val) (hw : width.val ≤ 11) (hf : first.val + step.val * count.val < width.val + step.val) :
    group x a count first step width ⦃ r => Shows .Q width.val r.val (placed (fun i => g.val 0 (a.val + i)) first.val step.val count.val) ⦄ := by
  have pl := one_plane hx hp
  have len : g.count ≤ x.data.val.length := by simpa [per] using OnRings.room pl
  unfold group group_loop
  let J (k : ℕ) (r : Array U32 11#usize) := Red r.val ∧ ∀ t < 11, see .Q r.val t = placed (fun i => g.val 0 (a.val + i)) first.val step.val k t
  refine spec_bind (index_loop _ J (J count.val) _ _ _ (by simp) ⟨?_, ?_⟩ ?_ ?_) fun r hr => (spec_ok _).2 (shows_placed hf (reduced_Q.2 hr.1) fun t ht => hr.2 t (by simpa [per] using ht))
  · exact Residue.red_of fun i _ => by rw [Array.repeat_val, Residue.replicate_zero rfl]; decide
  · exact fun t _ => by rw [see_Q, Array.repeat_val, Residue.replicate_zero rfl, show (0#usize).val = 0 from rfl, placed_zero]; simp
  · rintro i it it' o hi e ⟨ro, ho⟩
    have lt := place_lt hf hi
    simp only [group_loop.body, e, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨v, hv⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with Turns.array_put o i4 v (by scalar_tac) as ⟨o', ho'⟩
    have ev : v = x.data.val[a.val + i.val]! := by rw [hv, getElem!_pos _ _ (by omega)]; simp only [hi1]
    have get (t : ℕ) := ho' ▸ Turns.get_set o.val i4.val v (by scalar_tac) t
    refine ⟨_, rfl, Residue.red_of fun t _ => ?_, fun t ht => ?_⟩
    · rw [get]
      split
      · exact ev ▸ Residue.red_get (reduced_Q.1 pl.reduced) _
      · exact Residue.red_get ro t
    · rw [placed_succ hs, see_Q, get, hi4, hi3]
      split
      · subst t; rw [placed_at hs, if_neg (lt_irrefl _), zero_add, ev, ← see_Q, pl.inside _ (by omega)]
      · rw [← see_Q, ho t ht, add_zero]
  · rintro it it' o e h
    simp only [group_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem laws_Q : CheckLaws checkQ .Q readQ where
  toHeldLaws := heldQ
  computes := notHuge
  ten_congr _ _ _ e h := (e 0 Nat.one_pos ▸ h : OneQ _ _)
  sum_congr _ _ _ e h := (e 0 Nat.one_pos ▸ h : OneQ _ _)
  group_congr _ _ _ s h := ⟨s.1 ▸ h.1, s.1 ▸ shows_congr h.2 (s.2 0 Nat.one_pos)⟩
  turns_congr _ _ _ s h := ⟨s.1 ▸ h.1, s.1 ▸ shows_congr h.2 (s.2 0 Nat.one_pos)⟩
  group_count _ _ h := h.1
  copies := ⟨fun _ => rfl, fun _ => rfl⟩
  wipes := ⟨fun _ => ⟨_, default_Q⟩, fun _ => ⟨_, default_Q⟩, fun _ => ⟨_, default_Q⟩, fun _ => ⟨_, default_Q⟩, fun _ => ⟨_, default_Q⟩⟩
  zero_one := (spec_ok _).2 (by unfold ZERO; exact zero_Q)
  none := (spec_ok _).2 (by unfold NONE; exact zero_Q)
  room := (spec_ok _).2 trivial
  plus := plus_Q
  times := times_Q
  add_value := add_value_Q
  invert a x h _ e := by obtain ⟨v, rfl⟩ := e rfl; exact invert_Q a v h
  draw_one := draw_Q
  node := node_Q
  is_node := is_node_Q
  read p a h _ := read_Q p a (by simpa [per, degreeOf] using h)
  write := write_Q
  powers := spec_mono (embed_Q 1#u32 (by decide)) fun r hr => by
    show OneQ r (rootOf .Q ^ 0)
    rw [pow_zero, ← Nat.cast_one]
    exact hr
  lane a f c h hc := (spec_ok _).2 (by rw [Nat.lt_one_iff.1 hc]; exact h)
  set_lane a f c b y _ hc hb := (spec_ok _).2 (by
    show OneQ b (Function.update f c.val y 0)
    rwa [Nat.lt_one_iff.1 hc, Function.update_self])
  add_to a b f g := plus_Q a b (f 0) (g 0)
  shift a f t := shift_Q a (f 0) t
  sum := (spec_ok _).2 zero_Q
  add_lanewise s a b _ e f g hs ha hb _ := add_times_Q s a b (e 0) (f 0) (g 0) hs ha hb
  add_scaled_by s a b _ e x g hs ha hb _ := add_times_Q s a b (e 0) x (g 0) hs ha hb
  take s e := take_Q s (e 0)
  total s e hs := by
    rw [coords_Q, sum_range_one]
    exact take_Q s (e 0) hs
  add_outer a b p f y v ha hb hp := add_outer_Q a b p (f 0) y (v 0) ha hb (hp 0 Nat.one_pos)
  group x g a count first step width hx hp ha hs hw hf := spec_mono (group_Q x g a count first step width hx hp ha hs hw hf) fun _ h => ⟨hw, h⟩
  whole a g h := (spec_ok _).2 (whole_Q h.2)
  point a g t h := point_Q a g t h.1 h.2
  turns a g h := (spec_ok _).2 h
  product a b o g h _ ha hb _ hh _ := spec_mono (product_Q a b o g h ha.2 (hh ▸ hb.2)) fun _ h => ⟨ha.1, h⟩
  add_group s a b _ e x g hs ha hb _ := add_times_Q s a b (e 0) x _ hs ha (whole_Q hb.2)
  run e := absurd rfl e
  add_run e := absurd rfl e
  run_at e := absurd rfl e

end Refine.LargeEngine.Proof.Fields
