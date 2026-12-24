import Refine.GlazeKeygen.Proof.Tables.Pure
/-! # The three recursions on tables -/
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
namespace Tb
open Refine.Pingo.Sto (bang_set vget sget aget vmut)
open ControlFlow

abbrev Z64 := ZMod (2 ^ 64)
abbrev Row := Fin 16 → Z64
abbrev Line := Std.Array U64 16#usize
def row (x : Line) : Row := fun c => ((x.val[c.val]!).val : Z64)
/-- v is the table for a among r parties, with the values F. -/
def Is (r a : ℕ) (v : List Line) (F : ℕ → Row) : Prop := v.map row = (lay r a).map F
/-- t holds the counts of lines, up to n parties and for a below m. -/
def Counts (t : rests.Tables) (n m : ℕ) : Prop := t.lines.val.map (nats ·.val) = (range (n + 1)).map fun r => (range m).map (lines r)

theorem side : rests.SIDE.val = 16 := by simp [rests.SIDE]
theorem size64 : ((UScalar.size .U64 : ℕ) : ℕ) = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem u_add (a b : U64) : ((core.num.U64.wrapping_add a b).val : Z64) = a.val + b.val := by
  rw [core.num.U64.wrapping_add_val_eq, size64, ZMod.natCast_mod, Nat.cast_add]
theorem u_mul (a b : U64) : ((core.num.U64.wrapping_mul a b).val : Z64) = a.val * b.val := by
  rw [core.num.U64.wrapping_mul_val_eq, size64, ZMod.natCast_mod, Nat.cast_mul]
theorem u_sub (a b : U64) : ((core.num.U64.wrapping_sub a b).val : Z64) = a.val - b.val := by
  have := b.hBounds
  rw [core.num.U64.wrapping_sub_val_eq, size64, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (by simpa [UScalarTy.numBits] using this.le),
    ZMod.natCast_self]; ring
theorem u_cast {ty} (x : IScalar ty) : ((IScalar.hcast .U64 x).val : Z64) = (x.val : ℤ) := by
  rw [IScalar.hcast_val_eq, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact ZMod.intCast_mod x.val (2 ^ 64)
theorem smut {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, b, e, f⟩; exact ⟨by rw [e, getElem!_pos], fun y => by rw [f]; simp⟩

theorem Is.length {r a v F} (h : Is r a v F) : v.length = lines r a := by simpa [lay_length] using congrArg List.length h
theorem is_iff {r a v F} : Is r a v F ↔ v.length = lines r a ∧ ∀ x < lines r a, row v[x]! = F (lay r a)[x]! := by
  refine ⟨fun h => ⟨h.length, fun x hx => ?_⟩, fun ⟨h, e⟩ => List.ext_getElem (by simp [h, lay_length]) fun x h1 h2 => ?_⟩
  · have := congrArg (·[x]?) h
    rw [getElem!_pos v x (h.length ▸ hx), getElem!_pos _ x (lay_length r a ▸ hx)]
    simpa [List.getElem?_eq_getElem (h.length ▸ hx), List.getElem?_eq_getElem (lay_length r a ▸ hx)] using this
  · have hx : x < lines r a := by simpa [h] using h1
    have := e x hx
    rw [getElem!_pos v x (h ▸ hx), getElem!_pos _ x (lay_length r a ▸ hx)] at this
    simpa using this
theorem Is.congr {r a v F G} (h : Is r a v F) (e : ∀ w ∈ lay r a, F w = G w) : Is r a v G := h.trans (List.map_congr_left e)
theorem Is.split {r a v F} (h : Is (r + 1) (a + 1) v F) :
    Is r (a + 1) (v.take (lines r (a + 1))) (fun w => F (2 * w)) ∧ Is r a (v.drop (lines r (a + 1))) fun w => F (2 * w + 1) := by
  unfold Is at *
  rw [List.map_take, List.map_drop, h, lay, List.map_append, List.take_left' (by simp [lay_length]), List.drop_left' (by simp [lay_length])]
  simp [Function.comp_def]
theorem Is.join {r a u v F G H} (h : Is r (a + 1) u F) (h' : Is r a v G) (e : ∀ w, H (2 * w) = F w) (e' : ∀ w, H (2 * w + 1) = G w) :
    Is (r + 1) (a + 1) (u ++ v) H := by
  unfold Is at *
  simp [h, h', lay, Function.comp_def, e, e']
theorem Is.at {r a v F w} (h : Is r a v F) (hw : w < 2 ^ r) (c : cnt w ≤ a) : spot r a w < v.length ∧ row v[spot r a w]! = F w := by
  refine ⟨h.length ▸ spot_lt hw c, ((is_iff.1 h).2 _ (spot_lt hw c)).trans ?_⟩
  rw [List.getElem!_eq_getElem?_getD, lay_spot r a w hw c]; rfl
theorem lay_first (r a) : (lay r a)[0]! = 0 ∧ 0 < lines r a ∧ ∀ x, 0 < x → x < lines r a → 0 < cnt (lay r a)[x]! := by
  obtain ⟨l, e, h⟩ := lay_head r a
  have n := lay_length r a
  rw [e] at n ⊢
  refine ⟨rfl, by simp at n; omega, fun x h0 hx => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [List.getElem!_cons_succ]; exact h _ (Pingo.Sto.bang_mem (by simp at n; omega))

variable [pingo.Keys]
omit [pingo.Keys] in
theorem Counts.get {t n m} (h : Counts t n m) (r : Usize) (hr : r.val ≤ n) : ∃ v, t.lines.index_usize r = ok v ∧
    ∀ a : Usize, a.val < m → ∃ i, v.index_usize a = ok i ∧ i.val = lines r.val a.val := by
  have l : t.lines.val.length = n + 1 := by simpa using congrArg List.length h
  obtain ⟨v, ev, e⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec t.lines r (by simp; omega))
  refine ⟨v, ev, fun a ha => ?_⟩
  have e' : nats v.val = (range m).map (lines r.val) := by
    have := congrArg (·[r.val]?) h
    simpa [List.getElem?_eq_getElem (show r.val < t.lines.val.length by omega), ← e, show r.val < n + 1 by omega] using this
  have l' : v.val.length = m := by simpa [nats] using congrArg List.length e'
  obtain ⟨i, ei, f⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v a (by simp; omega))
  have := congrArg (·[a.val]?) e'
  exact ⟨i, ei, by simpa [nats, List.getElem?_eq_getElem (show a.val < v.val.length by omega), ← f, ha] using this⟩
omit [pingo.Keys] in
theorem cut_is {r a F} (v : Slice Line) (c : Usize) (hc : c.val = lines r (a + 1)) (h : Is (r + 1) (a + 1) v.val F) : ∃ x y back,
    core.slice.Slice.split_at_mut v c = ok ((x, y), back) ∧ Is r (a + 1) x.val (fun w => F (2 * w)) ∧ Is r a y.val (fun w => F (2 * w + 1)) ∧
    ∀ {x' y' G G'}, Is r (a + 1) x'.val G → Is r a y'.val G' → (back (x', y')).val = x'.val ++ y'.val := by
  have l := h.length
  rw [lines_succ] at l
  obtain ⟨⟨⟨x, y⟩, back⟩, e, -, -, e0, e1, hb⟩ := spec_imp_exists (core.slice.Slice.split_at_mut.spec v c (by simp; omega))
  simp only at e0 e1
  exact ⟨x, y, back, e, by rw [e0, hc]; exact h.split.1, by rw [e1, hc]; exact h.split.2,
    fun p q => (hb _ _ (by simp [p.length, hc]) (by simp [q.length, hc, l])).1⟩

theorem add_spec (x y : Line) : rests.add x y ⦃ z => row z = row x + row y ⦄ := by
  have := side
  unfold rests.add rests.add_loop
  refine spec_mono (fill_loop _ (fun j (v : U64) => (v.val : Z64) = (x.val[j]!).val + (y.val[j]!).val) _ _ x (by simp) (by simp [this]) ?_ ?_)
    fun z hz => funext fun c => hz.1 c (by simp) (by simp [this])
  · intro i it it' v _ hi e _ h2
    simp only [rests.add_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with aget v i (by simpa [this] using hi) as ⟨a, ha⟩
    step with aget y i (by simpa [this] using hi) as ⟨b, hb⟩
    step as ⟨z, hz⟩
    exact ⟨core.num.U64.wrapping_add a b, by rw [u_add, ha, hb, h2 _ (.inr le_rfl)], by rw [hz]⟩
  · intro it it' v e; simp [rests.add_loop.body, e]

omit [pingo.Keys] in
theorem row_zero : row (Array.repeat 16#usize 0#u64) = 0 := by
  funext c; rw [row, Array.repeat_val, getElem!_pos _ _ (by simp), List.getElem_replicate]; rfl
theorem clear_spec (v : Slice Line) : rests.clear v ⦃ u => u.length = v.length ∧ ∀ x < v.length, row u.val[x]! = 0 ⦄ := by
  unfold rests.clear rests.clear_loop
  refine index_loop _ (fun k (u : Slice Line) => u.length = v.length ∧ ∀ x < k, row u.val[x]! = 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' u hi e ⟨h1, h2⟩
    simp only [rests.clear_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have hi : i.val < u.val.length := by simp at hi h1; omega
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simpa [hs] using h1, fun x hx => ?_⟩
    rw [hs, Slice.set_val_eq, bang_set _ _ _ _ hi]
    split
    · exact row_zero
    · exact h2 x (by omega)
  · rintro it it' u e h
    simp only [rests.clear_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    exact h
theorem clear_is (v : Slice Line) {r a} (h : v.length = lines r a) : rests.clear v ⦃ u => Is r a u.val 0 ⦄ :=
  spec_mono (clear_spec v) fun _ e => is_iff.2 ⟨e.1.trans h, fun x hx => e.2 x (h ▸ hx)⟩

theorem pair_flat (more fewer : Slice Line) (b : Bool) (h : fewer.length ≤ more.length) :
    rests.Tables.pair_loop0 ⟨0#usize, fewer.len⟩ more fewer b ⦃ u v => u.length = more.length ∧ v.length = fewer.length ∧
      (∀ x, row u.val[x]! = row more.val[x]! + if b ∧ x < fewer.length then row fewer.val[x]! else 0) ∧
      ∀ x < fewer.length, row v.val[x]! = row fewer.val[x]! + if b then 0 else row more.val[x]! ⦄ := by
  unfold rests.Tables.pair_loop0
  refine index_loop _ (fun k (s : Slice Line × Slice Line × Bool) => s.2.2 = b ∧ s.1.length = more.length ∧ s.2.1.length = fewer.length ∧
    (∀ x, row s.1.val[x]! = row more.val[x]! + if b ∧ x < k then row fewer.val[x]! else 0) ∧
    ∀ x, row s.2.1.val[x]! = row fewer.val[x]! + if ¬ b ∧ x < k then row more.val[x]! else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨u, v, c⟩ hi e ⟨rfl, h1, h2, h3, h4⟩
    have hi : i.val < fewer.val.length := by simpa using hi
    have hu : i.val < u.val.length := by simp at h h1; omega
    have hv : i.val < v.val.length := by simp at h2; omega
    simp only [rests.Tables.pair_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    cases c
    · simp only [Bool.false_eq_true, if_false]
      step with smut v i hv as ⟨p, back, hp, hb⟩
      step with sget u i hu as ⟨q, hq⟩
      step with add_spec p q as ⟨z, hz⟩
      refine ⟨_, rfl, rfl, h1, by simpa [hb] using h2, by simpa using h3, fun x => ?_⟩
      simp only [hb, bang_set _ _ _ _ hv]
      split
      · subst x; rw [hz, hp, hq, h3, h4]; simp
      · simpa [show x < i.val + 1 ↔ x < i.val by omega] using h4 x
    · simp only [if_true]
      step with smut u i hu as ⟨p, back, hp, hb⟩
      step with sget v i hv as ⟨q, hq⟩
      step with add_spec p q as ⟨z, hz⟩
      refine ⟨_, rfl, rfl, by simpa [hb] using h1, h2, fun x => ?_, by simpa using h4⟩
      simp only [hb, bang_set _ _ _ _ hu]
      split
      · subst x; rw [hz, hp, hq, h3, h4]; simp
      · simpa [show x < i.val + 1 ↔ x < i.val by omega] using h3 x
  · rintro it it' ⟨u, v, c⟩ e ⟨rfl, h1, h2, h3, h4⟩
    simp only [rests.Tables.pair_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    exact ⟨h1, h2, by simpa using h3, fun x hx => by cases c <;> simpa [show x < fewer.val.length from hx] using h4 x⟩
theorem pair_base {r a : ℕ} (ha : 1 ≤ a) (c : r < a ∨ a = 1) (more fewer : Slice Line) (b : Bool) {F G} (h : Is r a more.val F) (h' : Is r (a - 1) fewer.val G) :
    rests.Tables.pair_loop0 ⟨0#usize, fewer.len⟩ more fewer b ⦃ u v => Is r a u.val (fun w => F w + if b ∧ cnt w < a then G w else 0) ∧
      Is r (a - 1) v.val fun w => G w + if b then 0 else F w ⦄ := by
  have le := lines_mono r (show a - 1 ≤ a by omega)
  have key : ∀ x < lines r a, (x < lines r (a - 1) ↔ cnt (lay r a)[x]! < a) ∧ (x < lines r (a - 1) → (lay r (a - 1))[x]! = (lay r a)[x]!) := by
    intro x hx
    rcases c with c | rfl
    · have e := lay_full (r := r) (a := a - 1) (b := a) (by omega) (by omega)
      have := (mem_lay (Pingo.Sto.bang_mem (l := lay r a) (i := x) (lay_length r a ▸ hx))).2.2
      rw [← lay_length r (a - 1), e, lay_length]; exact ⟨by omega, fun _ => rfl⟩
    · have := lay_first r 1
      rcases Nat.eq_zero_or_pos x with rfl | h0
      · simp [this.1]
      · have := this.2.2 x h0 hx; rw [show lines r (1 - 1) = 1 from lines_none r]; omega
  refine spec_mono (pair_flat more fewer b (by simp [h.length, h'.length, le])) ?_
  rintro ⟨u, v⟩ ⟨h1, h2, h3, h4⟩
  have l' : fewer.length = lines r (a - 1) := h'.length
  refine ⟨is_iff.2 ⟨h1.trans h.length, fun x hx => ?_⟩, is_iff.2 ⟨h2.trans h'.length, fun x hx => ?_⟩⟩
  · rw [h3, (is_iff.1 h).2 x hx, l']
    by_cases d : x < lines r (a - 1)
    · simp only [d, (key x hx).1.1 d, (is_iff.1 h').2 x d, (key x hx).2 d]
    · simp only [d, mt (key x hx).1.2 d, and_false, if_false]
  · rw [h4 x (l' ▸ hx), (is_iff.1 h').2 x hx, (is_iff.1 h).2 x (by omega), (key x (by omega)).2 hx]

variable {t : rests.Tables} {n m : ℕ} (ht : Counts t n m)
include ht
theorem pair_spec (r : ℕ) : ∀ (ru au : Usize) (more fewer : Slice Line) (b : Bool) F G, ru.val = r → r ≤ n → 1 ≤ au.val → au.val < m →
    Is r au.val more.val F → Is r (au.val - 1) fewer.val G → t.pair more fewer ru au b ⦃ u v =>
      Is r au.val u.val (fun w => F w + if b ∧ cnt w < au.val then G w else 0) ∧ Is r (au.val - 1) v.val fun w => G w + if b then 0 else F w ⦄ := by
  induction r with
  | zero =>
    intro ru au more fewer b F G h1 h2 h3 h4 h h'
    rw [rests.Tables.pair, if_pos (by scalar_tac)]
    exact pair_base h3 (.inl (by omega)) more fewer b h h'
  | succ r ih =>
    intro ru au more fewer b F G h1 h2 h3 h4 h h'
    rw [rests.Tables.pair]
    split
    · exact pair_base h3 (.inl (by scalar_tac)) more fewer b h h'
    split
    · exact pair_base h3 (.inr (by scalar_tac)) more fewer b h h'
    obtain ⟨a, ha⟩ : ∃ a, au.val = a + 2 := ⟨au.val - 2, by scalar_tac⟩
    rw [ha] at h h' ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    step as ⟨i, hi⟩
    have hi : i.val = r := by omega
    obtain ⟨v, ev, hv⟩ := ht.get i (by omega)
    obtain ⟨c, ec, hc⟩ := hv au h4
    obtain ⟨m0, m1, back, e, s0, s1, hb⟩ := cut_is more c (by rw [hc, hi, ha]) h
    simp only [ev, ec, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i2, hi2⟩
    have hi2 : i2.val = r := by omega
    obtain ⟨v', ev', hv'⟩ := ht.get i2 (by omega)
    simp only [ev', bind_tc_ok]
    step as ⟨a1, ha1⟩
    have ha1 : a1.val = a + 1 := by omega
    obtain ⟨c', ec', hc'⟩ := hv' a1 (by omega)
    obtain ⟨f0, f1, back', e', s0', s1', hb'⟩ := cut_is (a := a) fewer c' (by rw [hc', hi2, ha1]) h'
    simp only [ec', e', bind_tc_ok, uncurry_apply_pair]
    step as ⟨i5, hi5⟩
    step with ih i5 au m0 f0 b _ _ (by omega) (by omega) h3 h4 (by rw [ha]; exact s0) (by rw [ha]; exact s0') as ⟨u0, v0, p0, q0⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    have hi7 : i7.val = a + 1 := by omega
    step with ih i6 i7 m1 f1 b _ _ (by omega) (by omega) (by omega) (by omega) (by rw [hi7]; exact s1) (by rw [hi7]; exact s1') as ⟨u1, v1, p1, q1⟩
    rw [ha] at p0 q0; rw [hi7] at p1 q1
    rw [hb p0 p1, hb' q0 q1]
    exact ⟨p0.join p1 (by simp) (by simp), Is.join (a := a) q0 q1 (by simp) (by simp)⟩

theorem sum_spec (r : ℕ) : ∀ (ru au : Usize) (v : Slice Line) (down : Bool) F, ru.val = r → r ≤ n → au.val < m → Is r au.val v.val F →
    t.sum v ru au down ⦃ u => Is r au.val u.val (if down then sub r F else sup r au.val F) ⦄ := by
  induction r with
  | zero =>
    intro ru au v down F h1 h2 h4 h
    rw [rests.Tables.sum, if_neg (by scalar_tac), spec_ok]
    exact h.congr fun w hw => by obtain rfl : w = 0 := by simpa using hw
                                 cases down <;> simp [sub_base, sup_base]
  | succ r ih =>
    intro ru au v down F h1 h2 h4 h
    rw [rests.Tables.sum, if_pos (by scalar_tac)]
    split
    swap
    · obtain e : au.val = 0 := by scalar_tac
      rw [e] at h ⊢
      exact (spec_ok _).2 (h.congr fun w hw => by
        obtain rfl : w = 0 := by simpa using hw
        cases down <;> simp [sub_base, sup_base])
    obtain ⟨a, ha⟩ : ∃ a, au.val = a + 1 := ⟨au.val - 1, by scalar_tac⟩
    rw [ha] at h ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    step as ⟨i, hi⟩
    have hi : i.val = r := by omega
    obtain ⟨y, ey, hy⟩ := ht.get i (by omega)
    obtain ⟨c, ec, hc⟩ := hy au h4
    obtain ⟨m0, m1, back, e, s0, s1, hb⟩ := cut_is v c (by rw [hc, hi, ha]) h
    simp only [ey, ec, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i2, hi2⟩
    step with pair_spec ht r i2 au m0 m1 _ _ _ (by omega) (by omega) (by omega) h4 (by rw [ha]; exact s0) (by rw [ha]; exact s1) as ⟨u0, u1, p0, p1⟩
    step as ⟨i3, hi3⟩
    step with ih i3 au u0 down _ (by omega) (by omega) h4 p0 as ⟨w0, q0⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have hi5 : i5.val = au.val - 1 := by omega
    step with ih i4 i5 u1 down _ (by omega) (by omega) (by omega) (by rw [hi5]; exact p1) as ⟨w1, q1⟩
    rw [hi5, ha] at q1; rw [ha] at q0
    rw [hb q0 q1]
    refine Is.join (a := a) q0 q1 (fun w => ?_) fun w => ?_ <;> cases down <;> simp [sub_even, sub_odd, sup_even, sup_odd]

omit ht in
theorem weigh_base {r e a : ℕ} (c : r = 0 ∨ e = 0 ∨ a = 0) (u v : Slice Line) (terms : Slice U64) (τ : ℕ → Z64) (h0 : 0 < terms.length)
    (hτ : ((terms.val[0]!).val : Z64) = τ 0) {F G} (h : Is r e u.val G) (h' : Is r a v.val F) :
    rests.Tables.weigh_loop0 ⟨0#usize, rests.SIDE⟩ u v terms ⦃ y => Is r e y.val fun w => G w + if cnt w ≤ a then τ (cnt w) • F w else 0 ⦄ := by
  have := side
  have lu : 0 < u.val.length := h.length ▸ (lay_first r e).2.1
  have lv : 0 < v.val.length := h'.length ▸ (lay_first r a).2.1
  have f0 : row v.val[0]! = F 0 := by rw [(is_iff.1 h').2 0 (lay_first r a).2.1, (lay_first r a).1]
  unfold rests.Tables.weigh_loop0
  refine index_loop _ (fun k (y : Slice Line) => y.length = u.length ∧ (∀ x, x ≠ 0 → y.val[x]! = u.val[x]!) ∧
    ∀ c : Fin 16, row y.val[0]! c = row u.val[0]! c + if c.val < k then τ 0 * F 0 c else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2, h3⟩
    have hi : i.val < 16 := by omega
    have ly : 0 < y.val.length := by simp at h1; omega
    simp only [rests.Tables.weigh_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with sget y 0#usize ly as ⟨p, hp⟩
    step with aget p i hi as ⟨p1, hp1⟩
    step with sget terms 0#usize h0 as ⟨z, hz⟩
    step with sget v 0#usize lv as ⟨q, hq⟩
    step with aget q i hi as ⟨q1, hq1⟩
    step with smut y 0#usize ly as ⟨p', back, hp', hb⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, by simpa [hb] using h1, fun x hx => by rw [hb, bang_set _ _ _ _ ly, if_neg (by simpa using hx), h2 x hx], fun c => ?_⟩
    rw [hb, bang_set _ _ _ _ ly, if_pos rfl, row, ho, Array.set_val_eq, bang_set _ _ _ _ (by simpa using hi)]
    have := h3 c
    split
    · rename_i d
      have e1 : (p1.val : Z64) = row y.val[0]! c := by rw [hp1, hp, row, d]
      have e2 : (q1.val : Z64) = F 0 c := by rw [hq1, hq, ← f0, row, d]
      rw [u_add, u_mul, e1, e2, hz, hτ, this, if_neg (by omega), if_pos (by omega), add_zero]
    · rw [hp']; simpa only [row, show c.val < i.val + 1 ↔ c.val < i.val by omega] using this
  · rintro it it' y e ⟨h1, h2, h3⟩
    simp only [rests.Tables.weigh_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    refine is_iff.2 ⟨h1.trans h.length, fun x hx => ?_⟩
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · funext c
      rw [h3, (is_iff.1 h).2 0 hx, (lay_first r _).1]; simp [this]
    · have := (lay_first r _).2.2 x h0 hx
      rw [h2 x (by omega), (is_iff.1 h).2 x hx, if_neg, add_zero]
      rcases c with rfl | rfl | rfl
      · simp at hx; omega
      · simp at hx; omega
      · omega
theorem weigh_spec (r : ℕ) : ∀ (ru eu au : Usize) (u v : Slice Line) (terms : Slice U64) (τ : ℕ → Z64) F G, ru.val = r → r ≤ n → eu.val < m → au.val < m →
    min au.val eu.val < terms.length → (∀ j < terms.length, ((terms.val[j]!).val : Z64) = τ j) → Is r eu.val u.val G → Is r au.val v.val F →
    t.weigh u v ru eu au terms ⦃ y => Is r eu.val y.val fun w => G w + if cnt w ≤ au.val then τ (cnt w) • F w else 0 ⦄ := by
  induction r with
  | zero =>
    intro ru eu au u v terms τ F G h1 h2 h3 h4 h5 hτ h h'
    rw [rests.Tables.weigh, if_pos (by scalar_tac)]
    exact weigh_base (.inl rfl) u v terms τ (by omega) (hτ 0 (by omega)) h h'
  | succ r ih =>
    intro ru eu au u v terms τ F G h1 h2 h3 h4 h5 hτ h h'
    rw [rests.Tables.weigh, if_neg (by scalar_tac)]
    split
    · exact weigh_base (.inr (.inl (by scalar_tac))) u v terms τ (by omega) (hτ 0 (by omega)) h h'
    split
    · exact weigh_base (.inr (.inr (by scalar_tac))) u v terms τ (by omega) (hτ 0 (by omega)) h h'
    obtain ⟨e, he⟩ : ∃ e, eu.val = e + 1 := ⟨eu.val - 1, by scalar_tac⟩
    obtain ⟨a, ha⟩ : ∃ a, au.val = a + 1 := ⟨au.val - 1, by scalar_tac⟩
    rw [he] at h ⊢; rw [ha] at h' ⊢
    have s' := h'.split
    have l' := h'.length
    rw [lines_succ] at l'
    simp only [alloc.vec.Vec.index_slice_index]
    step as ⟨i, hi⟩
    have hi : i.val = r := by omega
    obtain ⟨y, ey, hy⟩ := ht.get i (by omega)
    obtain ⟨c, ec, hc⟩ := hy eu h3
    obtain ⟨m0, m1, back, e0, s0, s1, hb⟩ := cut_is u c (by rw [hc, hi, he]) h
    simp only [ey, ec, e0, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i2, hi2⟩
    have hi2 : i2.val = r := by omega
    obtain ⟨y', ey', hy'⟩ := ht.get i2 (by omega)
    obtain ⟨c', ec', hc'⟩ := hy' au h4
    rw [hi2, ha] at hc'
    simp only [ey', ec', bind_tc_ok]
    step as ⟨f0, e0', _⟩
    step as ⟨i3, hi3⟩
    step with ih i3 eu au m0 f0 terms τ _ _ (by omega) (by omega) h3 h4 h5 hτ (by rw [he]; exact s0)
      (by rw [ha, e0', hc', List.slice, List.drop_zero, Nat.sub_zero]; exact s'.1) as ⟨w0, q0⟩
    step as ⟨f1, e1', _⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨tl, et, lt⟩
    have hi5 : i5.val = e := by omega
    have hi6 : i6.val = a := by omega
    have lt : tl.length = terms.length - 1 := lt
    step with ih i4 i5 i6 m1 f1 tl (fun j => τ (j + 1)) _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun j hj => by rw [← hτ (j + 1) (by omega), et]; simp [add_comm]) (by rw [hi5]; exact s1) (by rw [hi6, e1', hc']; exact s'.2) as ⟨w1, q1⟩
    rw [hi5, hi6] at q1; rw [he, ha] at q0
    rw [hb q0 q1]
    exact q0.join q1 (by simp) (by simp)

end Tb
end Refine.GlazeKeygen
