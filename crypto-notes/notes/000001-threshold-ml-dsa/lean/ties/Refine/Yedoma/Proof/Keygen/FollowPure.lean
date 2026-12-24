import Refine.Yedoma.Statement.Keygen
import Refine.Yedoma.Proof.Basics
import Refine.Mldsa.Proof.Ntt
/-! # The local arithmetic of key generation -/
namespace Refine.Yedoma.Proof.Keygen
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Keygen Deal
open Common (q Fq)
set_option linter.unusedSectionVars false
variable [X : Engine]

omit X in
theorem wipe (v : alloc.vec.Vec U32) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) v = ok (alloc.vec.Vec.new U32) := by
  obtain ⟨m, hm⟩ := Mldsa.each_returns (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes).zeroize (fun x => ⟨_, rfl⟩) v.val
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm, bind_tc_ok]
omit X in
theorem wipe_polys {N : Usize} (a : Std.Array (Std.Array U32 256#usize) N) :
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a ⦃ _ => True ⦄ := Mldsa.zeroize_polys_spec a
omit X in
theorem nats_get {l : List U32} {i : ℕ} (h : i < l.length) : (nats l)[i]! = l[i].val := by simp [nats, h]
omit X in
theorem nats_ext {l : List U32} {n : ℕ} {f : ℕ → ℕ} (h : l.length = n) (e : ∀ j < n, (l[j]!).val = f j) :
    nats l = (List.range n).map f := by
  refine List.ext_getElem (by simp [h]) fun j h1 h2 => ?_
  have hj : j < l.length := by simpa using h1
  have := e j (h ▸ hj)
  simpa [nats, hj] using this
omit X in
theorem val_of_cast {a : ℕ} {x : Fq} (h : a < q) (e : (a : Fq) = x) : a = x.val := by rw [← e, ZMod.val_cast_of_lt h]

theorem joined_spec (t : Slice U32) (n : Usize) (y : List Fq) (h : nats t.val = y.map ZMod.val) (hn : 2 * n.val ≤ y.length) :
    keygen.joined t n ⦃ r => secret r = (List.range n.val).map fun i => (y[i]! + 3 * y[n.val + i]!).val ⦄ := by
  have len : t.val.length = y.length := by simpa using congrArg List.length h
  have get : ∀ i (hi : i < t.val.length), t.val[i].val = (y[i]!).val := fun i hi => by
    have := congrArg (·[i]!) h
    simpa [nats, hi, len ▸ hi] using this
  unfold keygen.joined keygen.joined_loop
  step as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine index_loop _ (fun k (x : Secrets) => x.val.val.length = n.val ∧ ∀ j < k, (x.val.val[j]!).val = (y[j]! + 3 * y[n.val + j]!).val)
    _ _ _ _ (by simp) ⟨by simp [hv], by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨l, hx⟩
    simp only [keygen.joined_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    step as ⟨b, hb⟩
    have a1 : a.val = (y[i.val]!).val := ha ▸ get _ _
    have b1 : b.val = (y[n.val + i.val]!).val := by rw [hb, get, hk]
    step with Mldsa.mul_spec 3#u32 b (by decide) (b1 ▸ ZMod.val_lt _) as ⟨c, c1, c2⟩
    step with Mldsa.add_spec a c (a1 ▸ ZMod.val_lt _) c1 as ⟨d, d1, d2⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, l], fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · simpa [hback, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show i.val ≠ j by omega)] using hx j hj
    · simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (show i.val < x.val.val.length by omega),
        Option.getD_some]
      refine val_of_cast d1 ?_
      rw [d2, c2, a1, b1]; simp [List.getElem!_eq_getElem?_getD]
  · rintro it it' x e ⟨l, hx⟩
    simp only [keygen.joined_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, nats_ext l hx⟩

theorem spread_spec (k : Code) (form all : Slice U32) (c : U32) (hc : c.val < q) (ec : (c.val : Fq) = 0x44444 - k.keyConstant)
    (hf : ∀ a ∈ form.val, a.val < q) (ha : ∀ a ∈ all.val, a.val < q) (hl : all.val.length = 5 * form.val.length) :
    keygen.spread form c all ⦃ r => nats r.val = spread k (nats form.val) (nats all.val) ⦄ := by
  unfold keygen.spread keygen.spread_loop0 keygen.spread_loop1
  refine spec_bind (index_loop _ (fun i (x : Slice U32) => x.val.length = form.val.length ∧ ∀ j < form.val.length,
      (x.val[j]!).val < q ∧ ((x.val[j]!).val : Fq) = if j < i then (c.val : Fq) - (form.val[j]!).val else (form.val[j]!).val)
    (fun x => x.val.length = form.val.length ∧ ∀ j < form.val.length,
      (x.val[j]!).val < q ∧ ((x.val[j]!).val : Fq) = (c.val : Fq) - (form.val[j]!).val) _ _ _ (by simp)
      ⟨rfl, fun j hj => ⟨hf _ (by simp [hj]), by simp⟩⟩ ?_ ?_) ?_
  · rintro i it it' x hi e ⟨l, hx⟩
    have hi' : i.val < form.val.length := by simpa using hi
    simp only [keygen.spread_loop0.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    have a1 := hx i.val hi'
    have a2 : x.val[i.val]! = a := by simp [ea, l, hi']
    rw [a2] at a1
    step with Mldsa.sub_spec c a hc a1.1 as ⟨d, d1, d2⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, l], fun j hj => ?_⟩
    by_cases m : j = i.val
    · subst m
      simp only [hs, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (show i.val < x.val.length by omega),
        Option.getD_some]
      refine ⟨d1, ?_⟩
      rw [d2, a1.2]; simp [List.getElem!_eq_getElem?_getD]
    · have := hx j hj
      have e2 : (j < i.val + 1) = (j < i.val) := by apply propext; omega
      simpa only [hs, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm m), e2] using this
  · rintro it it' x e ⟨l, hx⟩
    simp only [keygen.spread_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, fun j hj => by simpa [hj] using hx j hj⟩
  rintro y ⟨ly, hy⟩
  generalize hn : form.val.length = n at *
  refine index_loop _ (fun i (x : Slice U32) => x.val.length = n ∧ ∀ j < n, (x.val[j]!).val < q ∧ ((x.val[j]!).val : Fq) =
      (c.val : Fq) - (form.val[j]!).val + ∑ b ∈ Finset.range 5, if b * n + j < i then ((all.val[b * n + j]!).val : Fq) * 16 ^ b else 0)
    _ _ _ _ (by simp) ⟨ly, fun j hj => by simpa using hy j hj⟩ ?_ ?_
  · rintro i it it' x hi e ⟨l, hx⟩
    have hi' : i.val < 5 * n := by simpa [hl] using hi
    have n0 : 0 < n := by omega
    have hm := Nat.mod_lt i.val n0
    have hd : i.val / n < 5 := Nat.div_lt_of_lt_mul (by omega)
    have split := Nat.div_add_mod' i.val n
    have cn : form.len.val = n := by simpa using hn
    simp only [keygen.spread_loop1.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    rw [cn] at e1
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨i4, e4⟩
    rw [cn] at e4
    step as ⟨i5, e5⟩
    step as ⟨w, ew, _⟩
    have w1 : w.val = 16 ^ (i.val / n) := by
      rw [ew, e5, e4]
      generalize i.val / n = d at hd
      interval_cases d <;> simp [U32.size, U32.numBits]
    have w2 : w.val < q := by rw [w1]; generalize i.val / n = d at hd; interval_cases d <;> decide
    have a1 := hx _ hm
    have a2 : x.val[i.val % n]! = a := by simp [ea, e1, l, hm]
    rw [a2] at a1
    step with Mldsa.mul_spec b w (ha _ (by simp [eb])) w2 as ⟨p, p1, p2⟩
    step with Mldsa.add_spec a p a1.1 p1 as ⟨d, d1, d2⟩
    step as ⟨i9, e9⟩
    rw [cn] at e9
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, l], fun j hj => ?_⟩
    by_cases m : j = i.val % n
    · subst m
      simp only [hs, Slice.set_val_eq, e9, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (show i.val % n < x.val.length by omega),
        Option.getD_some]
      refine ⟨d1, ?_⟩
      rw [d2, a1.2, p2, w1, add_assoc]
      refine congrArg₂ (· + ·) (by rw [List.getElem!_eq_getElem?_getD]) ?_
      have eb' : (b.val : Fq) = (all.val[i.val / n * n + i.val % n]!).val := by rw [split]; simp [eb, hl, hi']
      rw [eb']
      clear ea
      generalize i.val / n = d at *
      generalize i.val % n = r at *
      have key : ∀ t, (t * n + r < i.val ↔ t < d) ∧ (t * n + r < i.val + 1 ↔ t ≤ d) := fun t => by
        rw [← split]
        constructor
        · rw [Nat.add_lt_add_iff_right, Nat.mul_lt_mul_right n0]
        · rw [Nat.lt_succ_iff, Nat.add_le_add_iff_right, Nat.mul_le_mul_right_iff n0]
      simp only [key, List.getElem!_eq_getElem?_getD]
      interval_cases d <;> simp [Finset.sum_range_succ, add_assoc]
    · have := hx j hj
      have e2 : ∀ b, (b * n + j < i.val + 1) = (b * n + j < i.val) := fun b => by
        apply propext
        refine ⟨fun h => lt_of_le_of_ne (by omega) fun h' => m ?_, fun h => by omega⟩
        rw [← h', Nat.mul_add_mod', Nat.mod_eq_of_lt hj]
      simpa only [hs, Slice.set_val_eq, e9, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm m), e2] using this
  · rintro it it' x e ⟨l, hx⟩
    simp only [keygen.spread_loop1.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    unfold spread
    rw [nats_length, hn]
    refine nats_ext l fun j hj => val_of_cast (hx j hj).1 ?_
    rw [(hx j hj).2, ec, nats_get (by omega)]
    refine congrArg₂ (· + ·) (by rw [getElem!_pos form.val j (by omega)]; rfl) (Finset.sum_congr rfl fun b hb => ?_)
    have hb := Finset.mem_range.1 hb
    have : b * n + j < all.val.length := by nlinarith
    rw [if_pos (by simpa using this), nats_get this, getElem!_pos all.val _ this]

theorem at_lanes_follows {σ : Type} (drawn kept : Slice U32) {s t : σ} {p}
    (run : (nats kept.val).mapM (entry (nats drawn.val)) s = some (p, t)) :
    t = s ∧ keygen.at_lanes drawn kept ⦃ r => nats r.val = p ⦄ := by
  refine ⟨?_, ?_⟩
  · rw [mapM_as_fold] at run
    refine foldlM_keeps (fun _ _ u => u = s) run rfl fun i h a u b v hp e => ?_
    obtain ⟨x, w, e1, e⟩ := run_map.1 e
    obtain ⟨_, e1⟩ := run_entry.1 e1
    cases e; cases e1; exact hp
  unfold keygen.at_lanes keygen.at_lanes_loop
  refine map_follows _ _ _ (fun x y _ => nats x.val = y) _ _ _ (by simp) run rfl ?_ ?_
  · rintro i it it' x y u z v hi e hy rfl run
    obtain ⟨h1, run⟩ := run_entry.1 run
    cases run
    have hi' : i.val < kept.val.length := by simpa using hi
    simp only [nats, List.getElem_map, List.length_map] at h1 hy
    simp only [keygen.at_lanes_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    have b1 : b.val = kept.val[i.val].val := by rw [eb, ea]; simp
    step as ⟨c, ec⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [ho, ec, nats, b1]⟩
  · rintro it it' x e h
    simpa [keygen.at_lanes_loop.body, e] using h

theorem seed_spec (w : Slice U64) (h : 4 ≤ w.val.length) : keygen.seed_of w ⦃ r => bytes r.val = seed w.val ⦄ := by
  unfold keygen.seed_of keygen.seed_of_loop
  refine index_loop _ (fun k (x : Std.Array U8 32#usize) => bytes (x.val.take (8 * k)) = (w.val.take k).flatMap (le 8 ·.val))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e hx
    have hi' : i.val < 4 := by simpa using hi
    simp only [keygen.seed_of_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s, back, hs, hs', hback⟩
    step as ⟨a, ea⟩
    simp only [lift, bind_tc_ok]
    step as ⟨s2, es2⟩
    refine ⟨_, rfl, ?_⟩
    have lx : x.val.length = 32 := by simp
    have l8 : s2.val.length = 8 := by simp [es2]
    have b8 : bytes s2.val = le 8 a.val := by rw [es2, Array.val_to_slice, u64_to_le]
    rw [List.take_add_one, List.flatMap_append, ← hx, hback, e1, List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← ea, ← b8, ← bytes_append, bytes_inj]
    simp only [List.setSlice!, l8, lx]
    rw [show min 8 (32 - 8 * i.val) = 8 by omega, List.take_of_length_le l8.le, List.take_append_of_le_length (by simp [l8, lx]; omega),
      List.take_of_length_le (by simp [l8, lx]; omega)]
  · rintro it it' x e hx
    simp only [keygen.seed_of_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at hx

omit X in
theorem chunk_get {l : List U32} {v : Mldsa.Poly} {i j : ℕ} (h : v.val = (l.drop (256 * i)).take 256) (hj : j < 256) :
    (v.val[j]!).val = (nats l)[256 * i + j]! := by
  have hl : 256 ≤ l.length - 256 * i := by have := congrArg List.length h; simp at this; omega
  rw [nats_get (by omega), h]; simp [hj, show 256 * i + j < l.length by omega]

theorem group_loop_spec (t : Slice U32) (a : Std.Array Mldsa.Poly 6#usize) (h : t.val.length = 1536) :
    keygen.group_loop ⟨0#usize, 6#usize⟩ t a ⦃ r => flat r.val = nats t.val ⦄ := by
  unfold keygen.group_loop
  refine spec_mono (fill_loop _ (fun j (v : Mldsa.Poly) => v.val = (t.val.drop (256 * j)).take 256) _ _ a (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' x - hi e - -
    have hi' : i.val < 6 := by simpa using hi
    simp only [keygen.group_loop.body, e, bind_tc_ok, lift]
    step as ⟨p, back, hp, hback⟩
    simp only [Array.to_slice_mut]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s1, es1, ls1⟩
    have l1 : s1.val.length = 256 := by scalar_tac
    step with core.slice.Slice.copy_from_slice.step_spec _ p.to_slice s1 (by simp [l1]) as ⟨s2, es2⟩
    refine ⟨p.from_slice s2, ?_, by rw [hback]⟩
    rw [Array.from_slice_val p s2 (by simp [es2, l1]), es2, es1, List.slice, e1, show i3.val - 256 * i.val = 256 by omega]
  · rintro it it' x e
    simp [keygen.group_loop.body, e]
  · rintro r ⟨hr, -⟩
    have e : r.val = (List.range 6).map (r.val[·]!) := List.ext_getElem (by simp) fun j h1 h2 => by
      rw [List.getElem_map, List.getElem_range, getElem!_pos r.val j h1]
    have g : ∀ j < 6, nats (r.val[j]!).val = ((nats t.val).drop (256 * j)).take 256 := fun j hj => by
      rw [hr j (by simp) (by simpa using hj)]; simp [nats, List.map_take, List.map_drop]
    rw [flat, e, List.flatMap_map, List.flatMap_congr fun j hj => g j (List.mem_range.1 hj)]
    have hl : (nats t.val).length = 1536 := by simpa using h
    generalize nats t.val = l at hl
    have key : ∀ n, (List.range n).flatMap (fun j => (l.drop (256 * j)).take 256) = l.take (256 * n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.take_add]; simp
    rw [key, List.take_of_length_le (by omega)]

theorem side0_spec (z : Secrets) (a : Std.Array Mldsa.Poly 5#usize) (h : 2816 ≤ z.val.val.length) (hq : ∀ x ∈ secret z, x < q) :
    keygen.Keygen.side_loop0 ⟨0#usize, 5#usize⟩ z a ⦃ r => Mldsa.AllRed r.val 5 ∧ Mldsa.vq r.val 5 = polys 5 (secret z) ⦄ := by
  unfold keygen.Keygen.side_loop0
  refine spec_mono (fill_loop _ (fun j (v : Mldsa.Poly) => v.val = (z.val.val.drop (256 * j)).take 256) _ _ a (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' x - hi e - -
    have hi' : i.val < 5 := by simpa using hi
    simp only [keygen.Keygen.side_loop0.body, e, bind_tc_ok, lift]
    step as ⟨p, back, hp, hback⟩
    simp only [Array.to_slice_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s1, es1, ls1⟩
    have l1 : s1.val.length = 256 := by scalar_tac
    step with core.slice.Slice.copy_from_slice.step_spec _ p.to_slice s1 (by simp [l1]) as ⟨s2, es2⟩
    refine ⟨p.from_slice s2, ?_, by rw [hback]⟩
    rw [Array.from_slice_val p s2 (by simp [es2, l1]), es2, es1, List.slice, e1, show i3.val - 256 * i.val = 256 by omega]
  · rintro it it' x e
    simp [keygen.Keygen.side_loop0.body, e]
  · rintro r ⟨hr, -⟩
    have g : ∀ i < 5, ∀ j < 256, ((r.val[i]!).val[j]!).val = (secret z)[256 * i + j]! := fun i hi j hj =>
      chunk_get (hr i (by simp) (by simpa using hi)) hj
    refine ⟨⟨by simp, fun i hi j hj => ?_⟩, ?_⟩
    · rw [g i hi j hj]
      have : 256 * i + j < (secret z).length := by simp [secret]; omega
      exact hq _ (by simp [this])
    · ext i hi j hj
      simp only [Mldsa.vq, Mldsa.rq, polys, Vector.getElem_ofFn, g i hi j hj]

theorem side1_spec (z form : Secrets) (t : Std.Array Mldsa.Poly 6#usize) (h : 2816 ≤ z.val.val.length) (hq : ∀ x ∈ secret z, x < q)
    (ht : Mldsa.AllRed t.val 6) (hf : form.val.val.length = 1536) :
    keygen.Keygen.side_loop1 ⟨0#usize, profile.LOW⟩ z t form ⦃ r => secret r = (List.range 1536).map fun i =>
      (((Mldsa.vq t.val 6)[i / 256]!)[i % 256]!.val + (secret z)[1280 + i]!) % q ⦄ := by
  have low : profile.LOW.val = 1536 := by simp [profile.LOW]
  have key : profile.KEY.val = 2816 := by simp [profile.KEY]
  unfold keygen.Keygen.side_loop1
  refine index_loop _ (fun k (x : Secrets) => x.val.val.length = 1536 ∧ ∀ i < k, (x.val.val[i]!).val =
    (((Mldsa.vq t.val 6)[i / 256]!)[i % 256]!.val + (secret z)[1280 + i]!) % q) _ _ _ _ (by simp) ⟨hf, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨l, hx⟩
    rw [low] at hi
    simp only [keygen.Keygen.side_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨c, ec⟩
    have b1 : b = (t.val[i.val / 256]!).val[i.val % 256]! := by
      simp [eb, ea, e1, e2, show i.val / 256 < 6 by omega, Nat.mod_lt]
    have b2 : b.val < q := b1 ▸ ht.2 _ (by omega) _ (Nat.mod_lt _ (by omega))
    have c1 : c.val = (secret z)[1280 + i.val]! := by
      rw [secret, nats_get (by omega), ec]; simp [show i5.val = 1280 + i.val by omega]
    have c2 : c.val < q := by
      have : 1280 + i.val < (secret z).length := by simp [secret]; omega
      rw [c1]; exact hq _ (by simp [this])
    step with Mldsa.add_spec b c b2 c2 as ⟨d, d1, d2⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, l], fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · simpa [hback, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show i.val ≠ j by omega)] using hx j hj
    · simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD (l := List.set ..),
        List.getElem?_set_self (show i.val < x.val.val.length by omega), Option.getD_some]
      have : ((Mldsa.vq t.val 6)[i.val / 256]!)[i.val % 256]!.val = b.val := by
        rw [getElem!_pos (Mldsa.vq t.val 6) _ (by omega), getElem!_pos (_ : Fips204.Rq) _ (Nat.mod_lt _ (by omega))]
        simp only [Mldsa.vq, Mldsa.rq, Vector.getElem_ofFn, ← b1, ZMod.val_cast_of_lt b2]
      rw [this, ← c1, val_of_cast d1 d2, ← Nat.cast_add, ZMod.val_natCast]
  · rintro it it' x e ⟨l, hx⟩
    simp only [keygen.Keygen.side_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, nats_ext l (low ▸ hx)⟩

end Refine.Yedoma.Proof.Keygen
