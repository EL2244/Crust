import Refine.GlazeKeygen.Proof.Direct.Blocks
/-! # The sums of one worker in the first program -/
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
open Refine.Pingo.Sto (vget vmut sget aget bang_set)
open ControlFlow

namespace Blk
/-- The sum of the draws in L with j idle members. -/
def gat (k : Held) (I j : ℕ) (L : List ℕ) (e : ℕ) : ℤ := (L.map fun w => if pop (w &&& I) = j then k.val w e else 0).sum
/-- The weight of a draw in the share (b = 0) and in Y. -/
def weight (c : Class) (size b a j : ℕ) : ℤ := if b = 0 then (if a + 1 = c.m then (c.D / (c.m - j) : ℕ) else 0) else c.W size a j
def tot (k : Held) (size I b : ℕ) (L : List ℕ) (e : ℕ) : ℤ := (L.map fun w => weight k.c size b (pop w) (pop (w &&& I)) * k.val w e).sum
theorem gat_snoc (k I j L w e) : gat k I j (L ++ [w]) e = gat k I j L e + if pop (w &&& I) = j then k.val w e else 0 := by simp [gat]
theorem tot_append (k s I b L L' e) : tot k s I b (L ++ L') e = tot k s I b L e + tot k s I b L' e := by simp [tot]
theorem tot_perm (k s I b e) {L L' : List ℕ} (h : L.Perm L') : tot k s I b L e = tot k s I b L' e := (h.map _).sum_eq
theorem gat_zero {k : Held} {I j L} (h : ∀ w ∈ L, pop (w &&& I) ≠ j) (e) : gat k I j L e = 0 :=
  List.sum_eq_zero fun x hx => by obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx; exact if_neg (h w hw)
theorem regroup (k : Held) (s I b a r e) (L : List ℕ) (h : ∀ w ∈ L, pop w = a ∧ pop (w &&& I) < r) :
    ∑ j ∈ Finset.range r, weight k.c s b a j * gat k I j L e = tot k s I b L e := by
  induction L using List.reverseRecOn with
  | nil => simp [gat, tot]
  | append_singleton L w ih =>
    have hw := h w (by simp)
    rw [tot_append, ← ih fun x hx => h x (by simp [hx])]
    simp only [gat_snoc, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range, hw.2, if_true]
    simp [tot, hw.1]
theorem gat_lt {k : Held} {rows sets} (hc : classOf rows sets = some k.c) (hi : k.i < k.c.N) {a} (ha : a < k.c.m) {L} (hL : L.Sublist (k.level a)) (I j e) :
    |gat k I j L e| < 2 ^ 29 := by
  have : gat k I j L e = ((L.filter fun w => pop (w &&& I) = j).map (k.val · e)).sum := by
    clear hL
    induction L with
    | nil => rfl
    | cons w L ih => by_cases c : pop (w &&& I) = j <;> simp [gat, c] at ih ⊢ <;> exact ih
  exact this ▸ level_lt hc hi ha (List.filter_sublist.trans hL) e
theorem exact32 {t : I32} {y : ℤ} (h : t.val ≡ y [ZMOD 2 ^ 32]) (hy : |y| < 2 ^ 31) : t.val = y := by
  obtain ⟨c, hc⟩ := h.dvd
  have := abs_lt.1 hy
  scalar_tac
theorem exact64 {t : I64} {y : ℤ} (h : t.val ≡ y [ZMOD 2 ^ 64]) (hy : |y| < 2 ^ 63) : t.val = y := by
  obtain ⟨c, hc⟩ := h.dvd
  have := abs_lt.1 hy
  scalar_tac
theorem bmod_mod (x : ℤ) (b : ℕ) : x.bmod (2 ^ b) ≡ x [ZMOD 2 ^ b] := by
  have := @Int.bmod_emod x (2 ^ b)
  push_cast at this
  exact this
theorem mul_ok (hw : Words64) (a b : Usize) (n : ℕ) (h : a.val * b.val = n) (hn : n < 2 ^ 60) : (a * b : Result Usize) ⦃ r => r.val = n ⦄ := by
  have := Pingo.Words64.max hw
  step as ⟨r, e⟩; omega
theorem add_ok (hw : Words64) (a b : Usize) (n : ℕ) (h : a.val + b.val = n) (hn : n < 2 ^ 60) : (a + b : Result Usize) ⦃ r => r.val = n ⦄ := by
  have := Pingo.Words64.max hw
  step as ⟨r, e⟩; omega
theorem small {a b : ℕ} (ha : a ≤ 2 ^ 50) (hb : b ≤ 16) : a * b < 2 ^ 60 := (Nat.mul_le_mul ha hb).trans_lt (by norm_num)
theorem polys_le {c : Class} (F : Facts c) : 11 ≤ c.polys ∧ c.polys ≤ 15 ∧ 2 ≤ c.m ∧ c.m ≤ 9 := by
  have := F.sizes; unfold Class.polys Class.m at *; omega
theorem split_at {m s j : ℕ} (h : j < m) : (s * m + j) / m = s ∧ (s * m + j) % m = j :=
  ⟨by rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, zero_add], by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]⟩

/-- For each of count sets and each number of idle members, v holds the sum over the list F of the set. -/
def Sums (v : List Short) (k : Held) (I : ℕ → ℕ) (count : ℕ) (F : ℕ → List ℕ) : Prop :=
  Blocks (fun t e (y : I32) => y.val ≡ gat k (I (t / k.c.m)) (t % k.c.m) (F (t / k.c.m)) e [ZMOD 2 ^ 32]) v k.c.polys (count * k.c.m)
theorem Sums.congr {v k I count F F'} (h : Sums v k I count F) (e : ∀ s < count, F s = F' s) : Sums v k I count F' :=
  h.imp fun t ht _ _ _ g => by rwa [← e _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))]

variable [pingo.Keys] (hw : Words64) {x} {k : Held} (hx : IsClass x k.c)
include hw hx
theorem gather_spec (idle batch : Slice U32) (drawn sums : Slice Short) (L : List ℕ) (I : ℕ → ℕ) (hc : idle.length ≤ 2 ^ 31)
    (hI : ∀ s < idle.length, (idle.val[s]!).val = I s) (hl : batch.length ≤ 16) (hb : ∀ w ∈ nats batch.val, pop w < k.c.m)
    (ld : drawn.length = 16 * k.c.polys)
    (hd : ∀ n < batch.length, ∀ e < 256 * k.c.polys, (at' drawn.val (256 * k.c.polys * n + e)).val = k.val (nats batch.val)[n]! e)
    (hs : Sums sums.val k I idle.length fun _ => L) : rests.gather x idle batch drawn sums ⦃ r => Sums r.val k I idle.length fun _ => L ++ nats batch.val ⦄ := by
  obtain ⟨p1, p2, m1, m2⟩ := polys_le hx.facts
  unfold rests.gather rests.gather_loop0
  step with IsClass.polys hx as ⟨p, ep⟩
  refine index_loop _ (fun s (v : Slice Short) => Sums v.val k I idle.length fun t => if t < s then L ++ nats batch.val else L) _ _ _ _ (by simp)
    (hs.congr fun _ _ => by simp) ?_ ?_
  · rintro s it it' v hs e h
    have hs : s.val < idle.length := by simpa using hs
    simp only [rests.gather_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have : rests.gather_loop0_loop0 ⟨0#usize, batch.len⟩ x idle batch drawn v p s ⦃ r =>
        Sums r.val k I idle.length fun t => if t < s.val + 1 then L ++ nats batch.val else L ⦄ := by
      unfold rests.gather_loop0_loop0
      refine index_loop _ (fun n (v : Slice Short) => Sums v.val k I idle.length fun t => if t < s.val then L ++ nats batch.val else
        if t = s.val then L ++ (nats batch.val).take n else L) _ _ _ _ (by simp) (h.congr fun _ _ => by simp) ?_ ?_
      · rintro n it it' v hn e h
        have hn : n.val < batch.length := by simpa using hn
        have hn' : n.val < (nats batch.val).length := by simpa [nats] using hn
        simp only [rests.gather_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
        step with IsClass.m hx as ⟨m, em⟩
        step with mul_ok hw s m (s.val * k.c.m) (by rw [em]) (small (by omega) (by omega)) as ⟨i1, e1⟩
        step with sget batch n hn as ⟨w, ew⟩
        step with sget idle s hs as ⟨u, eu⟩
        have ew : w.val = (nats batch.val)[n.val] := by rw [ew, getElem!_pos batch.val _ hn]; simp [nats]
        have eu : u.val = I s.val := eu ▸ hI _ hs
        step with size_spec as ⟨j, ej⟩
        rw [UScalar.val_and, eu] at ej
        have hj : j.val < k.c.m := ej ▸ ((pop_and_le ..).trans (min_le_left ..)).trans_lt (hb _ (ew ▸ List.getElem_mem hn'))
        have ht : s.val * k.c.m + j.val + 1 ≤ idle.length * k.c.m := by
          have : (s.val + 1) * k.c.m ≤ idle.length * k.c.m := Nat.mul_le_mul_right _ hs
          rw [add_mul] at this; omega
        have hu : idle.length * k.c.m ≤ 2 ^ 31 * 9 := Nat.mul_le_mul hc m2
        step with add_ok hw i1 j (s.val * k.c.m + j.val) (by rw [e1]) (by omega) as ⟨t, et⟩
        step with mul_ok hw t p ((s.val * k.c.m + j.val) * k.c.polys) (by rw [et, ep]) (small (by omega) (by omega)) as ⟨a, ea⟩
        step with add_ok hw a p ((s.val * k.c.m + j.val + 1) * k.c.polys) (by rw [ea, ep]; ring) (small (by omega) (by omega)) as ⟨b, eb⟩
        have f := h.fits ht
        have ab : a.val ≤ b.val := by rw [ea, eb]; exact Nat.mul_le_mul_right _ (by omega)
        step as ⟨s1, back, h1, _, h3⟩
        have own := one_iff.1 (h.sub _ 1 ht ea eb h1)
        step with mul_ok hw p n (k.c.polys * n.val) (by rw [ep]) (small (by omega) (by omega)) as ⟨c, ec⟩
        have : k.c.polys * n.val ≤ k.c.polys * 15 := Nat.mul_le_mul_left _ (by omega)
        step as ⟨n1, en1⟩
        step with mul_ok hw p n1 (k.c.polys * n.val + k.c.polys) (by rw [ep, en1]; ring) (by omega) as ⟨d, ed⟩
        have : d.val ≤ drawn.length := by omega
        step as ⟨s2, g1, g2⟩
        have l1 : s1.length = k.c.polys := own.1
        step with add_short_spec s1 s2 (by omega) as ⟨s3, l3, v3⟩
        obtain ⟨q1, q2⟩ := split_at (s := s.val) hj
        refine ⟨_, rfl, ?_⟩
        rw [h3, Slice.setSlice!_val]
        refine h.put (S := fun _ e (y : I32) => y.val ≡ gat k (I s.val) j.val (L ++ (nats batch.val).take (n.val + 1)) e [ZMOD 2 ^ 32]) _ 1 ht
          (one_iff.2 ⟨l3.trans l1, fun e he => ?_⟩) ea (fun y hy e he z g => ?_) fun y hy o e he z g => ?_
        · have g := own.2 e he
          simp only [add_zero, q1, q2, lt_irrefl, if_false, if_true] at g
          rw [v3 e (by omega), List.take_succ_eq_append_getElem hn', ← List.append_assoc, gat_snoc, ← ew, if_pos ej.symm, g1,
            at_slice _ _ _ _ (by omega), ec, ← mul_assoc, hd _ hn e he, getElem!_pos (nats batch.val) _ hn', ← ew]
          exact (bmod_mod _ 32).trans (g.add_right _)
        · obtain rfl : y = 0 := by omega
          simpa only [add_zero, q1, q2, lt_irrefl, if_false, if_true] using g
        · dsimp only at g ⊢
          by_cases c : y / k.c.m = s.val
          · have : y % k.c.m ≠ j.val := fun d => by
              have := Nat.div_add_mod y k.c.m
              rw [c, d, mul_comm] at this; omega
            simp only [c, lt_irrefl, if_false, if_true] at g ⊢
            rwa [List.take_succ_eq_append_getElem hn', ← List.append_assoc, gat_snoc, ← ew, ← ej, if_neg (Ne.symm this), add_zero]
          · simpa only [c, if_false] using g
      · rintro it it' v e h
        simp only [rests.gather_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        refine (spec_ok _).2 ⟨_, rfl, h.congr fun t _ => ?_⟩
        rw [List.take_of_length_le (by simp [nats])]
        split_ifs <;> first | rfl | omega
    step with this as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · rintro it it' v e h
    simp only [rests.gather_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun t ht => if_pos (by simpa using ht)⟩
omit hw hx [pingo.Keys] in
theorem clear_spec (v : Slice Short) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.length) : rests.fold_loop0_loop0 ⟨a, b⟩ v ⦃ r =>
    r.length = v.length ∧ ∀ e, (at' r.val e).val = if 256 * a.val ≤ e ∧ e < 256 * b.val then 0 else (at' v.val e).val ⦄ := by
  unfold rests.fold_loop0_loop0
  refine span_loop stepsSize _ (fun j (r : Slice Short) => r.length = v.length ∧
    ∀ e, (at' r.val e).val = if 256 * a.val ≤ e ∧ e < 256 * j then 0 else (at' v.val e).val) _ _ _ _ ⟨rfl, fun e => (if_neg (by omega)).symm⟩ ?_ ?_
  · rintro j it it' r h1 h2 e ⟨l, h⟩
    simp only [rests.fold_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, eu⟩
    refine .inl ⟨_, rfl, by simp [eu, ← l], fun e => ?_⟩
    have := h e
    rw [at'] at this
    rw [eu, at', Slice.set_val_eq, bang_set _ _ _ _ (by simp at l hb; omega)]
    split
    · rw [if_pos (by omega), Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact Nat.mod_lt _ (by decide)), List.getElem_replicate]; rfl
    · rw [this]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e h
    simp only [rests.fold_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [max_eq_right hab] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem fold_spec (a : Usize) (ha : a.val < k.c.m) (ws : Slice I64) (size r : ℕ) (hr : r ≤ k.c.m) (hs : ints ws.val = (range r).map (k.c.W size a.val))
    (own : Slice Short) (out : Slice Ints) (g A : ℕ → ℕ → ℤ) (ho : Blocks (fun j e (y : I32) => y.val = g j e) own.val k.c.polys k.c.m)
    (hA : Blocks (fun b e (y : I64) => y.val ≡ A b e [ZMOD 2 ^ 64]) out.val k.c.polys 2) : rests.fold x a ws own out ⦃ own' out' =>
      Blocks (fun j e (y : I32) => y.val = if j < r then 0 else g j e) own'.val k.c.polys k.c.m ∧
      Blocks (fun b e (y : I64) => y.val ≡ A b e + ∑ j ∈ Finset.range r, weight k.c size b a.val j * g j e [ZMOD 2 ^ 64]) out'.val k.c.polys 2 ⦄ := by
  have F := hx.facts
  obtain ⟨p1, p2, m1, m2⟩ := polys_le F
  have lw : ws.val.length = r := by simpa [ints] using congrArg List.length hs
  unfold rests.fold rests.fold_loop0
  step with IsClass.polys hx as ⟨p, ep⟩
  step as ⟨a1, ea⟩
  step with IsClass.m hx as ⟨m, em⟩
  refine index_loop _ (fun n (y : Slice Short × Slice Ints) => Blocks (fun j e (y : I32) => y.val = if j < n then 0 else g j e) y.1.val k.c.polys k.c.m ∧
    Blocks (fun b e (y : I64) => y.val ≡ A b e + ∑ j ∈ Finset.range n, weight k.c size b a.val j * g j e [ZMOD 2 ^ 64]) y.2.val k.c.polys 2) _ _ _ _ (by simp)
    ⟨ho.imp fun _ _ _ _ _ h => by simpa using h, hA.imp fun _ _ _ _ _ h => by simpa using h⟩ ?_ ?_
  · rintro j it it' ⟨v, o⟩ hj e ⟨h1, h2⟩
    have hj : j.val < r := by simpa [lw] using hj
    dsimp only at h1 h2
    simp only [rests.fold_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    have : (if decide (a1 = m) = true then do
        let i ← x.scale
        let i1 ← x.m
        let i2 ← i1 - j
        i / UScalar.hcast .I64 i2
      else ok 0#i64 : Result I64) ⦃ s => s.val = weight k.c size 0 a.val j.val ⦄ := by
      rw [weight, if_pos rfl]
      split
      · rename_i c
        have c : a.val + 1 = k.c.m := by simp [UScalar.eq_equiv] at c; omega
        step with IsClass.scale hx as ⟨d, ed⟩
        step with IsClass.m hx as ⟨m', em'⟩
        step as ⟨u, eu⟩
        have hu : (UScalar.hcast .I64 u).val = (k.c.m - j.val : ℕ) := by
          rw [UScalar.hcast_val_eq, eu, em']; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
        step as ⟨z, ez⟩
        rw [if_pos c, ez, hu, ed]; rfl
      · rename_i c
        have c : ¬ a.val + 1 = k.c.m := by simp [UScalar.eq_equiv] at c; omega
        rw [if_neg c]; exact (spec_ok _).2 rfl
    step with this as ⟨sp, es⟩
    have lo : o.length = 2 * k.c.polys := h2.1
    step as ⟨s, back, a1, _, a3⟩
    have hj' : j.val + 1 ≤ k.c.m := by omega
    have f := h1.fits hj'
    step with mul_ok hw j p (j.val * k.c.polys) (by rw [ep]) (small (by omega) (by omega)) as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    step with mul_ok hw i1 p ((j.val + 1) * k.c.polys) (by rw [ep, ei1]) (small (by omega) (by omega)) as ⟨i2, ei2⟩
    have ab : i.val ≤ i2.val := by rw [ei, ei2]; exact Nat.mul_le_mul_right _ (by omega)
    step as ⟨s1, b1, _⟩
    have src := one_iff.1 (h1.sub _ 1 hj' ei ei2 b1)
    have one := one_iff.1 (h2.sub 0 1 (by omega) (by simp) (by simp [ep]) a1)
    have ls : s.length = k.c.polys := one.1
    have ls1 : s1.length = k.c.polys := src.1
    step with add_times_spec s sp s1 (by omega) as ⟨s2, l2, v2⟩
    have mid : Blocks (fun b e (y : I64) => y.val ≡ A b e + ∑ j ∈ Finset.range (if b = 0 then j.val + 1 else j.val), weight k.c size b a.val j * g j e [ZMOD 2 ^ 64])
        (back s2).val k.c.polys 2 := by
      rw [a3]
      refine h2.put (S := fun _ e (y : I64) => y.val ≡ A 0 e + ∑ j ∈ Finset.range (j.val + 1), weight k.c size 0 a.val j * g j e [ZMOD 2 ^ 64]) 0 1 (by omega)
        (one_iff.2 ⟨l2.trans ls, fun e he => ?_⟩) (by simp) (fun y hy e he z g => ?_) fun y hy o e he z g => ?_
      · rw [v2 e (by omega), src.2 e he, add_zero, if_neg (lt_irrefl _), es, Finset.sum_range_succ, ← add_assoc, mul_comm (g _ _)]
        exact (bmod_mod _ 64).trans ((one.2 e he).add_right _)
      · obtain rfl : y = 0 := by omega
        exact g
      · rwa [if_neg (by omega)]
    have lb : (back s2).length = 2 * k.c.polys := mid.1
    step as ⟨s3, back1, c1, c2, c3⟩
    step with sget ws j (by omega) as ⟨u, eu⟩
    have eu : u.val = k.c.W size a.val j.val := by
      have := congrArg (·[j.val]?) hs
      simp only [ints, List.getElem?_map, List.getElem?_eq_getElem (show j.val < ws.val.length by omega), List.getElem?_range hj, Option.map_some,
        Option.some.injEq] at this
      rw [eu, getElem!_pos _ _ (by omega)]; exact this
    step with mul_ok hw j p (j.val * k.c.polys) (by rw [ep]) (small (by omega) (by omega)) as ⟨i4, ei4⟩
    step as ⟨i5, ei5⟩
    step with mul_ok hw i5 p ((j.val + 1) * k.c.polys) (by rw [ep, ei5]) (small (by omega) (by omega)) as ⟨i6, ei6⟩
    have ab : i4.val ≤ i6.val := by omega
    step as ⟨s4, d1, _⟩
    have src := one_iff.1 (h1.sub _ 1 hj' ei4 ei6 d1)
    have two := one_iff.1 (mid.sub (s := s3.val) 1 1 (by omega) (i := p.val) (by simp [ep]) rfl (by
      rw [c1, List.slice, List.take_of_length_le (by simp at lb ⊢; omega)]))
    have ls3 : s3.length = k.c.polys := two.1
    have ls4 : s4.length = k.c.polys := src.1
    step with add_times_spec s3 u s4 (by omega) as ⟨s5, l5, v5⟩
    step with mul_ok hw j p (j.val * k.c.polys) (by rw [ep]) (small (by omega) (by omega)) as ⟨i7, ei7⟩
    step as ⟨i8, ei8⟩
    step with mul_ok hw i8 p ((j.val + 1) * k.c.polys) (by rw [ep, ei8]) (small (by omega) (by omega)) as ⟨i9, ei9⟩
    step with clear_spec v i7 i9 (by omega) (by rw [ei9]; exact f) as ⟨v', l', z'⟩
    refine ⟨_, rfl, ⟨l'.trans h1.1, fun y hy e he => ?_⟩, ?_⟩
    · dsimp only
      rw [z', ei7, ei9, h1.2 y hy e he]
      rcases lt_trichotomy y j.val with c | rfl | c
      · have : (y + 1) * k.c.polys ≤ j.val * k.c.polys := Nat.mul_le_mul_right _ c
        rw [add_mul] at this
        rw [if_neg (by omega), if_pos c, if_pos (by omega)]
      · rw [if_pos (by rw [add_mul]; omega), if_pos (by omega)]
      · have : (j.val + 1) * k.c.polys ≤ y * k.c.polys := Nat.mul_le_mul_right _ c
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · dsimp only
      rw [c3]
      refine mid.put (S := fun _ e (y : I64) => y.val ≡ A 1 e + ∑ j ∈ Finset.range (j.val + 1), weight k.c size 1 a.val j * g j e [ZMOD 2 ^ 64]) 1 1 (by omega)
        (one_iff.2 ⟨l5.trans ls3, fun e he => ?_⟩) (by simp [ep]) (fun y hy e he z g => ?_) fun y hy o e he z g => ?_
      · rw [v5 e (by omega), src.2 e he, add_zero, if_neg (lt_irrefl _), eu, Finset.sum_range_succ, ← add_assoc, mul_comm (g _ _)]
        exact (bmod_mod _ 64).trans ((two.2 e he).add_right _)
      · obtain rfl : y = 0 := by omega
        exact g
      · rwa [if_pos (by omega)] at g
  · rintro it it' ⟨v, o⟩ e h
    simp only [rests.fold_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    simp only [Slice.len_val, Slice.length, lw] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Blk

end Refine.GlazeKeygen
