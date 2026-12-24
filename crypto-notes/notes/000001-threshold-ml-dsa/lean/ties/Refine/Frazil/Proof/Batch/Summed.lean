import Refine.Frazil.Proof.Batch.Added
import Refine.Frazil.Proof.Batch.Forms
import Refine.SeedEngine.Proof.Gr.Weights
/-! # The points of a part under (D) or (A) -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Layout)
open seed_engine.program (Wire Public)
open seed_engine.run (Run)
open Refine.SeedEngine.Proof (two_pow_G)
open Refine.SeedEngine.Proof.Gr (add64 mul64 sub64)
open Refine.Frazil.Proof
variable {p : Profile} {o : Order} {m count : ℕ}

theorem shift_spec (f : U64) (i : Usize) (hf : f.val ≤ 2) (hi : i.val ≤ 8) : (f <<< i : Result U64) ⦃ r => r.val = f.val * 2 ^ i.val ∧ r.val ≤ 512 ⦄ := by
  have : f.val * 2 ^ i.val ≤ 2 * 2 ^ 8 := Nat.mul_le_mul hf (Nat.pow_le_pow_right (by norm_num) hi)
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]
  omega
theorem sum_next {α R : Type} [AddCommMonoid R] (l : List α) (f : ℕ → α → R) {k : ℕ} (h : k < l.length) :
    ((l.take (k + 1)).mapIdx f).sum = ((l.take k).mapIdx f).sum + f k l[k] := by
  rw [take_next _ h, List.mapIdx_append]; simp [h.le]
/-- The first plane, lent and given back. -/
theorem first_plane (x : Slice U64) (c : Usize) (hc : c.val = count) (hx : x.val.length = m * count) (hm : 0 < m) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut ⟨c⟩ x ⦃ s back => s.val.length = count ∧ ∀ u d, Plus s.val u.val d →
      (back u).val.length = m * count ∧ ∀ n ≤ 64, ∀ i < count, laneG m n count (back u).val i = laneG m n count x.val i + (d i : GR m n) ⦄ := by
  have le : count ≤ m * count := Nat.le_mul_of_pos_left _ hm
  step as ⟨s, back, hs, ls, hback⟩
  refine ⟨hc ▸ ls, fun u d h => ?_⟩
  have ins := Plus.inside (a := 0) (b := count) (x := x.val) (by omega) (hc ▸ hs ▸ h)
  rw [← hback] at ins
  exact ⟨ins.1.trans hx, fun n hn i hi => Plus.first (by simpa using ins) hx hm hn hi⟩

theorem add_sum_spec (r : Run) (x : batch.levers.Added) (top : Slice Lift) (k : Usize) (f : U64) (into : Slice U64) (hm : Degree m) (hk : k.val = m)
    (hc : 0 < count ∧ count % 64 = 0) (hf : f.val ≤ 2) (hx : x.shown.val.length ≤ 8) (hs : ∀ e ∈ x.shown.val, count ≤ 64 * (packedBits r.store.publics e).length)
    (hl : ∀ l ∈ top.val, Holds r m count l) (ht : into.val.length = m * count) :
    batch.levers.add_sum r x top k f into ⦃ res out => out.val.length = m * count ∧ if OddIn r top.val then res = .Err .Test else
      res = .Ok () ∧ ∀ n, 1 ≤ n → n ≤ 64 → ∀ i < count, laneG m n count out.val i = laneG m n count into.val i + (f.val : GR m n) *
        ((x.shown.val.mapIdx fun c e => 2 ^ c * bitIn m n r.store.publics e i).sum +
          2 ^ x.shown.val.length * (top.val.mapIdx fun c l => 2 ^ min c 1 * lifted r m n count l i).sum) ⦄ := by
  have m0 : 0 < m := by rcases hm with e | e | e <;> omega
  unfold batch.levers.add_sum batch.levers.add_sum_loop0 batch.levers.add_sum_loop1
  step as ⟨c, hc'⟩
  have hc' : c.val = count := by rw [hc', hk]; simp [ht, Nat.mul_div_cancel_left _ m0]
  step with shift_spec f x.shown.len hf (by simpa using hx) as ⟨above, ha, ha'⟩
  refine spec_bind (index_loop _ (fun j (y : Slice U64) => y.val.length = m * count ∧ ∀ n ≤ 64, ∀ i < count, laneG m n count y.val i =
      laneG m n count into.val i + (f.val : GR m n) * ((x.shown.val.take j).mapIdx fun c e => 2 ^ c * bitIn m n r.store.publics e i).sum)
    (fun y : Slice U64 => y.val.length = m * count ∧ ∀ n ≤ 64, ∀ i < count, laneG m n count y.val i =
      laneG m n count into.val i + (f.val : GR m n) * (x.shown.val.mapIdx fun c e => 2 ^ c * bitIn m n r.store.publics e i).sum) _ _ _ (by simp)
    ⟨ht, by simp⟩ ?_ ?_) ?_
  · intro j it it' y hj nx ⟨ly, e⟩
    have hj : j.val < x.shown.val.length := by simpa using hj
    have he := hs _ (List.getElem_mem hj)
    simp only [batch.levers.add_sum_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step with first_plane y c hc' ly m0 as ⟨s, back, ls, hback⟩
    step as ⟨e', he'⟩
    subst he'
    step with public_bits_spec r _ (packedBits_lt (List.ne_nil_of_length_pos (show 0 < (packedBits r.store.publics x.shown.val[j.val]).length by omega))) as ⟨b, hb⟩
    step with shift_spec f j hf (by omega) as ⟨w, hw, _⟩
    step with add_bits_spec s b w (ls ▸ hc.2) (by rw [ls, hb]; exact he) as ⟨u, hu⟩
    refine ⟨_, rfl, (hback u _ hu).1, fun n hn i hi => ?_⟩
    rw [(hback u _ hu).2 n hn i hi, e n hn i hi, sum_next _ _ hj, hw, hb, bitIn]
    push_cast
    ring
  · intro it it' y nx e
    simp only [batch.levers.add_sum_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using e⟩
  intro y ⟨ly, e0⟩
  refine index_loop _ (fun j (s : Slice U64 × core.result.Result Unit seed_engine.Abort) => s.1.val.length = m * count ∧
    if OddIn r (top.val.take j) then s.2 = .Err .Test else s.2 = .Ok () ∧ ∀ n, 1 ≤ n → n ≤ 64 → ∀ i < count,
      laneG m n count s.1.val i = laneG m n count y.val i + (above.val : GR m n) * ((top.val.take j).mapIdx fun c l => 2 ^ min c 1 * lifted r m n count l i).sum)
    _ _ _ _ (by simp) ⟨ly, by simp [oddIn_nil]⟩ ?_ ?_
  · rintro i it it' ⟨z, res⟩ hi nx ⟨lz, e⟩
    have hi : i.val < top.val.length := by simpa using hi
    dsimp only at lz e
    simp only [batch.levers.add_sum_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, at_slice top i hi]
    refine spec_bind (show (if i = 0#usize then ok above else 2#u64 * above) ⦃ w => w.val = above.val * 2 ^ min i.val 1 ⦄ by
      split
      · simp [*]
      · step as ⟨w, hw⟩
        rw [hw, min_eq_right (by scalar_tac)]; simp; omega) fun w hw => ?_
    simp only [batch.add_after, take_next _ hi, oddIn_append]
    split_ifs at e with c
    · subst e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, lz, by rw [if_pos (Or.inl c)]⟩
    · obtain ⟨rfl, e⟩ := e
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with add_spec r _ _ z hm hc.1 (hl _ (List.getElem_mem hi)) lz as ⟨res, out, lo, h⟩
      refine ⟨_, rfl, lo, ?_⟩
      split_ifs at h with d
      · rw [if_pos (Or.inr d)]; exact h
      · rw [if_neg (not_or.2 ⟨c, d⟩)]
        refine ⟨h.1, fun n n1 hn j hj => ?_⟩
        rw [h.2 n n1 hn j hj, e n n1 hn j hj, ← take_next _ hi, sum_next _ _ hi, hw]
        push_cast
        ring
  · rintro it it' ⟨z, res⟩ nx ⟨lz, e⟩
    simp only [batch.levers.add_sum_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    simp only [Slice.len_val, Slice.length, List.take_length] at e
    refine ⟨_, rfl, lz, ?_⟩
    split_ifs at e ⊢
    · exact e
    · refine ⟨e.1, fun n n1 hn j hj => ?_⟩
      rw [e.2 n n1 hn j hj, e0 n hn j hj, ha]
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
      push_cast
      ring

theorem sub_pieces_spec (r : Run) (row : Tabled p) (me s : Usize) (x : batch.levers.Added) (f : U64) (into : Slice U64) (hme : me.val < p.n.val)
    (hs : s.val < p.slots.val) (hc : 0 < count ∧ count % 64 = 0) (hf : f.val ≤ 2) (hx : x.pieces.val.length ≤ 8 * p.n.val)
    (hb : ∀ u ∈ x.pieces.val.zipIdx, u.2 % p.n.val ≠ me.val → count ≤ 64 * (packedBits r.store.values u.1).length) (ht : into.val.length = deg p * count) :
    batch.levers.sub_pieces r p (me, s) x f into ⦃ out => out.val.length = deg p * count ∧ ∀ n ≤ 64, ∀ i < count,
      laneG (deg p) n count out.val i = laneG (deg p) n count into.val i - (f.val : GR (deg p) n) * (x.pieces.val.mapIdx fun c u =>
        if c % p.n.val = me.val then 0 else 2 ^ (c / p.n.val) * phi (pointG (deg p) n) (inG (deg p) n (slotAt p s.val)) (2 ^ (c % p.n.val)) me.val *
          bitIn (deg p) n r.store.values u i).sum ⦄ := by
  have := row.sizes
  have := row.late_eq
  have dg := row.deg_le
  have dg' := row.degree.2
  have p8 : 2 ^ deg p ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) dg.2.1
  unfold batch.levers.sub_pieces batch.levers.sub_pieces_loop
  refine index_loop _ (fun j (y : Slice U64) => y.val.length = deg p * count ∧ ∀ n ≤ 64, ∀ i < count,
      laneG (deg p) n count y.val i = laneG (deg p) n count into.val i - (f.val : GR (deg p) n) * ((x.pieces.val.take j).mapIdx fun c u =>
        if c % p.n.val = me.val then 0 else 2 ^ (c / p.n.val) * phi (pointG (deg p) n) (inG (deg p) n (slotAt p s.val)) (2 ^ (c % p.n.val)) me.val *
          bitIn (deg p) n r.store.values u i).sum) _ _ _ _ (by simp) ⟨ht, by simp⟩ ?_ ?_
  · intro k it it' y hk nx ⟨ly, e⟩
    have hk : k.val < x.pieces.val.length := by simpa using hk
    have lt := Nat.mod_lt k.val (show 0 < p.n.val by omega)
    simp only [batch.levers.sub_pieces_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩
    split
    · have ne : k.val % p.n.val ≠ me.val := by scalar_tac
      have he : count ≤ 64 * (packedBits r.store.values x.pieces.val[k.val]).length :=
        hb (_, k.val) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk)) ne
      step with small_on row as ⟨sm, hsm⟩
      step as ⟨a', ha'⟩
      refine spec_bind (show (1#u32 <<< a' : Result U32) ⦃ y => y.val = 2 ^ a'.val ⦄ by
        step as ⟨y, hy, _⟩
        rw [hy, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by rw [U32.size, U32.numBits]; exact Nat.pow_lt_pow_right (by norm_num) (by simp; omega))]) fun U hU => ?_
      have cast : (UScalar.cast .U8 me).val = me.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 8; omega)
      simp only [lift, bind_tc_ok]
      step as ⟨z, hz⟩
      step with slot_on s row hs as ⟨t, ht', _⟩
      refine spec_bind ((SeedEngine.Proof.Gr.inG_holds.2.2.2 _ _ hsm).2.2.2 p.n.val U z t 0#usize dg.2.2 (hU ▸ Nat.pow_lt_pow_right (by norm_num) (by omega))
        (by rw [ht', slotAt]; split <;> omega) |>.1 (by omega)) fun g hg => ?_
      step as ⟨q, hq⟩
      step with shift_spec f q hf (by rw [hq]; exact Nat.div_le_of_le_mul (by omega)) as ⟨w, hw, _⟩
      simp only [core.num.U64.wrapping_neg, bind_tc_ok]
      step as ⟨u', hu'⟩
      subst hu'
      refine spec_bind (show Run.known_bits r x.pieces.val[k.val] ⦃ b => b.val = packedBits r.store.values x.pieces.val[k.val] ⦄ from
        packedBits_spec _ _ (packedBits_lt (List.ne_nil_of_length_pos (by omega)))) fun b hb' => ?_
      step with small_on row as ⟨sm', hsm'⟩
      step with add_planes_spec (m := deg p) (count := count) y b sm'.m g _ ⟨hsm'.2.1, by omega, by omega⟩ ly hc.2 (hb' ▸ he) as ⟨u, lu, hu⟩
      refine ⟨_, rfl, lu, fun n hn i hi => ?_⟩
      have neg : (((⟨-w.bv⟩ : U64).val : ℕ) : GR (deg p) n) = -(w.val : ℕ) := by
        have := sub64 (two_pow_G (deg p) hn) 0#u64 w
        simpa [core.num.U64.wrapping_sub, UScalar.wrapping_sub] using this
      rw [hu n hn i hi, e n hn i hi, sum_next _ _ hk, if_neg ne, hg.2 n hn, neg, hw, hq]
      beta_reduce
      rw [phiG, phi, hU, ha', hz, cast, ht', hb', bitIn]
      simp only [pointG]
      push_cast
      ring
    · refine (spec_ok _).2 ⟨_, rfl, ly, fun n hn i hi => ?_⟩
      rw [e n hn i hi, sum_next _ _ hk, if_pos (by scalar_tac), add_zero]
  · intro it it' y nx e
    simp only [batch.levers.sub_pieces_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using e⟩

theorem added_at (l : Nonces) (a : Usize) (ha : a.val < 2) :
    Array.index_usize l.added a ⦃ x => x.shown.val = shownOf l a.val ∧ x.pieces.val = piecesOf l a.val ⦄ := by
  step as ⟨x, hx⟩
  have : a.val < l.added.val.length := by rw [l.added.property]; exact ha
  rw [hx, shownOf, piecesOf, List.getElem?_eq_getElem this]
  exact ⟨rfl, rfl⟩
theorem form_spec (r : Run) (row : Tabled p) (me s a : Usize) (l : Nonces) (into : Slice U64) (hme : me.val < p.n.val) (hr : r.me = me)
    (hs : s.val < p.slots.val) (ha : a.val < 2) (hcount : count = places a.val * tries p o s.val) (hc : 0 < count)
    (shape : if shownOf l a.val = [] then (ofNonces l a.val).length = 5 + a.val else
      (shownOf l a.val).length = 5 + a.val ∧ (piecesOf l a.val).length = (5 + a.val) * p.n.val)
    (hl : ∀ x ∈ ofNonces l a.val, Holds r (deg p) count x) (h1 : ∀ e ∈ shownOf l a.val, count ≤ 64 * (packedBits r.store.publics e).length)
    (h2 : ∀ u ∈ (piecesOf l a.val).zipIdx, u.2 % p.n.val ≠ me.val → count ≤ 64 * (packedBits r.store.values u.1).length)
    (ht : into.val.length = deg p * count) :
    batch.levers.form r p (me, s) (l, a) into ⦃ res out => out.val.length = deg p * count ∧ if OddIn r (ofNonces l a.val) then res = .Err .Test else
      res = .Ok () ∧ ∀ n, 1 ≤ n → n ≤ 64 → ∀ i < count, laneG (deg p) n count out.val i = laneG (deg p) n count into.val i + levered p o r n (l, s.val) a.val i ⦄ := by
  have dg := row.deg_le
  have hh := half_le p
  have c64 : count % 64 = 0 := by rw [hcount, places]; split <;> omega
  have e : (UScalar.cast_fromBool .U64 (decide (Pulls p 1))).val = half p := by unfold half; split <;> simp [*]
  unfold batch.levers.form batch.levers.width
  simp only [pulls_half, bind_tc_ok, lift]
  generalize UScalar.cast_fromBool .U64 (decide (Pulls p 1)) = h at e
  step as ⟨w, hw⟩
  have hw : w.val = 4 + a.val := by simpa using hw
  step with small_on row as ⟨sm, hsm⟩
  have em := hsm.2.1
  step as ⟨c, hc'⟩
  have hc' : c.val = count := by rw [hc', em]; simp [ht, Nat.mul_div_cancel_left _ (show 0 < deg p by omega)]
  step as ⟨f, hf⟩
  have f2 : f.val = 2 ^ half p ∧ f.val ≤ 2 := by rcases (show half p = 0 ∨ half p = 1 by omega) with z | z <;> simp [hf, e, z]
  clear hf
  obtain ⟨hf, f2⟩ := f2
  step with added_at l a ha as ⟨x, x1, x2⟩
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok, x1, List.isEmpty_iff]
  split
  · rename_i none
    rw [if_pos none] at shape
    step with lifts_at l a ha as ⟨v, hv⟩
    rw [dval] at hv
    step as ⟨b, hb, _⟩
    have hb : b.val = (ofNonces l a.val).take (4 + a.val) := by simpa [List.slice, hw, hv] using hb
    have lt : 4 + a.val < (ofNonces l a.val).length := by omega
    have rest : (ofNonces l a.val).drop (4 + a.val) = [(ofNonces l a.val)[4 + a.val]] := by
      rw [List.drop_eq_getElem_cons lt, List.drop_of_length_le (by omega)]
    have odd : OddIn r (ofNonces l a.val) ↔ OddIn r b.val ∨ OddIn r [(ofNonces l a.val)[4 + a.val]] := by rw [← oddIn_append, hb, ← rest, List.take_append_drop]
    step with add_number_spec r b f into row.degree.1 hc (by rw [hb, List.length_take]; omega) (fun y hy => hl y (List.mem_of_mem_take (hb ▸ hy))) ht as ⟨res, y, ly, k⟩
    simp only [odd]
    split_ifs at k with o₁
    · subst k
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
      exact ⟨ly, by rw [if_pos (Or.inl o₁)]⟩
    obtain ⟨rfl, k⟩ := k
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with lifts_at l a ha as ⟨v', hv'⟩
    rw [dval] at hv'
    step as ⟨g, hg⟩
    have hg : g = (ofNonces l a.val)[4 + a.val] := by simp only [hg, hv', hw]
    step as ⟨i1, e1⟩
    step with shift_spec f w f2 (by omega) as ⟨i2, e2, _⟩
    step with add_spec r g _ y row.degree.1 hc (hg ▸ hl _ (List.getElem_mem lt)) ly as ⟨res, z, lz, k'⟩
    rw [hg] at k'
    split_ifs at k' with o₂
    · subst k'
      simp only [bind_tc_ok, passed_on, spec_ok]
      exact ⟨lz, by rw [if_pos (Or.inr o₂)]⟩
    obtain ⟨rfl, k'⟩ := k'
    simp only [bind_tc_ok]
    step with first_plane z c hc' lz (by omega) as ⟨s', back, ls, hback⟩
    step with add_fixed_spec s' h as ⟨u, hu⟩
    refine ⟨(hback u _ hu).1, (if_neg (not_or.2 ⟨o₁, o₂⟩)).mpr fun n n1 hn i hi => ?_⟩
    rw [(hback u _ hu).2 n hn i hi, k' n n1 hn i hi, k n n1 hn i hi, sub64 (two_pow_G _ hn), levered, if_pos none, ← hcount, rest, hb, e1, e2, hf, hw, e,
      Nat.cast_sub (by simpa using hh)]
    simp only [binary, List.mapIdx_cons, List.mapIdx_nil, List.sum_cons, List.sum_nil]
    push_cast
    ring
  · rename_i some
    rw [if_neg some] at shape
    step with added_at l a ha as ⟨x', y1, y2⟩
    step with lifts_at l a ha as ⟨v, hv⟩
    step with add_sum_spec r x' v.deref sm.m f into row.degree.1 em ⟨hc, c64⟩ f2 (by rw [y1]; omega) (y1 ▸ h1) (hv ▸ hl) ht as ⟨res, y, ly, k⟩
    rw [hv, y1] at k
    split_ifs at k with o₁
    · subst k
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
      exact ⟨ly, by rw [if_pos o₁]⟩
    obtain ⟨rfl, k⟩ := k
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with added_at l a ha as ⟨x'', z1, z2⟩
    step with sub_pieces_spec (count := count) r row me s x'' f y hme hs ⟨hc, c64⟩ f2 (by rw [z2, shape.2]; exact Nat.mul_le_mul_right _ (by omega)) (z2 ▸ h2) ly as ⟨z, lz, k'⟩
    step with first_plane z c hc' lz (by omega) as ⟨s', back, ls, hback⟩
    step with shift_spec f w f2 (by omega) as ⟨i2, e2, _⟩
    step with add_fixed_spec s' _ as ⟨u, hu⟩
    refine ⟨(hback u _ hu).1, (if_neg o₁).mpr fun n n1 hn i hi => ?_⟩
    rw [(hback u _ hu).2 n hn i hi, k' n hn i hi, k n n1 hn i hi, sub64 (two_pow_G _ hn), levered, if_neg some, addedAt, ← hcount, z2, e2, hf, hw, e, hr]
    push_cast
    ring

end Refine.Frazil.Batch
