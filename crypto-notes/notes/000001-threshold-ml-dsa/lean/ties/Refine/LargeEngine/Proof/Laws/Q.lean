import Refine.LargeEngine.Proof.Laws.Q.Rows
import Refine.LargeEngine.Proof.Laws.Small
import Refine.SeedEngine.Proof.Hash.Residues
import Refine.SeedEngine.Proof.Wire.Put
import Refine.SeedEngine.Proof.Wire.Take
/-! # Residues meet the laws -/
noncomputable section
namespace Refine.LargeEngine.Proof.OnQ
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof Turns
open large_engine.base.Q.Insts

theorem whole_range {T : Type} (out : Slice T) (n : Usize) (h : out.val.length = n.val) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) out { «end» := n } ⦃ s back =>
      s.val = out.val ∧ ∀ y : Slice T, y.val.length = n.val → (back y).val = y.val ⦄ := by
  step as ⟨s, back, h1, h2, h3⟩
  refine ⟨by rw [h1]; exact List.take_of_length_le (by simp; omega), fun y hy => ?_⟩
  rw [h3]
  simp [List.setSlice!, h, hy]
theorem listed {l : List U32} {v : List ℕ} {n : ℕ} (e : nats l = v) (hn : v.length = n) (h : ∀ x ∈ v, x < q) :
    Plane .Q n l fun i => (v.getD i 0 : ℕ) := by
  subst e hn
  refine plane (by simp) fun i hi => ⟨?_, by rw [nats_getD, Int.cast_natCast]⟩
  rw [← nats_getD, List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)

theorem fill (out : Slice U32) (count : Usize) (v s) (hl : out.val.length = wordsFor .Q count.val) (hv : IsScalar .Q v s) :
    Large_engineBaseBaseU32.fill out count v ⦃ r => Plane .Q count.val r.val fun _ => s ⦄ := by
  rw [words_eq] at hl
  unfold Large_engineBaseBaseU32.fill
  refine spec_bind (whole_range out count hl) ?_
  rintro ⟨x, back⟩ ⟨hx, hb⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (core.slice.Slice.fill.spec _ x _ ((spec_ok _).2 rfl)) fun y hy => (spec_ok _).2 ?_
  have e : y.val = List.replicate count.val (UScalar.cast .U32 v) := by rw [hy.2, ← hl, ← hx]
  rw [hb y (by simp [e]), e]
  refine plane (by simp) fun i hi => ?_
  rw [getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]; exact cast_is hv
theorem draw (st s) (out : Slice U32) (count bits : Usize) (v s') (hs : From st s) (hl : out.val.length = wordsFor .Q count.val)
    (e : drawPlane .Q bits.val count.val s = some (v, s')) :
    Large_engineBaseBaseU32.draw st out count bits ⦃ st' r => From st' s' ∧ Plane .Q count.val r.val fun i => (v.getD i 0 : ℕ) ⦄ := by
  rw [words_eq] at hl
  obtain ⟨⟨l, j⟩, e1, e'⟩ := Option.map_eq_some_iff.1 e
  clear e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  have e : manyBelowQ s.1 count.val s.2 = some (l, j) := e1
  have ⟨h1, h2, _⟩ := manyBelowQ_facts e
  unfold Large_engineBaseBaseU32.draw
  refine spec_bind (whole_range out count hl) ?_
  rintro ⟨x, back⟩ ⟨hx, hb⟩
  refine spec_bind (residues_spec st x hs (by rw [hx, hl]; exact e)) ?_
  rintro ⟨st', y⟩ ⟨hy, hs'⟩
  refine (spec_ok _).2 ⟨hs', ?_⟩
  rw [hb y (by rw [← nats_length, hy, h1])]
  exact listed hy h1 h2
theorem encode (W : Words64) (out : alloc.vec.Vec U8) (x : Slice U32) (count bits : Usize) (hw : Width .Q bits.val) (hc : count.val < 2 ^ 52)
    (ho : out.val.length < 2 ^ 60) (hl : count.val ≤ per .Q * x.val.length) (hx : Reduced .Q x.val) :
    Large_engineBaseBaseU32.encode out x count bits ⦃ r =>
      bytes r.val = bytes out.val ++ pack bits.val ((List.range count.val).map fun i => lane .Q x.val i % 2 ^ bits.val) ⦄ := by
  have hw : bits.val = 23 := hw
  simp only [per, one_mul] at hl
  unfold Large_engineBaseBaseU32.encode
  step as ⟨s, h1, h2⟩
  have h2 : s.val.length = count.val := h2
  have h3 : ∀ i (h : i < s.val.length), s.val[i].val = lane .Q x.val i := fun i h => by
    rw [lane_eq, getElem!_pos _ _ (by omega)]; simp [h1, List.slice]
  have h4 : ∀ i, lane .Q x.val i < 2 ^ 23 := fun i => lt_trans (hx i) (by decide)
  refine spec_mono (put_values_spec W out s 23#usize ho (by omega) (by simp) fun y hy => ?_) fun r hr => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [h3]; exact h4 i
  · rw [hr, hw]
    congr 2
    exact List.ext_getElem (by simp [h2]) fun i h h' => by
      simp only [nats, List.getElem_map, List.getElem_range, h3, Nat.mod_eq_of_lt (h4 i)]
theorem beyond (out : Slice U32) (count : Usize) (hl : out.val.length = count.val) (h : ∀ i < count.val, (out.val[i]!).val < 2 ^ 23) :
    Large_engineBaseBaseU32.decode_loop ⟨0#usize, count⟩ out 0#u32 ⦃ r => (r.val = 0 ↔ ∀ i < count.val, (out.val[i]!).val < q) ⦄ := by
  unfold Large_engineBaseBaseU32.decode_loop
  refine index_loop _ (fun k (s : U32) => s.val = 0 ↔ ∀ i < k, (out.val[i]!).val < q) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    simp only [Large_engineBaseBaseU32.decode_loop.body, e, bind_tc_ok, lift]
    have hq : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
    step as ⟨m, em⟩
    step as ⟨v, ev⟩
    step as ⟨y, ey⟩
    refine ⟨_, rfl, ?_⟩
    have lt := h i.val hi
    have ev' : v.val = (out.val[i.val]!).val := by rw [ev, getElem!_pos _ _ (by omega)]
    have key : y.val = 0 ↔ (out.val[i.val]!).val < q := by
      rw [ey, core.num.U32.wrapping_sub_val_eq, Nat.shiftRight_eq_div_pow]
      simp only [q, UScalarTy.numBits, UScalar.size] at lt ⊢
      omega
    rw [UScalar.val_or, Nat.or_eq_zero_iff, hs, key]
    exact ⟨fun c k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (c.1 k) fun e => e ▸ c.2, fun c => ⟨fun k hk => c k (by omega), c _ (by omega)⟩⟩
  · intro it it' s e hs
    simp only [Large_engineBaseBaseU32.decode_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hs⟩
theorem decode (W : Words64) (b : Slice U8) (out : Slice U32) (count bits : Usize) (hc : count.val < 2 ^ 52)
    (hl : out.val.length = wordsFor .Q count.val) : Large_engineBaseBaseU32.decode b out count bits ⦃ r out' =>
      out'.val.length = out.val.length ∧ Matches (fun _ v => Plane .Q count.val out'.val fun i => (v.getD i 0 : ℕ)) r
        (orElse .Malformed (planeOf .Q bits.val count.val (bytes b.val))) ⦄ := by
  rw [words_eq] at hl
  unfold Large_engineBaseBaseU32.decode
  refine spec_bind (OnSmall.decode_spec W b out count 23#usize (by simp) hc hl) ?_
  rintro ⟨r, y⟩ ⟨ly, hr⟩
  have ly : y.val.length = out.val.length := ly
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨_, v, rfl, e, hv⟩
  · simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 ⟨ly, Take.refuse (by rw [planeOf, unpackQ, show unpack 23 count.val (bytes b.val) = none from e]; rfl)⟩
  · have e : unpack 23 count.val (bytes b.val) = some v := e
    have ev : v = split 23 count.val (number (bytes b.val)) := by
      unfold unpack at e; split at e <;> cases e; rfl
    have hn : v.length = count.val := by simp [ev, split]
    have lt : ∀ i < count.val, v.getD i 0 < 2 ^ 23 := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by omega)]; subst ev; simp only [split, List.getElem_map]; exact Nat.mod_lt _ (by norm_num)
    have same : ∀ i < count.val, (y.val[i]!).val = v.getD i 0 := fun i hi => by
      have := hv.inside i hi
      rw [see, Int.cast_natCast, ZMod.natCast_eq_natCast_iff'] at this
      have b1 := lt i hi
      have b2 : (y.val[i]!).val < 2 ^ 32 := (y.val[i]!).hBounds
      rw [show lane .Small y.val i = (y.val[i]!).val from nats_getD _ _] at this
      simp only [size] at this
      omega
    have ey : nats y.val = v := List.ext_getElem (by rw [nats_length]; omega) fun i h h' => by
      rw [← List.getD_eq_getElem _ 0 h, ← List.getD_eq_getElem _ 0 h', nats_getD, same i (by omega)]
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ct.open]
    refine spec_bind (beyond y count (by omega) fun i hi => same i hi ▸ lt i hi) fun o ho => ?_
    have all : (∀ i < count.val, (y.val[i]!).val < q) ↔ ∀ x ∈ v, x < q := by
      refine ⟨fun h x hx => ?_, fun h i hi => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [← List.getD_eq_getElem _ 0 hi, ← same i (by omega)]; exact h i (by omega)
      · rw [same i hi, List.getD_eq_getElem _ _ (by omega)]; exact h _ (List.getElem_mem _)
    split
    · rename_i z
      have good := all.1 (ho.1 (by rw [z]; rfl))
      exact (spec_ok _).2 ⟨ly, Take.accept (by rw [planeOf, unpackQ, e]; simpa using good) (listed ey hn good)⟩
    · rename_i z
      have bad : ¬ ∀ x ∈ v, x < q := fun h => z (UScalar.eq_of_val_eq (ho.2 (all.2 h)))
      exact (spec_ok _).2 ⟨ly, Take.refuse (by rw [planeOf, unpackQ, e]; simpa using bad)⟩

theorem same {l : List U32} (h : Reduced .Q l) {f : ℕ → R} (e : ∀ i, f i = see .Q l i) : Became .Q l l f := ⟨rfl, h, fun i _ => (e i).symm⟩

theorem laws (W : Words64) : Laws Large_engineBaseBaseU32 .Q where
  words64 := W
  kind := rfl
  ring := by unfold Large_engineBaseBaseU32 Large_engineBaseBaseU32.RING; rfl
  block := (spec_ok _).2 (by unfold Large_engineBaseBaseU32.BLOCK; rfl)
  zero := (spec_ok _).2 rfl
  clone _ := rfl
  words n := (spec_ok _).2 (words_eq _).symm
  add _ := add
  neg _ := neg
  mul _ := mul
  unit _ := unit
  inverse _ := inverse
  of a h := of a (h rfl)
  minus := neg 1#u64 1 ⟨show 1 < q by decide, rfl⟩
  huge h := nomatch h
  add_scaled := add_scaled
  add_product := add_product
  add_rows := add_rows
  add_high out x a b cols _ _ _ _ _ h := (spec_ok _).2 (same h fun i => by simp [above])
  high x i _ := (spec_ok _).2 (Nat.div_eq_of_lt (by rw [lane_eq]; exact lt_trans (UScalar.hBounds _) (by decide))).symm
  put_high x i v _ h := (spec_ok _).2 (same h fun i => by simp [above])
  fill := fill
  add_lanes out x a b len h1 h2 _ _ := add_lanes out x a b len h1 h2
  word h := nomatch h
  add_bits h := nomatch h
  get := get
  put := put
  draw st s out count bits v s' hs _ _ := draw st s out count bits v s' hs
  encode := encode W
  decode b out count bits _ := decode W b out count bits

end Refine.LargeEngine.Proof.OnQ

namespace Refine.LargeEngine.Proof
open Aeneas.Std.WP large_engine Refine.SeedEngine
theorem held_q (W : Words64) : HeldLaws onQ .Q where
  toLaws := OnQ.laws W
  hold x := (spec_ok _).2 ⟨rfl, fun _ => Iff.rfl⟩
  view d := by
    cases d
    case Q x =>
      refine (spec_ok _).2 ⟨rfl, fun v => ⟨fun h => ?_, fun ⟨g, e, h⟩ => e ▸ h⟩⟩
      rcases v with _ | ⟨_ | _ | _ | _ | _, g⟩ <;> first | exact ⟨g, rfl, h⟩ | exact h.elim
    all_goals exact (spec_ok _).2 fun _ h => h
end Refine.LargeEngine.Proof
