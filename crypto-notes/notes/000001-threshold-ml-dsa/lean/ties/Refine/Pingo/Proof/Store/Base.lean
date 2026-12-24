import Refine.Pingo.Proof.Ramp
import Refine.Pingo.Proof.Shape
import Refine.Pingo.Proof.Steps.Read
import Refine.Gauss.Proof.Shape
/-! # Grids, words modulo 2^64, and the numbers of a ramp -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read Took AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Coin (Row)
open Finset
namespace Sto
variable {T : Type} [Inhabited T]

def cell (v : List (Std.Array T 256#usize)) (j i : ℕ) : T := (v[j]!).val[i]!
theorem bang_set (l : List T) (i j : ℕ) (x : T) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · subst j; rw [getElem!_pos _ _ (by simpa using h), List.getElem_set_self]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem cell_set (v : List (Std.Array T 256#usize)) (j i : Usize) (hj : j.val < v.length) (hi : i.val < 256) (x : T) (a b : ℕ) :
    cell (v.set j.val ((v[j.val]!).set i x)) a b = if a = j.val ∧ b = i.val then x else cell v a b := by
  unfold cell
  rw [bang_set _ _ _ _ hj]
  by_cases e : a = j.val
  · subst e
    rw [if_pos rfl, Array.set_val_eq, bang_set _ _ _ _ (by simpa using hi)]
    simp
  · simp [e]
theorem bang_mem {l : List T} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by rw [getElem!_pos l i h]; exact List.getElem_mem _
theorem nats_at {ty} {v : List (UScalar ty)} {l : List ℕ} (h : nats v = l) (u : ℕ) (hu : u < l.length) : (v[u]!).val = l[u] := by
  subst h
  rw [getElem!_pos v u (by simpa using hu)]; simp [nats]
theorem vget (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, e⟩; rw [e, getElem!_pos]
theorem sget (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, e⟩; rw [e, getElem!_pos]
theorem aget {n : Usize} (v : Std.Array T n) (i : Usize) (h : i.val < n.val) : Array.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, e⟩; rw [e, getElem!_pos]
theorem vmut (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, b, e, f⟩; exact ⟨by rw [e, getElem!_pos], fun y => by rw [f]; simp⟩
theorem uget (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : alloc.vec.Vec.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  simpa only [alloc.vec.Vec.index_slice_index] using vget v i h
theorem umut (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut_usize v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  simpa only [alloc.vec.Vec.index_mut_slice_index] using vmut v i h
omit [Inhabited T] in
theorem ok_of {x : Result Usize} {y : Usize} (h : x ⦃ r => r.val = y.val ⦄) : x = ok y := by
  obtain ⟨m, e, hm⟩ := spec_imp_exists h
  rw [e]; congr 1; exact UScalar.eq_of_val_eq hm
theorem hcast32 (x : U32) : (UScalar.hcast .I64 x).val = x.val := by
  have := x.hBounds
  rw [UScalar.hcast_val_eq]; simp only [IScalarTy.numBits, UScalarTy.numBits] at *
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem cast_small {a b : UScalarTy} (x : UScalar a) (h : x.val < 2 ^ 32) (hb : b = .Usize ∨ b = .U64 ∨ b = .U32) : (UScalar.cast b x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) ?_))
  rcases hb with rfl | rfl | rfl <;> simp [UScalarTy.numBits, System.Platform.le_numBits]
theorem grid_spec {inst : core.clone.Clone T} (h : ∀ x, inst.clone x = ok x) (x : T) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray 256#usize inst) (Array.repeat 256#usize x) n ⦃ v =>
      v.val.length = n.val ∧ ∀ j < n.val, ∀ i < 256, cell v.val j i = x ⦄ := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst (Array.repeat 256#usize x) fun y _ => h y)
  refine spec_mono (alloc.vec.from_elem_spec _ _ n e) fun v hv => ⟨hv.2, fun j hj i hi => ?_⟩
  rw [cell, hv.1, getElem!_pos _ j (by rwa [List.length_replicate]), List.getElem_replicate, Array.repeat_val,
    getElem!_pos _ i (by rwa [List.length_replicate]), List.getElem_replicate]

theorem flat_len {α β : Type} (l : List α) (f : α → List β) (m : ℕ) (h : ∀ x, (f x).length = m) : (l.flatMap f).length = l.length * m := by
  simp [List.length_flatMap, h]
theorem flat_at {α β : Type} (l : List α) (f : α → List β) (m : ℕ) (h : ∀ x, (f x).length = m) (k t : ℕ) (hk : k < l.length) (ht : t < m) :
    (l.flatMap f)[k * m + t]? = (f l[k])[t]? := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    rw [List.flatMap_cons]
    rcases k with _ | k
    · rw [List.getElem?_append_left (by rw [h]; omega)]; simp
    · rw [List.getElem?_append_right (by rw [h]; nlinarith), h, show (k + 1) * m + t - m = k * m + t by rw [Nat.succ_mul]; omega]
      exact ih k (by simpa using hk)

theorem size_eq : ramp.SIZE = ok 2816#usize := ok_of (by simp only [ramp.SIZE, Dr.L_eq, Dr.K_eq, Dr.eleven, bind_tc_ok]; step*)
theorem fraction_eq : key.FRACTION = ok 3520#usize := ok_of (by simp only [key.FRACTION, size_eq, ramp.GRID, lift, bind_tc_ok]; step*)
theorem image_eq : key.IMAGE = ok 4416#usize := ok_of (by simp only [key.IMAGE, Dr.K_eq, bind_tc_ok]; step*)
theorem Q_val : mldsa.ring.Q.val = Common.q := by simp [mldsa.ring.Q, Common.q]

/-- A word as a residue. -/
abbrev Z64 := ZMod (2 ^ 64)
def z (x : I64) : Z64 := (x.val : ℤ)
theorem z_bmod (a : ℤ) : ((a.bmod (2 ^ 64) : ℤ) : Z64) = a := by
  rw [ZMod.intCast_eq_intCast_iff]; exact Int.bmod_emod
theorem z_add (a b : I64) : z (core.num.I64.wrapping_add a b) = z a + z b := by
  rw [z, core.num.I64.wrapping_add_val_eq]; exact (z_bmod _).trans (by simp [z])
theorem z_sub (a b : I64) : z (core.num.I64.wrapping_sub a b) = z a - z b := by
  rw [z, core.num.I64.wrapping_sub_val_eq]; exact (z_bmod _).trans (by simp [z])
theorem z_mul (a b : I64) : z (core.num.I64.wrapping_mul a b) = z a * z b := by
  rw [z, core.num.I64.wrapping_mul_val_eq]; exact (z_bmod _).trans (by simp [z])
theorem z_val {a : I64} {y : ℤ} (h : z a = y) (hy : |y| < 2 ^ 63) : a.val = y := by
  rw [z, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have : -2 ^ 63 ≤ a.val ∧ a.val < 2 ^ 63 := by scalar_tac
  rw [abs_lt] at hy
  obtain ⟨c, hc⟩ := h
  push_cast at hc
  omega

/-- The count of set bits of a word. -/
def pop (u : ℕ) : ℕ := ((List.range 64).filter u.testBit).length
theorem pop_word {n : ℕ} (hn : n ≤ 64) (U : Finset (Fin n)) : pop (word U) = #U := by
  rw [pop, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← card_map Fin.valEmbedding]
  congr 1; ext p
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Sd.testBit_word', mem_map, Fin.valEmbedding_apply]
  exact ⟨fun h => h.2, fun ⟨u, hu, e⟩ => ⟨by have := u.2; omega, u, hu, e⟩⟩
theorem count_spec (x : U64) : core.num.U64.count_ones x ⦃ r => r.val = pop x.val ⦄ := by
  have : pop x.val ≤ 64 := (List.length_filter_le ..).trans (by simp)
  simp only [core.num.U64.count_ones, spec_ok]
  exact Nat.mod_eq_of_lt (by unfold pop at this; omega)
theorem word_and {n : ℕ} (U V : Finset (Fin n)) : word U &&& word V = word (U ∩ V) := Nat.eq_of_testBit_eq fun p => by
  rw [Nat.testBit_and, Bool.eq_iff_iff, Bool.and_eq_true, Sd.testBit_word', Sd.testBit_word', Sd.testBit_word']
  exact ⟨fun ⟨⟨u, a, e⟩, v, b, f⟩ => ⟨u, mem_inter.2 ⟨a, (Fin.ext (f.trans e.symm) : v = u) ▸ b⟩, e⟩,
    fun ⟨u, a, e⟩ => ⟨⟨u, (mem_inter.1 a).1, e⟩, u, (mem_inter.1 a).2, e⟩⟩
theorem word_or {n : ℕ} (U V : Finset (Fin n)) : word U ||| word V = word (U ∪ V) := Nat.eq_of_testBit_eq fun p => by
  rw [Nat.testBit_or, Bool.eq_iff_iff, Bool.or_eq_true, Sd.testBit_word', Sd.testBit_word', Sd.testBit_word']
  simp only [mem_union, or_and_right, exists_or]
theorem word_single {n : ℕ} (p : Fin n) : word {p} = 2 ^ p.val := by simp [word]
/-- The test of one bit. -/
theorem bit_spec (x : U64) (p : Usize) (hp : p.val < 64) :
    (x >>> p : Result U64) ⦃ y => ((y &&& 1#u64) = 1#u64 ↔ x.val.testBit p.val) ⦄ := by
  step as ⟨y, e, _⟩
  rw [UScalar.eq_equiv, UScalar.val_and, e, Nat.testBit, show (1#u64).val = 1 from rfl, Nat.and_comm]
  simp [Nat.one_and_eq_mod_two]
theorem one_shl (p : Usize) (hp : p.val < 64) : (1#u64 <<< p : Result U64) ⦃ y => y.val = 2 ^ p.val ⦄ := by
  step as ⟨y, e, _⟩
  rw [e, Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_eq_of_lt (by rw [U64.size, U64.numBits]; exact Nat.pow_lt_pow_right (by norm_num) hp)

theorem inverse_spec (x : U32) (hx : x.val < Common.q) (h0 : x.val ≠ 0) : key.inverse x ⦃ y => y.val < Common.q ∧ (y.val : Fq) = (x.val : Fq)⁻¹ ⦄ := by
  unfold key.inverse key.inverse_loop
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  refine down_loop _ (fun k (o : U32) => o.val < Common.q ∧ (o.val : Fq) = (x.val : Fq) ^ ((Common.q - 2) / 2 ^ k)) _ 23#i32 _ (by simp)
    ⟨by decide, by simp [Common.q]⟩ ?_ ?_
  · rintro i k it it' o hi hk e ⟨h1, h2⟩
    have hk' : k < 23 := by simpa using hk
    simp only [key.inverse_loop.body, e, bind_tc_ok, lift]
    step with Mldsa.mul_spec o o h1 h1 as ⟨a, a1, a2⟩
    have Q : mldsa.ring.Q.val = Common.q := by simp [mldsa.ring.Q, Common.q]
    step as ⟨b, eb, _⟩
    step as ⟨c, ec, _⟩
    have ec' : c.val = (Common.q - 2) / 2 ^ k := by rw [ec, eb, Q, hi, Nat.shiftRight_eq_div_pow]; simp
    have sp : (Common.q - 2) / 2 ^ k = 2 * ((Common.q - 2) / 2 ^ (k + 1)) + c.val % 2 := by
      rw [ec', pow_succ, ← Nat.div_div_eq_div_mul]; omega
    split
    · next g =>
      have : c.val % 2 = 1 := by simpa [UScalar.eq_equiv, Nat.and_one_is_mod] using g
      step with Mldsa.mul_spec a x a1 hx as ⟨w, w1, w2⟩
      exact ⟨_, rfl, w1, by rw [w2, a2, h2, sp, this]; ring⟩
    · next g =>
      have : c.val % 2 = 0 := by
        have : ¬ c.val % 2 = 1 := by simpa [UScalar.eq_equiv, Nat.and_one_is_mod] using g
        omega
      exact (spec_ok _).2 ⟨_, rfl, a1, by rw [a2, h2, sp, this]; ring⟩
  · rintro it it' o e ⟨h1, h2⟩
    simp only [key.inverse_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    have n : (x.val : Fq) ≠ 0 := by rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) hx
    rw [h2, pow_zero, Nat.div_one]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ]; exact ZMod.pow_card_sub_one_eq_one n

/-- Each value of a draw lies within the bound of the sampler. -/
theorem sample_le {v w : ℕ × ℕ} (hv : Gauss.Allowed v) (hw : Gauss.Allowed w) {X x} (h : Rime.gaussianSample v w X = some x) (j : Fin 11) (c : Fin 256) :
    |Pieces.coeff x j c| ≤ max (Rime.Lemmas.Sampler.bound v.1 v.2) (Rime.Lemmas.Sampler.bound w.1 w.2) := by
  unfold Rime.gaussianSample at h
  have a (p : ℕ) (hp : p < 2816) : |(Rime.Lemmas.Sampler.sampleVec (Rime.Strings.bit X) (Rime.Lemmas.Sampler.blk v.1 v.2) (Rime.Lemmas.Sampler.blk w.1 w.2)).1.getD p 0| ≤
      max (Rime.Lemmas.Sampler.bound v.1 v.2) (Rime.Lemmas.Sampler.bound w.1 w.2) := by
    unfold Rime.Lemmas.Sampler.sampleVec
    rw [Gauss.map_range_getD _ _ hp, Gauss.value_lane]
    dsimp only
    split
    exacts [(Gauss.lane_le hv ..).trans (le_max_left ..), (Gauss.lane_le hw ..).trans (le_max_right ..)]
  generalize Rime.Lemmas.Sampler.sampleVec _ _ _ = r at h a
  dsimp only at h
  split at h <;> cases h
  unfold Pieces.coeff
  split
  · exact a _ (by omega)
  · exact a _ (by omega)

/-- The numbers that a ramp of the code holds. -/
structure Numbers (g : ramp.Ramp) (ρ : Row) : Prop where
  (n : g.n.val = ρ.N) (active : g.active.val = ρ.active) (lcm : g.lcm.val = Ramp.scale ρ) (s : (g.numbers.val[2]!).val = (rampOf ρ).s)
  beta : ∀ a < 4, (g.numbers.val[7 + a]!).val = (rampOf ρ).beta.getD a 0
theorem numbers {d ρ g} (h : OnRow d ρ) (hg : ramp.Ramp.new d.row = ok (some g)) : Numbers g ρ := by
  have t : ∀ ρ ∈ Coin.rows.take 10, ∀ r ∈ ramp.RAMP.val, (r.val[0]!).val = ρ.N → (r.val[1]!).val = ρ.active →
      ρ.active ≤ ρ.N ∧ min (ρ.N - ρ.active + 1) ρ.active < 10 ∧ [1, 1, 2, 6, 12, 60, 60, 420, 840, 2520][min (ρ.N - ρ.active + 1) ρ.active]! = (Ramp.scale ρ : ℤ) ∧
      (r.val[2]!).val = (rampOf ρ).s ∧ (∀ a < 4, (r.val[7 + a]!).val = (rampOf ρ).beta.getD a 0) ∧
      Gauss.Fits ((r.val[3]!).val, 1) ((r.val[4]!).val, 1) 5 6 ∧ Gauss.Fits ((r.val[5]!).val, 1) ((r.val[6]!).val, 1) 5 6 := by
    unfold ramp.RAMP Gauss.Fits Gauss.Allowed; decide +kernel
  have b := h.bounds.T
  have hn := h.1.N; have ha := h.1.active
  have s : ramp.Ramp.new d.row ⦃ o => ∀ g ∈ o, Numbers g ρ ⦄ := by
    unfold ramp.Ramp.new ramp.Ramp.new_loop
    simp only [lift, bind_tc_ok]
    refine span_scan stepsSize _ (fun _ => True) _ _ _ trivial ?_ ?_
    · intro i it it' _ hi e _
      have hi' : i.val < 10 := by simpa using hi
      simp only [ramp.Ramp.new_loop.body, e, bind_tc_ok, lift, Dr.L_eq, Dr.K_eq]
      step with aget ramp.RAMP i hi' as ⟨r, er⟩
      have mr : r ∈ ramp.RAMP.val := by rw [er, getElem!_pos _ _ (by simpa using hi')]; exact List.getElem_mem _
      step with aget r 0#usize (by decide) as ⟨x0, e0⟩
      split
      · next c0 =>
        step with aget r 1#usize (by decide) as ⟨x1, e1⟩
        split
        · next c1 =>
          obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := t ρ h.2 r mr
            (by rw [← hn, show r.val[0]! = x0 from e0.symm, c0, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega))
            (by rw [← ha, show r.val[1]! = x1 from e1.symm, c1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := h.bounds.T; have := h.bounds.sizes.active; simp [UScalarTy.numBits]; omega))
          step as ⟨y5, e5, _⟩
          step as ⟨y6, e6⟩
          step as ⟨y7, e7⟩
          have v7 : y7.val = min (ρ.N - ρ.active + 1) ρ.active := by rw [e7, core.cmp.impls.OrdUsize.min_val, e6, e5, hn, ha]
          refine spec_bind (aget (n := 10#usize) _ y7 (v7 ▸ t2)) fun l el => ?_
          step with aget r 3#usize (by decide) as ⟨x3, e3⟩
          step with aget r 4#usize (by decide) as ⟨x4, e4⟩
          step with Gauss.new_spec (x3, 1#u64) (x4, 1#u64) 5#usize 6#usize (by rw [e3, e4]; exact t6) as ⟨p, _⟩
          step with aget r 5#usize (by decide) as ⟨x5, e5'⟩
          step with aget r 6#usize (by decide) as ⟨x6, e6'⟩
          step with Gauss.new_spec (x5, 1#u64) (x6, 1#u64) 5#usize 6#usize (by rw [e5', e6']; exact t7) as ⟨q, _⟩
          refine .inr ⟨_, rfl, ?_⟩
          rintro _ ⟨⟩
          refine ⟨hn, ha, ?_, t4, t5⟩
          rw [← t3, ← v7, el]
          have : y7.val < 10 := v7 ▸ t2
          generalize y7.val = n at this
          interval_cases n <;> rfl
        · exact (spec_ok _).2 (.inl rfl)
      · exact (spec_ok _).2 (.inl rfl)
    · intro it it' e _
      simp only [ramp.Ramp.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, nofun⟩
  rw [hg] at s
  exact (spec_ok _).1 s g rfl

end Sto

end Refine.Pingo
