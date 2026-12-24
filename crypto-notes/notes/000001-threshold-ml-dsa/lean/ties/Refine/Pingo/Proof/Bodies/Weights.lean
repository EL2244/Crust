import Refine.Pingo.Proof.Base
import Refine.Pingo.Proof.Bodies.Count
/-! # The weights as the code computes them -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Finset
namespace Bd
open pingo.seeds (product product_loop weights_loop0 weights_loop0_loop0 weights_loop0_loop1 weights_loop0_loop2)

theorem product_spec (t me : Usize) (u : U32) (ht : t.val ≤ 17) (hm : me.val < 17) :
    product t me u ⦃ o => ∃ w, o = some w ∧ w.val = weight t.val me.val u.val ⦄ := by
  unfold product product_loop
  refine index_loop _ (fun k (w : I64) => w.val = weight k me.val u.val) _ _ _ _ (by simp) (by simp [weight]) ?_ ?_
  · intro p it it' w hp e h
    simp only [product_loop.body, e, bind_tc_ok]
    step as ⟨i, hi, _⟩
    refine spec_bind (show lift (i &&& 1#u32) ⦃ z => z = i &&& 1#u32 ⦄ by simp [lift]) fun i1 hi1 => ?_
    have bit := Sd.low_bit hi hi1 rfl
    have lt : i1.val < 2 := by rw [hi1, Scalar.and_low (k := 1) rfl]; omega
    have cast (z : Usize) (hz : z.val ≤ 17) : lift (UScalar.hcast .I64 z) ⦃ y => y.val = z.val ⦄ :=
      UScalar.hcast_inBounds_spec .I64 z (by scalar_tac)
    have f : (if i1 = 1#u32 then (do
          let i2 ← lift (UScalar.hcast .I64 p); let i3 ← lift (UScalar.hcast .I64 me); i2 - i3)
        else do let i2 ← lift (UScalar.hcast .I64 p); i2 + 1#i64 : Result I64) ⦃ x =>
        x.val = if u.val.testBit p.val then (p.val : ℤ) - me.val else p.val + 1 ⦄ := by
      split
      · rename_i c
        rw [if_pos (by by_contra n; have := bit.2 n; rw [c] at this; cases this)]
        refine spec_bind (cast p (by omega)) fun a ha => spec_bind (cast me (by omega)) fun b hb => ?_
        exact spec_mono (I64.sub_spec (by scalar_tac) (by scalar_tac)) fun d hd => by omega
      · rename_i c
        rw [if_neg (bit.1 (by by_contra n; exact c (UScalar.eq_of_val_eq (by show i1.val = 1; omega))))]
        refine spec_bind (cast p (by omega)) fun a ha => ?_
        exact spec_mono (I64.add_spec (by scalar_tac) (by scalar_tac)) fun d hd => by scalar_tac
    step with f as ⟨x, hx⟩
    have e1 : w.val * x.val = weight (p.val + 1) me.val u.val := by rw [h, hx, weight, weight, prod_range_succ]
    have sm := weight_small (p.val + 1) me.val u.val (by omega) hm
    obtain ⟨z, ez, hz⟩ : ∃ z, I64.checked_mul w x = some z ∧ z.val = w.val * x.val := by
      have cm := I64.checked_mul_bv_spec w x
      show ∃ z, core.num.checked_mul_IScalar w x = some z ∧ _
      generalize core.num.checked_mul_IScalar w x = o at cm
      rcases o with _ | z
      · exact absurd ⟨by rw [e1]; scalar_tac, by rw [e1]; scalar_tac⟩ cm
      · exact ⟨z, rfl, cm.2.2.1⟩
    simp only [ez, lift, bind_tc_ok, branch_some]
    exact (spec_ok _).2 ⟨z, rfl, hz.trans e1⟩
  · intro it it' w e h
    simp only [product_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, w, rfl, h⟩

theorem gcd_spec (a b : U64) : weights_loop0_loop2 a b ⦃ r => r.val = Nat.gcd a.val b.val ⦄ := by
  unfold weights_loop0_loop2
  refine loop.spec_decr_nat (fun x : U64 × U64 => x.2.val) (fun x => Nat.gcd x.1.val x.2.val = Nat.gcd a.val b.val) _ _ _ ?_ rfl
  rintro ⟨c, o⟩ h
  simp only [weights_loop0_loop2.body]
  split
  · rename_i n
    have o0 : o.val ≠ 0 := by scalar_tac
    step as ⟨r, hr⟩
    refine ⟨?_, by rw [hr]; exact Nat.mod_lt _ (by omega)⟩
    rw [← h, hr, Nat.gcd_comm c.val, Nat.gcd_rec o.val c.val, Nat.gcd_comm]
  · rename_i n
    have o0 : o.val = 0 := by scalar_tac
    simp only [spec_ok]
    rw [← h, o0, Nat.gcd_zero_right]

theorem abs_spec (x : I64) : core.num.I64.unsigned_abs x ⦃ r => r.val = x.val.natAbs ⦄ := by
  refine (spec_ok _).2 ?_
  have := x.hBounds
  show x.val.natAbs % 2 ^ 64 = _
  simp only [IScalarTy.numBits] at this
  omega

theorem divide_spec (hw : Words64) (out : alloc.vec.Vec I64) (g : U64) (W : List ℤ) (hW : ints out.val = W)
    (small : ∀ w ∈ W, w.natAbs < 2 ^ 62 ∧ w ≠ 0 ∧ g.val ∣ w.natAbs) :
    weights_loop0_loop0 ⟨0#usize, out.len⟩ out g 0#u128 ⦃ v total =>
      ints v.val = W.map (· / (g.val : ℤ)) ∧ total.val = (W.map fun w => w.natAbs / g.val).sum ⦄ := by
  unfold weights_loop0_loop0
  have len : out.val.length = W.length := by rw [← hW, ints_length]
  have big : W.length < 2 ^ 64 := by have := out.property; rw [hw.max] at this; omega
  refine index_loop _ (fun k (y : alloc.vec.Vec I64 × U128) => ints y.1.val = (W.take k).map (· / (g.val : ℤ)) ++ W.drop k ∧
    y.2.val = ((W.take k).map fun w => w.natAbs / g.val).sum ∧ y.2.val ≤ k * 2 ^ 62) _ _ _ _ (by simp) ⟨by simpa using hW, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨v, total⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < W.length := by simpa [len] using hi
    dsimp only at h1 h2 h3
    have vl : v.val.length = W.length := by have := congrArg List.length h1; simp at this; omega
    obtain ⟨s1, s2, s3⟩ := small _ (List.getElem_mem hi)
    have g1 : g.val ≤ W[i.val].natAbs := Nat.le_of_dvd (by omega) s3
    have g0 : 0 < g.val := Nat.pos_of_dvd_of_pos s3 (by omega)
    have vi : (v.val[i.val]'(by omega)).val = W[i.val] := by
      have := congrArg (·[i.val]?) h1
      rw [List.getElem?_append_right (by simp), List.length_map, List.length_take, min_eq_left hi.le, Nat.sub_self, List.getElem?_drop] at this
      simpa [ints, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i.val < v.val.length by omega)] using this
    simp only [weights_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (UScalar.hcast_inBounds_spec .I64 g (by scalar_tac)) fun c hc => ?_
    step as ⟨x, back, hx, hb⟩
    have xv : x.val = W[i.val] := by rw [hx, vi]
    refine spec_bind (I64.div_spec (by omega) (by omega)) fun q hq => ?_
    have qv : q.val = W[i.val] / (g.val : ℤ) := by
      rw [hq, hc, xv]; exact Int.tdiv_eq_ediv_of_dvd (Int.natCast_dvd.2 s3)
    have qa : q.val.natAbs = W[i.val].natAbs / g.val := by rw [qv, Int.natAbs_ediv_of_dvd (Int.natCast_dvd.2 s3), Int.natAbs_natCast]
    subst hb
    step as ⟨y, hy⟩
    step with abs_spec as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have bv : b.val = W[i.val].natAbs / g.val := by
      have yq : y = q := by rw [hy]; simp
      have := a.hBounds
      rw [hb, UScalar.cast_val_eq, Nat.mod_eq_of_lt (this.trans (by decide)), ha, yq, qa]
    have bl : b.val ≤ 2 ^ 62 := by rw [bv]; exact (Nat.div_le_self ..).trans s1.le
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_, ?_, by dsimp only; omega⟩
    · dsimp only
      rw [List.take_succ_eq_append_getElem hi, List.map_append, List.append_assoc]
      have : ints (v.set i q).val = (ints v.val).set i.val q.val := by simp [ints, List.map_set]
      rw [this, h1, List.set_append_right _ _ (by simp), List.drop_eq_getElem_cons hi, qv,
        List.length_map, List.length_take, min_eq_left hi.le, Nat.sub_self, List.set_cons_zero]
      rfl
    · dsimp only
      rw [hz, h2, bv, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  · rintro it it' ⟨v, total⟩ e ⟨h1, h2, -⟩
    simp only [weights_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have n : out.len.val = W.length := by simp [len]
    rw [n, List.take_length] at h1 h2
    exact ⟨by simpa using h1, h2⟩

theorem factorial_spec (t : Usize) (ht : t.val ≤ 17) : weights_loop0_loop1 ⟨0#usize, t⟩ pingo.field.Fe.ONE ⦃ r =>
    Is r (∏ p ∈ range t.val, (p + 1 : F)) ⦄ := by
  unfold weights_loop0_loop1
  refine index_loop _ (fun k x => Is x (∏ p ∈ range k, (p + 1 : F))) _ _ _ _ (by simp) ?_ ?_ ?_
  · have := one_is
    unfold field.Fe.ONE at this
    unfold pingo.field.Fe.ONE
    simpa using this
  · intro p it it' x hp e h
    simp only [weights_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have av : a.val = p.val := by rw [ha, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
    step as ⟨b, hb⟩
    refine spec_bind (small_spec b) fun y hy => spec_bind (mul_spec x y) fun z hz => (spec_ok _).2 ⟨z, rfl, ?_⟩
    rwa [prod_range_succ, ← h.2, show (p.val + 1 : F) = fe y by rw [hy.2, hb, av]; push_cast; rfl]
  · intro it it' x e h
    simp only [weights_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, h⟩

theorem weights_spec (hw : Words64) {T f} (π : Places T F) (j : Fin T) (l : List (Sets T f)) (t me : Usize) (sets : Slice U32)
    (hπ : Counts π) (hT : T ≤ 17) (ht : t.val = T) (hm : me.val = j) (out : ∀ U ∈ l, j ∉ U.1) (hs : nats sets.val = l.map (word ·.1)) :
    seeds.weights t me sets ⦃ r =>
      (∀ x ∈ r, Weighs π j l x.1.val x.2) ∧ (SizesOfRow T f → l.Nodup → r.isSome) ⦄ := by
  unfold pingo.seeds.weights weights_loop0
  have := j.2
  have len : sets.val.length = l.length := by simpa using congrArg List.length hs
  let W := l.map fun U => weight T j (word U.1)
  refine index_loop _ (fun k (y : alloc.vec.Vec I64 × U64) => ints y.1.val = W.take k ∧ (∀ w ∈ W.take k, y.2.val ∣ w.natAbs) ∧
    ∀ d, (∀ w ∈ W.take k, d ∣ w.natAbs) → d ∣ y.2.val) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨v, g⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < l.length := by simpa [len] using hi
    have hi' : i.val < W.length := by simpa [W] using hi
    dsimp only at h1 h2 h3
    have vl : v.val.length = i.val := by have := congrArg List.length h1; simp at this; omega
    have := sets.property
    simp only [weights_loop0.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    refine spec_bind (product_spec t me u (by omega) (by omega)) ?_
    rintro o ⟨w, ho, hw⟩
    have wv : w.val = W[i.val] := by
      have := congrArg (·[i.val]?) hs
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i.val < sets.val.length by omega),
        Option.map_some, Option.some.injEq] at this
      rw [hw, ht, hm, hu, this]; simp [W]
    subst ho
    simp only [branch_some, bind_tc_ok]
    step with abs_spec as ⟨a, ha⟩
    step with gcd_spec as ⟨c, hc⟩
    step as ⟨v1, hv⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [List.take_succ_eq_append_getElem hi']
    · rw [hv, ← h1, ← wv]; simp [ints]
    · intro x hx
      rw [hc]
      rcases List.mem_append.1 hx with m | m
      · exact (Nat.gcd_dvd_left ..).trans (h2 x m)
      · rw [List.mem_singleton.1 m, ← wv, ← ha]; exact Nat.gcd_dvd_right ..
    · intro d hd
      rw [hc, ha, wv]
      exact Nat.dvd_gcd (h3 d fun x hx => hd x (List.mem_append_left _ hx)) (hd _ (List.mem_append_right _ (List.mem_singleton_self _)))
  · rintro it it' ⟨v, g⟩ e ⟨h1, h2, h3⟩
    have n : sets.len.val = W.length := by simp [W, len]
    rw [n, List.take_length] at h1 h2 h3
    dsimp only at h1 h2 h3
    have good : ∀ w ∈ W, w.natAbs < 2 ^ 62 ∧ w ≠ 0 ∧ g.val ∣ w.natAbs := fun w m => by
      obtain ⟨U, hU, rfl⟩ := List.mem_map.1 m
      refine ⟨weight_small _ _ _ hT (by omega), weight_ne _ _ _ ?_, h2 _ m⟩
      rw [word_bit]; simpa [Fin.val_inj] using out U hU
    simp only [weights_loop0.body, e, bind_tc_ok]
    step with divide_spec hw v g W h1 good as ⟨v1, total, hv, htot⟩
    step with factorial_spec t (by omega) as ⟨fac, hfac⟩
    step as ⟨hi, hhi, _⟩
    rw [Nat.shiftRight_eq_div_pow] at hhi
    split
    · rename_i c
      have c : total.val < 2 ^ 64 := by have : hi.val = 0 := by rw [c]; rfl
                                        omega
      refine spec_bind (small_spec g) fun a ha => spec_bind (inverse_spec fac) fun b hb => spec_bind (mul_spec a b) fun z hz =>
        (spec_ok _).2 ⟨_, rfl, ?_, fun _ _ => rfl⟩
      rintro x ⟨⟩
      refine ⟨?_, hz.1, ?_⟩
      · dsimp only
        rw [hv, List.map_map, List.map_map]
        refine List.map_congr_left fun U hU => ?_
        rw [← weight_phi π hπ j U.1, hz.2, ha.2, hb.2, hfac.2, ht]
        have := Int.ediv_mul_cancel (Int.natCast_dvd.2 (good _ (List.mem_map_of_mem hU)).2.2)
        simp only [Function.comp]
        rw [← mul_assoc]
        congr 1
        conv_rhs => rw [← this]
        push_cast; rfl
      · rw [hv, List.map_map]
        refine lt_of_eq_of_lt (congrArg _ (List.map_congr_left fun w m => ?_)) (htot ▸ c)
        simp only [Function.comp]
        rw [Int.natAbs_ediv_of_dvd (Int.natCast_dvd.2 (good w m).2.2), Int.natAbs_natCast]
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, by simp, fun row nd => absurd ?_ c⟩
      have : total.val < 2 ^ 64 := by
        rw [htot]
        rcases l with _ | ⟨U, l⟩
        · simp
        · have g0 : 0 < g.val := by
            obtain ⟨-, a, b⟩ := good (weight T j (word U.1)) (by simp [W])
            exact Nat.pos_of_dvd_of_pos b (by omega)
          simpa [W, Function.comp_def] using total_small row j _ nd g.val g0 fun d hd => h3 d fun w m => by
            obtain ⟨V, hV, rfl⟩ := List.mem_map.1 m; exact hd V hV
      exact UScalar.eq_of_val_eq (by show hi.val = 0; omega)

end Bd

end Refine.Pingo
