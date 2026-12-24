import Refine.GlazeLasting.Proof.Arith.Words
import Refine.GlazeProof.Proof.Runs
import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.Wipe
/-! # Draws modulo Q -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)
open Common (Bytes)
open Glaze (Flow Runs firstKept draws loop_turn loop_div)
open Mldsa (Gives read)
/-- The kept candidates among the first m. -/
def keptTo (b : Bytes) (m : ℕ) : List ZQ := (GlazeJoined.cut 17 m b).filterMap candidate
theorem keptTo_succ (b m) : keptTo b (m + 1) = keptTo b m ++ (candidate ((b.drop (17 * m)).take 17)).toList := by
  simp only [keptTo, GlazeJoined.cut, List.range_succ, List.map_append, List.filterMap_append, List.map_cons, List.map_nil, List.filterMap_cons]
  cases candidate _ <;> rfl
theorem keptTo_le (b m) : (keptTo b m).length ≤ m := (List.length_filterMap_le _ _).trans (by simp [GlazeJoined.cut])
theorem keep_spec (b : Slice U8) (out : Slice zq.Zq) (done : Usize) (h : done.val + b.length / 17 ≤ out.length) : zq.keep b out done ⦃ next r =>
    let k := keptZ (bytes b.val)
    next.val = done.val + k.length ∧ ∃ x, AreZ x k ∧ r.val = out.val.take done.val ++ x ++ out.val.drop next.val ⦄ := by
  unfold zq.keep
  step as ⟨n, hn⟩
  unfold zq.keep_loop
  let I (m : ℕ) (o : Slice zq.Zq) (d : Usize) : Prop := d.val = done.val + (keptTo (bytes b.val) m).length ∧
    ∃ x, AreZ x (keptTo (bytes b.val) m) ∧ o.val = out.val.take done.val ++ x ++ out.val.drop d.val
  refine spec_mono (index_loop _ (fun m (s : Slice zq.Zq × Usize) => I m s.1 s.2) (fun s => I n.val s.2 s.1) _ _ _ (by simp)
    ⟨by simp [keptTo, GlazeJoined.cut], [], by simp [keptTo, GlazeJoined.cut, AreZ], by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨o, d⟩ hi e ⟨h1, x, h2, h3⟩
    simp only [zq.keep_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, ct.open]
    have hi : 17 * i.val + 17 ≤ b.val.length := by scalar_tac
    have le := keptTo_le (bytes b.val) i.val
    have lx := h2.length_eq
    dsimp only at h1 h3
    step as ⟨j, hj⟩
    refine spec_bind (word_spec _ _ (by scalar_tac)) fun lo hlo => ?_
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    step as ⟨m, hm⟩
    have h15 : (UScalar.cast .U64 m &&& 15#u64).val = (UScalar.cast .U64 m).val % 16 := Scalar.and_low (k := 4) rfl
    refine spec_bind (limbs_spec _ _ (by omega)) fun y hy => ?_
    have val : lo.val + 2 ^ 128 * (UScalar.cast .U64 m &&& 15#u64).val = number (((bytes b.val).drop (17 * i.val)).take 17) % 2 ^ 132 := by
      rw [h15, to64, hm, number_get, hlo, number_take, number_drop, hj2, hj1, hj, pow_add, ← Nat.div_div_eq_div_mul]
      generalize number (bytes b.val) / 256 ^ (17 * i.val) = M
      clear * -; omega
    rw [val] at hy
    refine spec_bind (above_spec hy) fun t ht => ?_
    simp only [I, keptTo_succ, candidate]
    split
    · next c =>
      have lt : number (((bytes b.val).drop (17 * i.val)).take 17) % 2 ^ 132 < Q := by by_contra n; rw [if_neg n, c] at ht; cases ht
      have lo : o.val.length = out.val.length := by rw [h3]; simp; scalar_tac
      step as ⟨s, hs⟩
      step as ⟨d2, hd2⟩
      refine ⟨_, rfl, ?_⟩
      rw [if_pos lt]
      refine ⟨by simp; omega, x ++ [y], List.rel_append h2 (.cons (hy.isZ lt) .nil), ?_⟩
      have at' : (out.val.take done.val ++ x).length = d.val := by simp; scalar_tac
      rw [hs, Slice.set_val_eq, h3, List.set_append_right _ _ at'.le, at', Nat.sub_self, List.drop_eq_getElem_cons (by scalar_tac), List.set_cons_zero, hd2]
      simp
    · next c =>
      have lt : ¬ number (((bytes b.val).drop (17 * i.val)).take 17) % 2 ^ 132 < Q := fun n => c (UScalar.eq_of_val_eq (by rw [ht, if_pos n]; rfl))
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_neg lt]
      exact ⟨by simpa using h1, x, by simpa using h2, h3⟩
  · rintro it it' ⟨o, d⟩ e h
    simp only [zq.keep_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨d, o⟩ h
    have : keptZ (bytes b.val) = keptTo (bytes b.val) n.val := by rw [keptZ, keptTo, bytes_length, hn]; rfl
    simp only [this]; exact h

/-! ## Draws in a row, read from the first one on -/
theorem draws_cons {α} (d : ℕ → Option (α × ℕ)) (n i : ℕ) : draws d (n + 1) i = (d i).bind fun p => (draws d n p.2).map fun q => (p.1 :: q.1, q.2) := by
  induction n with
  | zero => cases h : d i <;> simp [draws, h]
  | succ n ih =>
    rw [draws, ih]
    cases d i with
    | none => rfl
    | some p =>
      simp only [Option.bind_some, draws]
      cases draws d n p.2 with
      | none => rfl
      | some q => cases h : d q.2 <;> simp [h]
theorem firstKept_skip {α} {w} {keep : Bytes → Option α} {f : Flow} {i} (h : keep (read f i w) = none) : firstKept w keep f i = firstKept w keep f (i + w) := by
  have sh (t) : i + w * (t + 1) = i + w + w * t := by ring
  unfold firstKept
  by_cases c : ∃ t, (keep (read f (i + w + w * t) w)).isSome
  · have c' : ∃ t, (keep (read f (i + w * t) w)).isSome := c.elim fun t ht => ⟨t + 1, sh t ▸ ht⟩
    have : Nat.find c' = Nat.find c + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨sh _ ▸ Nat.find_spec c, fun k hk => ?_⟩
      cases k with
      | zero => simp [h]
      | succ k => rw [sh]; exact Nat.find_min c (by omega)
    rw [dif_pos c, dif_pos c']
    simp only [this, sh]
  · rw [dif_neg c, dif_neg]
    rintro ⟨t, ht⟩
    cases t with
    | zero => simp [h] at ht
    | succ t => exact c ⟨t, sh t ▸ ht⟩
theorem cut_read (f : Flow) (j c m : ℕ) (h : m < c) : ((read f j (17 * c)).drop (17 * m)).take 17 = read f (j + 17 * m) 17 :=
  List.ext_getElem (by simp [Mldsa.read]; omega) fun k _ _ => by simp only [Mldsa.read, List.getElem_take, List.getElem_drop, List.getElem_ofFn, Nat.add_assoc]
/-- m candidates give the first draws, if that many or more are due. -/
theorem draws_batch (f : Flow) (j c m r : ℕ) (hm : m ≤ c) (hr : m ≤ r) : draws (drawQ f) r j =
    (draws (drawQ f) (r - (keptTo (read f j (17 * c)) m).length) (j + 17 * m)).map fun q => (keptTo (read f j (17 * c)) m ++ q.1, q.2) := by
  induction m with
  | zero => simp [keptTo, GlazeJoined.cut]
  | succ m ih =>
    have le := keptTo_le (read f j (17 * c)) m
    rw [ih (by omega) (by omega), keptTo_succ, cut_read _ _ _ _ (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, r - (keptTo (read f j (17 * c)) m).length = k + 1 := ⟨r - (keptTo (read f j (17 * c)) m).length - 1, by omega⟩
    cases e : candidate (read f (j + 17 * m) 17) with
    | none =>
      simp only [Option.toList_none, List.append_nil, hk, draws_cons, drawQ, firstKept_skip e, Nat.mul_succ, Nat.add_assoc]
    | some v =>
      have : r - (keptTo (read f j (17 * c)) m ++ (some v).toList).length = k := by simp; omega
      rw [this, hk, draws_cons, drawQ, Glaze.firstKept_first e]
      simp [Nat.mul_succ, Nat.add_assoc, Function.comp_def, drawQ]
theorem firstKept_from {α w} {keep : Bytes → Option α} {f : Flow} {i q} (hq : firstKept w keep f i = some q) : i ≤ q.2 := by
  unfold firstKept at hq
  split at hq
  · rw [← Option.some.inj hq]; exact Nat.le_add_right _ _
  · cases hq
theorem draws_from {f : Flow} {n i p} (h : draws (drawQ f) n i = some p) : i ≤ p.2 := by
  induction n generalizing i p with
  | zero => cases h; rfl
  | succ n ih =>
    rw [draws_cons] at h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    have := ih hr
    have := firstKept_from hq
    dsimp only at *; omega
theorem fill_turn {f j} (s : mldsa.keccak.Stream) (o : Slice zq.Zq) (b : Array U8 136#usize) (d : Usize) (g : Gives s f j) (h : d.val < o.val.length) :
    zq.Zq.fill_loop.body s o b d ⦃ r => ∃ s' o' b' d' c, r = .cont (s', o', b', d') ∧ 0 < c ∧ c ≤ o.val.length - d.val ∧ Gives s' f (j + 17 * c) ∧
      d'.val = d.val + (keptTo (read f j (17 * c)) c).length ∧
      ∃ x, AreZ x (keptTo (read f j (17 * c)) c) ∧ o'.val = o.val.take d.val ++ x ++ o.val.drop d'.val ⦄ := by
  unfold zq.Zq.fill_loop.body
  rw [if_pos (by scalar_tac)]
  step as ⟨i2, h2⟩
  have : (if i2 < 8#usize then (let i3 := Slice.len o; i3 - d) else ok 8#usize) ⦃ c => 0 < c.val ∧ c.val ≤ 8 ∧ c.val ≤ o.val.length - d.val ⦄ := by
    split
    · step; scalar_tac
    · exact (spec_ok _).2 (by scalar_tac)
  refine spec_bind this fun c ⟨c0, c8, cr⟩ => ?_
  step as ⟨n, hn⟩
  step as ⟨s1, back, e1, e2, e3⟩
  step with Mldsa.squeeze_spec s s1 g as ⟨t, y, y1, y2, y3⟩
  step as ⟨n', hn'⟩
  step as ⟨s4, h4, h4'⟩
  have l1 : s1.val.length = 17 * c.val := by scalar_tac
  have b4 : bytes s4.val = read f j (17 * c.val) := by
    rw [h4, Array.val_to_slice, e3, ← l1, ← y2]
    simp [List.setSlice!, List.slice, hn', y1, l1, show 17 * c.val ≤ 136 by omega]
  have l4 : s4.val.length = 17 * c.val := by simpa [Mldsa.read] using congrArg List.length b4
  refine spec_bind (keep_spec s4 o d (by scalar_tac)) ?_
  rintro ⟨d2, o2⟩ ⟨k1, k2⟩
  have : keptZ (bytes s4.val) = keptTo (read f j (17 * c.val)) c.val := by rw [keptZ, keptTo, bytes_length, l4, b4, Nat.mul_div_cancel_left _ (by omega)]
  rw [this] at k1 k2
  exact (spec_ok _).2 ⟨_, _, _, _, c.val, rfl, c0, cr, l1 ▸ y3, k1, k2⟩
theorem fill_spec {f i} (s : mldsa.keccak.Stream) (out : Slice zq.Zq) (g : Gives s f i) :
    Runs (zq.Zq.fill s out) (draws (drawQ f) out.length i) fun r y => AreZ r.2.val y.1 ∧ Gives r.1 f y.2 := by
  let I (σ : mldsa.keccak.Stream × Slice zq.Zq × Array U8 136#usize × Usize) (j : ℕ) : Prop := Gives σ.1 f j ∧ σ.2.1.val.length = out.val.length ∧
    σ.2.2.2.val ≤ out.val.length ∧ ∃ xs, AreZ (σ.2.1.val.take σ.2.2.2.val) xs ∧
      draws (drawQ f) out.length i = (draws (drawQ f) (out.val.length - σ.2.2.2.val) j).map fun q => (xs ++ q.1, q.2)
  have turn (σ j) (h : I σ j) (lt : σ.2.2.2.val < out.val.length) :
      zq.Zq.fill_loop.body σ.1 σ.2.1 σ.2.2.1 σ.2.2.2 ⦃ r => ∃ σ' j', r = .cont σ' ∧ j < j' ∧ I σ' j' ⦄ := by
    obtain ⟨s, o, b, d⟩ := σ
    obtain ⟨g, l, -, xs, hx, e⟩ := h
    dsimp only at *
    refine spec_mono (fill_turn s o b d g (by omega)) ?_
    rintro _ ⟨s', o', b', d', c, rfl, c0, cr, g', hd, x, hx', ho⟩
    have le := keptTo_le (read f j (17 * c)) c
    have lx := hx'.length_eq
    refine ⟨_, j + 17 * c, rfl, by omega, g', by rw [ho]; simp; omega, by dsimp only; omega, xs ++ keptTo (read f j (17 * c)) c, ?_, ?_⟩
    · dsimp only
      rw [ho, List.take_left' (by simp; omega)]; exact List.rel_append hx hx'
    · dsimp only
      rw [e, draws_batch f j c c _ le_rfl (by omega), Option.map_map, hd, Nat.sub_sub]
      simp [Function.comp_def]
  have start (b) : I (s, out, b, 0#usize) i := ⟨g, rfl, by simp, [], by simp [AreZ], by simp⟩
  unfold zq.Zq.fill zq.Zq.fill_loop
  cases e : draws (drawQ f) out.length i with
  | none =>
    have : ∀ b, loop (fun (s1, out1, b1, done2) => zq.Zq.fill_loop.body s1 out1 b1 done2) (s, out, b, 0#usize) = .div := fun b => by
      refine loop_div _ (fun σ => ∃ j, I σ j) ?_ _ ⟨i, start b⟩
      rintro σ ⟨j, h⟩
      refine spec_mono (turn σ j h ?_) fun r ⟨σ', j', a, _, c⟩ => ⟨σ', a, j', c⟩
      obtain ⟨-, -, le, xs, -, e'⟩ := h
      by_contra n
      rw [e, show out.val.length - σ.2.2.2.val = 0 by omega] at e'; cases e'
    show _ = _
    simp only [this]; simp
  | some y =>
    have all (m) : ∀ σ j, I σ j → y.2 - j < m → loop (fun (s1, out1, b1, done2) => zq.Zq.fill_loop.body s1 out1 b1 done2) σ ⦃ r =>
        AreZ r.2.1.val y.1 ∧ Gives r.1 f y.2 ⦄ := by
      induction m with
      | zero => intro _ _ _ h; omega
      | succ m ih =>
        intro σ j h hm
        rw [loop_turn]
        by_cases lt : σ.2.2.2.val < out.val.length
        · refine spec_bind (turn σ j h lt) ?_
          rintro _ ⟨σ', j', rfl, hj, h'⟩
          refine ih σ' j' h' ?_
          obtain ⟨-, -, -, xs, -, e'⟩ := h'
          rw [e] at e'
          obtain ⟨q, hq, e'⟩ := Option.map_eq_some_iff.1 e'.symm
          have := draws_from hq
          rw [← e'] at hm ⊢; dsimp only at *; omega
        · obtain ⟨s, o, b, d⟩ := σ
          obtain ⟨g, l, le, xs, hx, e'⟩ := h
          dsimp only at *
          rw [e, show out.val.length - d.val = 0 by omega] at e'
          cases e'
          unfold zq.Zq.fill_loop.body
          rw [if_neg (by scalar_tac)]
          rw [List.take_of_length_le (by omega)] at hx
          simpa using ⟨hx, g⟩
    refine Runs.some (spec_bind (all _ _ _ (start _) (Nat.lt_succ_self _)) ?_)
    rintro ⟨s1, o1, b1⟩ h
    obtain ⟨b, hb⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) b1
    simp only [uncurry_apply_pair, hb, bind_tc_ok]
    exact (spec_ok _).2 h
theorem draw_spec {f i} (s : mldsa.keccak.Stream) (g : Gives s f i) : Runs (zq.Zq.draw s) (drawQ f i) fun r y => IsZ r.1 y.1 ∧ Gives r.2 f y.2 := by
  unfold zq.Zq.draw
  obtain ⟨s1, back, e0, h1, h2⟩ : ∃ (s1 : Slice zq.Zq) (back : Slice zq.Zq → Array zq.Zq 1#usize), (Array.make 1#usize [zq.Zq.ZERO]).to_slice_mut = (s1, back) ∧ s1.val = [zq.Zq.ZERO] ∧
    back = (Array.make 1#usize [zq.Zq.ZERO]).from_slice := ⟨_, _, rfl, rfl, rfl⟩
  simp only [lift, bind_tc_ok, e0, uncurry_apply_pair]
  have key := fill_spec s s1 g
  have l : s1.length = 1 := by simp [h1]
  rw [l, draws_cons] at key
  cases e : drawQ f i with
  | none => rw [e] at key; show _ = _; rw [show zq.Zq.fill s s1 = .div from key]; simp
  | some y =>
    rw [e] at key
    refine Runs.some (spec_bind key ?_)
    rintro ⟨s2, s3⟩ ⟨a, b⟩
    have l3 : s3.val.length = 1 := a.length_eq
    step as ⟨z, hz⟩
    refine ⟨?_, b⟩
    have := get_z a (i := 0) (by dsimp only; omega)
    simpa [hz, h2, Array.from_slice, l3] using this
end Refine.GlazeLasting.Arith.Own
