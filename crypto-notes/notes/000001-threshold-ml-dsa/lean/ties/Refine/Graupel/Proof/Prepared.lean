import Refine.Graupel.Proof.Rising
/-! # The public part of an attempt, and the returned values -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

open Coord
namespace Prepared
theorem spec_ok_of {α : Type} {x : α} {P : α → Prop} (h : P x) : (.ok x : Result α) ⦃ y => P y ⦄ := by simpa using h
theorem flat_piece {α : Type} (l : List α) (f : α → Bytes) (m k : ℕ) (h : ∀ a ∈ l, (f a).length = m) (a : α)
    (ha : l[k]? = some a) : ((l.flatMap f).drop (m * k)).take m = f a := by
  induction l generalizing k with
  | nil => simp at ha
  | cons b l ih =>
    have hb := h b (by simp)
    cases k with
    | zero => obtain rfl : b = a := by simpa using ha
              simp [← hb]
    | succ k =>
      rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' hb]
      exact ih k (fun a h' => h a (by simp [h'])) (by simpa using ha)
theorem flat_length {α : Type} (l : List α) (f : α → Bytes) (m : ℕ) (h : ∀ a ∈ l, (f a).length = m) :
    (l.flatMap f).length = m * l.length := by
  induction l with
  | nil => simp
  | cons b l ih => simp [h b (by simp), ih fun a h' => h a (by simp [h']), Nat.mul_succ, Nat.add_comm]
theorem pack_v (x : ℕ) : (pack P4 [x]).length = 5 := by rw [pack_length]; simp; decide +kernel
theorem pack_w (v : Rounded) : (pack (2 ^ 14) (vals v)).length = 2688 := by
  rw [pack_length, vals, List.length_ofFn]; decide +kernel
theorem take_piece {α : Type} (x : List α) (m k : ℕ) : x.take (m * (k + 1)) = x.take (m * k) ++ (x.drop (m * k)).take m := by
  rw [Nat.mul_succ, List.take_add]
end Prepared
open Prepared

@[step] theorem read_values_spec (reply : Slice U8) (count : Usize) (h : count.val ≤ 56) :
    session.read_values reply count ⦃ out => match out with
      | .Ok v => v.length = count.val ∧ (∀ x ∈ v.val, x.val < P4) ∧
          bytes reply.val = (nats v.val).flatMap fun x => pack P4 [x]
      | .Err k => k = .Malformed ∧ ∀ l : List ℕ, l.length = count.val → (∀ x ∈ l, x < P4) →
          bytes reply.val ≠ l.flatMap fun x => pack P4 [x] ⦄ := by
  have := usize_big
  unfold session.read_values
  step as ⟨five, h5⟩
  step as ⟨n, hn⟩
  split
  · refine spec_ok_of ⟨rfl, fun l hl _ e => ?_⟩
    have := congrArg List.length e
    rw [flat_length _ _ 5 fun a _ => pack_v a, bytes_length] at this
    scalar_tac
  have hlen : reply.val.length = 5 * count.val := by scalar_tac
  have main : session.read_values_loop ⟨0#usize, count⟩ reply (alloc.vec.Vec.with_capacity U64 count) true ⦃ v b =>
      (b → v.length = count.val ∧ (∀ x ∈ v.val, x.val < P4) ∧ bytes reply.val = (nats v.val).flatMap fun x => pack P4 [x]) ∧
      (¬ b → ∀ l : List ℕ, l.length = count.val → (∀ x ∈ l, x < P4) → bytes reply.val ≠ l.flatMap fun x => pack P4 [x]) ⦄ := by
    unfold session.read_values_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec U64 × Bool) => s.1.length ≤ k ∧
      (s.2 → s.1.length = k ∧ (∀ x ∈ s.1.val, x.val < P4) ∧
        (bytes reply.val).take (5 * k) = (nats s.1.val).flatMap fun x => pack P4 [x]) ∧
      (¬ s.2 → ∀ l : List ℕ, l.length = count.val → (∀ x ∈ l, x < P4) → bytes reply.val ≠ l.flatMap fun x => pack P4 [x]))
      _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
    · rintro k it it' ⟨v, b⟩ hk hn ⟨h0, h1, h2⟩
      dsimp only at h0 h1 h2
      simp only [session.read_values_loop.body, hn, bind_tc_ok]
      step as ⟨five, h5⟩
      step as ⟨s, hs⟩
      step as ⟨p, hp⟩
      step with read_spec s 1#usize p (by rw [hp]; decide) (by decide) as ⟨r, hr⟩
      have hb : bytes s.val = ((bytes reply.val).drop (5 * k.val)).take 5 := by rw [hs, h5, bytes_take, bytes_drop]
      rcases r with y | e
      · obtain ⟨a1, a2, a3⟩ := hr
        obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 (show y.val.val.length = 1 by simpa using a1)
        step*
        refine ⟨_, rfl, by simp_all, fun hb' => ?_, h2⟩
        obtain ⟨b1, b2, b3⟩ := h1 hb'
        have e : i2 = z := by simp_all
        refine ⟨by simp_all, fun x hx => ?_, ?_⟩
        · rw [values1_post, List.mem_append, List.mem_singleton] at hx
          exact hx.elim (b2 x) fun e' => by rw [e', e, ← hp]; exact a2 z (by simp [hz])
        · rw [take_piece, b3, ← hb, ← a3, values1_post, nats_append, List.flatMap_append, hz, hp, e]; simp [nats]
      · refine spec_ok_of ⟨_, rfl, by dsimp only; omega, by simp, fun _ l hl hx e => ?_⟩
        have hk' : k.val < l.length := by omega
        refine hr.2 [l[k.val]] rfl (by simpa [hp] using hx _ (List.getElem_mem hk')) ?_
        rw [hb, e, hp, flat_piece l (fun x => pack P4 [x]) 5 k.val (fun a _ => pack_v a) _ (List.getElem?_eq_getElem hk')]
    · rintro it it' ⟨v, b⟩ hn ⟨-, h1, h2⟩
      simp only [session.read_values_loop.body, hn, bind_tc_ok]
      refine spec_ok_of ⟨_, rfl, fun hb => ?_, h2⟩
      obtain ⟨b1, b2, b3⟩ := h1 hb
      exact ⟨b1, b2, by rw [← b3, List.take_of_length_le (by simp [hlen])]⟩
  step with main as ⟨v, b, h1, h2⟩
  split
  · exact spec_ok_of (h1 ‹_›)
  · exact spec_ok_of ⟨rfl, h2 ‹_›⟩

variable (C : Setting)
@[step] theorem attempts_spec (x : session.Task) (t : Task) (h : C.HoldsTask x t) :
    session.Task.attempts x ⦃ n => n.val = 7 * (t.extra + 1) ⦄ := by
  have := usize_big; have := h.1; have := t.extra.2
  unfold session.Task.attempts graupel_fhe.generator.ATTEMPTS
  step*
/-- The public part of attempt a. -/
def HoldsPrepared (y : session.Prepared) (bodies : Bodies) (a : Attempt) : Prop :=
  y.number.val = a.val ∧ bytes y.commitments.val = row (entries (bodies a).2) ∧ nats y.sum.val.val = vals (bodies a).1
theorem prepared_read_malformed (x : session.Task) (reply : Slice U8) (i : Usize) (t : Task) (h : C.HoldsTask x t)
    (hr : reply.length ≠ 7 * (t.extra + 1) * (64 * #t.signers + 2688)) :
    session.Prepared.read x reply i ⦃ out => out = .Err .Malformed ⦄ := by
  have := usize_big; have hl := h.length; have := card_le t.signers; have := t.extra.2
  unfold session.Prepared.read commit.COMMITMENT
  step with attempts_spec C x t h as ⟨n, hn⟩
  step as ⟨a, ha⟩
  step as ⟨w, hw⟩
  step as ⟨b, hb⟩
  have : n.val * b.val ≤ 56 * (64 * 128 + 2688) := Nat.mul_le_mul (by omega) (by scalar_tac)
  step as ⟨c, hc⟩
  rw [if_pos]
  · simp
  · have : b.val = 64 * #t.signers + 2688 := by scalar_tac
    rw [hn, this] at hc; scalar_tac
theorem Prepared.commitments_loop_spec (reply : Slice U8) (i n e : Usize) (v₀ : alloc.vec.Vec U8) (S : Finset Party) (I : Finset Attempt)
    (x : Attempt → ByParty Digest) (a : Attempt) (rest : Bytes) (hon : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a))
    (ha : a ∈ I) (hr : bytes reply.val = byParty x ++ rest) (hi : i.val = place I a) (hn : n.val = #I) (he : e.val = #S)
    (h0 : v₀.val = []) : session.Prepared.read_loop ⟨0#usize, e⟩ reply i n v₀ ⦃ v => bytes v.val = row (entries (x a)) ⦄ := by
  have := usize_big; have hc := card_le S
  have hI : #I ≤ 56 := by simpa using I.card_le_univ
  have hby := byParty_length hon
  have hon' : On (· ∈ S) (x a) := fun j => by simpa [ha] using hon a j
  have ha' := place_lt ha
  have hlen : 64 * #I * #S ≤ reply.val.length := by rw [← bytes_length, hr, List.length_append, hby]; omega
  unfold session.Prepared.read_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = row ((entries (x a)).take k)) _ _ _ _
    (by simp) (by simp [h0, row]) ?_ ?_
  · intro k it it' v hk hn' hv
    obtain ⟨j, hj, e⟩ := exists_place (S := S) (k := k.val) (by omega)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ((hon' j).2 hj)
    have hp := byParty_piece hon (a := a) (j := j) hd
    rw [e] at hp
    have h1 : n.val * k.val ≤ 56 * 128 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : #I * (k.val + 1) ≤ #I * #S := Nat.mul_le_mul_left _ (by omega)
    have h3 : 64 * (#I * k.val + place I a + 1) ≤ 64 * #I * #S := by rw [Nat.mul_succ] at h2; rw [Nat.mul_assoc]; omega
    have hvl : v.val.length ≤ 64 * 128 := by
      rw [← bytes_length, hv, row_length, List.length_take, entries_length hon']; omega
    simp only [session.Prepared.read_loop.body, hn', bind_tc_ok, commit.COMMITMENT]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have e3 : i2.val = #I * k.val + place I a := by rw [e2, e1, hn, hi]
    have e4 : (64#usize).val = 64 := rfl
    step with piece_spec reply 64#usize i2 (by rw [e3, e4]; exact h3.trans hlen) (by omega) as ⟨s, hs'⟩
    have hsl : s.val.length ≤ 64 := by rw [hs', List.length_take]; omega
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    have h4 : (entries (x a))[k.val]? = some d := by rw [← e, entries_place hon' hj, hd]
    rw [hv', bytes_append, hv, hs', bytes_take, bytes_drop, hr, List.take_add_one (i := k.val), h4, e3,
      List.drop_append_of_le_length (by rw [hby]; omega), List.take_append_of_le_length
        (by rw [List.length_drop, hby]; omega), hp]
    simp [row]
  · intro it it' v hn' hv
    simp only [session.Prepared.read_loop.body, hn', bind_tc_ok]
    exact spec_ok_of ⟨_, rfl, by rw [hv, List.take_of_length_le (by rw [entries_length hon', he])]⟩
@[step] theorem prepared_read_spec (x : session.Task) (reply : Slice U8) (i : Usize) (t : Task) (bodies : Bodies) (a : Attempt)
    (h : C.HoldsTask x t) (hs : Shaped t bodies) (hr : bytes reply.val = bodiesBytes t bodies) (ha : t.Has a)
    (hi : i.val = a.val) : session.Prepared.read x reply i ⦃ out => ∃ y, out = .Ok y ∧ HoldsPrepared y bodies a ⦄ := by
  have := usize_big; have hl := h.length; have hc := card_le t.signers; have := t.extra.2
  have hlen : reply.val.length = 7 * (t.extra + 1) * (64 * #t.signers + 2688) := by
    rw [← bytes_length, hr, bodiesBytes_length hs]
  have hon : ∀ a, On (fun j => j ∈ t.signers ∧ a ∈ ({a | t.Has a} : Finset Attempt)) ((fun a => (bodies a).2) a) :=
    fun a j => by simpa using (hs a).1 j
  have hby := byParty_length hon
  rw [card_has] at hby
  have ha' : a.val < 7 * (t.extra + 1) := ha
  unfold session.Prepared.read commit.COMMITMENT
  step with attempts_spec C x t h as ⟨n, hn⟩
  step as ⟨u, hu⟩
  step as ⟨w, hw⟩
  step as ⟨b, hb⟩
  have : n.val * b.val ≤ 56 * (64 * 128 + 2688) := Nat.mul_le_mul (by omega) (by scalar_tac)
  step as ⟨c, hc⟩
  have hb' : b.val = 64 * #t.signers + 2688 := by scalar_tac
  rw [if_neg (by rw [hn, hb'] at hc; scalar_tac)]
  step as ⟨u', hu'⟩
  have loop := commitments_loop_spec reply i n x.signers.len (alloc.vec.Vec.with_capacity U8 u') _ _ _ a _ hon (by simpa using ha) hr
    (by rw [place_has ha, hi]) (by rw [card_has, hn]) (by simp [hl]) rfl
  step with loop as ⟨v, hv⟩
  step as ⟨i7, e7⟩
  have h7 : i7.val * n.val = 64 * (7 * (t.extra + 1)) * #t.signers := by
    rw [e7, hn]; simp only [vec_len_val, hl]; show 64 * _ * _ = _; ring
  have h8 : 64 * (7 * (t.extra + 1)) * #t.signers ≤ 64 * 56 * 128 := Nat.mul_le_mul (by omega) (card_le _)
  step as ⟨i8, e8⟩
  have h9 : reply.val.length = i8.val + 2688 * (7 * (t.extra + 1)) := by rw [hlen, e8, h7]; ring
  step as ⟨sums, hsums⟩
  step as ⟨w', hw'⟩
  step with piece_spec sums w' i (by simp only [Slice.length, hsums, List.length_drop, h9, hw', hi]; omega) (by omega) as ⟨s, hs'⟩
  step as ⟨lk, hlk⟩
  step as ⟨m, hm⟩
  have hb : bytes s.val = pack m.val (vals (bodies a).1) := by
    rw [hs', hsums, bytes_take, bytes_drop, bytes_drop, hr, bodiesBytes, List.drop_left' (by rw [hby, e8, h7]), hw', hi, hm]
    refine flat_piece _ _ 2688 _ (fun a _ => pack_w _) a ?_
    have := sort_place (S := {a | t.Has a}) (j := a) (by simpa using ha)
    rw [place_has ha] at this
    rwa [filter_has t]
  have hv' : ∀ y ∈ vals (bodies a).1, y < m.val := fun y hy => by
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    rw [hm]; exact ZMod.val_lt _
  step with read_spec s lk m (by omega) (by omega) as ⟨r, hr'⟩
  rcases r with y | e
  · obtain ⟨a1, a2, a3⟩ := hr'
    simp only [branch_ok, bind_tc_ok]
    refine spec_ok_of ⟨_, rfl, hi, hv, pack_inj (m := m.val) (by rw [nats_length, vals, List.length_ofFn]; exact a1.trans hlk)
      (fun z hz => ?_) hv' (a3.trans hb)⟩
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    exact a2 z' hz'
  · exact (hr'.2 _ (by rw [vals, List.length_ofFn, hlk]) hv' hb.symm).elim

/-- The low 14 bits of each word. -/
abbrev Prepared.Low (w : List U16) (v : Rounded) : Prop := (nats w).map (· % 2 ^ 14) = vals v
theorem Prepared.low_iff {w : List U16} {v : Rounded} :
    Low w v ↔ w.length = 1536 ∧ ∀ k : Fin (6 * 256), w[k.val]!.val % 2 ^ 14 = (v k).val := by
  constructor
  · intro h
    have hl : w.length = 1536 := by have := congrArg List.length h; rwa [List.length_map, nats_length, vals, List.length_ofFn] at this
    refine ⟨hl, fun k => ?_⟩
    have hk : k.val < w.length := by have := k.2; omega
    have := congrArg (·[k.val]?) h
    simpa only [vals, nats, List.getElem?_map, List.getElem?_ofFn, List.getElem?_eq_getElem hk, Option.map_some, k.2,
      _root_.dite_true, Option.some.injEq, Fin.eta, getElem!_pos w k.val hk] using this
  · rintro ⟨hl, h⟩
    refine List.ext_getElem (by rw [List.length_map, nats_length, vals, List.length_ofFn, hl]) fun k h1 h2 => ?_
    have hk : k < w.length := by simpa using h1
    have := h ⟨k, by omega⟩
    rw [getElem!_pos w k hk] at this
    simpa only [vals, nats, List.getElem_map, List.getElem_ofFn] using this
theorem Prepared.vals_get {ty} {l : List (UScalar ty)} {v : Rounded} (h : nats l = vals v) :
    l.length = 1536 ∧ ∀ k : Fin (6 * 256), l[k.val]!.val = (v k).val := by
  have hl : l.length = 1536 := by have := congrArg List.length h; rwa [nats_length, vals, List.length_ofFn] at this
  refine ⟨hl, fun k => ?_⟩
  have hk : k.val < l.length := by have := k.2; omega
  have := congrArg (·[k.val]?) h
  simpa only [vals, nats, List.getElem?_map, List.getElem?_ofFn, List.getElem?_eq_getElem hk, Option.map_some, k.2,
    _root_.dite_true, Option.some.injEq, Fin.eta, getElem!_pos l k.val hk] using this
theorem Prepared.uncover_spec (w : Slice U16) (s : Slice U64) (u v : Rounded) (hw : Low w.val u) (hs : nats s.val = vals v) :
    session.uncover w s ⦃ r => Low r.val (u - v) ⦄ := by
  obtain ⟨l1, h1⟩ := low_iff.1 hw
  obtain ⟨l2, h2⟩ := vals_get hs
  unfold session.uncover session.uncover_loop
  refine index_loop _ (fun n (r : Slice U16) => r.val.length = 1536 ∧ ∀ k : Fin (6 * 256),
    r.val[k.val]!.val % 2 ^ 14 = if k.val < n then ((u - v) k).val else (u k).val) _ _ _ _ (by simp) ⟨l1, by simpa using h1⟩ ?_ ?_
  · rintro n it it' r hn hit ⟨l3, h3⟩
    have hn' : n.val < 1536 := by scalar_tac
    simp only [session.uncover_loop.body, hit, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', l3], fun k => ?_⟩
    by_cases e : k.val = n.val
    · have e1 := h3 k; have e2 := h2 k
      rw [e, if_neg (lt_irrefl _), getElem!_pos _ _ (by omega), ← ha] at e1
      rw [e, getElem!_pos _ _ (by omega), ← hb] at e2
      have e3 : r'.val[k.val]! = d := by rw [hr', e]; simp [l3, hn']
      have hv : (v k).val < 2 ^ 14 := ZMod.val_lt _
      have hu : (u k).val < 2 ^ 14 := ZMod.val_lt _
      have e4 : ((u - v) k).val = ((u k).val + 2 ^ 14 - (v k).val) % 2 ^ 14 := by
        have : (u - v) k = (((u k).val + 2 ^ 14 - (v k).val : ℕ) : ZMod (2 ^ 14)) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]; rfl
        rw [this, ZMod.val_natCast]
      have e5 : c.val = b.val := by rw [hc]; scalar_tac
      have e6 : d.val = (a.val + (2 ^ 16 - c.val)) % 2 ^ 16 := by rw [hd]; simp [U16.size, U16.numBits]
      rw [e3, if_pos (by omega), e4, e6]; omega
    · have : r'.val[k.val]! = r.val[k.val]! := by rw [hr']; simp [List.getElem?_set, Ne.symm e]
      rw [this, h3 k]
      exact if_congr (by omega) rfl rfl
  · rintro it it' r hit ⟨l3, h3⟩
    simp only [session.uncover_loop.body, hit, bind_tc_ok]
    exact spec_ok_of ⟨_, rfl, low_iff.2 ⟨l3, fun k => by rw [h3 k, if_pos (by have := k.2; scalar_tac)]⟩⟩
theorem Prepared.copy_spec (y : session.Prepared) (n : Usize) (w₀ : alloc.vec.Vec U16) (v : Rounded) (hn : n.val = 1536)
    (h0 : w₀.val = []) (hy : nats y.sum.val.val = vals v) :
    session.Prepared.open_w_loop0 ⟨0#usize, n⟩ y w₀ ⦃ y' w => y' = y ∧ Low w.val v ⦄ := by
  obtain ⟨l2, h2⟩ := vals_get hy
  have := usize_big
  unfold session.Prepared.open_w_loop0
  refine index_loop _ (fun m (r : alloc.vec.Vec U16) => r.val.length = m ∧ ∀ k : Fin (6 * 256), k.val < m →
    r.val[k.val]!.val % 2 ^ 14 = (v k).val) _ _ _ _ (by simp) (by simp [h0]) ?_ ?_
  · rintro m it it' r hm hit ⟨l3, h3⟩
    simp only [session.Prepared.open_w_loop0.body, hit, bind_tc_ok]
    step as ⟨z, hz⟩
    subst hz
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', l3], fun k hk => ?_⟩
    by_cases e : k.val = m.val
    · have e2 := h2 k
      rw [e, getElem!_pos _ _ (by omega), ← ha] at e2
      have hv : (v k).val < 2 ^ 14 := ZMod.val_lt _
      have e3 : r'.val[k.val]! = b := by rw [hr', e, ← l3]; simp
      have : b.val = a.val := by rw [hb]; scalar_tac
      rw [e3]; omega
    · have : r'.val[k.val]! = r.val[k.val]! := by
        rw [hr', getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega), List.getElem_append_left]
      rw [this, h3 k (by omega)]
  · rintro it it' r hit ⟨l3, h3⟩
    simp only [session.Prepared.open_w_loop0.body, hit, bind_tc_ok]
    exact spec_ok_of ⟨_, rfl, rfl, low_iff.2 ⟨by omega, fun k => h3 k (by have := k.2; omega)⟩⟩

@[step] theorem prepared_open_w_spec (y : session.Prepared) (x : session.Task) (rid : Str 64#usize) (openers : Slice U8)
    (count k : Usize) (t : Task) (bodies : Bodies) (I : Finset Attempt) (o : Attempt → ByParty Opener) (a : Attempt)
    (hy : HoldsPrepared y bodies a) (h : C.HoldsTask x t) (hs : Shaped t bodies) (ht : t.Has a) (ha : a ∈ I)
    (ho : ∀ a, On (fun j => j ∈ t.signers ∧ a ∈ I) (o a)) (hx : bytes openers.val = byParty o)
    (hc : count.val = #I) (hk : k.val = place I a) : @session.Prepared.open_w C.X y x rid openers count k ⦃ out =>
      if ∀ j, ∀ v ∈ o a j, (bodies a).2 j = some (C.O (.wCommit (dig rid) a j v)).1 then
        ∃ w, out = .Ok w ∧ (nats w.val).map (· % 2 ^ 14) = vals (openedW C.O t (dig rid) bodies o a)
      else out = .Err .BadOpening ⦄ := by
  have := usize_big; have hl := h.length; have hS := card_le t.signers
  have hI : #I ≤ 56 := by simpa using I.card_le_univ
  have ha' := place_lt ha
  have hon : On (· ∈ t.signers) (bodies a).2 := fun j => by simpa [ht] using (hs a).1 j
  have hoa : On (· ∈ t.signers) (o a) := fun j => by simpa [ha] using ho a j
  have hlen : openers.val.length = 48 * #I * #t.signers := by rw [← bytes_length, hx, byParty_length ho]
  have hcl : y.commitments.val.length = 64 * #t.signers := by rw [← bytes_length, hy.2.1, row_length, entries_length hon]
  unfold session.Prepared.open_w
  step as ⟨n, hn⟩
  step as ⟨n', hn'⟩
  step with copy_spec y n' (alloc.vec.Vec.with_capacity U16 n) _ hn' rfl hy.2.2 as ⟨y', w, hy', hw⟩
  subst y'
  have main : @session.Prepared.open_w_loop1 C.X ⟨0#usize, x.signers.len⟩ y x.signers rid openers count k w true ⦃ w' b =>
      Low w'.val (openedW C.O t (dig rid) bodies o a) ∧
      (b ↔ ∀ j, ∀ v ∈ o a j, (bodies a).2 j = some (C.O (.wCommit (dig rid) a j v)).1) ⦄ := by
    unfold session.Prepared.open_w_loop1
    refine index_loop _ (fun m (s : alloc.vec.Vec U16 × Bool) =>
      Low s.1.val ((bodies a).1 - ∑ j ∈ t.signers with place t.signers j < m, (C.O (.wCommit (dig rid) a j ((o a j).getD 0))).2) ∧
      (s.2 ↔ ∀ j ∈ t.signers, place t.signers j < m → ∀ v ∈ o a j, (bodies a).2 j = some (C.O (.wCommit (dig rid) a j v)).1))
      _ _ _ _ (by simp) ⟨by simpa using hw, by simp⟩ ?_ ?_
    · rintro m it it' ⟨w, b⟩ hm hit ⟨h1, h2⟩
      dsimp only at h1 h2
      obtain ⟨j, hj, e⟩ := exists_place (S := t.signers) (k := m.val) (by scalar_tac)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hoa j).2 hj)
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ((hon j).2 hj)
      have hm' : m.val < #t.signers := by scalar_tac
      have hp := byParty_piece ho hv
      rw [e] at hp
      have h3 : count.val * m.val ≤ 56 * 128 := Nat.mul_le_mul (by omega) (by omega)
      have h4 : #I * (m.val + 1) ≤ #I * #t.signers := Nat.mul_le_mul_left _ (by omega)
      have h5 : 48 * (#I * m.val + place I a + 1) ≤ openers.val.length := by
        rw [Nat.mul_succ] at h4; rw [hlen, Nat.mul_assoc]; omega
      simp only [session.Prepared.open_w_loop1.body, hit, bind_tc_ok, commit.OPENER, commit.COMMITMENT]
      step as ⟨i, hi⟩
      have hi' : Names i j := by
        have := numbers_place hj
        rw [← h.2.1, e] at this
        rw [hi]; simpa [bytes, hl, hm'] using this
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have e3 : i2.val = #I * m.val + place I a := by rw [e2, e1, hc, hk]
      step with piece_spec openers 48#usize i2 (by rw [e3]; exact h5) (by omega) as ⟨s, hs'⟩
      have hs2 : Are s.val v := by rw [Are, hs', bytes_take, bytes_drop, hx, e3, hp]
      step with hash_commit_w_spec C rid y.number i s a j v hy.1 hi' hs2 as ⟨due, hide, hdue, hhide⟩
      have test : (if b then (do
          let s1 ← wire.piece y.commitments.deref 64#usize m
          let r ← commit.check due s1
          core.result.Result.is_ok r) else .ok false : Result Bool) ⦃ b' =>
          (b' ↔ b ∧ (bodies a).2 j = some (C.O (.wCommit (dig rid) a j v)).1) ⦄ := by
        cases b
        · simp
        simp only [if_true]
        step with piece_spec y.commitments.deref 64#usize m (by simp [alloc.vec.Vec.deref, hcl]; omega) (by omega) as ⟨s1, hs1⟩
        have : bytes s1.val = List.ofFn d := by
          rw [hs1, bytes_take, bytes_drop]
          simp only [alloc.vec.Vec.deref, Slice.from_val]
          rw [hy.2.1, row_piece _ _ d (by rw [← e, entries_place hon hj, hd])]
        step as ⟨r, hr⟩
        have key : due.val = s1.val ↔ (bodies a).2 j = some (C.O (.wCommit (dig rid) a j v)).1 := by
          rw [hd, ← hdue, ← bytes_inj, this, ← ofFn_fixed 64 due.val (by simp), List.ofFn_inj, Option.some.injEq, eq_comm]
        rw [hr, ← key]
        by_cases hh : due.val = s1.val <;> simp [core.result.Result.is_ok, hh]
      step with test as ⟨b', hb'⟩
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      step as ⟨z, hz⟩
      step with uncover_spec w.slice z.deref _ _ h1 (by rw [hz]; simpa [alloc.vec.Vec.deref] using hhide) as ⟨s2, hs2'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [← e, filter_succ hj, sum_insert (by simp), hv, Option.getD_some, e, add_comm, ← sub_sub]
        simpa using hs2'
      · rw [hb', h2]
        refine ⟨fun ⟨p, q⟩ l hl hlt u hu => ?_, fun p => ⟨fun l hl hlt => p l hl (by omega), p j hj (by omega) v hv⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | hlt
        · exact p l hl hlt u hu
        · obtain rfl : l = j := by
            have := sort_place hl; rw [hlt, ← e, sort_place hj] at this; exact (Option.some.inj this).symm
          obtain rfl : u = v := Option.some.inj (hu.symm.trans hv)
          exact q
    · rintro it it' ⟨w, b⟩ hit ⟨h1, h2⟩
      simp only [session.Prepared.open_w_loop1.body, hit, bind_tc_ok]
      have hall : ∀ j ∈ t.signers, place t.signers j < x.signers.len.val := fun j hj => by have := place_lt hj; scalar_tac
      refine spec_ok_of ⟨_, rfl, ?_, h2.trans ⟨fun p j u hu => ?_, fun p j _ _ => p j⟩⟩
      · rwa [filter_true_of_mem hall] at h1
      · have hj := (hoa j).1 (by rw [hu]; rfl)
        exact p j hj (hall j hj) u hu
  step with main as ⟨w', b, h1, h2⟩
  split
  · exact spec_ok_of (by rw [if_pos (h2.1 ‹_›)]; exact ⟨_, rfl, h1⟩)
  · exact spec_ok_of (by rw [if_neg (fun p => ‹¬ b = true› (h2.2 p))])
end Refine.Graupel
