import Refine.GlazeLasting.Proof.Streams.Member
import Refine.GlazeProof.Proof.HashDraws
import Refine.MoulinUnaided.Proof.CoreField
import Refine.MoulinUnaided.Proof.ChannelTask
import Refine.MoulinUnaided.Proof.Ring.Prime
/-! # Streams of pairs, tags, and pads modulo P -/
noncomputable section
namespace Refine.GlazeLasting.Streams
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read Gives Took)
open Glaze (F Flow Runs Words64 strings strs text back_val strs_index label draws firstKept)
open Glaze.Argument (sample)
open Refine.MoulinUnaided (Word)
open Refine.MoulinUnaided.Wire (Holding)

theorem absorb_parts_spec {r n d} (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 40) (k : ℕ) :
    ∀ (y) (i : Usize) (M), i.val + k = x.val.length → Took y r n d M →
      pairs.absorb_parts y x i ⦃ z => Took z r n d (M ++ strings ((parts x.val).drop i.val)) ⦄ := by
  induction k with
  | zero =>
    intro y i M hi h
    rw [pairs.absorb_parts, if_neg (by scalar_tac), List.drop_eq_nil_of_le (by simp [parts]; omega)]
    simpa [strings] using h
  | succ k ih =>
    intro y i M hi h
    have hlt : i.val < x.val.length := by omega
    rw [pairs.absorb_parts, if_pos (by scalar_tac)]
    step as ⟨s, hs⟩
    step
    have := hx s (hs ▸ List.getElem_mem hlt)
    step with Mldsa.absorb_string_spec y s h (by simp only [Slice.length] at this; omega) as ⟨y1, h1⟩
    step as ⟨j, hj⟩
    refine spec_mono (ih y1 j _ (by omega) h1) fun z hz => ?_
    rw [List.drop_eq_getElem_cons (by simpa [parts] using hlt)]
    simpa [parts, strings, hs, hj] using hz

variable {p : pairs.Pairs} {π : Pairs}
theorem shape (h : PairsIs p π) : π.set = nats p.set.val ∧ π.place = p.place.val ∧ π.keys = strs p.keys.val.val ∧
    p.set.val.length = π.set.length ∧ p.keys.val.val.length = π.set.length := by
  have := h.2.2.2.2.2
  rw [h.1] at this ⊢
  simpa [strs] using this
theorem len_spec' (h : PairsIs p π) : p.len ⦃ r => r.val = π.set.length ⦄ := by simp [pairs.Pairs.len, (shape h).2.2.2.1]
theorem set_get (h : PairsIs p π) (j : Usize) (hj : j.val < π.set.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) p.set j ⦃ r => r.val = π.set[j.val]! ⦄ := by
  obtain ⟨e, -, -, l, -⟩ := shape h
  step as ⟨a, ha⟩
  rw [getElem!_pos π.set j.val hj, ha]; simp [e, nats]
theorem own_spec' (h : PairsIs p π) : p.party ⦃ r => r.val = π.party ⦄ := by
  have e := (shape h).2.1
  exact spec_mono (set_get h p.place (e ▸ h.2.2.2.2.1)) fun r hr => by rw [hr, Pairs.party, e]
theorem stream_spec' {s l} (other : Usize) (ab : Array Usize 2#usize) (x : Slice (Slice U8)) (h : PairsIs p π) (hs : Spells s l) (hx : Parts 40 x)
    (ho : other.val < π.set.length) : p.stream other s ab x ⦃ r => Gives r (π.stream other.val l ab.val[0]!.val ab.val[1]!.val (parts x.val)) 0 ⦄ := by
  obtain ⟨-, -, e, -, lk⟩ := shape h
  unfold pairs.Pairs.stream
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step as ⟨a, ha⟩
  have t : core.str.Str.as_bytes s ⦃ r => bytes r.val = label l ⦄ := (spec_ok _).2 hs.1
  refine spec_bind t fun t ht => ?_
  have lt : t.val.length < 2 ^ 10 := by rw [← bytes_length, ht]; exact hs.2.2
  refine spec_bind (Mldsa.kmac256_spec _ t (by simp) (by omega)) fun y hy => ?_
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine spec_bind (Mldsa.absorb_string_spec y _ hy (by simp)) fun y1 h1 => spec_bind (absorb_parts_spec x hx.2 x.val.length y1 0#usize _ (by simp) h1)
    fun y2 h2 => spec_mono (Mldsa.finish_kmac_xof_spec y2 h2) fun r hr => ?_
  rw [List.append_assoc (Mldsa.kmacHead _ _), Mldsa.kmac_eq, ht] at hr
  rw [Pairs.stream, kmac, e, strs_index _ _ (by omega), ← ha, getElem!_pos ab.val 0 (by simp), getElem!_pos ab.val 1 (by simp), ← hi, ← hj, le_cast, le_cast]
  simpa [strings, Array.make] using hr
theorem tag_spec' (other : Usize) (sends : Bool) (step : U8) (ctx m : Slice U8) (h : PairsIs p π) (ho : other.val < π.set.length) (hc : ctx.length < 2 ^ 40)
    (hm : m.length < 2 ^ 40) : p.tag other sends step ctx m ⦃ r => bytes r.val = π.tag other.val sends step.val (bytes ctx.val) (bytes m.val) ⦄ := by
  unfold pairs.Pairs.tag
  refine spec_bind (own_spec' h) fun a ha => spec_bind (set_get h other ho) fun b hb => ?_
  cases sends <;> simp only [if_true, if_false, Bool.false_eq_true, lift, bind_tc_ok, Array.to_slice_mut] <;>
    refine spec_bind (stream_spec' other _ _ h (spells _ (by simp)) ⟨by simp, by simp; exact ⟨hc, hm⟩⟩ ho) fun s hs => ?_ <;>
    step with Mldsa.squeeze_spec s _ hs as ⟨t, y, y1, y2, y3⟩ <;>
    rw [back_val (N := 32#usize) _ y (by simpa using y1), y2, Pairs.tag, ← ha, ← hb, le_one] <;> simp [parts, Array.make]
theorem hand_spec' (w : Words64) (other : Usize) (step : U8) (ctx m : Slice U8) (out : alloc.vec.Vec U8) (h : PairsIs p π) (ho : other.val < π.set.length)
    (hc : ctx.length < 2 ^ 40) (hm : m.length < 2 ^ 40) (hl : out.length < 2 ^ 40) :
    p.hand other step ctx m out ⦃ r => text r = text out ++ π.hand other.val step.val (bytes ctx.val) (bytes m.val) ⦄ := by
  have big : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, show System.Platform.numBits = 64 from w]
  unfold pairs.Pairs.hand
  step as ⟨o, e⟩
  refine spec_bind (tag_spec' other true step ctx m h ho hc hm) fun a ha => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  simp [text, Pairs.hand, hr, e, ha]
theorem handed_spec' [Ext] (other : Usize) (step : U8) (ctx b : Slice U8) (h : PairsIs p π) (ho : other.val < π.set.length) (hc : ctx.length < 2 ^ 40)
    (hb : b.length < 2 ^ 40) : p.handed other step ctx b ⦃ r => r.map (bytes ·.val) = π.handed other.val step.val (bytes ctx.val) (bytes b.val) ⦄ := by
  unfold pairs.Pairs.handed Pairs.handed
  have c := Usize.checked_sub_bv_spec b.len pairs.TAG
  simp only [lift, bind_tc_ok, bytes_length]
  cases e : Usize.checked_sub b.len pairs.TAG with
  | none =>
    simp only [e, tag_val, Slice.len_val] at c
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    rw [if_neg fun x => by have := x.1; simp only [Slice.length] at c; omega]; rfl
  | some n =>
    simp only [e, tag_val, Slice.len_val, Slice.length] at c
    simp only [branch_some, bind_tc_ok]
    step as ⟨s, s1, s2⟩
    refine spec_bind (tag_spec' other false step ctx s h ho hc (by simp only [Slice.length] at *; omega)) fun a ha => ?_
    step as ⟨t, t1, t2⟩
    refine spec_bind (MoulinUnaided.Wire.same_spec _ _) fun v hv => ?_
    have es : bytes s.val = (bytes b.val).take (b.val.length - 32) := by rw [s1, ← bytes_take, c.2.1]; simp [List.slice]
    have et : bytes t.val = (bytes b.val).drop (b.val.length - 32) := by rw [t1, ← bytes_drop, c.2.1]
    rw [to_slice_val] at hv
    simp only [← es, ← et, ← ha, bytes_inj]
    split
    · next d =>
      step as ⟨u, u1, u2⟩
      rw [if_pos ⟨c.1, (hv.1 d).symm⟩, Option.map_some, u1, s1]
    · next d => exact (spec_ok _).2 (by rw [if_neg fun x => d (hv.2 x.2.symm)]; rfl)

theorem draw_p_runs {f i} (s : mldsa.keccak.Stream) (h : Gives s f i) : Runs (pairs.draw_p s) (sample f i) fun r y => Word r.1 y.1 ∧ Gives r.2 f y.2 := by
  unfold pairs.draw_p pairs.draw_p_loop sample
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  have key := Runs.firstKept (fun (x : mldsa.keccak.Stream × zeroize.Zeroizing (Array U8 8#usize)) => pairs.draw_p_loop.body x.1 x.2) 6
    (fun x => if number x % 2 ^ 44 < Moulin.P then some ((number x % 2 ^ 44 : ℕ) : F) else none) f
    (fun x j => Gives x.1 f j ∧ x.2.val.val.drop 6 = [0#u8, 0#u8]) (fun y q => Gives y.1 f q.2 ∧ (y.2.val : F) = q.1) (s, ⟨Array.repeat 8#usize 0#u8⟩) i
    ⟨h, by simp [Array.repeat_val]⟩ ?_
  · rw [← Option.map_id' (x := firstKept _ _ _ _)]
    refine Runs.map key ?_
    rintro ⟨s1, v⟩ q - ⟨h1, h2⟩
    exact spec_bind (MoulinUnaided.fp_reduce v) fun x hx => (spec_ok _).2 ⟨h2 ▸ hx, h1⟩
  · rintro ⟨s, b⟩ j ⟨hs, hb⟩
    unfold pairs.draw_p_loop.body
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok, ct.open]
    step as ⟨s1, back, h1, h2, h3⟩
    step with Mldsa.squeeze_spec s s1 hs as ⟨t, y, e1, e2, e3⟩
    have n : s1.val.length = 6 := h2
    have ly : y.val.length = 6 := by omega
    have hy : (back y).val = y.val ++ [0#u8, 0#u8] := by
      rw [h3, ← hb]; simp [List.setSlice!, ly]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have v2 : i2.val = 2 ^ 44 - 1 := by rw [hi2, hi1]; simp [U64.size, U64.numBits]
    have vi : (core.num.U64.from_le_bytes (back y)).val = number (Mldsa.read f j 6) := by
      rw [u64_from_le, hy, bytes_append, show bytes [0#u8, 0#u8] = List.replicate 2 0 from rfl, number_zeros, e2, n]
    have vv : (core.num.U64.from_le_bytes (back y) &&& i2).val = number (Mldsa.read f j 6) % 2 ^ 44 := by
      rw [UScalar.val_and, v2, vi, Nat.and_two_pow_sub_one_eq_mod]
    refine spec_bind MoulinUnaided.Ring.p_val fun q hq => ?_
    rw [n] at e3
    rw [← vv]
    generalize core.num.U64.from_le_bytes (back y) &&& i2 = v
    by_cases c : v.val < Moulin.P
    · rw [if_pos (by simpa [hq] using c), if_pos c]; exact (spec_ok _).2 ⟨_, rfl, e3, rfl⟩
    · rw [if_neg (by simpa [hq] using c), if_neg c]; exact (spec_ok _).2 ⟨_, rfl, e3, by simp [hy, ly]⟩

theorem Holding.get {x : List U64} {v : List F} (h : Holding x v) {i} (hi : i < x.length) : Word x[i] v[i]! := by
  have l : x.length = v.length := by simpa using congrArg List.length h
  have := List.getElem_of_eq h (i := i) (by simpa using hi)
  rw [getElem!_pos v i (by omega)]; simpa [nats, Word] using this
theorem Holding.set {x : List U64} {v : List F} (h : Holding x v) {a b} (e : Word a b) (i) : Holding (x.set i a) (v.set i b) := by
  unfold Holding nats at *
  rw [List.map_set, List.map_set, h, show a.val = b.val from e]
theorem zip_step {α : Type} (g : α → α → α) (v xs : List α) (q : α) (h : xs.length < v.length) :
    (List.zipWith g v xs ++ v.drop xs.length)[xs.length]'(by simp; omega) = v[xs.length] ∧
    (List.zipWith g v xs ++ v.drop xs.length).set xs.length (g v[xs.length] q) = List.zipWith g v (xs ++ [q]) ++ v.drop (xs ++ [q]).length := by
  induction xs generalizing v with
  | nil => cases v with
    | nil => simp at h
    | cons a v => simp
  | cons x xs ih => cases v with
    | nil => simp at h
    | cons a v => simpa using ih v (by simpa using h)
theorem add_draws_runs {f v} (s : mldsa.keccak.Stream) (add : Bool) (values : Slice U64) (h : Gives s f 0) (hv : Holding values.val v) :
    Runs (pairs.add_draws s add values) ((drawsP f v.length).map fun x => List.zipWith (fun a b => if add then a + b else a - b) v x)
      fun r y => Holding r.val y ∧ y.length = v.length := by
  have l : values.val.length = v.length := by simpa using congrArg List.length hv
  unfold pairs.add_draws pairs.add_draws_loop drawsP
  have key := Runs.draws_loop (fun (x : Span × mldsa.keccak.Stream × Slice U64) => pairs.add_draws_loop.body add x.1 x.2.1 x.2.2) (sample f)
    (fun xs j σ => Gives σ.1 f j ∧ Holding σ.2.val (List.zipWith (fun a b => if add then a + b else a - b) v xs ++ v.drop xs.length))
    (fun r q => Holding r.val (List.zipWith (fun a b => if add then a + b else a - b) v q.1) ∧ q.1.length = v.length) values.len (s, values) 0
    ⟨h, by simpa using hv⟩ ?_ ?_
  · rw [show values.len.val = v.length by simpa using l] at key
    cases e : draws (sample f) v.length 0 <;> rw [e] at key
    · exact key
    · exact spec_mono key fun r hr => ⟨hr.1, by simp [hr.2]⟩
  · rintro k it it' ⟨s, x⟩ xs j hk e hx ⟨h1, h2⟩
    have hk : k.val < v.length := by simpa [← l] using hk
    have lx : x.val.length = v.length := by have := congrArg List.length h2; simp at this; omega
    simp only [pairs.add_draws_loop.body, e, bind_tc_ok]
    rw [← Option.map_id' (x := sample f j)]
    refine Runs.map (draw_p_runs s h1) ?_
    rintro ⟨a, s1⟩ q - ⟨c, g⟩
    dsimp only at *
    step as ⟨u, hu⟩
    obtain ⟨z1, z2⟩ := zip_step (fun a b => if add then a + b else a - b) v xs q.1 (by omega)
    simp only [hx] at z1 z2 h2
    have wu : Word u v[k.val] := by
      have := Holding.get h2 (i := k.val) (by omega)
      rwa [← hu, getElem!_pos _ _ (by simp; omega), z1] at this
    have mv : pairs.moved_p add u a ⦃ r => Word r (if add then v[k.val] + q.1 else v[k.val] - q.1) ⦄ := by
      unfold pairs.moved_p
      cases add
      · exact MoulinUnaided.fp_sub wu c
      · exact MoulinUnaided.fp_add wu c
    refine spec_bind mv fun z hz => ?_
    step as ⟨x', hx'⟩
    refine ⟨_, rfl, g, ?_⟩
    rw [hx', Slice.set_val_eq, ← z2]
    exact Holding.set h2 hz k.val
  · rintro it it' ⟨s, x⟩ xs j e hx ⟨h1, h2⟩
    simp only [pairs.add_draws_loop.body, e, bind_tc_ok]
    have : xs.length = v.length := by simpa [← l] using hx
    exact (spec_ok _).2 ⟨_, rfl, by simpa [this] using h2, this⟩

theorem both_spec {s l} (other : Usize) (x : Slice (Slice U8)) (h : PairsIs p π) (hs : Spells s l) (hx : Parts 40 x) (ho : other.val < π.set.length) :
    p.both other s x ⦃ r => Gives r (π.stream other.val l (min π.party π.set[other.val]!) (max π.party π.set[other.val]!) (parts x.val)) 0 ⦄ := by
  unfold pairs.Pairs.both pairs.ordered
  refine spec_bind (own_spec' h) fun a ha => spec_bind (set_get h other ho) fun b hb => ?_
  rw [← ha, ← hb]
  split <;> rename_i c <;> simp only [decide_eq_true_iff, UScalar.lt_equiv] at c <;> simp only [bind_tc_ok] <;>
    refine spec_mono (stream_spec' other _ x h hs hx ho) fun r hr => ?_
  · rw [min_eq_left c.le, max_eq_right c.le]; exact hr
  · rw [min_eq_right (by omega), max_eq_left (by omega)]; exact hr
theorem add_zero_p_runs {s l v} (x : Slice (Slice U8)) (values : Slice U64) (h : PairsIs p π) (hs : Spells s l) (hx : Parts 40 x) (hv : Holding values.val v) :
    Runs (p.add_zero_p s x values) (π.padP l (parts x.val) v) fun r y => Holding r.val y ∧ y.length = v.length := by
  have big := usize_big
  have few := h.2.2.2.1
  have pl := (shape h).2.1
  let g (v : List F) (o : ℕ) := (drawsP (π.stream o l (min π.party π.set[o]!) (max π.party π.set[o]!) (parts x.val)) v.length).map fun y =>
    List.zipWith (fun a b => if π.place < o then a + b else a - b) v y
  have key (k : ℕ) : ∀ (o : Usize) (values : Slice U64) (u : List F), o.val + k = π.set.length → Holding values.val u →
      Runs (p.add_from o s x values) (((List.range' o.val k).erase π.place).foldlM g u) fun r y => Holding r.val y ∧ y.length = u.length := by
    induction k with
    | zero =>
      intro o values u ho hu
      rw [pairs.Pairs.add_from]
      refine Runs.step (spec_mono (len_spec' h) fun n hn => ?_)
      rw [if_neg (by scalar_tac)]
      exact Runs.ok ⟨hu, rfl⟩
    | succ k ih =>
      intro o values u ho hu
      rw [pairs.Pairs.add_from]
      refine Runs.step (spec_mono (len_spec' h) fun n hn => ?_)
      rw [if_pos (by scalar_tac), List.range'_succ, pairs.Pairs.add_one]
      have next (values : Slice U64) (w : List F) (hw : Holding values.val w) (e : w.length = u.length) :
          Runs (do let i ← o + 1#usize; p.add_from i s x values) (((List.range' (o.val + 1) k).erase π.place).foldlM g w)
            fun r y => Holding r.val y ∧ y.length = u.length :=
        Runs.step (spec_mono (Usize.add_spec (x := o) (y := 1#usize) (by simp; omega)) fun i hi => by
          rw [← show i.val = o.val + 1 from hi, ← e]; exact ih i values w (by simp at hi; omega) hw)
      by_cases c : o.val = π.place
      · rw [if_neg (by simp [← pl, c]), bind_tc_ok, c, List.erase_cons_head,
          ← List.erase_of_not_mem (a := π.place) (l := List.range' _ k) (by simp), ← c]
        exact c ▸ next values u hu rfl
      · rw [if_pos (by simp [← pl, c]), List.erase_cons_tail (by simpa using c), List.foldlM_cons, bind_assoc]
        refine Runs.step (spec_mono (both_spec o x h hs hx (by omega)) fun t ht => Runs.bind (Q := fun r y => Holding r.val y ∧ y.length = u.length) ?_
          fun a y _ ha => next a y ha.1 ha.2)
        simpa [g, pl] using add_draws_runs t (decide (p.place < o)) values ht hu
  have := key π.set.length 0#usize values v (by simp) hv
  rwa [show (0#usize).val = 0 from rfl, ← List.range_eq_range'] at this

end Refine.GlazeLasting.Streams
