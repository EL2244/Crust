import Refine.MoulinUnaided.Proof.Engine.Params
import Refine.MoulinUnaided.Proof.Uniform
import Refine.MoulinUnaided.Proof.Answers
import Refine.MoulinUnaided.Proof.Ring.Slot
/-! # Draws by rejection: Prime::draw, uniform vectors and the pad on Ko -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii word)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.sample

/-! ## Words of a stream -/
theorem past_past (f : Stream) (a b : ℕ) : past (past f a) b = past f (a + b) := funext fun i => by simp [past, Nat.add_assoc]
theorem past_zero (f : Stream) : past f 0 = f := funext fun i => by simp [past]
theorem word_past (b : ℕ) (f : Stream) (t i : ℕ) : word b (past f ((b + 7) / 8 * t)) i = word b f (t + i) := by
  simp only [word, past, Nat.mul_add, Nat.add_assoc]
theorem lastTry_facts (b m : ℕ) (f : Stream) : lastTry b m f ≤ 1023 ∧ (word b f (lastTry b m f) < m ∨ lastTry b m f = 1023) ∧
    ∀ t < lastTry b m f, ¬ word b f t < m :=
  ⟨Nat.sInf_le (.inr rfl), Nat.sInf_mem (s := {t | word b f t < m ∨ t = 1023}) ⟨1023, .inr rfl⟩,
    fun _ ht h => Nat.notMem_of_lt_sInf ht (.inl h)⟩
theorem lastTry_eq {b m t : ℕ} {f : Stream} (le : t ≤ lastTry b m f) (h : word b f t < m ∨ t = 1023) : lastTry b m f = t :=
  le_antisymm (Nat.sInf_le h) le
theorem kept_lt {b m : ℕ} {f : Stream} {z : ℤ} (hz : 0 ≤ z ∧ z < m) (n) : 0 ≤ kept b m f n z ∧ kept b m f n z < m := by
  unfold kept; dsimp only; split
  exacts [⟨Int.natCast_nonneg _, by exact_mod_cast ‹_›⟩, hz]
theorem pooled_lt {b m u : ℕ} {f : Stream} (hm : 0 < m) (j) : 0 ≤ pooled b m u f j ∧ pooled b m u f j < m := by
  unfold pooled; split
  · rename_i lt
    have := Nat.nth_mem (p := (word b f · < m)) j fun fin => lt.trans_le (Nat.count_le_card fin u)
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast this⟩
  · exact ⟨le_rfl, by exact_mod_cast hm⟩
theorem prime_zero (g : ℕ) : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < prime g := ⟨le_rfl, prime_pos g⟩
theorem tries_val : ring.prime.TRIES.val = 1024 := by simp [ring.prime.TRIES]
theorem prime_room {m : ℕ} (h : 2 ^ 33 < m ∧ m < 2 ^ 50) : 2 ^ (8 * ((Nat.size m + 7) / 8 - 1)) ≤ m ∧ 0 < Nat.size m ∧ Nat.size m ≤ 50 := by
  have pos : 0 < Nat.size m := Nat.size_pos.2 (by omega)
  exact ⟨Nat.lt_size.1 (by omega), pos, Nat.size_le.2 h.2⟩
theorem word_first (b : ℕ) (f : Stream) : word b f 0 = Rust.number (moulin_core.Xof.first f ((b + 7) / 8)) % 2 ^ b := by
  rw [word, Rust.number, moulin_core.Xof.first, List.map_map, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  simp [Function.comp_def]

theorem inTurn_mod {m : Modulus} {n : ℕ} {f : Stream} (i : ℕ) {g} (hg : g < count m) :
    inTurn m n f i % prime (first m + g) = kept (Nat.size (prime (first m + g))) (prime (first m + g)) (rest m n f g) i := by
  rw [inTurn, (joined_spec m fun g _ => kept_lt (prime_zero _) i).2 g hg,
    Nat.add_sub_cancel_left]
/-- A loop whose turns lower a number that the state does not hold. -/
theorem ghost_loop {σ β : Type} (I : ℕ → σ → Prop) {post : β → Prop} {body : σ → Result (ControlFlow σ β)} {n s} (h0 : I n s)
    (hs : ∀ n s, I n s → body s ⦃ r => (∃ s' k, r = .cont s' ∧ k < n ∧ I k s') ∨ ∃ y, r = .done y ∧ post y ⦄) :
    loop body s ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun s => sInf {n | I n s}) (fun s => ∃ n, I n s) _ _ _ (fun s h => ?_) ⟨n, h0⟩
  refine spec_mono (hs _ s (Nat.sInf_mem h)) ?_
  rintro _ (⟨s', k, rfl, lt, hk⟩ | ⟨y, rfl, hy⟩)
  exacts [⟨⟨k, hk⟩, (Nat.sInf_le hk).trans_lt lt⟩, hy]

variable [X : Ext]
theorem draw_spec {p m st} {f : Stream} (hp : PrimeIs p m) (h : Yields st f) : ring.prime.Prime.draw p st ⦃ r =>
    (r.1.val : ℤ) = kept (Nat.size m) m f 0 ∧ Yields r.2 (after (Nat.size m) m f 1) ⦄ := by
  obtain ⟨hm, pos, most⟩ := prime_room hp.range
  obtain ⟨top', hit, -⟩ := lastTry_facts (Nat.size m) m f
  have bits := hp.bits
  have least {t} := @lastTry_eq (Nat.size m) m t f
  show _ ⦃ (r : U64 × moulin_core.hash.Stream) => (r.1.val : ℤ) = (if word (Nat.size m) f (lastTry (Nat.size m) m f) < m then
    (word (Nat.size m) f (lastTry (Nat.size m) m f) : ℤ) else 0) ∧ Yields r.2 (past f ((Nat.size m + 7) / 8 * (lastTry (Nat.size m) m f + 1))) ⦄
  generalize lastTry (Nat.size m) m f = N at *
  generalize Nat.size m = b at *
  unfold ring.prime.Prime.draw ring.prime.Prime.draw_loop
  simp only [moulin_core.secret.Secret.new, bind_tc_ok]
  refine spec_bind (loop.spec_decr_nat (fun x => x.2.2.2.2.val)
    (fun (x : moulin_core.hash.Stream × Array U8 8#usize × U64 × Bool × Usize) => ∃ t, t + x.2.2.2.2.val = 1024 ∧
      Yields x.1 (past f ((b + 7) / 8 * t)) ∧ bytes (x.2.1.val.drop ((b + 7) / 8)) = List.replicate (8 - (b + 7) / 8) 0 ∧
      if x.2.2.2.1 then t ≤ N ∨ t = N + 1 ∧ t = 1024 ∧ ¬ word b f N < m else t = N + 1 ∧ x.2.2.1.val = word b f N ∧ word b f N < m)
    (fun y => Yields y.1 (past f ((b + 7) / 8 * (N + 1))) ∧ if y.2.2 then ¬ word b f N < m else y.2.1.val = word b f N ∧ word b f N < m)
    _ _ ?_ ⟨0, by simp [tries_val], by rwa [Nat.mul_zero, past_zero], by
      rw [bytes_drop, show bytes (Array.repeat 8#usize 0#u8).val = List.replicate 8 0 from rfl, List.drop_replicate], by simp⟩) ?_
  swap
  · rintro ⟨s, x, refused⟩ ⟨y, now⟩
    cases refused <;> simp only [Bool.false_eq_true, if_false, if_true] at now
    · exact spec.ret ⟨by rw [if_pos now.2]; exact_mod_cast now.1, y⟩
    · exact spec.ret ⟨by rw [if_neg now]; rfl, y⟩
  rintro ⟨s, a, x, refused, room⟩ ⟨t, left, y, z, now⟩
  dsimp only at left y z now
  cases refused
  · exact spec.ret ⟨now.1 ▸ y, now.2⟩
  simp only [if_true] at now
  simp only [ring.prime.Prime.draw_loop.body, if_true, Std.lift, bind_tc_ok, ct.open, secret_deref,
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.uncurry_apply_pair]
  split
  swap
  · have spent := now.resolve_left (by scalar_tac)
    exact spec.ret ⟨spent.1 ▸ y, spent.2.2⟩
  have more : 0 < room.val := by scalar_tac
  replace now : t ≤ N := now.resolve_right (by omega)
  have cb : (UScalar.cast .Usize p.bits).val = p.bits.val := by scalar_tac
  step as ⟨i1, h1⟩
  step as ⟨w, hw⟩
  rw [h1, cb, bits] at hw
  refine spec_bind (Wire.start_mut _ w (by show _ ≤ 8; omega)) ?_
  rintro ⟨u, back⟩ ⟨hu, hback⟩
  have len : a.val.length = 8 := a.property
  have ul : u.val.length = w.val := by rw [show u.val = _ from hu]; simp; omega
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (fill_yields y u) ?_
  rintro ⟨s1, u1⟩ ⟨e1, y1⟩
  rw [ul] at e1 y1
  have l1 : u1.val.length = w.val := by rw [← bytes_length, show bytes u1.val = _ from e1]; simp [moulin_core.Xof.first]
  simp only [Std.uncurry_apply_pair]
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have top : i5.val = 2 ^ b - 1 := by
    have e : 2 ^ 64 = 2 ^ b * 2 ^ i4.val := by rw [← pow_add]; congr 1; omega
    have p1 := Nat.two_pow_pos b; have p2 := Nat.two_pow_pos i4.val
    rw [h5, Nat.shiftRight_eq_div_pow, show U64.rMax = 2 ^ 64 - 1 from rfl, e]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.sub_mul]; omega
    · rw [Nat.sub_add_cancel p1]; have := Nat.mul_pos p1 p2; omega
  have val : (core.num.U64.from_le_bytes (back u1) &&& i5).val = word b f t := by
    rw [Scalar.and_low top, u64_from_le, hback u1 l1, bytes_append, show bytes u1.val = _ from e1, hw, z, number_zeros,
      ← word_first, word_past, Nat.add_zero]
  have y1 : Yields s1 (past f ((b + 7) / 8 * (t + 1))) := by rw [Nat.mul_succ, ← past_past, ← hw]; exact hw ▸ y1
  have z1 : bytes ((back u1).val.drop ((b + 7) / 8)) = List.replicate (8 - (b + 7) / 8) 0 := by
    rw [hback u1 l1, ← hw, List.drop_left' l1, hw, z]
  step as ⟨room', hr, _⟩
  refine ⟨⟨t + 1, by omega, y1, z1, ?_⟩, by omega⟩
  by_cases lt : word b f t < m
  · obtain rfl : N = t := least now (.inl lt)
    rw [if_neg (by simp only [decide_eq_true_eq, ge_iff_le, UScalar.le_equiv, val, hp.value]; omega)]
    exact ⟨rfl, val, lt⟩
  · rw [if_pos (by simp only [decide_eq_true_eq, ge_iff_le, UScalar.le_equiv, val, hp.value]; omega)]
    by_cases e : t = N
    · subst e; exact .inr ⟨rfl, by have := hit.resolve_left lt; omega, lt⟩
    · exact .inl (by omega)
/-- Draw number i, from the stream after i draws. -/
theorem draw_next {p m st f i} (hp : PrimeIs p m) (h : Yields st (after (Nat.size m) m f i)) :
    ring.prime.Prime.draw p st ⦃ r => (r.1.val : ℤ) = kept (Nat.size m) m f i ∧ r.1.val < m ∧
      Yields r.2 (after (Nat.size m) m f (i + 1)) ⦄ := by
  refine spec_mono (draw_spec hp h) fun r hr => ⟨hr.1, ?_, hr.2⟩
  have := (kept_lt (b := Nat.size m) (f := after (Nat.size m) m f i) (m := m) (z := 0) ⟨le_rfl, by have := hp.range.1; omega⟩ 0).2
  rw [← hr.1] at this
  exact_mod_cast this
omit X in
/-- A loop that draws once for each place of a row. -/
theorem row_loop (Y : ℕ → moulin_core.hash.Stream → Prop) (z : ℕ → ℤ) {n : ℕ} {u} {row : Slice U64} {st} (h : Words row.val n u) (y : Y 0 st)
    (body : Span × moulin_core.hash.Stream × Slice U64 → Result (ControlFlow _ (moulin_core.hash.Stream × Slice U64))) {e : Usize}
    (he : e.val = n) (hs : ∀ (i : Usize) it it' s (r : Slice U64), i.val < n → nextOf it = ok (some i, it') → Y i s → r.val.length = n →
      ((r.val[i.val]!).val : ℤ) = u i → body (it, s, r) ⦃ t => ∃ s' r' w, t = .cont (it', s', r') ∧ Y (i + 1) s' ∧
        r'.val = r.val.set i w ∧ (w.val : ℤ) = z i ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done s)) :
    loop body (⟨0#usize, e⟩, st, row) ⦃ r => Y n r.1 ∧ Words r.2.val n z ⦄ := by
  refine index_loop body (fun k x => Y k x.1 ∧ Words x.2.val n fun i => if i < k then z i else u i) _ _ _ _ (by simp) ⟨y, by simpa using h⟩ ?_ ?_
  · rintro i it it' ⟨s, r⟩ hi e ⟨y, w⟩
    refine spec_mono (hs i it it' s r (he ▸ hi) e y w.1 (by simpa using w.2 i (he ▸ hi))) ?_
    rintro _ ⟨s', r', v, rfl, y', er, hv⟩
    refine ⟨_, rfl, y', by simp [er, w.1], fun j hj => ?_⟩
    have lt : j < r.val.length := w.1 ▸ hj
    rw [er, getElem!_pos _ j (by simpa), List.getElem_set, ← getElem!_pos r.val j lt]
    by_cases c : i.val = j
    · subst c; simpa using hv
    · rw [if_neg c, w.2 j hj]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨s, r⟩ e ⟨y, w⟩
    rw [hd _ _ _ e]
    exact spec.ret ⟨_, rfl, he ▸ y, w.1, fun i hi => by simpa [he, hi] using w.2 i hi⟩
/-- The rows after k primes have drawn: the first k hold z, and the others are as at first. -/
def Drawn (m : Modulus) (n : ℕ) (f : Stream) (u z : ℕ → ℕ → ℤ) (k : ℕ) (s : moulin_core.hash.Stream) (r : ring.residues.Residues) : Prop :=
  Yields s (rest m n f k) ∧ RowsAre r m n fun g => if g < k then z g else u g
omit X in
theorem Drawn.next {m n f u z k s r} (y : Yields s (rest m n f (k + 1)))
    (h : RowsAre r m n (Function.update (fun g => if g < k then z g else u g) k (z k))) : Drawn m n f u z (k + 1) s r := by
  refine ⟨y, ?_⟩
  convert h using 1
  funext g
  by_cases e : g = k
  · subst e; simp
  · rw [Function.update_of_ne e]; split_ifs <;> first | rfl | omega
theorem pads : Pads := by
  have size : ring.N.val = 16384 := by unfold ring.N; rfl
  refine ⟨spec_bind (residues_zero _ _ (by omega)) fun r hr => spec.ret (size ▸ hr), fun pad l s f neg hp y => ?_⟩
  let u (g i : ℕ) := padOf l i % prime (first .Q2 + g)
  let z (g i : ℕ) := padOf (l ++ [(f, neg)]) i % prime (first .Q2 + g)
  unfold engine.KeyPad.add engine.KeyPad.add_loop0
  refine spec_bind (first_spec _) fun a ha => spec_bind (end_spec _) fun e he => ?_
  refine index_loop _ (fun k (x : ring.residues.Residues × moulin_core.hash.Stream) => Drawn .Q2 16384 f u z k x.2 x.1) _ _ _ _
    (by omega) (by rw [ha]; exact ⟨y, residues_iff.1 hp⟩) ?_ ?_
  · rintro g it it' ⟨r, s⟩ hg e ⟨y, h⟩
    have hg : g.val < 3 := by rw [he] at hg; exact hg
    simp only [engine.KeyPad.add_loop0.body, e, bind_tc_ok]
    refine spec_bind (row_mut_spec h g ⟨Nat.zero_le _, hg⟩) ?_
    rintro ⟨row, back⟩ ⟨hw, hback⟩
    refine spec_bind (row_loop (fun i s => Yields s (after (Nat.size (prime g)) (prime g) (rest .Q2 16384 f g) i)) (z g) hw y _ size
      (fun i it it' s r hi e y lr hr => ?_) fun it it' s e => by simp only [engine.KeyPad.add_loop0_loop0.body, e, bind_tc_ok]; rfl) ?_
    · simp only [engine.KeyPad.add_loop0_loop0.body, e, bind_tc_ok]
      refine prime_at (by omega) fun p hp => spec_bind (draw_next hp y) ?_
      rintro ⟨x, s'⟩ ⟨hx, lt, y'⟩
      have hr2 : ((r.val[i.val]!).val : ℤ) = padOf l i % prime g := by simpa [first, u] using hr
      have e := inTurn_mod (m := .Q2) (n := 16384) (f := f) i hg
      simp only [first, Nat.zero_add] at e
      refine spec_bind (Pₘ := fun w : U64 => (w.val : ℤ) = z g i) ?_ fun w hw => ?_
      · simp only [z, padOf, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, first, Nat.zero_add]
        cases neg <;> simp only [Bool.false_eq_true, if_false, if_true] <;> refine prime_at (by omega) fun p hp => ?_ <;>
          step as ⟨v, hv⟩ <;> rw [← getElem!_pos r.val i.val (by omega)] at hv <;> subst hv
        · refine spec_mono (prime_add hp _ x (word_lt hr2) lt) fun w hw => ?_
          rw [hw, hr2, hx, ← e, one_mul, ← Int.add_emod]; rfl
        · refine spec_mono (prime_sub hp _ x (word_lt hr2) lt) fun w hw => ?_
          rw [hw, hr2, hx, ← e, neg_one_mul, ← Int.sub_emod]; rfl
      step as ⟨r', hr'⟩
      exact ⟨_, _, w, rfl, y', by simp [hr'], hw⟩
    rintro ⟨s', row'⟩ ⟨y', hw'⟩
    exact spec.ret ⟨_, rfl, Drawn.next (by simpa [rest, first] using y') (hback row' _ hw')⟩
  · rintro it it' ⟨r, s⟩ e ⟨y, h⟩
    simp only [engine.KeyPad.add_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, h.residues fun g hg i _ => by rw [if_pos (he ▸ hg)]⟩

/-! ## The streams of a key of draws -/
section Streams
variable {H : Calls} (hH : H = Wire.calls) {d : Draws} {v : Str} {s : String}
theorem fresh_spec {s f} (y : Yields s f) : Draws.fresh s ⦃ d => KeyOf d f ⦄ := by
  unfold Draws.fresh
  step as ⟨v, hv, lv⟩
  simp only [secret_new, deref_mut_eq, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine spec_bind (fill_yields y _) ?_
  rintro ⟨_, u⟩ ⟨e, -⟩
  refine spec.ret ?_
  rw [show v.slice.val.length = 64 from lv] at e
  simpa [KeyOf, Wire.first_eq] using e
include hH
theorem stream_eq (v : Str) (i : U16) : Draws.stream d v i =
    ok (moulin_core.hash.opened 136#usize (H.g (purpose "draw") [bytes d.val, bytes v.val, Wire.le 2 i.val])) := by
  have lab : bytes labels.DRAW.val = purpose "draw" := by unfold labels.DRAW; rw [toStr_bytes _ (by decide)]; decide
  simp only [Draws.stream, secret_deref, core.str.Str.as_bytes, Std.lift, bind_tc_ok, moulin_core.hash.g_under, hH, Wire.calls,
    Wire.encode_eq, Wire.label_eq, lab, Wire.le_eq, ← u16_to_le]
  simp [parts]
  exact bind_tc_ok (α := Slice U8) _ _
variable (hv : bytes v.val = ascii s) {k : Usize} (hk : k.val < 2 ^ 14)
include hv hk
theorem first_opened : Draws.first d v k ⦃ r => r = moulin_core.hash.opened 136#usize (stream H (bytes d.val) s (4 * k)) ⦄ := by
  unfold Draws.first
  step as ⟨i, hi⟩
  · cases System.Platform.numBits_eq <;> simp [*]
  have hi : i.val = 2 ^ 14 := by
    rw [hi]; cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]
  have c : (UScalar.cast .U16 k).val = k.val := by scalar_tac
  simp only [massert, show k < i by scalar_tac, if_true, bind_tc_ok, Std.lift]
  step as ⟨j, hj⟩
  rw [stream_eq hH, hv, hj, c]
  exact spec.ret rfl
theorem first_yields : Draws.first d v k ⦃ r => Yields r (stream H (bytes d.val) s (4 * k)) ⦄ :=
  spec_mono (first_opened hH hv hk) fun _ e => e ▸ Wire.yields_opened _
theorem four_lanes : Draws.four d v k ⦃ r => ∀ j < 4, r.lanes j = stream H (bytes d.val) s (4 * k + j) ⦄ := by
  unfold Draws.four
  have c : (UScalar.cast .U16 k).val = k.val := by scalar_tac
  simp only [Std.lift, bind_tc_ok]
  step as ⟨j, hj⟩
  refine spec_bind (first_opened hH hv hk) ?_; rintro _ rfl
  step as ⟨j1, h1⟩
  rw [stream_eq hH, bind_tc_ok]
  step as ⟨j2, h2⟩
  rw [stream_eq hH, bind_tc_ok]
  step as ⟨j3, h3⟩
  rw [stream_eq hH, bind_tc_ok, hv, h1, h2, h3, hj, c]
  simp only [moulin_core.hash.Four.new, Std.lift, bind_tc_ok, moulin_core.hash.Four.join]
  rw [if_pos (by simp [moulin_core.hash.opened])]
  refine spec.ret fun j hj => ?_
  interval_cases j <;> simp [moulin_core.hash.opened, stream]
end Streams
variable {H : Calls} (hH : Serves H) {d : Draws} {v : Str} {s : String} (hv : bytes v.val = ascii s)
  (k n : Usize) (hk : k.val < 2 ^ 14) (hn : n.val < 2 ^ 20)
include hH hv hk hn
theorem uniform_spec : uniform d v k n ⦃ r => r.val.length = n.val ∧
    ∀ i < n.val, Word r.val[i]! (kept 44 Moulin.P (stream H (bytes d.val) s (4 * k)) i : Fp) ⦄ := by
  have size : Nat.size Moulin.P = 44 := size_eq (k := 43) (by decide) (by decide)
  unfold uniform uniform_loop
  refine spec_bind (first_yields (show H = Wire.calls from hH) hv hk) fun st y => ?_
  simp only [secret_new, bind_tc_ok]
  refine index_loop _ (fun j (x : moulin_core.hash.Stream × alloc.vec.Vec U64) =>
    Yields x.1 (after (Nat.size Moulin.P) Moulin.P (stream H (bytes d.val) s (4 * k)) j) ∧ x.2.val.length = j ∧
    ∀ i < j, Word x.2.val[i]! (kept 44 Moulin.P (stream H (bytes d.val) s (4 * k)) i : Fp)) _ _ _ _ (by simp) ⟨y, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨st, out⟩ hi e ⟨y, len, h⟩
    simp only [uniform_loop.body, e, bind_tc_ok]
    refine spec_bind field_spec fun p hp => spec_bind (draw_next hp y) ?_
    rintro ⟨x, st'⟩ ⟨hx, -, y'⟩
    refine spec_bind (fp_reduce x) fun w hw => spec_bind (secret_push _ out w (by simp only at len; scalar_tac)) fun out' e =>
      spec.ret ⟨_, rfl, y', by simp [e, len], fun j hj => ?_⟩
    simp only at len hx
    by_cases c : j = i.val
    · rw [e, c, ← len, getElem!_pos _ _ (by simp), List.getElem_concat_length rfl, len, ← size, ← hx]
      exact_mod_cast hw
    · rw [e, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos out.val j (by omega)]
      exact h j (by omega)
  · rintro it it' ⟨st, out⟩ e ⟨-, h⟩
    simp only [uniform_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, h⟩
theorem residues_spec (m) : residues d v k m n ⦃ r => Residues r m n (inTurn m n (stream H (bytes d.val) s (4 * k))) ⦄ := by
  have most := end_le m
  unfold residues residues_loop0
  refine spec_bind (first_yields (show H = Wire.calls from hH) hv hk) fun st y => spec_bind (residues_zero m n (by omega)) fun r hr => ?_
  generalize stream H (bytes d.val) s (4 * k) = f at *
  let z (g i : ℕ) := kept (Nat.size (prime (first m + g))) (prime (first m + g)) (rest m n f g) i
  refine spec_bind (first_spec _) fun a ha => spec_bind (end_spec _) fun e he => ?_
  refine span_loop stepsSize _ (fun j (x : moulin_core.hash.Stream × ring.residues.Residues) =>
    Drawn m n f (fun g i => (0 : ℕ → ℤ) i % prime (first m + g)) z (j - first m) x.1 x.2) _ _ _ _
    (by rw [ha, Nat.sub_self]; exact ⟨y, residues_iff.1 hr⟩) ?_ ?_
  · rintro g it it' ⟨st, r⟩ lo hg e ⟨y, h⟩
    have eg : first m + (g.val - first m) = g.val := by omega
    simp only [residues_loop0.body, e, bind_tc_ok]
    refine spec_bind (row_mut_spec h g ⟨ha ▸ lo, he ▸ hg⟩) ?_
    rintro ⟨row, back⟩ ⟨hw, hback⟩
    refine spec_bind (row_loop (fun i s => Yields s (after (Nat.size (prime g)) (prime g) (rest m n f (g - first m)) i))
      (z (g - first m)) hw y _ rfl (fun i it it' s r hi e y lr _ => ?_)
      fun it it' s e => by simp only [residues_loop0_loop0.body, e, bind_tc_ok]; rfl) ?_
    · simp only [residues_loop0_loop0.body, e, bind_tc_ok]
      refine prime_at (by omega) fun p hp => spec_bind (draw_next hp y) ?_
      rintro ⟨x, s'⟩ ⟨hx, -, y'⟩
      step as ⟨r', hr'⟩
      exact ⟨_, _, x, rfl, y', by simp [hr'], by simpa only [z, eg] using hx⟩
    rintro ⟨s', row'⟩ ⟨y', hw'⟩
    refine spec.ret (.inl ⟨_, rfl, ?_⟩)
    rw [show g.val + 1 - first m = g.val - first m + 1 by omega]
    exact Drawn.next (by simpa only [rest, eg] using y') (hback row' _ hw')
  · rintro it it' ⟨st, r⟩ e ⟨y, h⟩
    simp only [residues_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, h.residues fun g hg i _ => by rw [if_pos (by omega), inTurn_mod i hg]⟩
end Refine.MoulinUnaided.Engine
