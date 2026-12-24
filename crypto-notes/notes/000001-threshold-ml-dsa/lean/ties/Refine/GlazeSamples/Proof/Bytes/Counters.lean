import Refine.GlazeSamples.Statement.Bytes
import Refine.GlazeLasting.Proof.Arith.Words
import Refine.GlazeLasting.Proof.Many.Start
/-! # Counters in bytes -/
noncomputable section
namespace Refine.GlazeSamples.Packed.Unary
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open GlazeLasting.Arith.Own (number_append number_get)

theorem span_cons (t l) : span (t :: l) = t + 1 + span l := by simp [span]
theorem span_append (a b) : span (a ++ b) = span a + span b := by simp [span]
theorem ones_lt : ∀ l, ones l < 2 ^ span l
  | [] => by simp [ones, span]
  | t :: l => by
    have := ones_lt l; have p : 0 < 2 ^ t := by positivity
    rw [ones, span_cons, pow_add 2 (t + 1), pow_succ]; nlinarith [Nat.sub_add_cancel p]
theorem ones_append : ∀ a b, ones (a ++ b) = ones a + 2 ^ span a * ones b
  | [], b => by simp [ones, span]
  | t :: a, b => by rw [List.cons_append, ones, ones, ones_append a b, span_cons, pow_add 2 (t + 1)]; ring
theorem bits_of (t A i : ℕ) (h : i ≤ t) : (2 ^ t - 1 + 2 ^ (t + 1) * A).testBit i = decide (i < t) := by
  have p : 0 < 2 ^ t := by positivity
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (by rw [pow_succ]; omega), if_pos (by omega), Nat.testBit_two_pow_sub_one]
theorem ones_inj : ∀ a b : List ℕ, a.length = b.length → ones a = ones b → a = b
  | [], [], _, _ => rfl
  | t :: a, s :: b, l, e => by
    rw [ones, ones] at e
    have ts : t = s := by
      rcases lt_trichotomy t s with h | h | h
      · have := bits_of t (ones a) t le_rfl; rw [e, bits_of s _ t h.le] at this; simp [h] at this
      · exact h
      · have := bits_of s (ones b) s le_rfl; rw [← e, bits_of t _ s h.le] at this; simp [h] at this
    subst ts
    rw [ones_inj a b (by simpa using l) (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel e))]
theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1; exact Fin.ext (by show (a.val + 256 * number x) % 256 = a.val; omega)
theorem pow_bytes (n : ℕ) : 256 ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num
theorem number_counters (l) : number (counters l) = ones l := by
  rw [counters, number_le, Nat.mod_eq_of_lt]
  exact (ones_lt l).trans_le (by rw [pow_bytes]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
theorem counters_iff (l b) : counters l = b ↔ (span l + 7) / 8 = b.length ∧ number b = ones l :=
  ⟨fun e => e ▸ ⟨by simp [counters], number_counters l⟩, fun ⟨p, q⟩ => by rw [counters, p, ← q, le_number]⟩
theorem read_of {n b l} (h : Counted n b l) : readCounters n b = some l := by
  have e : ∃ l, Counted n b l := ⟨l, h⟩
  have c := e.choose_spec
  rw [readCounters, dif_pos e, ones_inj e.choose l (c.1.trans h.1.symm) (by rw [← number_counters, c.2.2, ← h.2.2, number_counters])]
theorem read_write (l : List ℕ) (h : ∀ t ∈ l, t < 256) : readCounters l.length (counters l) = some l := read_of ⟨rfl, h, rfl⟩
theorem read_some {n b l} (h : readCounters n b = some l) : Counted n b l := by
  unfold readCounters at h
  split at h
  · next e => cases h; exact e.choose_spec
  · cases h
theorem read_none {n b} (h : ∀ l, ¬ Counted n b l) : readCounters n b = none := dif_neg fun ⟨l, c⟩ => h l c
theorem number_set (x : Bytes) (i : ℕ) (h : i < x.length) (y) : number (x.set i y) + 256 ^ i * x[i].val = number x + 256 ^ i * y.val := by
  induction x generalizing i with
  | nil => simp at h
  | cons a x ih => cases i with
    | zero => simp [number_cons]; omega
    | succ i =>
      have := ih i (by simpa using h)
      simp only [List.set_cons_succ, number_cons, List.getElem_cons_succ, pow_succ']
      nlinarith
theorem byte_bit (l : List U8) (j : ℕ) (h : j / 8 < l.length) : (l[j / 8].val / 2 ^ (j % 8) % 2 = 1) ↔ (number (bytes l)).testBit j := by
  rw [number_get l _ h, pow_bytes, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, show j = 8 * (j / 8) + j % 8 by omega, pow_add, ← Nat.div_div_eq_div_mul,
    show 8 * (j / 8) + j % 8 = j by omega]
  have : j % 8 < 8 := by omega
  generalize number (bytes l) / 2 ^ (8 * (j / 8)) = M
  generalize j % 8 = r at *
  interval_cases r <;> omega
theorem run_of (N a s : ℕ) (up : ∀ j, a ≤ j → j < a + s → N.testBit j) (stop : ¬ N.testBit (a + s)) :
    N % 2 ^ (a + s + 1) = N % 2 ^ a + 2 ^ a * (2 ^ s - 1) := by
  rw [Nat.add_assoc, pow_add, Nat.mod_mul]
  congr 2
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  rcases lt_trichotomy i s with h | h | h
  · simp [h, h.le, up (i + a) (by omega) (by omega)]
  · subst h; simpa [Nat.add_comm] using stop
  · simp [show ¬ i < s + 1 by omega, show ¬ i < s by omega]
theorem next_of {o t rest i} (h : i ≤ t) : (ones (o ++ t :: rest)).testBit (span o + i) = decide (i < t) := by
  rw [ones_append, Nat.add_comm (ones o), Nat.testBit_two_pow_mul_add _ (ones_lt o), if_neg (by omega), Nat.add_sub_cancel_left, ones, bits_of _ _ _ h]

theorem room (w : Glaze.Words64) : 2 ^ 62 ≤ Usize.max := by have : System.Platform.numBits = 64 := w; simp [Usize.max, Usize.numBits, this]
/-- After the bytes p stand n bytes with the number X. -/
def Has (p : List U8) (n X : ℕ) (v : alloc.vec.Vec U8) : Prop := ∃ y, v.val = p ++ y ∧ y.length = n ∧ number (bytes y) = X
theorem mark_spec (w : Glaze.Words64) (p : List U8) (first a e : Usize) (X n) (v) (hf : first.val = p.length) (hp : p.length < 2 ^ 40) (ae : a.val ≤ e.val) (he : e.val < 2 ^ 41)
    (hn : e.val / 8 < n) (hX : X < 2 ^ a.val) (h : Has p n X v) :
    samples.Counters.write_loop0_loop0 ⟨a, e⟩ v first ⦃ r => Has p n (X + 2 ^ a.val * (2 ^ (e.val - a.val) - 1)) r ⦄ := by
  have big := room w
  unfold samples.Counters.write_loop0_loop0
  refine index_loop _ (fun j v => a.val ≤ j ∧ Has p n (X + 2 ^ a.val * (2 ^ (j - a.val) - 1)) v) _ _ _ _ ae ⟨le_rfl, by simpa using h⟩ ?_ ?_
  · rintro j it it' v hj e' ⟨aj, y, ev, ly, ny⟩
    simp only [samples.Counters.write_loop0_loop0.body, e', bind_tc_ok, lift]
    have lv : v.val.length = p.length + n := by rw [ev, List.length_append, ly]
    step as ⟨r, hr⟩
    step as ⟨m, hm⟩
    step as ⟨q, hq⟩
    step as ⟨k, hk⟩
    step as ⟨old, back, ho, hb⟩
    refine ⟨_, rfl, by omega, ?_⟩
    have qy : q.val < y.length := by omega
    have pw : 2 ^ j.val = 2 ^ a.val * 2 ^ (j.val - a.val) := by rw [← pow_add]; congr 1; omega
    have p0 : 0 < 2 ^ (j.val - a.val) := by positivity
    have lt : number (bytes y) < 2 ^ j.val := by rw [ny, pw, Nat.mul_sub_one]; have : 2 ^ a.val ≤ 2 ^ a.val * 2 ^ (j.val - a.val) := Nat.le_mul_of_pos_right _ p0; omega
    have sp : 2 ^ j.val = 256 ^ q.val * 2 ^ r.val := by rw [pow_bytes, ← pow_add]; congr 1; omega
    have eo : old = y[q.val] := by rw [ho]; simp only [ev, hk, hf]; rw [List.getElem_append_right (by omega)]; simp
    have lo : old.val < 2 ^ r.val := by
      rw [eo, number_get y _ qy]
      exact (Nat.mod_le _ _).trans_lt (Nat.div_lt_of_lt_mul (sp ▸ lt))
    have r8 : r.val < 8 := by omega
    have mv : m.val = 2 ^ r.val := by rw [hm]; generalize r.val = z at *; interval_cases z <;> simp [U8.size, U8.numBits]
    have nv : (old ||| m).val = old.val + 2 ^ r.val := by
      have := Nat.two_pow_add_eq_or_of_lt lo 1
      rw [Nat.mul_one] at this
      rw [UScalar.val_or, mv, Nat.or_comm, Nat.add_comm, this]
    refine ⟨y.set q.val (old ||| m), ?_, by simp [ly], ?_⟩
    · rw [hb]; simp only [alloc.vec.Vec.set_val_eq, ev, hk, hf]; rw [List.set_append_right _ _ (by omega)]; simp
    · have := number_set (bytes y) q.val (by simpa using qy) (byte (old ||| m))
      rw [show bytes (y.set q.val (old ||| m)) = (bytes y).set q.val (byte (old ||| m)) by simp [bytes, List.map_set]]
      have g : ((bytes y)[q.val]'(by simpa using qy)).val = old.val := by simp [bytes, eo, byte_val]
      rw [g, byte_val, nv, ny, Nat.mul_add, ← sp] at this
      rw [Nat.mul_sub_one, ← pw] at this
      rw [show j.val + 1 - a.val = j.val - a.val + 1 by omega, pow_succ, Nat.mul_sub_one, ← Nat.mul_assoc, ← pw]
      have : 2 ^ a.val ≤ 2 ^ j.val := Nat.pow_le_pow_right (by norm_num) aj
      omega
  · rintro it it' v e' ⟨-, h⟩
    simp only [samples.Counters.write_loop0_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem span_le (l : List U8) : span (nats l) ≤ 256 * l.length := by
  induction l with
  | nil => simp [span, nats]
  | cons a l ih => have : a.val < 256 := by scalar_tac
                   rw [show nats (a :: l) = a.val :: nats l from rfl, span_cons, List.length_cons]; omega
theorem write_spec (w : Glaze.Words64) (c : samples.Counters) (out : alloc.vec.Vec U8) (hc : c.length < 2 ^ 32) (ho : out.length < 2 ^ 40) :
    samples.Counters.write c out ⦃ r => bytes r.val = bytes out.val ++ counters (nats c.val) ⦄ := by
  have big := room w
  have hc : c.val.length < 2 ^ 32 := hc
  have ho : out.val.length < 2 ^ 40 := ho
  unfold samples.Counters.write samples.Counters.write_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × Usize) => s.2.val = span (nats (c.val.take k)) ∧ Has out.val ((s.2.val + 7) / 8) (ones (nats (c.val.take k))) s.1)
    _ _ _ _ (by simp) ⟨by simp [span, nats], [], by simp, by simp, by simp [ones, nats, number]⟩ ?_ ?_
  · rintro k it it' ⟨v, a⟩ hk e ⟨ea, y, ev, ly, ny⟩
    have hk : k.val < c.val.length := by simpa using hk
    have sl := span_le (c.val.take k.val)
    have tl : (c.val.take k.val).length ≤ k.val := by simp
    simp only at ea ev ly ny
    simp only [samples.Counters.write_loop0.body, e, bind_tc_ok, lift]
    step as ⟨t, ht⟩
    have t8 : t.val < 256 := by scalar_tac
    have ct : (UScalar.cast .Usize t).val = t.val := by simp
    step as ⟨en, hen⟩
    step as ⟨q, hq⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    have lv : v.val.length = out.val.length + (a.val + 7) / 8 := by rw [ev, List.length_append, ly]
    have fl : (alloc.vec.Vec.len out).val = out.val.length := by simp
    step with GlazeLasting.Many.resize_spec v i4 (by omega) as ⟨v1, h1⟩
    have H1 : Has out.val (q.val + 1) (ones (nats (c.val.take k.val))) v1 :=
      ⟨y ++ List.replicate (i4.val - v.val.length) 0#u8, by rw [h1, ev, List.append_assoc], by simp; omega, by
        rw [bytes_append, number_append, ny, GlazeLasting.Many.bytes_zeros]; simp [number]⟩
    step with mark_spec w out.val _ a en _ _ v1 fl ho (by omega) (by omega) (by omega) (ea ▸ ones_lt _) H1 as ⟨v2, h2⟩
    step as ⟨a1, ha1⟩
    have tk : nats (c.val.take (k.val + 1)) = nats (c.val.take k.val) ++ [t.val] := by
      rw [List.take_succ_eq_append_getElem hk, nats_append, ht]; rfl
    refine ⟨_, rfl, ?_, ?_⟩
    · show a1.val = _
      rw [tk, span_append, span_cons]; simp [span]; simp [span] at ea; omega
    · show Has _ ((a1.val + 7) / 8) _ v2
      rw [tk, ones_append, ← ea, show (a1.val + 7) / 8 = q.val + 1 by omega]
      simpa [ones, show en.val - a.val = t.val by omega] using h2
  · rintro it it' ⟨v, a⟩ e ⟨ea, y, ev, ly, ny⟩
    simp only [samples.Counters.write_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [List.take_of_length_le (show c.val.length ≤ (alloc.vec.Vec.len c).val by simp)] at ea ny
    simp only at ev ly
    rw [ev, bytes_append, (counters_iff _ (bytes y)).2 ⟨by simp [← ea, ly], ny⟩]

theorem skip_spec (w : Glaze.Words64) (b : Slice U8) (a : Usize) (hb : b.val.length < 2 ^ 40) (ha : a.val ≤ 8 * b.val.length) :
    samples.Counters.read_loop0_loop0 b a ⦃ r => a.val ≤ r.val ∧ r.val ≤ 8 * b.val.length ∧ (∀ j, a.val ≤ j → j < r.val → (number (bytes b.val)).testBit j) ∧
      (r.val < 8 * b.val.length → ¬ (number (bytes b.val)).testBit r.val) ⦄ := by
  have big := room w
  unfold samples.Counters.read_loop0_loop0
  refine loop.spec_decr_nat (fun x => 8 * b.val.length - x.val) (fun x => a.val ≤ x.val ∧ x.val ≤ 8 * b.val.length ∧ ∀ j, a.val ≤ j → j < x.val → (number (bytes b.val)).testBit j)
    _ _ _ ?_ ⟨le_rfl, ha, fun j p q => absurd p (by omega)⟩
  rintro x ⟨h1, h2, h3⟩
  unfold samples.Counters.read_loop0_loop0.body
  have lb : (Slice.len b).val = b.val.length := by simp
  step as ⟨n, hn⟩
  split
  · next c =>
    have c : x.val < 8 * b.val.length := by scalar_tac
    step as ⟨q, hq⟩
    step as ⟨y, hy⟩
    step as ⟨r, hr⟩
    step as ⟨z, hz⟩
    simp only [lift, bind_tc_ok]
    have bit : (z &&& 1#u8) = 1#u8 ↔ (number (bytes b.val)).testBit x.val := by
      have e : (z &&& 1#u8).val = y.val / 2 ^ (x.val % 8) % 2 := by
        rw [UScalar.val_and, hz, hr, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
      have ey : y = b.val[x.val / 8]'(by omega) := by rw [hy]; simp only [hq]
      rw [← byte_bit b.val x.val (by omega), ← ey, ← e]
      exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    split
    · next d =>
      step as ⟨x1, hx⟩
      refine ⟨by omega, by omega, fun j p q => ?_, by omega⟩
      by_cases e : j = x.val
      · exact e ▸ bit.1 d
      · exact h3 j p (by omega)
    · next d => exact (spec_ok _).2 ⟨h1, h2, h3, fun _ t => d (bit.2 t)⟩
  · next c =>
    have c : ¬ x.val < 8 * b.val.length := by scalar_tac
    exact (spec_ok _).2 ⟨h1, h2, h3, fun t => absurd t c⟩

theorem read_spec (w : Glaze.Words64) (b : Slice U8) (count : Usize) (hb : b.length < 2 ^ 40) (hc : count.val < 2 ^ 32) :
    samples.Counters.read b count ⦃ r => r.map (nats ·.val) = readCounters (20 * ((count.val + 27) / 28)) (bytes b.val) ⦄ := by
  have big := room w
  have hb : b.val.length < 2 ^ 40 := hb
  have c1 : params.CHUNK.val = 28 := by simp [params.CHUNK]
  have c2 : params.COLUMNS.val = 20 := by simp [params.COLUMNS]
  have c3 : params.SHIFTS.val = 256 := by simp [params.SHIFTS]
  unfold samples.Counters.read
  step as ⟨i, hi⟩
  have hi : i.val = (count.val + 27) / 28 := by rw [hi, c1]; omega
  step as ⟨all, hall⟩
  rw [← hi, ← c2, ← hall]
  generalize hN : number (bytes b.val) = N
  have lb : (Slice.len b).val = b.val.length := by simp
  have few : all.val < 2 ^ 40 := by rw [hall, c2]; omega
  have fit {l} (h : Counted all.val (bytes b.val) l) : (span l + 7) / 8 = b.val.length ∧ N = ones l := by simpa [hN] using (counters_iff _ _).1 h.2.2
  unfold samples.Counters.read_loop0
  refine span_loop stepsSize _ (fun k (s : Usize × alloc.vec.Vec U8) => s.2.val.length = k ∧ s.1.val = span (nats s.2.val) ∧ s.1.val ≤ 8 * b.val.length ∧
      N % 2 ^ s.1.val = ones (nats s.2.val) ∧ ∀ l, Counted all.val (bytes b.val) l → l.take k = nats s.2.val) _ _ _ _
    ⟨by simp, by simp [span, nats], by simp, by simp [ones, nats, Nat.mod_one], by simp [nats]⟩ ?_ ?_
  · rintro k it it' ⟨a, o⟩ - hk e ⟨lo, ea, ha, hm, hl⟩
    simp only at lo ea ha hm hl
    simp only [samples.Counters.read_loop0.body, e, bind_tc_ok, lift]
    step with skip_spec w b a hb ha as ⟨a1, p1, p2, p3, p4⟩
    rw [hN] at p3 p4
    have due {l} (h : Counted all.val (bytes b.val) l) : ∃ t rest, l = nats o.val ++ t :: rest ∧ t < 256 ∧ a1.val = a.val + t ∧ a1.val < 8 * b.val.length := by
      have kl : k.val < l.length := by rw [h.1]; exact hk
      have el : l = nats o.val ++ l[k.val] :: l.drop (k.val + 1) := by rw [← hl l h, ← List.drop_eq_getElem_cons, List.take_append_drop]
      obtain ⟨f1, f2⟩ := fit h
      have sp := congrArg span el
      rw [span_append, span_cons, ← ea] at sp
      have bits (i) (hi : i ≤ l[k.val]) : N.testBit (a.val + i) = decide (i < l[k.val]) := by
        rw [f2, ea, congrArg ones el]; exact next_of hi
      have up : a1.val ≤ a.val + l[k.val] := by
        by_contra c
        have := p3 (a.val + l[k.val]) (by omega) (by omega); rw [bits _ le_rfl] at this; simp at this
      have dn : a.val + l[k.val] ≤ a1.val := by
        by_contra c
        have := p4 (by omega); rw [show a1.val = a.val + (a1.val - a.val) by omega, bits _ (by omega)] at this; simp at this; omega
      exact ⟨_, _, el, h.2.1 _ (List.getElem_mem _), by omega, by omega⟩
    step as ⟨n, hn⟩
    split
    · next c =>
      refine (spec_ok _).2 (.inr ⟨_, rfl, (read_none fun l h => ?_).symm⟩)
      obtain ⟨t, -, -, -, -, q⟩ := due h
      rw [c, hn, lb] at q; omega
    · next c =>
      have c : a1.val < 8 * b.val.length := by have : a1.val ≠ n.val := fun h => c (UScalar.eq_of_val_eq h); omega
      step as ⟨d, hd⟩
      split
      · next g =>
        refine (spec_ok _).2 (.inr ⟨_, rfl, (read_none fun l h => ?_).symm⟩)
        obtain ⟨t, -, -, q, q', -⟩ := due h
        have : 256 ≤ d.val := by scalar_tac
        omega
      · next g =>
        have g : d.val < 256 := by scalar_tac
        step as ⟨d', hd'⟩
        step as ⟨o1, h1⟩
        step as ⟨a2, h2⟩
        have cv : (UScalar.cast .U8 d').val = a1.val - a.val := by rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
        have n1 : nats o1.val = nats o.val ++ [a1.val - a.val] := by rw [h1, nats_append, ← cv]; rfl
        refine .inl ⟨_, rfl, by simp [h1, lo], ?_, by show a2.val ≤ _; omega, ?_, fun l h => ?_⟩
        · show a2.val = span (nats o1.val); rw [n1, span_append, span_cons, ← ea]; simp [span]; omega
        · show N % 2 ^ a2.val = ones (nats o1.val)
          rw [n1, ones_append, ← ea, ← hm, show a2.val = a.val + (a1.val - a.val) + 1 by omega,
            run_of N _ _ (fun j p q => p3 j p (by omega)) (by rw [show a.val + (a1.val - a.val) = a1.val by omega]; exact p4 c)]
          simp [ones]
        · obtain ⟨t, rest, rfl, -, q, -⟩ := due h
          show _ = nats o1.val
          rw [n1, show a1.val - a.val = t by omega, ← lo, ← nats_length, List.take_append, List.take_of_length_le (by omega)]; simp
  · rintro it it' ⟨a, o⟩ e ⟨lo, ea, ha, hm, hl⟩
    simp only at lo ea ha hm hl
    have lo : o.val.length = all.val := by simpa using lo
    have sole {l} (h : Counted all.val (bytes b.val) l) : l = nats o.val := by rw [← hl l h, List.take_of_length_le (by rw [h.1]; simp)]
    have small : ∀ t ∈ nats o.val, t < 256 := fun t m => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; scalar_tac
    have yes : Counted all.val (bytes b.val) (nats o.val) ↔ (a.val + 7) / 8 = b.val.length ∧ N < 2 ^ a.val := by
      rw [Counted, counters_iff, ← ea, hN, ← hm, bytes_length]
      exact ⟨fun ⟨_, _, p, q⟩ => ⟨p, q ▸ Nat.mod_lt _ (by positivity)⟩, fun ⟨p, q⟩ => ⟨by simp [lo], small, p, (Nat.mod_eq_of_lt q).symm⟩⟩
    have top : N < 256 ^ b.val.length := by simpa [hN] using number_lt (bytes b.val)
    simp only [samples.Counters.read_loop0.body, e, bind_tc_ok, lift]
    step as ⟨r, hr⟩
    refine spec_bind (Pₘ := fun (f : Bool) => (a.val + 7) / 8 = b.val.length → (f = true ↔ N < 2 ^ a.val)) ?_ fun f hf => ?_
    · split
      · next z =>
        have z : r.val = 0 := by rw [z]; rfl
        exact (spec_ok _).2 fun p => ⟨fun _ => by rwa [pow_bytes, show 8 * b.val.length = a.val by omega] at top, fun _ => rfl⟩
      · next z =>
        have z : r.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
        step as ⟨q, hq⟩
        step as ⟨y, hy⟩
        step as ⟨r', hr'⟩
        step as ⟨u, hu⟩
        intro p
        have ey : y.val = N / 256 ^ q.val := by
          rw [hy, number_get b.val _ (by omega), hN, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ]; rwa [show q.val + 1 = b.val.length by omega]))]
        have eu : u.val = N / 2 ^ a.val := by
          rw [hu, Nat.shiftRight_eq_div_pow, ey, pow_bytes, Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
        rw [decide_eq_true_iff, ← Nat.div_eq_zero_iff_lt (by positivity), ← eu]
        exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    · step as ⟨n, hn⟩
      have hn : n.val = (a.val + 7) / 8 := by rw [hn]; rfl
      split
      · next c =>
        have c : (a.val + 7) / 8 = b.val.length := by rw [← hn, c, lb]
        split
        · next t => exact (spec_ok _).2 ⟨_, rfl, (read_of (yes.2 ⟨c, (hf c).1 t⟩)).symm⟩
        · next t => exact (spec_ok _).2 ⟨_, rfl, (read_none fun l h => t ((hf c).2 (yes.1 (sole h ▸ h)).2)).symm⟩
      · next c => exact (spec_ok _).2 ⟨_, rfl, (read_none fun l h => c (UScalar.eq_of_val_eq (by rw [hn, lb, (yes.1 (sole h ▸ h)).1]))).symm⟩

end Refine.GlazeSamples.Packed.Unary
