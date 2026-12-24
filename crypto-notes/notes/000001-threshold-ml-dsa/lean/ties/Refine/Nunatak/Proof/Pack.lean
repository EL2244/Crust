import Refine.Nunatak.Proof.Bits
import Rust.Std.Spec
/-! # pack and unpack -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open nunatak

theorem mod_step (N T b : ℕ) : N % 2 ^ (T + b) = N % 2 ^ T + 2 ^ T * (N / 2 ^ T % 2 ^ b) := by
  rw [pow_add, Nat.mod_mul]

/-- The bits of N from s up to T + b, from those up to T and the next b. -/
theorem join_bits (N s h b : ℕ) :
    N % 2 ^ (s + h) / 2 ^ s ||| (N / 2 ^ (s + h) % 2 ^ b) <<< h = N % 2 ^ (s + h + b) / 2 ^ s := by
  have hlt : N % 2 ^ (s + h) / 2 ^ s < 2 ^ h := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm h]; exact Nat.mod_lt _ (by positivity)
  rw [mod_step N (s + h) b, Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hlt,
    show 2 ^ (s + h) * (N / 2 ^ (s + h) % 2 ^ b) = 2 ^ s * (2 ^ h * (N / 2 ^ (s + h) % 2 ^ b)) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm]

theorem window_lt (N s h : ℕ) : N % 2 ^ (s + h) / 2 ^ s < 2 ^ h := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm h]; exact Nat.mod_lt _ (by positivity)

theorem pack_inner (base : Bytes) (N T : ℕ) (out : alloc.vec.Vec U8) (held : U64) (h : U32) (k : ℕ)
    (ho : bytes out.val = base ++ le k N) (hT : 8 * k + h.val = T) (hh : held.val = N % 2 ^ T / 2 ^ (8 * k))
    (hm : base.length + T / 8 ≤ Usize.max) :
    online.pack_loop0_loop0 out held h ⦃ o x g => bytes o.val = base ++ le (T / 8) N ∧ g.val = T % 8 ∧
      x.val = N % 2 ^ T / 2 ^ (8 * (T / 8)) ⦄ := by
  unfold online.pack_loop0_loop0
  refine loop.spec_decr_nat (fun s => s.2.2.val)
    (fun s => ∃ k, bytes s.1.val = base ++ le k N ∧ 8 * k + s.2.2.val = T ∧ s.2.1.val = N % 2 ^ T / 2 ^ (8 * k))
    _ _ _ ?_ ⟨k, ho, hT, hh⟩
  rintro ⟨o, x, g⟩ ⟨k, ho, hT, hh⟩
  dsimp only at ho hT hh
  simp only [online.pack_loop0_loop0.body]
  split
  · rename_i h8
    have h8 : 8 ≤ g.val := by scalar_tac
    have hl : o.val.length = base.length + k := by simpa using congrArg List.length ho
    step as ⟨b, hb⟩
    step as ⟨o', ho'⟩
    step as ⟨x', hx'⟩
    step as ⟨g', hg'⟩
    refine ⟨⟨k + 1, ?_, by omega, ?_⟩, by omega⟩
    · rw [ho', bytes_append, ho, le_snoc, List.append_assoc]
      congr 2
      simp only [bytes_cons, bytes_nil, List.cons.injEq, and_true]
      apply Fin.ext
      have : b.val = x.val % 2 ^ 8 := by rw [hb]; simp [UScalar.cast_val_eq]
      rw [byte_val, this, hh, window_mod _ _ _ _ (by omega)]
      simp [pow_mul]
    · rw [hx', hh, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]; rfl
  · rename_i h8
    have h8 : g.val < 8 := by scalar_tac
    have : T / 8 = k := by omega
    simp only [WP.spec_ok, this]
    exact ⟨ho, by omega, hh⟩

theorem pack_spec' (values : Slice U32) (bits : U32) (out : alloc.vec.Vec U8) (b : ℕ) (hb : bits.val = b) (h32 : b ≤ 32)
    (hv : ∀ x ∈ values.val, x.val < 2 ^ b) (h8 : 8 ∣ values.val.length * b)
    (hm : out.val.length + values.val.length * b / 8 ≤ Usize.max) :
    online.pack values bits out ⦃ r => bytes r.val =
      bytes out.val ++ le (values.val.length * b / 8) (Nat.ofDigits (2 ^ b) (nats values.val)) ⦄ := by
  set N := Nat.ofDigits (2 ^ b) (nats values.val)
  have key : online.pack_loop0 ⟨0#usize, values.len⟩ values bits out 0#u64 0#u32 ⦃ o x g =>
      bytes o.val = bytes out.val ++ le (values.val.length * b / 8) N ∧ g.val = values.val.length * b % 8 ⦄ := by
    unfold online.pack_loop0
    refine index_loop _ (fun i s => bytes s.1.val = bytes out.val ++ le (i * b / 8) N ∧ s.2.2.val = i * b % 8 ∧
      s.2.1.val = N % 2 ^ (i * b) / 2 ^ (8 * (i * b / 8))) _ _ _ _ (by simp) (by simp [le, Nat.mod_one]) ?_ ?_
    · rintro i it it' ⟨o, x, g⟩ hi e ⟨ho, hg, hx⟩
      have hi : i.val < values.val.length := by simpa using hi
      dsimp only at ho hg hx
      simp only [online.pack_loop0.body, e, bind_tc_ok]
      step as ⟨v, hv'⟩
      step as ⟨w, hw⟩
      have hvi : v.val = N / 2 ^ (i.val * b) % 2 ^ b := by
        rw [Nat.mul_comm, ofDigits_digit b _ (by simpa [nats] using hv) i.val (by simpa using hi), hv']
        simp [nats]
      have hvl : v.val < 2 ^ 32 := v.hBounds
      have hg8 : g.val < 8 := by omega
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨g', hg'⟩
      have hw' : w.val = v.val := by rw [hw]; simp
      have hy' : y.val = v.val <<< g.val := by
        rw [hy, hw']
        refine Nat.mod_eq_of_lt ?_
        rw [Nat.shiftLeft_eq]
        calc v.val * 2 ^ g.val < 2 ^ 32 * 2 ^ 8 := Nat.mul_lt_mul'' hvl (Nat.pow_lt_pow_right (by norm_num) hg8)
          _ ≤ _ := by simp [U64.size, U64.numBits]
      have es : i.val * b = 8 * (i.val * b / 8) + g.val := by omega
      have hz' : z.val = N % 2 ^ ((i.val + 1) * b) / 2 ^ (8 * (i.val * b / 8)) := by
        have := join_bits N (8 * (i.val * b / 8)) g.val b
        rw [← es] at this
        rw [hz, UScalar.val_or, hy', hx, hvi, this, Nat.add_mul, Nat.one_mul]
      have hle : (i.val + 1) * b / 8 ≤ values.val.length * b / 8 := Nat.div_le_div_right (Nat.mul_le_mul_right _ hi)
      step with pack_inner (bytes out.val) N ((i.val + 1) * b) o z g' (i.val * b / 8) ho
        (by rw [hg', hb, Nat.add_mul]; omega) hz' (by rw [bytes_length]; omega) as ⟨o', x', g'', h1, h2, h3⟩
      exact ⟨_, rfl, h1, h2, h3⟩
    · rintro it it' ⟨o, x, g⟩ e ⟨ho, hg, _⟩
      simp only [online.pack_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, by simpa using ho, by simpa using hg⟩
  unfold online.pack
  step with key as ⟨o, x, g, ho, hg⟩
  have : g.val = 0 := by omega
  rw [if_neg (by scalar_tac)]
  simpa using ho

@[step] theorem pack_spec {n : ℕ} (values : Slice U32) (bits : U32) (out : alloc.vec.Vec U8) (v : Fin n → ℕ)
    (hn : nats values.val = List.ofFn v) (h32 : bits.val ≤ 32) (hv : ∀ i, v i < 2 ^ bits.val) (h8 : 8 ∣ n * bits.val)
    (hm : out.val.length + n * bits.val / 8 ≤ Usize.max) :
    online.pack values bits out ⦃ r => bytes r.val = bytes out.val ++ bitPack bits.val v ⦄ := by
  have hl : values.val.length = n := by simpa using congrArg List.length hn
  refine WP.spec_mono (pack_spec' values bits out _ rfl h32 (fun x hx => ?_) (hl ▸ h8) (hl ▸ hm)) fun r h => ?_
  · have : x.val ∈ List.ofFn v := hn ▸ List.mem_map_of_mem hx
    obtain ⟨i, e⟩ := List.mem_ofFn.1 this
    exact e ▸ hv i
  · rw [h, bitPack_eq, hn, hl]

theorem unpack_inner (x : Slice U8) (bits : U32) (a : ℕ) (N s : ℕ) (hN : N = number ((bytes x.val).drop a))
    (p : Usize) (held : U64) (h : U32) (m : ℕ) (hp : p.val = a + m) (hs : s + h.val = 8 * m)
    (hh : held.val = N % 2 ^ (8 * m) / 2 ^ s) (h32 : bits.val ≤ 32) (hb : h.val < bits.val + 8)
    (hl : 8 * a + s + bits.val ≤ 8 * x.val.length) :
    online.unpack_loop0_loop0 x bits p held h ⦃ p' y g => ∃ m, p'.val = a + m ∧ s + g.val = 8 * m ∧
      y.val = N % 2 ^ (8 * m) / 2 ^ s ∧ bits.val ≤ g.val ∧ g.val < bits.val + 8 ⦄ := by
  unfold online.unpack_loop0_loop0
  refine loop.spec_decr_nat (fun t => bits.val + 8 - t.2.2.val)
    (fun t => ∃ m, t.1.val = a + m ∧ s + t.2.2.val = 8 * m ∧ t.2.1.val = N % 2 ^ (8 * m) / 2 ^ s ∧
      t.2.2.val < bits.val + 8) _ _ _ ?_ ⟨m, hp, hs, hh, hb⟩
  rintro ⟨p, y, g⟩ ⟨m, hp, hs, hh, hb⟩
  dsimp only at hp hs hh hb
  simp only [online.unpack_loop0_loop0.body]
  split
  · rename_i hlt
    have hlt : g.val < bits.val := by scalar_tac
    have hpl : p.val < x.val.length := by omega
    step as ⟨c, hc⟩
    step as ⟨w, hw⟩
    step as ⟨u, hu⟩
    step as ⟨z, hz⟩
    step as ⟨p', hp'⟩
    step as ⟨g', hg'⟩
    have hcl : c.val < 2 ^ 8 := c.hBounds
    have hw' : w.val = c.val := by rw [hw]; simp
    have hu' : u.val = c.val <<< g.val := by
      rw [hu, hw']
      refine Nat.mod_eq_of_lt ?_
      rw [Nat.shiftLeft_eq]
      calc c.val * 2 ^ g.val < 2 ^ 8 * 2 ^ 32 := Nat.mul_lt_mul'' hcl (Nat.pow_lt_pow_right (by norm_num) (by omega))
        _ ≤ _ := by simp [U64.size, U64.numBits]
    have hcN : c.val = N / 2 ^ (s + g.val) % 2 ^ 8 := by
      have := number_digit ((bytes x.val).drop a) m (by simp; omega)
      rw [hs, pow_mul, hN]
      refine Eq.trans ?_ this.symm
      simp [bytes, hc, hp]
    refine ⟨⟨m + 1, by omega, by omega, ?_, by omega⟩, by omega⟩
    rw [hz, UScalar.val_or, hu', hh, hcN, ← hs, join_bits, hs]; rfl
  · rename_i hlt
    have hlt : bits.val ≤ g.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨m, hp, hs, hh, hlt, hb⟩

@[step] theorem unpack_spec (x : Slice U8) (a count : Usize) (bits : U32) (h32 : bits.val ≤ 32)
    (hl : 8 * a.val + count.val * bits.val ≤ 8 * x.val.length) :
    online.unpack x a count bits ⦃ r =>
      nats r.val = List.ofFn fun i : Fin count.val => bitsAt bits.val (bytes x.val) a.val i ⦄ := by
  set N := number ((bytes x.val).drop a.val) with hN
  unfold online.unpack
  step as ⟨o, ho⟩
  have ho' : o.val = 2 ^ bits.val := by
    rw [ho, Nat.shiftLeft_eq]
    refine (Nat.mod_eq_of_lt ?_).trans (by simp)
    calc _ = 2 ^ bits.val := by simp
      _ < 2 ^ 33 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ ≤ _ := by simp [U64.size, U64.numBits]
  have : 0 < 2 ^ bits.val := by positivity
  step as ⟨mask, hmask⟩
  unfold online.unpack_loop0
  refine index_loop _ (fun i s => nats s.1.val = (List.range i).map (bitsAt bits.val (bytes x.val) a.val) ∧
    ∃ m, s.2.1.val = a.val + m ∧ bits.val * i + s.2.2.2.val = 8 * m ∧
      s.2.2.1.val = N % 2 ^ (8 * m) / 2 ^ (bits.val * i) ∧ s.2.2.2.val < 8) _ _ _ _ (by simp)
      ⟨by simp [nats, alloc.vec.Vec.with_capacity], 0, by simp [Nat.mod_one]⟩ ?_ ?_
  · rintro i it it' ⟨out, p, y, g⟩ hi e ⟨hout, m, hp, hs, hy, hg⟩
    dsimp only at hout hp hs hy hg
    simp only [online.unpack_loop0.body, e, bind_tc_ok]
    have hle : (i.val + 1) * bits.val ≤ count.val * bits.val := Nat.mul_le_mul_right _ hi
    step with unpack_inner x bits a.val N (bits.val * i.val) hN p y g m hp hs hy h32 (by omega)
      (by rw [Nat.add_mul, Nat.mul_comm i.val] at hle; omega) as ⟨p', y', g', m', hp', hs', hy', hb1, hb2⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    have hlen : out.val.length = i.val := by simpa using congrArg List.length hout
    have := count.hBounds
    step as ⟨out', hout'⟩
    step as ⟨y'', hy''⟩
    step as ⟨g'', hg''⟩
    have hz' : z.val = bitsAt bits.val (bytes x.val) a.val i.val := by
      rw [hz, UScalar.val_and, hmask, ho', Nat.and_two_pow_sub_one_eq_mod, hy', window_mod _ _ _ _ (by omega)]; rfl
    have hw' : w.val = z.val := by
      rw [hw, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (hz' ▸ lt_of_lt_of_le (bitsAt_lt ..) (Nat.pow_le_pow_right (by norm_num) h32))
    refine ⟨_, rfl, ?_, m', hp', by dsimp only; rw [Nat.mul_succ]; omega, ?_, by dsimp only; omega⟩
    · rw [hout', nats_append, hout, List.range_succ, List.map_append]; simp [nats, hw', hz']
    · rw [hy'', hy', Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]; rfl
  · rintro it it' ⟨out, p, y, g⟩ e ⟨hout, _⟩
    simp only [online.unpack_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, hout.trans ?_⟩
    apply List.ext_getElem <;> simp

end Refine.Nunatak
