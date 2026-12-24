import Refine.GlazeProof.Proof.HashDraws
/-! # The reader of bits -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

/-- The reader r stands on B at the place s, or has failed. -/
def At (B : Bytes) (r : pack.Reader) (s : Option ℕ) : Prop :=
  bytes r.b.val = B ∧ match s with
    | none => r.ok = false
    | some a => r.ok = true ∧ r.at.val = a ∧ a ≤ 8 * B.length
/-- What a read leaves: the reader at the next place, and a value that stands for the parser's if it has one. -/
def Got {α β : Type} (B : Bytes) (o : Option (β × ℕ)) (Q : α → β → Prop) (x : α) (r : pack.Reader) : Prop :=
  At B r (o.map (·.2)) ∧ ∀ q ∈ o, Q x q.1

theorem reads_bind {α β : Type} (p : Reads α) (f : α → Reads β) (a : ℕ) : (p >>= f) a = (p a).bind fun q => f q.1 q.2 := rfl
theorem reads_map {α β : Type} (p : Reads α) (f : α → β) (a : ℕ) : (f <$> p) a = (p a).map fun q => (f q.1, q.2) := by
  show (p a).bind _ = _
  cases p a <;> rfl

theorem number_bit (B : Bytes) (p : ℕ) : (number B).testBit p = (B.getD (p / 8) 0).val.testBit (p % 8) := by
  induction B generalizing p with
  | nil => simp [number]
  | cons a x ih =>
    rw [number_cons, add_comm, show 256 * number x = 2 ^ 8 * number x from rfl, Nat.testBit_two_pow_mul_add _ a.isLt]
    split
    · rename_i h
      rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
    · rw [ih, show p / 8 = (p - 8) / 8 + 1 by omega, show (p - 8) % 8 = p % 8 by omega]; rfl
theorem bit_eq (x p : ℕ) : x / 2 ^ p % 2 = if x.testBit p then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (x / 2 ^ p)
  split <;> simp_all

theorem bits_loop_spec (w64 : System.Platform.numBits = 64) (s : Slice U8) (a n : Usize) (hn : n.val ≤ 64)
    (h : a.val + n.val ≤ 8 * s.val.length) (hs : s.val.length < 2 ^ 32) :
    pack.Reader.bits_loop ⟨0#usize, n⟩ s a 0#u64 ⦃ v => v.val = number (bytes s.val) / 2 ^ a.val % 2 ^ n.val ⦄ := by
  unfold pack.Reader.bits_loop
  have big : 2 ^ 40 ≤ Usize.max := by simp [Usize.max, Usize.numBits, w64]
  refine index_loop _ (fun k (v : U64) => v.val = number (bytes s.val) / 2 ^ a.val % 2 ^ k) _ _ _ _ (by simp) (by simp [Nat.mod_one]) ?_ ?_
  · intro i it it' v hi e hv
    simp only [pack.Reader.bits_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨b, hb⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨v1, h1⟩
    refine ⟨v1, rfl, ?_⟩
    have lt : i2.val < s.val.length := by omega
    have vb : b.val = number (bytes s.val) / 2 ^ a.val / 2 ^ i.val % 2 := by
      rw [hb, Scalar.and_low (k := 1) rfl, h5, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, ← hp, pow_one, bit_eq, bit_eq,
        number_bit, ← h2, ← h4, bytes_getD lt, h3]
    have b2 : b.val < 2 := by omega
    have v6 : i6.val = b.val := by rw [h6]; simp
    have p2 : 2 ^ i.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have v7 : i7.val = b.val * 2 ^ i.val := by
      rw [h7, v6, Nat.shiftLeft_eq]
      refine Nat.mod_eq_of_lt ?_
      have : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      nlinarith
    rw [h1, Scalar.or_high (k := i.val) (by rw [hv]; exact Nat.mod_lt _ (by positivity)) v7, hv, Nat.mod_pow_succ, vb, mul_comm]
  · intro it it' v e hv
    simp only [pack.Reader.bits_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩

variable (w64 : System.Platform.numBits = 64) {B : Bytes} (hB : B.length < 2 ^ 32)
include w64 hB
theorem bits_spec {s} (r : pack.Reader) (h : At B r s) (n : U32) (hn : n.val ≤ 64) :
    pack.Reader.bits r n ⦃ x r' => Got B (s.bind (bits B n.val)) (fun x v => x.val = v) x r' ⦄ := by
  unfold pack.Reader.bits
  have big : 2 ^ 40 ≤ Usize.max := by simp [Usize.max, Usize.numBits, w64]
  obtain ⟨hb, h⟩ := h
  have l : r.b.val.length = B.length := by rw [← hb, bytes_length]
  step as ⟨n1, h1⟩
  have v1 : n1.val = n.val := by rw [h1]; simp
  cases s with
  | none =>
    rw [if_neg (by simp [show r.ok = false from h])]
    exact (spec_ok _).2 ⟨⟨hb, h⟩, nofun⟩
  | some a =>
    obtain ⟨k, rfl, le⟩ := h
    rw [if_pos k]
    step as ⟨i, hi⟩
    step as ⟨i2, h2⟩
    have h2 : i2.val = 8 * B.length := by rw [h2, ← l]; simp
    split
    · rename_i c
      have : bits B n.val r.at.val = none := if_neg (by scalar_tac)
      refine (spec_ok _).2 ?_
      simp only [Option.bind_some, this]
      exact ⟨⟨hb, rfl⟩, nofun⟩
    · rename_i c
      have c : r.at.val + n.val ≤ 8 * B.length := by scalar_tac
      step with bits_loop_spec w64 r.b r.at n1 (by omega) (by omega) (by omega) as ⟨v, hv⟩
      step as ⟨i3, h3⟩
      simp only [Option.bind_some, bits, if_pos c]
      exact ⟨⟨hb, k, by simp only; omega, c⟩, by rintro _ ⟨⟩; rw [hv, hb, v1]⟩
theorem fp_spec {s} (r : pack.Reader) (h : At B r s) :
    pack.Reader.fp r ⦃ x r' => Got B (s.bind (element B)) (fun x v => Canon x ∧ fp x = v) x r' ⦄ := by
  unfold pack.Reader.fp
  have k : field.BITS.val = 44 := by simp [field.BITS]
  step with bits_spec w64 hB r h field.BITS (by omega) as ⟨v, r1, g⟩
  rw [k] at g
  have e : s.bind (element B) = (s.bind (bits B 44)).bind fun q => if q.1 < Moulin.P then some ((q.1 : F), q.2) else none := by
    cases s with
    | none => rfl
    | some a =>
      simp only [Option.bind_some, element, reads_bind]
      congr 1; funext q; split <;> rfl
  rw [e]
  step as ⟨o, o1, o2⟩
  cases o with
  | none =>
    have : ¬ v.val < Moulin.P := by simpa using o1
    refine (spec_ok _).2 ?_
    cases t : s.bind (bits B 44) with
    | none => exact ⟨⟨g.1.1, rfl⟩, nofun⟩
    | some q =>
      rw [Option.bind_some, if_neg (g.2 q t ▸ this)]
      exact ⟨⟨g.1.1, rfl⟩, nofun⟩
  | some x =>
    have : v.val < Moulin.P := by simpa using o1
    refine (spec_ok _).2 ?_
    cases t : s.bind (bits B 44) with
    | none => rw [t] at g; exact ⟨g.1, nofun⟩
    | some q =>
      rw [Option.bind_some, if_pos (g.2 q t ▸ this)]
      rw [t] at g
      exact ⟨g.1, by rintro _ ⟨⟩; exact g.2 q rfl ▸ o2 x rfl⟩
omit w64 hB in
/-- Eight bits, cast to a byte. -/
theorem octet_of {s : Option ℕ} {x : U64} {r} (g : Got B (s.bind (bits B 8)) (fun x v => x.val = v) x r) :
    Got B (s.bind (octet B)) (fun x v => byte x = v) (UScalar.cast .U8 x) r := by
  have e : s.bind (octet B) = (s.bind (bits B 8)).map fun q => (Fin.ofNat 256 q.1, q.2) := by
    cases s with
    | none => rfl
    | some a => exact reads_map ..
  rw [e]
  cases t : s.bind (bits B 8) with
  | none => rw [t] at g; exact ⟨g.1, nofun⟩
  | some q =>
    rw [t] at g
    refine ⟨g.1, ?_⟩
    rintro _ ⟨⟩
    exact Fin.ext (by rw [byte_val, UScalar.cast_val_eq, g.2 q rfl]; rfl)
omit w64 hB in
/-- A loop that reads n values. -/
theorem many_loop {α σ : Type} (body : Span × pack.Reader × σ → Result (ControlFlow (Span × pack.Reader × σ) (Slice U8 × Usize × Bool × σ)))
    (p : Reads α) (I : ℕ → σ → Prop) (R : σ → List α → Prop) (n : Usize) (r : pack.Reader) (v : σ) (s : Option ℕ) (h : At B r s)
    (i0 : I 0 v) (h0 : R v [])
    (hs : ∀ (k : Usize) it it' r v s, k.val < n.val → nextOf it = ok (some k, it') → At B r s → I k.val v →
      body (it, r, v) ⦃ x => ∃ r' v', x = .cont (it', r', v') ∧ I (k.val + 1) v' ∧
        Got B (s.bind p) (fun v' y => ∀ xs, xs.length = k.val → R v xs → R v' (xs ++ [y])) v' r' ⦄)
    (hd : ∀ it it' r v, nextOf it = ok (none, it') → body (it, r, v) = ok (.done (r.b, r.at, r.ok, v))) :
    loop body (⟨0#usize, n⟩, r, v) ⦃ y => Got B (s.bind (many n.val p)) R y.2.2.2 ⟨y.1, y.2.1, y.2.2.1⟩ ⦄ := by
  refine index_loop body (fun k x => I k x.2 ∧ Got B (s.bind (many k p)) R x.2 x.1) _ _ _ _ (by simp) ⟨i0, ?_⟩ ?_ ?_
  · cases s with
    | none => exact ⟨h, nofun⟩
    | some a => exact ⟨h, by rintro _ ⟨⟩; exact h0⟩
  · rintro k it it' ⟨r, v⟩ hk e ⟨hi, g1, g2⟩
    refine spec_mono (hs k it it' r v _ hk e g1 hi) ?_
    rintro _ ⟨r', v', rfl, hi', g1', g2'⟩
    refine ⟨(r', v'), rfl, hi', ?_⟩
    cases s with
    | none => exact ⟨g1', nofun⟩
    | some a =>
      simp only [Option.bind_some, many, draws] at *
      cases t : draws p k.val a with
      | none => rw [t] at g1'; exact ⟨g1', nofun⟩
      | some q =>
        rw [t] at g1' g2'
        simp only [Option.map_some, Option.bind_some, Option.bind_eq_bind] at *
        cases t' : p q.2 with
        | none => rw [t'] at g1'; exact ⟨g1', nofun⟩
        | some z =>
          rw [t'] at g1' g2'
          exact ⟨g1', by rintro _ ⟨⟩; exact g2' z rfl _ (draws_length t) (g2 q t)⟩
  · rintro it it' ⟨r, v⟩ e ⟨_, g⟩
    rw [hd it it' r v e]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
omit w64 hB in
theorem Got.mono {α α' β : Type} {o : Option (β × ℕ)} {Q : α → β → Prop} {Q' : α' → β → Prop} {x x' r} (g : Got B o Q x r)
    (h : ∀ y, Q x y → Q' x' y) : Got B o Q' x' r := ⟨g.1, fun q m => h _ (g.2 q m)⟩
theorem fps_spec {s} (r : pack.Reader) (h : At B r s) (n : Usize) :
    pack.Reader.fps r n ⦃ x r' => Got B (s.bind (many n.val (element B))) (fun x v => Holds x.val v) x r' ⦄ := by
  unfold pack.Reader.fps pack.Reader.fps_loop
  step as ⟨i, _⟩
  step as ⟨i1, _⟩
  have key := many_loop (fun x => pack.Reader.fps_loop.body x.1 x.2.1 x.2.2) (element B) (fun k v => v.val.length = k)
    (fun x v => Holds x.val v) n r (alloc.vec.Vec.with_capacity field.Fp i1) s h rfl Holds.nil ?_ ?_
  · step with key as ⟨a, b, c, d, g⟩
    exact g
  · intro k it it' r v s hk e h hi
    simp only [pack.Reader.fps_loop.body, e, bind_tc_ok]
    step with fp_spec w64 hB r h as ⟨x, r1, g⟩
    step as ⟨v1, h1⟩
    exact ⟨r1, v1, rfl, by simp [h1, hi], g.mono fun y q xs _ hx => h1 ▸ hx.push q.1 q.2⟩
  · intro it it' r v e
    simp only [pack.Reader.fps_loop.body, e, bind_tc_ok]; rfl
theorem rows_spec {s} (r : pack.Reader) (h : At B r s) (m n : Usize) : pack.Reader.rows r m n ⦃ x r' =>
    Got B (s.bind (many m.val (many n.val (element B)))) (fun x v => Rows x.val v) x r' ⦄ := by
  unfold pack.Reader.rows pack.Reader.rows_loop
  step as ⟨i, _⟩
  step as ⟨i1, _⟩
  have key := many_loop (fun x => pack.Reader.rows_loop.body n x.1 x.2.1 x.2.2) (many n.val (element B))
    (fun k v => v.val.length = k) (fun x v => Rows x.val v) m r (alloc.vec.Vec.with_capacity Fps i1) s h rfl .nil ?_ ?_
  · step with key as ⟨a, b, c, d, g⟩
    exact g
  · intro k it it' r v s hk e h hi
    simp only [pack.Reader.rows_loop.body, e, bind_tc_ok]
    step with fps_spec w64 hB r h n as ⟨x, r1, g⟩
    step as ⟨v1, h1⟩
    exact ⟨r1, v1, rfl, by simp [h1, hi], g.mono fun y q xs _ hx => h1 ▸ hx.push q⟩
  · intro it it' r v e
    simp only [pack.Reader.rows_loop.body, e, bind_tc_ok]; rfl
theorem bytes_spec {s} (r : pack.Reader) (h : At B r s) (n : Usize) :
    pack.Reader.bytes r n ⦃ x r' => Got B (s.bind (many n.val (octet B))) (fun x v => bytes x.val = v) x r' ⦄ := by
  unfold pack.Reader.bytes pack.Reader.bytes_loop
  step as ⟨i, _⟩
  step as ⟨i1, _⟩
  have key := many_loop (fun x => pack.Reader.bytes_loop.body x.1 x.2.1 x.2.2) (octet B) (fun k v => v.val.length = k)
    (fun x v => bytes x.val = v) n r (alloc.vec.Vec.with_capacity U8 i1) s h rfl rfl ?_ ?_
  · step with key as ⟨a, b, c, d, g⟩
    exact g
  · intro k it it' r v s hk e h hi
    simp only [pack.Reader.bytes_loop.body, e, bind_tc_ok]
    step with bits_spec w64 hB r h 8#u32 (by simp) as ⟨x, r1, g⟩
    step as ⟨y, hy⟩
    step as ⟨v1, h1⟩
    exact ⟨r1, v1, rfl, by simp [h1, hi], (octet_of g).mono fun z q xs _ hx => by rw [h1, bytes_append, hx, hy, ← q]; rfl⟩
  · intro it it' r v e
    simp only [pack.Reader.bytes_loop.body, e, bind_tc_ok]; rfl
theorem digest_spec {s} (r : pack.Reader) (h : At B r s) (n : Usize) (hn : n.val ≤ 64) :
    pack.Reader.digest r n ⦃ x r' => Got B (s.bind (many n.val (octet B))) (fun x v => used n.val x = v) x r' ⦄ := by
  unfold pack.Reader.digest pack.Reader.digest_loop
  have key := many_loop (fun x => pack.Reader.digest_loop.body x.1 x.2.1 x.2.2) (octet B) (fun _ _ => True)
    (fun x v => used v.length x = v) n r (Array.repeat 64#usize 0#u8) s h trivial rfl ?_ ?_
  · step with key as ⟨a, b, c, d, g⟩
    exact ⟨g.1, fun q m => by
      obtain ⟨_, -, m'⟩ := Option.bind_eq_some_iff.1 m
      rw [← draws_length m']; exact g.2 q m⟩
  · intro k it it' r v s hk e h _
    simp only [pack.Reader.digest_loop.body, e, bind_tc_ok]
    step with bits_spec w64 hB r h 8#u32 (by simp) as ⟨x, r1, g⟩
    step as ⟨y, hy⟩
    step as ⟨v1, h1⟩
    refine ⟨r1, v1, rfl, (octet_of g).mono fun z q xs l hx => ?_⟩
    have lv : v.val.length = 64 := by simp
    rw [List.length_append, l, used, h1, Array.set_val_eq, ← hx, l, used, bytes, List.map_set, List.length_singleton,
      List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, List.getElem_set_self, hy, q]
    rfl
  · intro it it' r v e
    simp only [pack.Reader.digest_loop.body, e, bind_tc_ok]; rfl
theorem digests_spec {s} (r : pack.Reader) (h : At B r s) (m n : Usize) (hn : n.val ≤ 64) : pack.Reader.digests r m n ⦃ x r' =>
    Got B (s.bind (many m.val (many n.val (octet B)))) (fun x v => x.val.map (used n.val) = v) x r' ⦄ := by
  unfold pack.Reader.digests pack.Reader.digests_loop
  step as ⟨i, _⟩
  step as ⟨i1, _⟩
  have key := many_loop (fun x => pack.Reader.digests_loop.body n x.1 x.2.1 x.2.2) (many n.val (octet B))
    (fun k v => v.val.length = k) (fun x v => x.val.map (used n.val) = v) m r (alloc.vec.Vec.with_capacity Digest i1) s h rfl rfl ?_ ?_
  · step with key as ⟨a, b, c, d, g⟩
    exact g
  · intro k it it' r v s hk e h hi
    simp only [pack.Reader.digests_loop.body, e, bind_tc_ok]
    step with digest_spec w64 hB r h n hn as ⟨x, r1, g⟩
    step as ⟨v1, h1⟩
    exact ⟨r1, v1, rfl, by simp [h1, hi], g.mono fun y q xs _ hx => by rw [h1, List.map_append, hx, ← q]; rfl⟩
  · intro it it' r v e
    simp only [pack.Reader.digests_loop.body, e, bind_tc_ok]; rfl
theorem end_spec' {s} (r : pack.Reader) (h : At B r s) :
    pack.Reader.end r ⦃ b _ => b = true ↔ ∃ a ∈ s, (a + 7) / 8 = B.length ∧ number B / 2 ^ a = 0 ⦄ := by
  unfold pack.Reader.end
  have big : 2 ^ 40 ≤ Usize.max := by simp [Usize.max, Usize.numBits, w64]
  have l : r.b.val.length = B.length := by rw [← h.1, bytes_length]
  cases s with
  | none =>
    rw [if_neg (by simp [show r.ok = false from h.2])]
    simp
  | some a =>
    obtain ⟨k, rfl, le⟩ := h.2
    rw [if_pos k]
    step as ⟨i, hi⟩
    split
    · refine (spec_ok _).2 ⟨nofun, ?_⟩
      rintro ⟨_, ⟨⟩, c, -⟩
      scalar_tac
    · rename_i c
      have c : (r.at.val + 7) / 8 = B.length := by scalar_tac
      step as ⟨i3, h3⟩
      have h3 : i3.val = 8 * B.length := by rw [h3, ← l]; simp
      step as ⟨rest, hr⟩
      step as ⟨n, hn⟩
      have vn : n.val = rest.val := by rw [hn, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
      step with bits_spec w64 hB r h n (by omega) as ⟨x, r1, g⟩
      simp only [Option.bind_some, bits, if_pos (show r.at.val + n.val ≤ 8 * B.length by omega)] at g
      have vx : x.val = number B / 2 ^ r.at.val := by
        rw [g.2 _ rfl]
        refine Nat.mod_eq_of_lt ?_
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show n.val + r.at.val = 8 * B.length by omega, pow_mul]
        exact number_lt B
      split
      · rename_i z
        exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, c, by rw [← vx, z]; rfl⟩, fun _ => g.1.2.1⟩
      · rename_i z
        refine (spec_ok _).2 ⟨nofun, ?_⟩
        rintro ⟨_, ⟨⟩, -, y⟩
        exact (z (UScalar.eq_of_val_eq (vx.trans y))).elim
omit w64 hB in
/-- A read in the form that the next read takes: a value y, which counts only if the reader has not failed. -/
theorem Got.next {α β : Type} [Inhabited β] {s : Option ℕ} {p : Reads β} {Q : α → β → Prop} {x r} (g : Got B (s.bind p) Q x r) :
    ∃ y s', At B r s' ∧ (s'.isSome → s.isSome ∧ Q x y) ∧
      ∀ {γ : Type} (f : β → Reads γ), s.bind (p >>= f : Reads γ) = s'.bind (f y) := by
  cases s with
  | none => exact ⟨default, none, g.1, nofun, fun _ => rfl⟩
  | some a =>
    rw [Option.bind_some] at g
    cases e : p a with
    | none => rw [e] at g; exact ⟨default, none, g.1, nofun, fun _ => by rw [Option.bind_some, reads_bind, e]; rfl⟩
    | some q =>
      rw [e] at g
      exact ⟨q.1, some q.2, g.1, fun _ => ⟨rfl, g.2 q rfl⟩, fun _ => by rw [Option.bind_some, reads_bind, e]; rfl⟩

end Refine.Glaze.Argument
