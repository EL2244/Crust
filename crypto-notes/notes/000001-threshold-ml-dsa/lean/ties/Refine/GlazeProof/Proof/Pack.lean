import Refine.GlazeProof.Proof.Setup
import Refine.GlazeProof.Proof.PackReader
/-! # Reading a proof -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

set_option maxHeartbeats 1000000 in
@[step] theorem decode_spec (w64 : System.Platform.numBits = 64) (su : proof.Setup) (L : Level) (hL : Small L) (h : SetupIs su L)
    (b : Slice U8) (hb : b.length < 2 ^ 32) :
    proof.decode su b ⦃ r => match decode L (bytes b.val) with
      | none => r = none
      | some M => ∃ m, r = some m ∧ MessageIs m L M ⦄ := by
  have hB : (bytes b.val).length < 2 ^ 32 := by rw [bytes_length]; exact hb
  have big : 2 ^ 40 ≤ Usize.max := by simp [Usize.max, Usize.numBits, w64]
  obtain ⟨⟨p1, p2⟩, l2, ⟨q1, q2⟩, l4, l5, l6, l7, l8⟩ := hL
  have a0 : At (bytes b.val) ⟨b, 0#usize, true⟩ (some 0) := ⟨rfl, rfl, rfl, Nat.zero_le _⟩
  have e : decode L (bytes b.val) = ((some 0).bind (parse L (bytes b.val))).bind fun q =>
      if (q.2 + 7) / 8 = (bytes b.val).length ∧ number (bytes b.val) / 2 ^ q.2 = 0 then some q.1 else none := rfl
  rw [e]
  generalize bytes b.val = B at *
  have d1 : L.d1 ≤ 300 := by unfold Level.d1 Level.dRow; omega
  have v1 := h.p.hash; have v2 := h.shape.nc; have v3 := h.shape.queries; have v4 := h.shape.eta; have v5 := h.frame.d1
  have v6 := h.p.rho; have v7 := h.frame.dgl; have v8 := h.p.lp; have v9 := h.shape.nu; have v10 := h.shape.beta
  have v11 := h.p.queries; have v12 := h.shape.mu; have v13 := h.p.salt; have v14 := h.p.log_n
  have m1 : L.tests * (L.nc + L.queries) ≤ 64 * 128 := Nat.mul_le_mul l4 l8
  have m2 : L.points * L.nu ≤ 16 * 1024 := Nat.mul_le_mul p2 l7
  have m3 : L.points * 4 * L.queries ≤ 16 * 4 * 64 := Nat.mul_le_mul (by omega) q2
  have m4 : L.queries * L.salt ≤ 64 * 64 := Nat.mul_le_mul q2 l6
  unfold proof.decode pack.Reader.new pcs.Shape.test_len pcs.Shape.column_len parse
  simp only [bind_tc_ok]
  step with digest_spec w64 hB _ a0 su.p.hash_bytes (by omega) as ⟨root, r1, g⟩
  rw [v1] at g; obtain ⟨y1, s1, a1, c1, k⟩ := g.next; rw [k]; clear g k
  step as ⟨j, hj⟩
  step as ⟨i, hi⟩
  step with fps_spec w64 hB _ a1 i as ⟨test, r2, g⟩
  rw [hi, hj, v2, v3, v4] at g; obtain ⟨y2, s2, a2, c2, k⟩ := g.next; rw [k]; clear g k
  step with post_places_spec su.layout h.layout as ⟨v, hv⟩
  have lv : v.len.val = 671 := by rw [← laterPlaces_inside.1, ← hv]; simp [places]
  step with fps_spec w64 hB _ a2 v.len as ⟨post, r3, g⟩
  rw [lv] at g; obtain ⟨y3, s3, a3, c3, k⟩ := g.next; rw [k]; clear g k
  step as ⟨i2, h2⟩
  step with rows_spec w64 hB _ a3 su.p.rho i2 as ⟨x1, r4, g⟩
  rw [h2, v5, v6] at g; obtain ⟨y4, s4, a4, c4, k⟩ := g.next; rw [k]; clear g k
  step with rows_spec w64 hB _ a4 su.p.rho su.frame.dgl as ⟨x2, r5, g⟩
  rw [v6, v7] at g; obtain ⟨y5, s5, a5, c5, k⟩ := g.next; rw [k]; clear g k
  step as ⟨i3, h3⟩
  step with fps_spec w64 hB _ a5 i3 as ⟨w, r6, g⟩
  rw [h3, v8, v9] at g; obtain ⟨y6, s6, a6, c6, k⟩ := g.next; rw [k]; clear g k
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step with fps_spec w64 hB _ a6 i5 as ⟨vbar, r7, g⟩
  rw [h5, h4, v8, v10, v11] at g; obtain ⟨y7, s7, a7, c7, k⟩ := g.next; rw [k]; clear g k
  step with bits_spec w64 hB _ a7 64#u32 (by simp) as ⟨nonce, r8, g⟩
  obtain ⟨y8, s8, a8, c8, k⟩ := Got.next (p := bits B 64) g; rw [k]; clear g k
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step with fps_spec w64 hB _ a8 i7 as ⟨cols, r9, g⟩
  rw [h7, h6, v10, v11, v12] at g; obtain ⟨y9, s9, a9, c9, k⟩ := g.next; rw [k]; clear g k
  step as ⟨i8, h8⟩
  step with bytes_spec w64 hB _ a9 i8 as ⟨salts, r10, g⟩
  rw [h8, v11, v13] at g; obtain ⟨y10, s10, a10, c10, k⟩ := g.next; rw [k]; clear g k
  step with bits_spec w64 hB _ a10 16#u32 (by simp) as ⟨i9, r11, g⟩
  obtain ⟨y11, s11, a11, c11, k⟩ := Got.next (p := bits B 16) g; rw [k]; clear g k
  step as ⟨n, hn⟩
  step as ⟨i10, h10⟩
  have v15 : i10.val = 13 := by rw [h10, ← v14]; simp
  step as ⟨i11, h11⟩
  have vn : n.val = i9.val := by
    rw [hn, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa [w64] using i9.hBounds)
  rw [v11, v15] at h11
  cases s11 with
  | none =>
    split
    · simp
    · step with digests_spec w64 hB _ a11 n su.p.hash_bytes (by omega) as ⟨nodes, r12, g⟩
      step with end_spec' w64 hB _ g.1 as ⟨z, r13, hz⟩
      rw [if_neg (by simp [hz])]
      simp
  | some a =>
    obtain ⟨t10, rfl⟩ := c11 rfl
    obtain ⟨t9, f10⟩ := c10 t10; obtain ⟨t8, f9⟩ := c9 t9; obtain ⟨t7, f8⟩ := c8 t8; obtain ⟨t6, f7⟩ := c7 t7
    obtain ⟨t5, f6⟩ := c6 t6; obtain ⟨t4, f5⟩ := c5 t5; obtain ⟨t3, f4⟩ := c4 t4; obtain ⟨t2, f3⟩ := c3 t3
    obtain ⟨t1, f2⟩ := c2 t2; obtain ⟨-, f1⟩ := c1 t1
    split
    · rename_i c
      rw [if_pos (show L.queries * 13 < i9.val by scalar_tac)]
      exact (spec_ok _).2 rfl
    · rename_i c
      rw [if_neg (show ¬ L.queries * 13 < i9.val by scalar_tac)]
      step with digests_spec w64 hB _ a11 n su.p.hash_bytes (by omega) as ⟨nodes, r12, g⟩
      rw [vn, v1] at g
      step with end_spec' w64 hB _ g.1 as ⟨z, r13, hz⟩
      rw [Option.bind_some] at g hz
      rw [Option.bind_some, reads_bind]
      cases e12 : many i9.val (many L.hash (octet B)) a with
      | none =>
        rw [if_neg (by simp [hz, e12])]
        exact (spec_ok _).2 rfl
      | some q =>
        rw [e12] at g hz
        have hz : z = true ↔ (q.2 + 7) / 8 = B.length ∧ number B / 2 ^ q.2 = 0 := by simpa using hz
        simp only [Option.bind_some, StateT.pure, pure]
        split
        · rename_i y
          rw [if_pos (hz.1 y)]
          exact (spec_ok _).2 ⟨_, rfl, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, g.2 q rfl⟩
        · rename_i y
          rw [if_neg (fun x => y (hz.2 x))]
          exact (spec_ok _).2 rfl
theorem reads_some {α β : Type} {p : Reads α} {f : α → Reads β} {a r} (h : (p >>= f : Reads β) a = some r) :
    ∃ q, p a = some q ∧ f q.1 q.2 = some r := Option.bind_eq_some_iff.1 h
theorem rows_sized {α : Type} {p : Reads α} {m n a q} (h : many m (many n p) a = some q) :
    q.1.length = m ∧ ∀ r ∈ q.1, r.length = n :=
  ⟨draws_length h, draws_all (Q := fun r => r.length = n) (fun _ _ e => draws_length e) h⟩
theorem decode_shaped {L : Level} {B : Bytes} {M : Message} (h : decode L B = some M) : Shaped L M := by
  obtain ⟨⟨m, a⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  swap; · cases h
  cases h
  unfold parse at e
  obtain ⟨_, e1, e⟩ := reads_some e; obtain ⟨_, e2, e⟩ := reads_some e; obtain ⟨_, e3, e⟩ := reads_some e
  obtain ⟨_, e4, e⟩ := reads_some e; obtain ⟨_, e5, e⟩ := reads_some e; obtain ⟨_, e6, e⟩ := reads_some e
  obtain ⟨_, e7, e⟩ := reads_some e; obtain ⟨_, e8, e⟩ := reads_some e; obtain ⟨_, e9, e⟩ := reads_some e
  obtain ⟨_, e10, e⟩ := reads_some e; obtain ⟨n, e11, e⟩ := reads_some e
  by_cases c : L.queries * 13 < n.1
  · rw [if_pos c] at e; cases e
  rw [if_neg c] at e
  obtain ⟨_, e12, e⟩ := reads_some e
  cases e
  have := rows_sized e12
  exact ⟨draws_length e1, draws_length e2, draws_length e3, rows_sized e4, rows_sized e5, draws_length e6, draws_length e7,
    draws_length e9, draws_length e10, by dsimp only; omega, this.2⟩

end Refine.Glaze.Argument
