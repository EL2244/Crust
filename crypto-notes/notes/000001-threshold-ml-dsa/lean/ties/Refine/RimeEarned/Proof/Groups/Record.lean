import Refine.RimeEarned.Proof.Groups.Describe
import Refine.RimeEarned.Proof.Groups.Copies
import Refine.RimeEarned.Proof.Groups.Tools
import Refine.RimeEarned.Proof.Group
import Refine.RimeEarned.Proof.Pack
import Refine.Mldsa.Proof.Encode
import Refine.Mldsa.Proof.Round
/-! # The calls of record.rs -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
structure IsRecord (x : groups.record.Record) (y : Record) : Prop where
  (cls : IsClass x.class y.d.ρ) (text : bytes x.bytes.val = y.bytes) (run : x.run = !y.d.dealt)
  (len : y.bytes.length = recordLen y.d.ρ) (did : part y.bytes 70 64 = y.d.did)
variable {x : groups.record.Record} {y : Record} {dx : groups.describe.Description} {d : Description}
theorem sid_val : groups.record.SID ⦃ r => r.val = 134 ⦄ := by
  have := usize_big
  unfold groups.record.SID; step*
theorem salt_val : groups.record.SALT ⦃ r => r.val = 198 ⦄ := by
  have := usize_big
  unfold groups.record.SALT; refine spec_bind sid_val fun _ _ => ?_; step; omega
theorem rho_val : groups.record.RHO ⦃ r => r.val = 262 ⦄ := by
  have := usize_big
  unfold groups.record.RHO; refine spec_bind salt_val fun _ _ => ?_; step; omega
theorem image_val : groups.record.IMAGE ⦃ r => r.val = 294 ⦄ := by
  have := usize_big
  unfold groups.record.IMAGE; refine spec_bind rho_val fun _ _ => ?_; step; omega
theorem record_len {c} (h : IsClass c ρ) : groups.record.Record.len c ⦃ r => r.val = recordLen ρ ∧ recordLen ρ = 6182 ⦄ := by
  have := usize_big; have := h.three.nums
  unfold groups.record.Record.len recordLen
  refine spec_bind (k2_spec h.row) fun k hk => ?_
  step as ⟨i, hi⟩
  refine spec_bind image_val fun n hn => ?_
  step as ⟨j, hj⟩
  omega
theorem values_spec (x : groups.record.Record) {b} (h : bytes x.bytes.val = b) (hl : b.length = 6182) (r : Usize) (hr : r.val < 8) :
    groups.record.Record.values x r
      ⦃ w => Under (2 ^ 23) w ∧ ∀ c < 256, ((w.val[c]!).val : ℤ) = unpacked 23 (b.drop 294) (256 * r.val + c) ⦄ := by
  have := usize_big
  unfold groups.record.Record.values
  step as ⟨i, hi⟩
  refine spec_bind image_val fun n hn => ?_
  step as ⟨j, hj⟩
  exact unpack_at (deref_bytes h) j 23#u32 (by decide) (by simp; omega) (by simp; omega)
omit [rime_earned.Ext] in
theorem repeat_false (N : Usize) (u : ℕ) : (Array.repeat N false).val[u]! = false := by
  simp only [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
theorem sound_row_spec (w : Poly) (hw : Under (2 ^ 23) w) {X : ℕ → ℤ} (hx : ∀ c < 256, ((w.val[c]!).val : ℤ) = X c) :
    groups.record.sound_row w ⦃ r => r = true ↔ (∀ c < 256, 0 ≤ 2 ^ 13 * (X c / 2 ^ 13) + (4096 - X c % 2 ^ 13) ∧
      2 ^ 13 * (X c / 2 ^ 13) + (4096 - X c % 2 ^ 13) < q) ∧ 128 ≤ #((range 256).image fun c => X c / 2 ^ 13) ⦄ := by
  have := usize_big
  unfold groups.record.sound_row groups.record.sound_row_loop
  refine spec_bind (Pₘ := fun z : Usize × Bool => z.1.val = #((range 256).image fun c => X c / 2 ^ 13) ∧ (z.2 = true ↔
    ∀ c < 256, 0 ≤ 2 ^ 13 * (X c / 2 ^ 13) + (4096 - X c % 2 ^ 13) ∧ 2 ^ 13 * (X c / 2 ^ 13) + (4096 - X c % 2 ^ 13) < q)) ?_ ?_
  · refine index_loop _ (fun k (s : Array Bool 1024#usize × Usize × Bool) =>
      (∀ u : ℕ, u < 1024 → (s.1.val[u]! = true ↔ (u : ℤ) ∈ (range k).image fun c => X c / 2 ^ 13)) ∧
      s.2.1.val = #((range k).image fun c => X c / 2 ^ 13) ∧ (s.2.2 = true ↔
        ∀ c < k, 0 ≤ 2 ^ 13 * (X c / 2 ^ 13) + (4096 - X c % 2 ^ 13) ∧ 2 ^ 13 * (X c / 2 ^ 13) + (4096 - X c % 2 ^ 13) < q)) _ _ _ _
      (by simp) ⟨fun u hu => by rw [repeat_false]; simp, by simp, by simp⟩ ?_ ?_
    · rintro c it it' ⟨seen, n, f⟩ hc e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have hc : c.val < 256 := hc
      have cn : n.val ≤ 256 := h2 ▸ card_image_le.trans (by simp; omega)
      simp only [groups.record.sound_row_loop.body, e, lift, bind_tc_ok]
      refine spec_bind (array_index w c hc) fun i hi => ?_
      have b := hw _ hc
      have ex := hx _ hc
      rw [← hi] at b ex
      step as ⟨i1, g1⟩
      rw [Nat.shiftRight_eq_div_pow] at g1
      have eh : (UScalar.cast .Usize i1).val = i.val / 2 ^ 13 := by rw [← g1]; simp
      have e2 : (UScalar.hcast .I64 (UScalar.cast .Usize i1)).val = (i.val / 2 ^ 13 : ℕ) := by
        rw [UScalar.hcast_val_eq, eh]; exact Signed.b64 (by rw [abs_of_nonneg (by positivity)]; omega)
      step as ⟨i3, g3⟩
      have g3 : i3.val = 2 ^ 13 * (i.val / 2 ^ 13 : ℕ) := by
        rw [g3, e2, Int.shiftLeft_eq, mul_comm, show I64.size = 2 ^ 64 by simp [I64.size, I64.numBits]]
        exact Signed.b64 (by rw [abs_lt]; omega)
      step as ⟨i4, g4⟩
      refine spec_bind (array_index w c hc) fun i5 g5 => ?_
      have e6 : (i5 &&& 8191#u32).val = i.val % 2 ^ 13 := by rw [g5, ← hi]; exact Scalar.and_low (by rfl)
      step as ⟨i7, g7⟩
      step as ⟨t, gt⟩
      have et : t.val = 2 ^ 13 * (X c.val / 2 ^ 13) + (4096 - X c.val % 2 ^ 13) := by rw [← ex]; omega
      refine spec_bind (Pₘ := fun z : Bool => z = true ↔ 0 ≤ t.val ∧ t.val < q) ?_ fun z hz => ?_
      · split_ifs with s
        · have s : 0 ≤ t.val := s
          step as ⟨u, hu⟩
          have : mldsa.ring.Q.val = q := by unfold mldsa.ring.Q; rfl
          simp [IScalar.lt_equiv, hu, this, s]
        · have s : ¬ 0 ≤ t.val := s
          exact (spec_ok _).2 (by simp [s])
      have lt : (UScalar.cast .Usize i1).val < 1024 := by omega
      refine spec_bind (array_index seen _ lt) fun b1 g8 => ?_
      have g8 := g8 ▸ h1 _ lt
      rw [eh, show ((i.val / 2 ^ 13 : ℕ) : ℤ) = X c.val / 2 ^ 13 by rw [← ex]; omega] at g8
      have bs := bool_size (decide (¬ b1 = true))
      have : (decide (¬ b1 = true)).toNat ≤ 1 := Bool.toNat_le _
      step as ⟨n', gn⟩
      step as ⟨a, ga⟩
      refine ⟨_, rfl, fun u hu => ?_, ?_, ?_⟩
      · dsimp only
        rw [ga, Mldsa.set_get _ _ _ _ lt, range_add_one, image_insert, mem_insert, ← h1 u hu, eh, ← ex]
        split_ifs with s
        · simp [s]
        · simp; omega
      · dsimp only
        rw [gn, bs, range_add_one, image_insert, card_insert_eq_ite, h2]
        split_ifs with s
        · simp [g8.2 s]
        · simp [mt g8.1 s]
      · dsimp only
        rw [Bool.and_eq_true, h3, hz, et, Nat.forall_lt_succ_right]
    · rintro it it' ⟨seen, n, f⟩ e ⟨-, h2, h3⟩
      simp only [groups.record.sound_row_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩
  · rintro ⟨n, f⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    cases f
    · exact (spec_ok _).2 (by rw [← h2]; simp)
    · exact (spec_ok _).2 (by rw [← h1, ← h2]; simp [UScalar.le_equiv])
theorem sound_record (x : groups.record.Record) (hc : IsClass x.class d.ρ) {b} (h : bytes x.bytes.val = b) (hl : b.length = 6182) :
    groups.record.Record.sound x ⦃ r => r = true ↔ let y : Record := ⟨d, b⟩; ∀ r < d.ρ.k,
      (∀ c < 256, 0 ≤ 2 ^ 13 * y.t₁ (256 * r + c) + y.t₀ (256 * r + c) ∧ 2 ^ 13 * y.t₁ (256 * r + c) + y.t₀ (256 * r + c) < q) ∧
        128 ≤ #((range 256).image fun c => y.t₁ (256 * r + c)) ⦄ := by
  have := hc.three.nums
  unfold groups.record.Record.sound groups.record.Record.sound_loop
  refine spec_bind (k2_spec hc.row) fun k hk => ?_
  refine spec_mono (all_loop _ (fun r => let y : Record := ⟨d, b⟩
    (∀ c < 256, 0 ≤ 2 ^ 13 * y.t₁ (256 * r + c) + y.t₀ (256 * r + c) ∧ 2 ^ 13 * y.t₁ (256 * r + c) + y.t₀ (256 * r + c) < q) ∧
      128 ≤ #((range 256).image fun c => y.t₁ (256 * r + c))) _ _ _ (by simp) ?_ ?_) fun r hr => by rw [hr, hk]; simp
  · intro r it it' f _ hr e
    simp only [groups.record.Record.sound_loop.body, e, bind_tc_ok]
    exact spec_bind (values_spec _ h hl r (by omega)) fun w hw => spec_bind (sound_row_spec w hw.1 hw.2) fun z hz =>
      (spec_ok _).2 ⟨_, rfl, by rw [Bool.and_eq_true, hz]; rfl⟩
  · intro it it' f e
    simp only [groups.record.Record.sound_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
omit [rime_earned.Ext] in
theorem head_length (d : Description) : d.head.length = 134 := by simp [Description.head, zeros, cd, Description.did, didOf]
theorem head_spec (h : IsDesc dx d) : groups.record.head dx ⦃ v => bytes v.val = d.head ⦄ := by
  unfold groups.record.head
  simp only [lift, bind_tc_ok]
  have e0 : bytes (alloc.slice.Slice.into_vec (Array.make 6#usize [1#u8, dx.class.row.number, 0#u8, 0#u8, 0#u8, 0#u8]).to_slice).val =
      le 1 1 ++ le 1 d.ρ.number ++ zeros 4 := by
    rw [← h.cls.row.number, le_one]; simp [alloc.slice.Slice.into_vec]; rfl
  refine spec_bind (class_digest h.cls) fun a ha => spec_bind (extend_bytes e0 (arr_bytes ha) (by simp [zeros, cd])) fun v hv => ?_
  exact extend_bytes hv (arr_bytes h.did) (by simp [zeros, cd, Description.did, didOf])
theorem record_read (h : IsDesc dx d) (b : Slice U8) :
    groups.record.Record.read dx b ⦃ (Gives (fun r y => IsRecord r y ∧ y.d = d) · (d.read (bytes b.val))) ⦄ := by
  unfold groups.record.Record.read Description.read
  refine spec_bind (record_len h.cls) fun n ⟨hn, hn'⟩ => gate (by rw [ne_len, hn]) rfl fun hl => spec_bind sid_val fun s hs => ?_
  refine spec_bind (slice_to rfl s (by omega)) fun u hu => spec_bind (head_spec h) fun v hv =>
    spec_bind (same_bytes hu (deref_bytes hv)) fun f hf => gate' (by rw [hf, hs]) rfl fun hh => ?_
  rw [class_clone, bind_tc_ok]
  refine spec_bind (vec_bytes rfl) fun w hw => spec_bind (sound_record (d := d) _ h.cls hw (by omega)) fun z hz =>
    gate' hz rfl fun _ => (spec_ok _).2 ⟨⟨h.cls, hw, by simp [h.dealt], hl, ?_⟩, rfl⟩
  have : part (bytes b.val) 70 64 = ((bytes b.val).take 134).drop 70 := by rw [part, List.drop_take]
  rw [this, hh, Description.head, List.drop_left' (by simp [zeros, cd])]
theorem lifted_row (t : Poly) (ht : Red t) : groups.record.lifted t ⦃ w => Under (2 ^ 23) w ∧ ∀ c < 256, ((w.val[c]!).val : ℤ) =
    2 ^ 13 * (power2Round ((t.val[c]!).val : ℤ)).1 + 4096 - (power2Round ((t.val[c]!).val : ℤ)).2 ⦄ := by
  unfold groups.record.lifted groups.record.lifted_loop
  refine spec_bind (Mldsa.power2rounds_spec t ht) fun ⟨a, b⟩ ⟨h1, h2, _, h4⟩ => ?_
  refine spec_mono (fill_loop _ (fun c (u : U32) => u.val < 2 ^ 23 ∧ (u.val : ℤ) =
    2 ^ 13 * (power2Round ((t.val[c]!).val : ℤ)).1 + 4096 - (power2Round ((t.val[c]!).val : ℤ)).2) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr => ⟨fun c hc => (hr.1 c (by simp) hc).1, fun c hc => (hr.1 c (by simp) hc).2⟩
  · intro c it it' o _ hc e _ _
    have hc : c.val < 256 := hc
    have ea : ((a.val[c.val]!).val : ℤ) = (power2Round ((t.val[c.val]!).val : ℤ)).1 := by
      rw [← Mldsa.ri_getElem _ _ hc, h2, Vector.getElem_map, Mldsa.rq_getElem _ _ hc, Int.cast_natCast]; rfl
    have eb : (b.val[c.val]!).val = (power2Round ((t.val[c.val]!).val : ℤ)).2 := by
      rw [← Mldsa.si_getElem _ _ hc, h4, Vector.getElem_map, Mldsa.rq_getElem _ _ hc, Int.cast_natCast]; rfl
    have lo : -4096 < (b.val[c.val]!).val ∧ (b.val[c.val]!).val ≤ 4096 := by
      rw [eb]; simp only [power2Round, modpm, Fips204.d]; split_ifs <;> omega
    have hi := h1 _ hc
    simp only [groups.record.lifted_loop.body, e, lift, bind_tc_ok]
    refine spec_bind (array_index a c hc) fun i e0 => ?_
    rw [← e0] at ea hi
    step as ⟨i1, e1⟩
    have e1 : i1.val = 2 ^ 13 * i.val := by
      rw [e1, Nat.shiftLeft_eq, mul_comm]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
    refine spec_bind (array_index b c hc) fun i2 e2 => ?_
    rw [← e2] at eb lo
    step as ⟨i3, e3⟩
    have e4 : ((IScalar.hcast .U32 i3).val : ℤ) = 4096 - i2.val := by rw [IScalar.hcast_val_eq, e3]; simp; omega
    step as ⟨i5, e5⟩
    · simp only [U32.max, U32.numBits, UScalarTy.numBits]; omega
    step as ⟨o', ho⟩
    exact ⟨i5, by omega, by rw [← ea, ← eb]; omega, by rw [ho]⟩
  · intro it it' o e
    simp only [groups.record.lifted_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem record_new (h : IsDesc dx d) (sid salt rho) (t : Slice Poly) {T} (ht : Words 8 t.val T) (hq : ∀ p < 2048, T p < q) :
    groups.record.Record.new dx sid salt rho t
      ⦃ (Gives (fun r y => IsRecord r y ∧ y.d = d) · (d.record (bytes sid.val) (bytes salt.val) (bytes rho.val) T)) ⦄ := by
  have := usize_big; have nums := h.cls.three.nums; have := head_length d; have lt := ht.1
  unfold groups.record.Record.new Description.record groups.record.Record.new_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (head_spec h) fun v0 h0 => spec_bind (extend_bytes h0 (arr_bytes rfl) (by simp; omega)) fun v1 h1 =>
    spec_bind (extend_bytes h1 (arr_bytes rfl) (by simp; omega)) fun v2 h2 => spec_bind (extend_bytes h2 (arr_bytes rfl) (by simp; omega))
      fun v3 h3 => spec_bind (record_len h.cls) fun n ⟨hn, hn'⟩ => ?_
  have l3 : v3.val.length = 294 := by rw [length_of h3]; simp; omega
  step as ⟨v4, h4⟩
  have l4 : v4.val.length = 6182 := by rw [h4]; simp; omega
  generalize hX : (fun p => 2 ^ 13 * (power2Round (T p)).1 + 4096 - (power2Round (T p)).2) = X
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => Mldsa.Written r.val v4.val 294 (packed 23 8 X)) ?_ fun v5 h5 => ?_
  · refine index_loop _ (fun k (r : alloc.vec.Vec U8) => Mldsa.Written r.val v4.val 294 (packed 23 k X)) _ _ _ _ (by simp)
      (Mldsa.Written.nil _ (by omega)) ?_ ?_
    · intro r it it' s hr e hs
      have hr : r.val < 8 := by simpa [lt] using hr
      simp only [groups.record.Record.new_loop.body, e, lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
      refine spec_bind (slice_index t r (by omega)) fun a ha => spec_bind (lifted_row a fun c hc => ?_) fun w hw => ?_
      · have := hq (256 * r.val + c) (by omega)
        rw [← ht.at hr hc, ← ha] at this; exact_mod_cast this
      step as ⟨i, hi⟩
      refine spec_bind image_val fun m hm => ?_
      step as ⟨j, hj⟩
      refine spec_bind (pack_next (X := X) 23#u32 (by decide) hs w hw.1 (fun c hc => ?_) j (by simp; omega) (by simp; omega))
        fun s1 g1 => (spec_ok _).2 ⟨_, rfl, g1⟩
      rw [hw.2 c hc, ha, ht.at hr hc, ← hX]
    · intro it it' s e hs
      simp only [groups.record.Record.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lt] using hs⟩
  · refine spec_mono (record_read h _) fun r hr => ?_
    rwa [deref_val, h5.1, packed_length _ _ _ (by norm_num), List.drop_of_length_le (by simp; omega), List.append_nil, ← bytes_take, h4,
      show (v3.val.resize n.val 0#u8).take 294 = v3.val by
        rw [List.resize, if_pos (by omega), List.take_append_of_le_length (by simp; omega), List.take_take, List.take_of_length_le (by omega)], h3, ← nums.2.2.1] at hr
theorem record_name (h : IsRecord x y) : groups.record.Record.name x ⦃ r => bytes r.val = y.name ⦄ := by
  have := h.cls.three.nums; have := h.len; have := length_of h.text
  have l : (alloc.vec.Vec.deref x.bytes).length ≤ 2 ^ 32 := by simp [recordLen] at *; omega
  unfold groups.record.Record.name Record.name
  rw [h.run, ← h.text]
  cases y.d.dealt <;> simp only [lift, bind_tc_ok, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false]
  · exact spec_bind (hx_spec _ "run-id" (by rw [Array.val_to_slice]; decide) (by simp)) fun z hz => spec_bind (hz.part _ l) fun u hu =>
      spec_mono hu.public fun r hr => by simpa using hr
  · exact spec_bind (hx_spec _ "id" (by rw [Array.val_to_slice]; decide) (by simp)) fun z hz => spec_bind (hz.part _ l) fun u hu =>
      spec_mono hu.public fun r hr => by simpa using hr
theorem record_source (h : IsRecord x y) : groups.record.Record.source x ⦃ r => IsSource r y.d.ρ y.sid y.salt ⦄ := by
  have := h.len; have := length_of h.text
  unfold groups.record.Record.source
  refine spec_bind sid_val fun i hi => spec_bind (digest_at_spec _ i (by simp [recordLen] at *; omega)) fun a ha =>
    spec_bind salt_val fun j hj => spec_bind (digest_at_spec _ j (by simp [recordLen] at *; omega)) fun a1 h1 => ?_
  refine spec_mono (source_new h.cls a a1) fun r hr => ?_
  rwa [ha, h1, bytes_part, bytes_part, deref_val, h.text, hi, hj] at hr
theorem split_spec (x : groups.record.Record) {b} (h : bytes x.bytes.val = b) (hl : b.length = 6182) (r : Usize) (hr : r.val < 8) :
    groups.record.Record.split x r ⦃ a z => ∀ c < 256, ((a.val[c]!).val : ℤ) = unpacked 23 (b.drop 294) (256 * r.val + c) / 2 ^ 13 ∧
      (z.val[c]!).val = 4096 - unpacked 23 (b.drop 294) (256 * r.val + c) % 2 ^ 13 ⦄ := by
  unfold groups.record.Record.split groups.record.Record.split_loop
  refine spec_bind (values_spec x h hl r hr) fun w ⟨_, hw⟩ => ?_
  refine index_loop _ (fun k (s : Poly × SignedPoly) => ∀ c < 256, if c < k then
    ((s.1.val[c]!).val : ℤ) = (w.val[c]!).val / 2 ^ 13 ∧ (s.2.val[c]!).val = 4096 - (w.val[c]!).val % 2 ^ 13 else s.1.val[c]! = w.val[c]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' ⟨a, z⟩ hc e hs
    have hc : c.val < 256 := hc
    have ec := hs _ hc
    rw [if_neg (lt_irrefl _)] at ec
    simp only [groups.record.Record.split_loop.body, e, lift, bind_tc_ok]
    refine spec_bind (array_index a c hc) fun i hi => ?_
    have e1 : (i &&& 8191#u32).val = i.val % 2 ^ 13 := Scalar.and_low (by rfl)
    have e2 : (UScalar.hcast .I32 (i &&& 8191#u32)).val = (i.val % 2 ^ 13 : ℕ) := by
      rw [UScalar.hcast_val_eq, e1]; exact Signed.b32 (by rw [abs_of_nonneg (by positivity)]; omega)
    step as ⟨i3, e3⟩
    step as ⟨z', ez⟩
    refine spec_bind (array_index a c hc) fun i4 e4 => ?_
    step as ⟨i5, e5⟩
    step as ⟨a', ea⟩
    refine ⟨_, rfl, fun u hu => ?_⟩
    have := hs u hu
    dsimp only at this ec ⊢
    rw [ea, ez, Mldsa.set_get _ _ _ _ hc, Mldsa.set_get _ _ _ _ hc]
    by_cases s : u = c.val
    · rw [if_pos (by omega), if_pos s, if_pos s, s, ← ec, e5, e3, e2, e4, hi, Nat.shiftRight_eq_div_pow]; omega
    · rw [if_neg s, if_neg s]
      split_ifs at this ⊢ <;> first | exact this | omega
  · rintro it it' ⟨a, z⟩ e hs
    simp only [groups.record.Record.split_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun c hc => ?_⟩
    have := hs c hc
    rwa [if_pos (by simpa using hc), hw c hc] at this
omit [rime_earned.Ext] in
theorem get_push {T : Type} [Inhabited T] (v : List T) (w : T) (l : ℕ) (hl : l ≤ v.length) : (v ++ [w])[l]! = if l = v.length then w else v[l]! := by
  split_ifs with e
  · simp [e]
  · rw [getElem!_pos (v ++ [w]) _ (by simp; omega), List.getElem_append_left (by omega), getElem!_pos v l (by omega)]
theorem record_group (h : IsRecord x y) (gid) : groups.record.Record.group x gid
    ⦃ (Gives (fun r g => IsGroup r g ∧ g.ρ = y.d.ρ) · (y.group (bytes gid.val))) ⦄ := by
  have := usize_big; have nums := h.cls.three.nums; have := length_of h.text
  have hl : y.bytes.length = 6182 := by rw [h.len, recordLen, nums.2.2.1]
  have row := h.cls.row
  unfold groups.record.Record.group groups.record.Record.group_loop
  refine spec_bind (k2_spec row) fun k hk => ?_
  refine spec_bind (Pₘ := fun s : alloc.vec.Vec Poly × alloc.vec.Vec SignedPoly => s.1.val.length = 8 ∧ s.2.val.length = 8 ∧
    ∀ l < 8, ∀ c < 256, (((s.1.val[l]!).val[c]!).val : ℤ) = y.t₁ (256 * l + c) ∧ ((s.2.val[l]!).val[c]!).val = y.t₀ (256 * l + c)) ?_
    fun ⟨high, low⟩ ⟨l1, l2, hv⟩ => ?_
  · refine index_loop _ (fun n (s : alloc.vec.Vec Poly × alloc.vec.Vec SignedPoly) => s.1.val.length = n ∧ s.2.val.length = n ∧
      ∀ l < n, ∀ c < 256, (((s.1.val[l]!).val[c]!).val : ℤ) = y.t₁ (256 * l + c) ∧ ((s.2.val[l]!).val[c]!).val = y.t₀ (256 * l + c))
      _ _ _ _ (by simp) ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
    · rintro r it it' ⟨a, z⟩ hr e ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      simp only [groups.record.Record.group_loop.body, e, bind_tc_ok]
      refine spec_bind (split_spec _ h.text hl r (by omega)) fun ⟨u, w⟩ hu => ?_
      step as ⟨a', ea⟩
      step as ⟨z', ez⟩
      refine ⟨_, rfl, by simp [ea, g1], by simp [ez, g2], fun l hl c hc => ?_⟩
      dsimp only
      rw [ea, ez, get_push _ _ _ (by omega), get_push _ _ _ (by omega), g1, g2]
      split_ifs with s
      · rw [s]; exact hu c hc
      · exact g3 l (by omega) c hc
    · rintro it it' ⟨a, z⟩ e hs
      simp only [groups.record.Record.group_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [show k.val = 8 by omega] at hs⟩
  dsimp only at l1 l2 hv
  simp only [lift, Array.to_slice_mut, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind rho_val fun i1 e1 => spec_bind image_val fun i2 e2 =>
    spec_bind (vec_part h.text i1 i2 (n := 32) (by omega) (by omega)) fun s1 g1 => ?_
  have lr : y.rho.length = 32 := part_length _ (by omega)
  rw [e1] at g1
  refine spec_bind (copy_into _ g1 lr) fun s2 g2 => spec_bind (Mldsa.pk_len_spec _) fun n hn => ?_
  step as ⟨pk, hpk, lpk⟩
  have pk8 : (Mldsa.par x.class.row.set).k = 8 := by rw [row.set]; exact nums.2.2.1
  refine spec_bind (Mldsa.pk_encode_spec _ _ _ _ ⟨by simp [pk8, l1], fun l hl c hc => ?_⟩ (by rw [← hn]; exact lpk.ge)) fun s5 g5 => ?_
  · have := (hv l (by omega) c hc).1
    have := unpacked_range 23 (y.bytes.drop 294) (256 * l + c)
    rw [deref_val]; rw [Record.t₁] at *; omega
  have ev : pkEncode (Mldsa.par x.class.row.set) y.rho (vi (alloc.vec.Vec.deref high).val _) = pkEncode y.d.ρ.P y.rho (polys y.d.ρ.k y.t₁) := by
    have : vi (alloc.vec.Vec.deref high).val y.d.ρ.k = polys y.d.ρ.k y.t₁ := Vector.ext fun l hl => by
      simp only [vi, polys, Vector.getElem_ofFn, deref_val]
      exact Mldsa.ri_ext fun c hc => by rw [Vector.getElem_ofFn]; exact (hv l (by omega) c hc).1
    rw [← this, row.set]
  have lp : (pkEncode y.d.ρ.P y.rho (polys y.d.ρ.k y.t₁)).length = y.d.ρ.P.pkLen := by
    rw [pkEncode, List.length_append, lr, length_flatMap_const _ _ 320 fun w => by rw [simpleBitPack_length]; rfl, Vector.length_toList,
      row.sizes.groups h.cls.kind]; rfl
  rw [g2, show part y.bytes 262 32 = y.rho from rfl, ev] at g5
  have e5 := g5.whole (by rw [lp, ← row.set, ← hn]; exact lpk.symm)
  refine spec_bind sid_val fun i4 e4 => ?_
  step as ⟨i5, e6⟩
  refine spec_bind (digest_at_spec _ i5 (by simp; omega)) fun a ha => ?_
  have ea : bytes a.val = y.d.did := by rw [ha, bytes_part, deref_val, h.text, ← h.did, e6, e4]
  refine spec_mono (group_new_spec row a gid _ (by rw [Slice.length, deref_val, vec_mk_val, length_of e5, lp]) low (t₀ := y.t₀)
    ⟨Holds.of_at (by omega) fun l hl c hc => (hv l (by omega) c hc).2, fun p _ => ?_⟩ _ (T := []) (by simp [h.cls.kind]) .nil) fun r hr => ?_
  · rw [Record.t₀, abs_le]; omega
  rw [deref_val, vec_mk_val, e5, ea, show (pkEncode _ y.rho _).take 32 = y.rho by rw [Fips204.pkEncode_form]; exact List.take_left' lr] at hr
  refine gives_mono hr fun a g e c => ⟨c, ?_⟩
  revert e
  unfold Record.group
  dsimp only
  cases must Why.nobody (expandA y.d.ρ.P real Mldsa.used y.rho) <;> intro e <;> cases e
  rfl
end Refine.RimeEarned.Groups
