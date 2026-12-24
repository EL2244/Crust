import Proof.Frodo.Contracts
import Proof.X86.Routines.FrodoAesStart
import Proof.X86.Routines.FrodoRowsAs5Lanes

/-!
# The run of the variants of `rows_as` for AVX-512

The outer loop takes four rows, the loop inside it four rows of `s` (a half), and the innermost loop
16 or 32 columns.
-/

namespace FrodoAsm.X86

open Frodo trace_event

/-- The arguments of a call. -/
structure as5_call where
  /-- The product. -/
  out : BitVec 64
  /-- The eight rows of the secret. -/
  s : BitVec 64
  /-- The rows of the matrix. -/
  rows : BitVec 64
  /-- The dimension. -/
  n : Nat
  /-- The bytes from a row to the next. -/
  stride : Nat
  /-- The count of the rows. -/
  count : Nat

namespace as5_call

variable (c : as5_call)

/-- The regions that a call reads. -/
abbrev rr : List (BitVec 64 × Nat) := [(c.s, 16 * c.n), (c.rows, c.count * c.stride)]

/-- The registers with the rows at offset `a`, `s` at `b`, the product at `o` and `t` halves
left. -/
def at_ (a b o t : Nat) (g : BitVec 4 → BitVec 64) : Prop :=
  g 1#4 = BitVec.ofNat 64 (2 * c.n) ∧ g 8#4 = BitVec.ofNat 64 c.stride ∧
    g 2#4 = c.rows + BitVec.ofNat 64 a ∧ g 6#4 = c.s + BitVec.ofNat 64 b ∧
    g 7#4 = c.out + BitVec.ofNat 64 o ∧ g 9#4 = BitVec.ofNat 64 t

/-- The sum of the first `j` products of the words at two offsets. -/
def dot (m : Memory) (x y j : Nat) : BitVec 16 :=
  bsum j (as5_term m (c.rows + BitVec.ofNat 64 x) (c.s + BitVec.ofNat 64 y))

/-- The state of a half after `j` columns. -/
def cols (sz : vec_width) (a b o t : Nat) (m0 : Memory) (x : BitVec 512) (j : Nat)
    (g : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
  c.at_ (a + 2 * j) (b + 2 * j) o t g ∧
    g 0#4 = c.rows + BitVec.ofNat 64 (a + 2 * j + 2 * c.stride) ∧
    g 10#4 = c.s + BitVec.ofNat 64 (b + 2 * j + 2 * (2 * c.n)) ∧
    m = m0 ∧ z 30#5 = x ∧ as5_mask sz (z 31#5) ∧
    ∀ r, r < 4 → ∀ k, k < 4 → as5_total sz (z (BitVec.ofNat 5 (4 * r + k))) =
      c.dot m0 (a + r * c.stride) (b + k * (2 * c.n)) j

end as5_call

/-- The addresses of four rows as offsets. -/
theorem as5_four_offset (p : BitVec 64) (a d : Nat) {r : Nat} (hr : r < 4) :
    as5_four (p + BitVec.ofNat 64 a) (BitVec.ofNat 64 d) (p + BitVec.ofNat 64 (a + 2 * d)) r =
      p + BitVec.ofNat 64 (a + r * d) := by
  revert r
  simp only [as5_forall, as5_four, Arm.add_ofNat_add_ofNat, Nat.zero_mul, Nat.add_zero, Nat.one_mul,
    show a + 2 * d + d = a + 3 * d by omega, and_self]

variable {c : as5_call} {pc : site} {ws : List (BitVec 64 × Nat)} {a b o t : Nat} {m0 : Memory}
  {x : BitVec 512} {sz : vec_width} {F : BitVec 512 → Nat → Nat → BitVec 16}

/-- A list of products adds `k` columns. -/
theorem as5_pass_reaches {is : List instruction} {k j : Nat} (h : as5_pass is sz k)
    {v : wide_state} (ha : a + 3 * c.stride + 2 * c.n ≤ c.count * c.stride)
    (hb : b + 8 * c.n ≤ 16 * c.n) (hj : j + k ≤ c.n)
    (hv : c.cols sz a b o t m0 x j v.regs v.zmm v.mem) :
    reaches pc c.rr ws (.run is) v fun w => c.cols sz a b o t m0 x (j + k) w.regs w.zmm w.mem ∧
      w.regs 11#4 = v.regs 11#4 ∧ (k = 8 * wlanes sz → w.zf =
        some (decide (c.rows + BitVec.ofNat 64 (a + 2 * j + 2 * k) = v.regs 11#4))) := by
  obtain ⟨⟨g1, g8, g2, g6, g7, g9⟩, g0, g10, hm, z30, z31, hs⟩ := hv
  obtain ⟨ev, mem, up, kept, k30, k31, zf, sums⟩ := h v
  simp only [List.forall_mem_cons, g0, g1, g2, g6, g7, g8, g9, g10, Arm.add_ofNat_add_ofNat]
    at ev up kept zf
  obtain ⟨u0, u2, u6, u10, -⟩ := up
  obtain ⟨u1, u7, u8, u9, u11, -⟩ := kept
  refine reaches_run [] ev ?_ nofun fun _ => ⟨⟨⟨u1, u8, u2.trans ?_, u6.trans ?_, u7, u9⟩,
    u0.trans ?_, u10.trans ?_, mem.trans hm, k30.trans z30, k31 ▸ z31, fun r hr e he => ?_⟩,
    u11, zf⟩
  · simp only [inbounds_load_iff, trace_within_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | exact inside_offset (.head _) (by omega)
      | exact inside_offset (.tail _ (.head _)) (by omega)
  iterate 4 exact congrArg (_ + BitVec.ofNat 64 ·) (by omega)
  rw [sums r hr e he, hs r hr e he, g0, g1, g2, g6, g8, g10, as5_four_offset _ _ _ hr,
    as5_four_offset _ _ _ he, hm, as5_call.dot, as5_call.dot, bsum_add]
  refine congrArg _ (bsum_congr fun i _ => ?_)
  have e : ∀ y d, y + 2 * j + d + 2 * i = y + d + 2 * (j + i) := by omega
  simp only [as5_term, Arm.add_ofNat_add_ofNat, e]

/-- The state after the head of a half. -/
theorem as5_head_cols {is : List instruction} (h : as5_heads is sz) {v : wide_state}
    (hv : c.at_ a b o t v.regs) (hz : as5_mask sz (v.zmm 31#5)) :
    c.cols sz a b o t v.mem ((wide_run is v).zmm 30#5) 0 (wide_run is v).regs (wide_run is v).zmm
      (wide_run is v).mem := by
  obtain ⟨g1, g8, g2, g6, g7, g9⟩ := hv
  obtain ⟨⟨km, kg, kz⟩, h10, h0, hs⟩ := h v
  simp only [List.forall_mem_cons, g1, g8, g2, g6, g7, g9] at kg kz
  rw [g1, g6, add_ofNat_mul_ofNat, Arm.add_ofNat_add_ofNat] at h10
  rw [g2, g8, add_ofNat_mul_ofNat, Arm.add_ofNat_add_ofNat] at h0
  exact ⟨⟨kg.1, kg.2.1, kg.2.2.1, kg.2.2.2.1, kg.2.2.2.2.1, kg.2.2.2.2.2.1⟩, h0, h10, km, rfl,
    kz.1 ▸ hz, hs⟩

/-- The loop and the end of a half, with `q` steps of `k` columns left. -/
theorem as5_tail_reaches {step fin : List instruction} {k j q o3 o4 : Nat}
    (hstep : as5_pass step sz k) (hfin : as5_ends fin sz F) (hk : k = 8 * wlanes sz)
    (hq : 0 < q) (hj : j + k * q = c.n) (hn : c.n ≤ 1344)
    (ha : a + 3 * c.stride + 2 * c.n ≤ c.count * c.stride) (hb : b + 8 * c.n ≤ 16 * c.n)
    (ht : t < 4) {v : wide_state} (hv : c.cols sz a b o (t + 1) m0 x j v.regs v.zmm v.mem)
    (h11 : v.regs 11#4 = c.rows + BitVec.ofNat 64 (a + 2 * c.n)) :
    reaches pc c.rr ws (.seq (.loop o3 o4 <| .run step) <| .run fin) v fun w =>
      c.at_ a (b + 8 * c.n) o t w.regs ∧ w.mem = m0 ∧ w.zmm 30#5 = x ∧
      as5_mask sz (w.zmm 31#5) ∧ w.zf = some (decide (t % 2 = 0)) ∧
      ∀ r, r < 4 → ∀ e, e < 4 → F (w.zmm 0#5) r e =
        c.dot m0 (a + r * c.stride) (b + e * (2 * c.n)) c.n := by
  have hk' : k = 8 ∨ k = 16 ∨ k = 32 := by cases sz <;> simp only [hk, wlanes] <;> decide
  refine reaches_seq (reaches_loop (n := q) (fun u g z m => c.cols sz a b o (t + 1) m0 x
    (j + k * u) g z m ∧ g 11#4 = c.rows + BitVec.ofNat 64 (a + 2 * c.n)) hq ?_ ⟨hv, h11⟩)
    fun y _ hy => ?_
  · rintro u y hu ⟨hy, h11⟩
    refine reaches_imp (as5_pass_reaches hstep ha hb
      (by rcases hk' with rfl | rfl | rfl <;> omega) hy) fun w _ h =>
      ⟨⟨Nat.add_assoc j _ k ▸ h.1, h.2.1.trans h11⟩, ?_⟩
    rw [h.2.2 hk, h11]
    simp only [BitVec.add_right_inj, Option.some.injEq, decide_eq_decide]
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rcases hk' with rfl | rfl | rfl <;> omega
  rw [hj] at hy
  obtain ⟨⟨⟨g1, g8, g2, -, g7, g9⟩, -, g10, hm, z30, z31, hs⟩, -⟩ := hy
  obtain ⟨⟨km, kg, kz⟩, ev, e6, e2, e9, ezf, es⟩ := hfin y z31
  simp only [List.forall_mem_cons, g1, g8, g7, z30] at kg kz
  have t1 : ∀ t, t < 4 → BitVec.ofNat 64 (t + 1) - 1#64 = BitVec.ofNat 64 t ∧
      decide (BitVec.ofNat 64 t &&& 1#64 = 0#64) = decide (t % 2 = 0) := by decide
  rw [g9, (t1 t ht).1] at e9 ezf
  refine reaches_run [] ev (trace_within_nil _ _) nofun fun _ =>
    ⟨⟨kg.1, kg.2.1, ?_, ?_, kg.2.2.1, e9⟩, km.trans hm, kz.1, kz.2.1 ▸ z31,
      ezf.trans (congrArg _ (t1 t ht).2), fun r hr k hk => (es r hr k hk).trans (hs r hr k hk)⟩
  · rw [e2, g2, g1, ← Arm.add_ofNat_add_ofNat, BitVec.add_sub_cancel]
  · rw [e6, g10, g1, Arm.add_ofNat_add_ofNat]
    exact congrArg (_ + BitVec.ofNat 64 ·) (by omega)

/-- What a half does: four rows by four rows of `s`. -/
def as5_halves (half : prog) (sz : vec_width) (F : BitVec 512 → Nat → Nat → BitVec 16) : Prop :=
  ∀ (c : as5_call) (pc : site) (ws : List (BitVec 64 × Nat)) (a b o t : Nat) (v : wide_state),
    valid_n c.n → a + 3 * c.stride + 2 * c.n ≤ c.count * c.stride → b + 8 * c.n ≤ 16 * c.n →
    t < 4 → c.at_ a b o (t + 1) v.regs → as5_mask sz (v.zmm 31#5) →
    reaches pc c.rr ws half v fun w =>
      c.at_ a (b + 8 * c.n) o t w.regs ∧ w.mem = v.mem ∧
      (∀ r, r < 4 → ∀ k, k < 4 → F (w.zmm 30#5) r k = F (v.zmm 0#5) r k) ∧
      as5_mask sz (w.zmm 31#5) ∧ w.zf = some (decide (t % 2 = 0)) ∧
      ∀ r, r < 4 → ∀ k, k < 4 → F (w.zmm 0#5) r k =
        c.dot v.mem (a + r * c.stride) (b + k * (2 * c.n)) c.n

/-- The program of a half in 512 bits. -/
def as5_half (odd step : List instruction) (o1 o2 o3 o4 : Nat) : prog :=
  .seq (.run frodo_as5_head) <| .seq (.skip false o1 o2 <| .run odd) <|
    .seq (.run frodo_as5_mid) <| .seq (.loop o3 o4 <| .run step) <| .run frodo_as5_end

/-- A half in 512 bits. -/
theorem as5_half_reaches {odd step : List instruction} (hodd : as5_pass odd V512 16)
    (hstep : as5_pass step V512 32) {o1 o2 o3 o4 : Nat} :
    as5_halves (as5_half odd step o1 o2 o3 o4) V512 as5_folded := by
  intro c pc ws a b o t v hn ha hb ht hv hz
  obtain ⟨n1, n2, n3⟩ :
      decide (BitVec.ofNat 64 (2 * c.n) &&& 32#64 = 0#64) = decide (c.n % 32 = 0) ∧
      BitVec.ofNat 64 (2 * c.n) >>> 6 <<< 6 = BitVec.ofNat 64 (64 * (c.n / 32)) ∧
      (c.n % 32 = 0 ∨ c.n % 32 = 16) ∧ 32 ≤ c.n ∧ c.n ≤ 1344 := by
    rcases hn with e | e | e <;> rw [e] <;> decide
  let C := c.cols V512 a b o (t + 1) v.mem ((wide_run frodo_as5_head v).zmm 30#5)
  refine reaches_seq (M := fun y => C 0 y.regs y.zmm y.mem ∧ y.zf = some (decide (c.n % 32 = 0)))
    (reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
      ⟨as5_head_cols as5_head_run hv hz, ?_⟩) fun y _ hy => ?_
  · show some (decide (v.regs 1#4 &&& 32#64 = 0#64)) = _
    rw [hv.1, n1]
  refine reaches_seq (M := fun y => C (c.n % 32) y.regs y.zmm y.mem) ?_ fun y _ hy => ?_
  · rcases n3.1 with e | e <;> rw [e] at hy ⊢
    · exact reaches_over hy.2 hy.1
    · exact reaches_into hy.2 (reaches_imp (as5_pass_reaches hodd ha hb (by omega) hy.1)
        fun _ _ h => h.1)
  refine reaches_seq (M := fun y => C (c.n % 32) y.regs y.zmm y.mem ∧
      y.regs 11#4 = c.rows + BitVec.ofNat 64 (a + 2 * c.n))
    (reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ => ⟨hy, ?_⟩)
    fun y _ hy => reaches_imp (as5_tail_reaches hstep as5_end_run rfl (q := c.n / 32) (by omega)
      (by omega) n3.2.2 ha hb ht hy.1 hy.2) fun w _ ⟨w1, w2, w3, w4⟩ =>
        ⟨w1, w2, fun _ _ _ _ => by rw [w3, ← wlow_512 (v.zmm 0#5)]; rfl, w4⟩
  change y.regs 1#4 >>> 6 <<< 6 + y.regs 2#4 = _
  rw [hy.1.1, hy.1.2.2.1, n2, BitVec.add_comm, Arm.add_ofNat_add_ofNat]
  exact congrArg (_ + BitVec.ofNat 64 ·) (by omega)

def as5_prog (start : List instruction) (half : prog) (store : List instruction) (o0 o5 o6 : Nat) :
    prog :=
  .seq (.run start) <| .seq (.loop o0 o6 <| .seq (.loop o0 o5 half) <| .run store) <|
  .run frodo_leave_evex

/-- The rows of the product that a memory has. -/
def as5_call.done (c : as5_call) (m0 m : Memory) (rows : Nat) : Prop :=
  ∀ r k, r < rows → k < 8 → load16 (c.out + BitVec.ofNat 64 (2 * (8 * r + k))) m =
    bsum c.n fun j => stored16 (load_list c.rows (c.count * c.stride) m0) c.stride r j *
      w16 (load_list c.s (16 * c.n) m0) (k * c.n + j)

section parts
variable {start store : List instruction} {half : prog} (hstart : as5_starts start sz)
  (hhalf : as5_halves half sz F) (hstore : as5_stores store F) {o0 o5 o6 : Nat}
include hstart hhalf hstore

theorem as5_run {pc : Nat} {sp : BitVec 64}
    (hc : valid_n c.n ∧ (c.count = 4 ∨ c.count = 8) ∧ 2 * c.n ≤ c.stride ∧ c.stride ≤ 4096)
    (hap : ∀ q ∈ c.rr, no_overlap q (c.out, 16 * c.count)) (v : wide_state)
    (hv : called [c.out, c.s, c.rows, BitVec.ofNat 64 c.n, BitVec.ofNat 64 c.stride,
      BitVec.ofNat 64 c.count] sp v.regs) :
    reaches ⟨pc, sp, 0⟩ c.rr [(c.out, 16 * c.count)] (as5_prog start half store o0 o5 o6) v
      fun w => high_zero w.zmm ∧ c.done v.mem w.mem c.count := by
  obtain ⟨hn, hcount, hlo, -⟩ := hc
  obtain ⟨g7, g6, g2, g1, g8, g9⟩ : v.regs 7#4 = c.out ∧ v.regs 6#4 = c.s ∧ v.regs 2#4 = c.rows ∧
      v.regs 1#4 = BitVec.ofNat 64 c.n ∧ v.regs 8#4 = BitVec.ofNat 64 c.stride ∧
      v.regs 9#4 = BitVec.ofNat 64 c.count := by simpa [arg_regs] using hv.2
  let I (q : Nat) (g : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    c.at_ (4 * (q * c.stride)) 0 (64 * q) (c.count / 2 - 2 * q) g ∧ as5_mask sz (z 31#5) ∧
      agrees_outside [(c.out, 16 * c.count)] v.mem m ∧ c.done v.mem m (4 * q)
  obtain ⟨ev, s1, s9, s31, km, kg, -⟩ := hstart v
  simp only [List.forall_mem_cons, g8, g2, g6, g7] at kg
  obtain ⟨k8, k2, k6, k7, -⟩ := kg
  refine reaches_seq (M := fun y => I 0 y.regs y.zmm y.mem)
    (reaches_run [] ev (trace_within_nil _ _) nofun fun _ =>
      ⟨⟨?_, k8, ?_, ?_, ?_, ?_⟩, s31, km ▸ agrees_outside_refl _ _, fun r k hr => nomatch hr⟩)
    fun y _ hy => reaches_seq (reaches_loop (n := c.count / 4) I (by omega) ?_ hy) fun w _ hw =>
      reaches_imp (leave_evex_run _ _ _ w) fun _ _ h => ⟨h.1, ?_⟩
  · rw [s1, g1, ← BitVec.ofNat_add, Nat.two_mul]
  · exact k2.trans (by rw [Nat.zero_mul, BitVec.add_zero])
  · exact k6.trans (BitVec.add_zero _).symm
  · exact k7.trans (BitVec.add_zero _).symm
  · rw [s9, g9]
    rcases hcount with e | e <;> rw [e] <;> rfl
  rotate_left
  · rw [h.2.2]
    exact fun r k hr => hw.2.2.2 r k (by omega)
  rintro q y hq ⟨hy, hz, hag, hd⟩
  have hqs : 4 * (q * c.stride) + 4 * c.stride ≤ c.count * c.stride := by
    rw [← Nat.mul_assoc, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  let D (h : Nat) (x : BitVec 512) : Prop := ∀ r, r < 4 → ∀ k, k < 4 → F x r k =
    c.dot y.mem (4 * (q * c.stride) + r * c.stride) (8 * c.n * h + k * (2 * c.n)) c.n
  refine reaches_seq (reaches_loop (n := 2) (fun h g z m =>
    c.at_ (4 * (q * c.stride)) (8 * c.n * h) (64 * q) (c.count / 2 - 2 * q - h) g ∧ m = y.mem ∧
      as5_mask sz (z 31#5) ∧ (0 < h → D (h - 1) (z 0#5)) ∧ (h = 2 → D 0 (z 30#5))) (by decide) ?_
    ⟨hy, rfl, hz, nofun, nofun⟩) ?_
  · rintro h x hh ⟨hx, hm, hz, h0, -⟩
    have hb : 8 * c.n * h + 8 * c.n ≤ 16 * c.n := by
      obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
      all_goals omega
    rw [show c.count / 2 - 2 * q - h = c.count / 2 - 2 * q - (h + 1) + 1 by omega] at hx
    refine reaches_imp (hhalf c _ _ _ _ _ _ x hn (by omega) hb (by omega) hx hz)
      fun w _ ⟨w1, w2, w3, w4, w5, w6⟩ =>
        ⟨⟨w1, w2.trans hm, w4, fun _ => by rwa [hm] at w6, fun e => ?_⟩,
        w5.trans (congrArg _ (decide_eq_decide.2 (by omega)))⟩
    obtain rfl : h = 1 := by omega
    exact fun r hr k hk => (w3 r hr k hk).trans (h0 (by decide) r hr k hk)
  rintro x - ⟨⟨g1, g8, g2, g6, g7, g9⟩, hm, hz, h0, h30⟩
  obtain ⟨kg, kz, ⟨evs, ev, hin⟩, e6, e2, e7, ezf, hY⟩ := hstore x
  simp only [List.forall_mem_cons, g1, g8, g9] at kg
  rw [g7] at hin e7 hY
  refine reaches_run [(c.out, 16 * c.count)] ev (hin _ _ fun _ _ _ =>
    Arm.add_ofNat_add_ofNat c.out _ _ ▸ inside_offset (.head _) (by omega))
    (fun _ h => ⟨h, no_overlap_empty _ _⟩) fun hag' =>
      ⟨⟨⟨kg.1, kg.2.1, ?_, ?_, ?_, kg.2.2.1⟩, kz ▸ hz,
        fun i hi => (hag' i hi).trans (hm ▸ hag i hi), fun r k hr hk => ?_⟩, ?_⟩
  · rw [e2, g2, g8, add_ofNat_mul_ofNat, Arm.add_ofNat_add_ofNat, Nat.succ_mul q, Nat.mul_add]
  · have : BitVec.ofNat 64 (2 * c.n) <<< 3 = BitVec.ofNat 64 (8 * c.n * 2) := by
      rcases hn with e | e | e <;> rw [e] <;> rfl
    rw [e6, g6, g1, this, BitVec.add_sub_cancel, BitVec.add_zero]
  · rw [e7, Arm.add_ofNat_add_ofNat, Nat.mul_succ]
  · by_cases hlt : r < 4 * q
    · have h := io_bytes_of_slot (k := 64) (wide_run_agrees (rr := []) ev (hin _ _ fun _ _ h =>
        inside_offset (.head _) h)) (2 * (8 * r + k)) 2 (by omega) (by omega) (by omega)
      exact (congrArg (BitVec.ofNat 16) h).trans (hm ▸ hd r k hlt hk)
    obtain ⟨r, rfl⟩ : ∃ r', r = 4 * q + r' := ⟨r - 4 * q, by omega⟩
    have hr4 : r < 4 := by omega
    have hrs : r * c.stride ≤ 3 * c.stride := Nat.mul_le_mul_right _ (by omega)
    have hkn : k * c.n ≤ 7 * c.n := Nat.mul_le_mul_right _ (by omega)
    have hv : F (if k < 4 then x.zmm 30#5 else x.zmm 0#5) r (k % 4) =
        c.dot y.mem (4 * (q * c.stride) + r * c.stride) (2 * (k * c.n)) c.n := by
      by_cases h4 : k < 4
      · rw [ite_eq_left h4, Nat.mod_eq_of_lt h4, h30 rfl r hr4 k h4, Nat.mul_zero, Nat.zero_add,
          Nat.mul_left_comm k]
      · obtain ⟨k, rfl⟩ : ∃ k', k = 4 + k' := ⟨k - 4, by omega⟩
        rw [ite_eq_right h4, show (4 + k) % 4 = k by omega, h0 (by decide) r hr4 k (by omega),
          Nat.mul_left_comm k, Nat.add_mul 4 k]
        exact congrArg (c.dot _ _ · _) (show 8 * c.n * 1 + _ = _ by omega)
    rw [show 2 * (8 * (4 * q + r) + k) = 64 * q + 2 * (8 * r + k) by omega,
      ← Arm.add_ofNat_add_ofNat, hY r hr4 k hk, hv,
      ← load_list_of_agrees_outside hag c.rows _ fun _ h =>
        List.mem_singleton.1 h ▸ hap _ (.tail _ (.head _)),
      ← load_list_of_agrees_outside hag c.s _ fun _ h =>
        List.mem_singleton.1 h ▸ hap _ (.head _)]
    refine bsum_congr fun j hj => ?_
    have e : (4 * q + r) * c.stride = 4 * (q * c.stride) + r * c.stride := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [stored16_read _ _ (by omega), w16_load_list _ _ (by omega), e, as5_term,
      Arm.add_ofNat_add_ofNat, Arm.add_ofNat_add_ofNat, Nat.mul_add 2]
  · have t1 : ∀ t, t < 4 → decide (BitVec.ofNat 64 t = 0#64) = decide (t = 0) := by decide
    rw [ezf, g9, t1 _ (by omega)]
    exact congrArg _ (decide_eq_decide.2 (by omega))

/-- The two statements of a routine with this program. -/
theorem as5_of_parts {mc tmc : List (BitVec 8)} (hb : mc = [0xf3, 0x0f, 0x1e, 0xfa] ++ tmc)
    {len : Nat} (hok : routine_ok tmc (as5_prog start half store o0 o5 o6) len 6 = true)
    (habi : ∀ i : BitVec 4, i = 4 ∨ i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat →
      (as5_prog start half store o0 o5 o6).keeps_gpr i = true) :
    rows_as_correct mc high_zero ∧ rows_as_safe mc := by
  have run := fun out s rows n stride count pc sp hc
      (hs : separate pc mc.length sp _ [(out, 16 * count)]) v hv =>
    reaches_imp (as5_run (c := ⟨out, s, rows, n, stride, count⟩) (pc := pc + 4) (sp := sp)
      hstart hhalf hstore hc (hs.2.2 _ (.head _)) v hv)
      fun w hw h => And.intro (a := abi_kept v w) (runs_keeps_abi hw habi) h
  refine ⟨fun out s rows n stride count S A pc sp ra hc hs => prog_correct hb hok rfl _ _
      (Post := fun m z m' => high_zero z ∧
        as5_call.done ⟨out, s, rows, n, stride, count⟩ m m' count) hs.1
      (run _ _ _ _ _ _ _ _ hc hs) ?_,
    fun args pc sp ra => laid_events _ len 0 args pc sp sp ra,
    fun e out s rows n stride count pc _ _ _ hc hs ha => ha ▸ prog_safe hb hok rfl e
      (Post := fun m z m' => high_zero z ∧
        as5_call.done ⟨out, s, rows, n, stride, count⟩ m m' count) hs.1
      (run _ _ _ _ _ _ _ _ hc hs)⟩
  rintro m z m' ⟨rfl, rfl⟩ ⟨hz, h⟩
  refine ⟨hz, is_as_of (ofInt_stored _ _) fun r k hr hk => ?_⟩
  rw [w16_load_list _ _ (by omega), Nat.zero_add]
  exact h r k hr hk

end parts

/-- The two statements of a variant of 512 bits, from its lists of products. -/
theorem as5_statements {odd step : List instruction} (hodd : as5_pass odd V512 16)
    (hstep : as5_pass step V512 32) {o0 o1 o2 o3 o4 o5 o6 len : Nat}
    {mc tmc : List (BitVec 8)} (hb : mc = [0xf3, 0x0f, 0x1e, 0xfa] ++ tmc)
    (hok : routine_ok tmc (as5_prog frodo_as5_start (as5_half odd step o1 o2 o3 o4)
      frodo_as5_store o0 o5 o6) len 6 = true)
    (habi : ∀ i : BitVec 4, i = 4 ∨ i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat → (as5_prog frodo_as5_start
      (as5_half odd step o1 o2 o3 o4) frodo_as5_store o0 o5 o6).keeps_gpr i = true) :
    rows_as_correct mc high_zero ∧ rows_as_safe mc :=
  as5_of_parts as5_start_run (as5_half_reaches hodd hstep) as5_store_run hb hok habi

end FrodoAsm.X86
