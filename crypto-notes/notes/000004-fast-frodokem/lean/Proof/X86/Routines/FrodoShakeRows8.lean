import Proof.X86.Routines.FrodoShakeRows8Lists

/-!
# `frodo_shake_rows8`: `_CORRECT` and `_SAFE`

A pass of the outer loop permutes the eight states, in twelve passes of two rounds, and stores a
block of each. The stores of a block reach eight bytes into the next, which the next pass writes
again, and after the last block those bytes are outside what the contract reads. The run is proved
for any lists that have `rows8_form`, which those of `frodo_shake_rows4_vl` have too.
-/

namespace FrodoAsm.X86

open Frodo Keccak trace_event

/-- The lists of a variant with `L` states. -/
structure rows8_form (L : Nat) (head even odd tail : List instruction) : Prop where
  /-- The head makes the first states. -/
  start : rows8_start L head
  /-- The lists of the inner loop are rounds. -/
  rounds : rows8_round L even 0#64 rows8_home rows8_away ∧
    rows8_round L odd 8#64 rows8_away rows8_home
  /-- The last list of a block is the pointers, the groups and the counts. -/
  stores : ∃ lea pair, tail = lea ++ (rows8_pairs pair 11 ++ rows8_add) ∧ rows8_aims L lea ∧
    rows8_group L pair
  /-- The general registers that the lists keep. -/
  gpr : ∀ i : BitVec 4, i ≠ 0#4 → (prog.run even).keeps_gpr i ∧ (prog.run odd).keeps_gpr i ∧
    (i ≠ 1#4 → (prog.run head).keeps_gpr i ∧
      (i ∉ [6#4, 7#4, 10#4, 11#4] → (prog.run tail).keeps_gpr i))
  /-- The stores keep the states. -/
  vec : ∀ j ∈ rows8_home, (prog.run tail).keeps_vec j

def rows8_prog (head even odd tail : List instruction) (o1 o2 o3 o4 : Nat) : prog :=
  .seq (.run head) <|
  .seq (.loop o1 o2 <|
    .seq (.run frodo_shake_rows8_1) <|
    .seq (.loop o3 o4 <| .seq (.run even) <| .seq (.run odd) <| .run frodo_rows8_count) <|
    .run tail) <|
  .run frodo_leave_evex

/-- What a call leaves: the blocks of each row, by their words. -/
def rows8_post (L : Nat) (out seed rc : BitVec 64) (first blocks stride : Nat)
    (m : Memory) (z : BitVec 5 → BitVec 512) (m' : Memory) : Prop :=
  high_zero z ∧ (memory_words rc 24 m = round_constants → ∀ r t, r < L → t < 21 * blocks →
    rows8_word out stride m' r t = nth (t % 21) (iter_p (row_state (load64 seed m)
      (load64 (seed + 8#64) m) (first + r)) (t / 21 + 1)))

section forms
variable {L : Nat} {head even odd tail : List instruction} (F : rows8_form L head even odd tail)
include F

/-- The inner loop permutes each state. -/
theorem rows8_permute {s : site} {rr ws : List (BitVec 64 × Nat)} {rc : BitVec 64} {o1 o2 : Nat}
    (hr : (rc, 192) ∈ rr) (v : wide_state) (h0 : v.regs 0#4 = 0#64) (h2 : v.regs 2#4 = rc) :
    reaches s rr ws (.loop o1 o2 <| .seq (.run even) <|
        .seq (.run odd) (.run frodo_rows8_count)) v fun w =>
      w.mem = v.mem ∧ (memory_words rc 24 v.mem = round_constants → ∀ r, r < L →
        rows8_state rows8_home w.zmm r = keccak_f (rows8_state rows8_home v.zmm r)) := by
  simp only [keccak_f_eq]
  refine reaches_imp (reaches_loop (n := 12) (fun u g z m => g 0#4 = BitVec.ofNat 64 (16 * u) ∧
    g 2#4 = rc ∧ m = v.mem ∧ (memory_words rc 24 v.mem = round_constants → ∀ r, r < L →
      rows8_state rows8_home z r = keccak (2 * u) (rows8_state rows8_home v.zmm r))) (by decide)
    ?_ ⟨h0, h2, rfl, fun _ _ _ => rfl⟩) fun _ _ h => h.2.2
  rintro u x hu ⟨i0, i2, im, iz⟩
  obtain ⟨e1, g1, m1, z1⟩ := F.rounds.1 x
  obtain ⟨e2, g2, m2, z2⟩ := F.rounds.2 (wide_run even x)
  rw [g1] at e2 z2 g2
  rw [m1] at z2 m2
  rw [i0, i2, ← BitVec.ofNat_add] at e1 z1 e2 z2
  have hc : ∀ i d, i < 24 → d = 8 * i → memory_words rc 24 v.mem = round_constants →
      load64 (rc + BitVec.ofNat 64 d) x.mem = round_constant i := fun i d hi hd h => by
    rw [round_constant_eq i hi, ← h, nth_memory_words _ _ hi, im, hd]
  have hin : ∀ d, d ≤ 8 → trace_within [Loads (rc + BitVec.ofNat 64 (16 * u + d)) 8]
      rr [] := fun d hd =>
    inbounds_load_iff.2 ⟨inside_offset hr (by omega), trace_within_nil _ _⟩
  refine reaches_seq (M := (· = wide_run even x))
    (reaches_run [] e1 (hin 0 (by decide)) nofun fun _ => rfl) fun _ _ h => h ▸
      reaches_seq (M := (· = wide_run odd (wide_run even x)))
        (reaches_run [] e2 (hin 8 (by decide)) nofun fun _ => rfl) fun y _ hy => ?_
  rw [← hy] at g2 m2 z2
  refine reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
    ⟨⟨?_, ?_, m2.trans im, fun h r hr => ?_⟩, ?_⟩
  · show y.regs 0#4 + 16#64 = _
    rw [g2, i0, ← BitVec.ofNat_add, Nat.mul_succ]
  · exact (congrFun g2 2#4).trans i2
  · refine (z2 (2 * u + 1) r hr (hc _ _ (by omega) (by omega) h)).trans ?_
    rw [z1 (2 * u) r hr (hc _ _ (by omega) (by omega) h), iz h r hr]
    rfl
  · show some (decide (y.regs 0#4 + 16#64 = 192#64)) = _
    rw [g2, i0]
    exact (by decide : ∀ u, u < 12 → some (decide (BitVec.ofNat 64 (16 * u) + 16#64 = 192#64)) =
      some (decide (u + 1 = 12))) u hu

/-- The stores of a block from word `n` of each row, and the counts. -/
theorem rows8_block (rr : List (BitVec 64 × Nat)) {out : BitVec 64} {stride n : Nat}
    (hst : stride ≤ 4096) (hn : 8 * n + 176 ≤ stride) (v : wide_state)
    (h7 : v.regs 7#4 = out + BitVec.ofNat 64 (8 * n)) (h9 : v.regs 9#4 = BitVec.ofNat 64 stride) :
    frodo_added rr [(out, L * stride)] v.ev (wide_run tail v).ev ∧
      (wide_run tail v).regs 7#4 = out + BitVec.ofNat 64 (8 * (n + 21)) ∧
      (wide_run tail v).regs 1#4 = v.regs 1#4 + 1#64 ∧
      (wide_run tail v).zf = some (decide (v.regs 1#4 + 1#64 = v.regs 8#4)) ∧
      ∀ r t, r < L → t < n + 21 → rows8_word out stride (wide_run tail v).mem r t =
        if t < n then rows8_word out stride v.mem r t
        else nth (t - n) (rows8_state rows8_home v.zmm r) := by
  obtain ⟨lea, pair, rfl, hlea, hpair⟩ := F.stores
  rw [wide_run_append, wide_run_append]
  obtain ⟨hp, e0, m0, z0, g1, g8⟩ := hlea _ _ _ v h7 h9
  obtain ⟨he, hg, -, hm⟩ := rows8_pairs_run hpair rr hst hn _ hp 11 (by decide)
  simp only [rows8_counts, hg, g1, g8, hp.1, Arm.add_ofNat_add_ofNat, true_and]
  refine ⟨e0 ▸ he, rfl, fun r t hr ht => (hm r t hr (by omega)).trans ?_⟩
  rw [m0, z0]
  exact ite_congr rfl (fun _ => rfl) fun _ => (nth_rows8_home _ _ _ (by omega)).symm

theorem rows8_run {out seed rc sp : BitVec 64} {first blocks stride pc len o1 o2 o3 o4 : Nat}
    (hb : 1 ≤ blocks ∧ blocks ≤ 16 ∧ 168 * blocks + 8 ≤ stride ∧ stride ≤ 4096 ∧
      first + L ≤ 0x10000)
    (hs : separate pc len sp [(seed, 16), (rc, 192)]
      [(out, L * stride), (sp - BitVec.ofNat 64 0, 0)]) (v : wide_state)
    (hc : called [out, seed, rc, BitVec.ofNat 64 first, BitVec.ofNat 64 blocks,
      BitVec.ofNat 64 stride] sp v.regs) :
    reaches ⟨pc + 4, sp, 0⟩
      [(seed, 16), (rc, 192), (out, L * stride), (sp - BitVec.ofNat 64 0, 0)]
      [(out, L * stride), (sp - BitVec.ofNat 64 0, 0)]
      (rows8_prog head even odd tail o1 o2 o3 o4) v fun w =>
        abi_kept v w ∧ rows8_post L out seed rc first blocks stride v.mem w.zmm w.mem := by
  obtain ⟨h7, h6, h2, h1, h8, h9⟩ : v.regs 7#4 = out ∧ v.regs 6#4 = seed ∧ v.regs 2#4 = rc ∧
      v.regs 1#4 = BitVec.ofNat 64 first ∧ v.regs 8#4 = BitVec.ofNat 64 blocks ∧
      v.regs 9#4 = BitVec.ofNat 64 stride := by
    simpa [arg_regs] using hc.2
  have hno := hs.2.2 _ List.mem_cons_self
  have hfr : ∀ r ∈ [(out, L * stride)], no_overlap (sp, 8 * 0) r := fun _ _ =>
    no_overlap_empty _ _
  have hmid : ∀ i, i ≠ 0#4 → (prog.loop o3 o4 <| .seq (.run even) <| .seq (.run odd) <|
      .run frodo_rows8_count).keeps_gpr i := fun i hi =>
    Bool.and_eq_true_iff.2 ⟨(F.gpr i hi).1, Bool.and_eq_true_iff.2 ⟨(F.gpr i hi).2.1,
      by revert i; decide⟩⟩
  refine reaches_imp (reaches_within (rr' := [(seed, 16), (rc, 192), (out, L * stride)])
    (ws' := [(out, L * stride)]) (fun _ h => Arm.trace_within_within h
      (Arm.regions_within_of_mem (by simp)) (Arm.regions_within_of_mem (by simp))) ?_)
    fun w hw h => ⟨runs_keeps_abi hw fun i hi => ?_, h.1⟩
  rotate_left
  · obtain ⟨n0, n1, n6, x1, x2⟩ : i ≠ 0#4 ∧ i ≠ 1#4 ∧ i ∉ [6#4, 7#4, 10#4, 11#4] ∧
        (prog.run frodo_shake_rows8_1).keeps_gpr i ∧ (prog.run frodo_leave_evex).keeps_gpr i := by
      revert i
      decide +kernel
    have hk := (F.gpr i n0).2.2 n1
    exact Bool.and_eq_true_iff.2 ⟨hk.1, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2
      ⟨x1, Bool.and_eq_true_iff.2 ⟨hmid i n0, hk.2 n6⟩⟩, x2⟩⟩
  have hL : 8 * L ≤ L * stride := Nat.mul_comm 8 L ▸ Nat.mul_le_mul_left L (by omega)
  have k0 : ∀ i, i = 2#4 ∨ i = 8#4 ∨ i = 9#4 →
      (prog.run head).keeps_gpr i ∧ (prog.run tail).keeps_gpr i := fun i hi =>
    have h : i ≠ 0#4 ∧ i ≠ 1#4 ∧ i ∉ [6#4, 7#4, 10#4, 11#4] := by revert i; decide
    ((F.gpr i h.1).2.2 h.2.1).imp_right (· h.2.2)
  let S (r : Nat) : List (BitVec 64) :=
    row_state (load64 seed v.mem) (load64 (seed + 8#64) v.mem) (first + r)
  -- After `b` passes each state has had `b` permutations, and `b` blocks of it are stored.
  let I (b : Nat) (g : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    g 7#4 = out + BitVec.ofNat 64 (8 * (21 * b)) ∧ g 1#4 = BitVec.ofNat 64 b ∧
      (∀ i, i = 2#4 ∨ i = 8#4 ∨ i = 9#4 → g i = v.regs i) ∧
      agrees_outside [(out, L * stride)] v.mem m ∧
      (memory_words rc 24 v.mem = round_constants → ∀ r, r < L →
        rows8_state rows8_home z r = iter_p (S r) b ∧ ∀ t, t < 21 * b →
          rows8_word out stride m r t = nth (t % 21) (iter_p (S r) (t / 21 + 1)))
  obtain ⟨e0, g1, z0⟩ := F.start [(seed, 16), (rc, 192), (out, L * stride)]
    [(out, L * stride)] _ _ _ _ v hL (by simp) (by simp) (by simp)
    (no_overlap_prefix_right (hno _ (by simp)) _ hL) hb.2.2.2.2 h7 h6 h1
  refine reaches_seq (M := (· = wide_run head v)) (frodo_reaches hfr ⟨e0, rfl⟩)
    fun y hy e => reaches_seq (reaches_loop (n := blocks) I hb.1 ?_
      ⟨(runs_keeps_gpr hy ((F.gpr _ (by decide)).2.2 (by decide)).1).trans
        (h7.trans (BitVec.add_zero _).symm), e ▸ g1,
        fun i hi => runs_keeps_gpr hy (k0 i hi).1, runs_agrees hy,
        fun _ r hr => ⟨e ▸ z0 r hr, nofun⟩⟩) fun w _ hw =>
      reaches_imp (leave_evex_run _ _ _ w) fun _ _ h =>
        ⟨h.1, fun hc r t hr ht => h.2.2 ▸ (hw.2.2.2.2 hc r hr).2 t ht⟩
  rintro b x hlt ⟨i7, i1, ig, im, iz⟩
  refine reaches_seq (M := (· = wide_run frodo_shake_rows8_1 x))
    (frodo_reaches hfr ⟨frodo_added_nil, rfl⟩) fun x1 r1 e => ?_
  subst e
  refine reaches_seq (rows8_permute F (rc := rc) (by simp) _ rfl ((ig _ (.inl rfl)).trans h2))
    fun x2 r2 ⟨m2, z2⟩ => ?_
  have k2 : ∀ i, i ≠ 0#4 → x2.regs i = x.regs i := fun i hi =>
    (runs_keeps_gpr r2 (hmid i hi)).trans (runs_keeps_gpr r1 (by revert i; decide))
  obtain ⟨e3, g7, g1, zf, m3⟩ := rows8_block F [(seed, 16), (rc, 192), (out, L * stride)]
    (out := out) (n := 21 * b) hb.2.2.2.1 (by omega) x2 ((k2 _ (by decide)).trans i7)
    ((k2 _ (by decide)).trans ((ig _ (by decide)).trans h9))
  rw [k2 1#4 (by decide), i1, ← BitVec.ofNat_add] at g1 zf
  refine reaches_imp (M := (· = wide_run tail x2)) (frodo_reaches hfr ⟨e3, rfl⟩)
    fun x3 r3 e => ?_
  subst e
  refine ⟨⟨g7, g1, fun i hi => ?_, agrees_outside_trans im (m2 ▸ runs_agrees r3), fun h r hr => ?_⟩,
    ?_⟩
  · exact (runs_keeps_gpr r3 (k0 i hi).2).trans
      ((k2 i (by revert i; decide)).trans (ig i hi))
  · have hz : rows8_state rows8_home x2.zmm r = iter_p (S r) (b + 1) :=
      (z2 ((memory_words_of_agrees_outside im rc 24 fun q hq =>
        List.mem_singleton.1 hq ▸ hno _ (by simp)).trans h) r hr).trans
          (congrArg keccak_f (iz h r hr).1)
    refine ⟨hz ▸ List.map_congr_left fun j hj => ?_, fun t ht => (m3 r t hr ht).trans ?_⟩
    · rw [runs_keeps_vec r3 (F.vec j hj)]
    · split
      · next hlo => exact m2 ▸ (iz h r hr).2 t hlo
      · rw [hz, show t % 21 = t - 21 * b by omega, show t / 21 = b by omega]
  · rw [zf, k2 8#4 (by decide), ig _ (by decide), h8]
    simp only [Option.some.injEq, decide_eq_decide]
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

variable {mc tmc : List (BitVec 8)} (hmc : mc = [0xf3, 0x0f, 0x1e, 0xfa] ++ tmc)
  {o o1 o2 o3 o4 : Nat}
  (hok : routine_ok tmc (rows8_prog head even odd tail o1 o2 o3 o4) o 6 = true)
include hmc hok

theorem rows8_correct : shake_rows_correct mc L 0 high_zero := by
  intro out seed rc first blocks stride D pc sp ra hb hs
  refine prog_correct hmc hok rfl _ _ hs.1 (rows8_run F hb hs) ?_
  rintro m z m' ⟨rfl, hc⟩ ⟨hz, h⟩
  refine ⟨hz, fun r hr => ?_⟩
  have hup : (r + 1) * stride ≤ L * stride := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at hup
  rw [subrange_load_list out m' (by omega),
    shake128_row_input (length_load_list _ _ _) (by omega),
    le64_at_load_list seed m (by decide), le64_at_load_list seed m (by decide),
    BitVec.add_zero]
  refine squeezed_of_memory (rw := 21) fun k l hk hl => ?_
  rw [Arm.add_ofNat_add_ofNat]
  refine (h hc r (21 * k + l) hr (by omega)).trans ?_
  rw [show (21 * k + l) % 21 = l by omega, show (21 * k + l) / 21 = k by omega]

theorem rows8_safe : shake_rows_safe mc L 0 :=
  ⟨fun args pc sp ra =>
    laid_events (rows8_prog head even odd tail o1 o2 o3 o4) o 0 args pc sp sp ra,
    fun e _ _ _ _ _ _ _ _ _ _ hb hs ha => ha ▸ prog_safe hmc hok rfl e hs.1 (rows8_run F hb hs)⟩

end forms

theorem rows8_lists :
    rows8_form 8 frodo_shake_rows8_0 frodo_rows8_even frodo_rows8_odd frodo_shake_rows8_5 :=
  ⟨rows8_head, rows8_rounds, ⟨_, _, rows8_tail_eq, rows8_pointers, rows8_pair_run⟩,
    by decide +kernel, by decide +kernel⟩

/-- A call leaves the first blocks of SHAKE128 of the inputs of eight rows. -/
theorem FRODO_SHAKE_ROWS8_SUBROUTINE_CORRECT :
    shake_rows_correct frodo_shake_rows8_mc 8 0 high_zero :=
  rows8_correct rows8_lists frodo_shake_rows8_mc_bridge frodo_shake_rows8_ok

theorem FRODO_SHAKE_ROWS8_SUBROUTINE_SAFE : shake_rows_safe frodo_shake_rows8_mc 8 0 :=
  rows8_safe rows8_lists frodo_shake_rows8_mc_bridge frodo_shake_rows8_ok

end FrodoAsm.X86
