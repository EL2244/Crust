import Proof.Common.BlocksWritten
import Proof.Common.MemFramePart
import Proof.X86.WideEval
import Proof.X86.Routines.FrodoAesForm

/-!
# The parts that several routines `frodo_*` start or end with

The regions of a call of `frodo_aes_*`, the runs of the lists that write the round constants, the
tables `F` and `G` and the copy of `s`, and the runs of the last lists. `frodo_reaches` is the rule
for a list whose run `wide_eval` evaluates.
-/

namespace FrodoAsm.X86

open Frodo

/-- A state is written out. -/
theorem frodo_state_eta (v : wide_state) : v = ⟨file16 (v.regs 0#4) (v.regs 1#4) (v.regs 2#4)
    (v.regs 3#4) (v.regs 4#4) (v.regs 5#4) (v.regs 6#4) (v.regs 7#4) (v.regs 8#4) (v.regs 9#4)
    (v.regs 10#4) (v.regs 11#4) (v.regs 12#4) (v.regs 13#4) (v.regs 14#4) (v.regs 15#4),
    file32 (v.zmm 0#5) (v.zmm 1#5) (v.zmm 2#5) (v.zmm 3#5) (v.zmm 4#5) (v.zmm 5#5) (v.zmm 6#5)
      (v.zmm 7#5) (v.zmm 8#5) (v.zmm 9#5) (v.zmm 10#5) (v.zmm 11#5) (v.zmm 12#5) (v.zmm 13#5)
      (v.zmm 14#5) (v.zmm 15#5) (v.zmm 16#5) (v.zmm 17#5) (v.zmm 18#5) (v.zmm 19#5) (v.zmm 20#5)
      (v.zmm 21#5) (v.zmm 22#5) (v.zmm 23#5) (v.zmm 24#5) (v.zmm 25#5) (v.zmm 26#5) (v.zmm 27#5)
      (v.zmm 28#5) (v.zmm 29#5) (v.zmm 30#5) (v.zmm 31#5), v.zf, v.mem, v.ev⟩ := by
  rw [← file16_eta, ← file32_eta]

/-- The events `ev` are `ev0` with later events inside the regions added. -/
def frodo_added (rr ws : List (BitVec 64 × Nat)) (ev0 ev : List trace_event) : Prop :=
  ∃ evs, ev = evs ++ ev0 ∧ trace_within evs rr ws

section
variable {rr ws : List (BitVec 64 × Nat)} {ev0 ev : List trace_event} {a : BitVec 64} {k : Nat}

theorem frodo_added_nil : frodo_added rr ws ev0 ev0 := ⟨[], rfl, trace_within_nil _ _⟩

theorem frodo_added_load (h : inside a k rr) (h0 : frodo_added rr ws ev0 ev) :
    frodo_added rr ws ev0 (.Loads a k :: ev) :=
  let ⟨evs, e, hin⟩ := h0
  ⟨.Loads a k :: evs, congrArg _ e, inbounds_load_iff.2 ⟨h, hin⟩⟩

theorem frodo_added_store (h : inside a k ws) (h0 : frodo_added rr ws ev0 ev) :
    frodo_added rr ws ev0 (.Stores a k :: ev) :=
  let ⟨evs, e, hin⟩ := h0
  ⟨.Stores a k :: evs, congrArg _ e, inbounds_store_iff.2 ⟨h, hin⟩⟩

/-- `reaches_run`, with what is to be shown of `wide_run` in one statement. -/
theorem frodo_reaches {s : site} {is : List instruction} {v : wide_state} {R : wide_state → Prop}
    (hfr : ∀ r ∈ ws, no_overlap (s.base, 8 * s.size) r)
    (h : frodo_added rr ws v.ev (wide_run is v).ev ∧ R (wide_run is v)) : reaches s rr ws (.run is)
      v R :=
  let ⟨⟨_, e, hin⟩, hR⟩ := h
  reaches_run ws e hin (fun r hr => ⟨hr, hfr r hr⟩) fun _ => hR

/-- Bytes inside a part of a region. -/
theorem frodo_inside_part {b : BitVec 64} {off n : Nat} (hr : (b + BitVec.ofNat 64 off, n) ∈ ws)
    {i : Nat}
    (hlo : off ≤ i) (hhi : i + k ≤ off + n) : inside (b + BitVec.ofNat 64 i) k ws := by
  have e := inside_offset (off := i - off) (k := k) hr (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hlo] at e

end

/-- The scratch is apart from the other regions. -/
theorem aes_scratch_apart {c : aes_call} (hc : c.ok) :
    ∀ r ∈ [(c.s, 16 * c.n), (c.rk, 176), (c.out, 16 * c.n), (c.xout, c.blocks * c.rate),
      (c.sp - 144#64, 144)], no_overlap (c.scratch, 30976 + 16 * c.n) r := by
  have h := hc.written
  have k := hc.kept _ (.tail _ (.tail _ (.head _)))
  simp only [aes_call.ws, List.pairwise_cons, List.forall_mem_cons] at h ⊢
  exact ⟨no_overlap_symm k.1, no_overlap_symm k.2, no_overlap_symm h.1.2.1,
    no_overlap_symm h.2.1.1, h.2.2.1.1, nofun⟩

/-- A part of the scratch is outside the frame. -/
theorem aes_part_apart {c : aes_call} (hc : c.ok) {off k : Nat} (h : off + k ≤ 30976 + 16 * c.n) :
    no_overlap (c.site.base, 8 * c.site.size) (c.scratch + BitVec.ofNat 64 off, k) :=
  no_overlap_symm (no_overlap_offset (aes_scratch_apart hc _ (by simp)) off k h)

/-- Events inside a part of the scratch are inside a larger part. -/
theorem frodo_inbounds_part {a : BitVec 64} {off k off' k' : Nat} (hlo : off' ≤ off)
    (hhi : off + k ≤ off' + k') (rr : List (BitVec 64 × Nat)) (evs : List trace_event)
    (h : trace_within evs rr [(a + BitVec.ofNat 64 off, k)]) :
    trace_within evs rr [(a + BitVec.ofNat 64 off', k')] :=
  Arm.trace_within_within h (Arm.regions_within_of_mem fun _ h => h)
    (Arm.regions_within_cons (off - off') (.head _)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hlo]) (by omega)
      (Arm.regions_within_nil _))

/-- The regions of a variant are outside the frame. -/
theorem aes_own_apart {c : aes_call} (hc : c.ok) :
    ∀ r, r ∈ c.own → no_overlap (c.site.base, 8 * c.site.size) r := by
  have h := hc.written
  simp only [aes_call.ws, List.pairwise_cons, List.forall_mem_cons] at h
  simp only [aes_call.own, List.forall_mem_cons]
  exact ⟨no_overlap_symm h.1.2.2.1, aes_part_apart hc (by omega), nofun⟩

/-- Events inside the regions of a variant are inside those of the call. -/
theorem aes_own_within {c : aes_call} (hc : c.ok) (evs : List trace_event)
    (h : trace_within evs c.rr c.own) : trace_within evs c.rr c.ws := by
  have _ := hc
  exact Arm.trace_within_within h (Arm.regions_within_of_mem fun _ h => h)
    (Arm.regions_within_cons 0 (.head _) (BitVec.add_zero _).symm (by omega)
      (Arm.regions_within_cons 5248 (.tail _ (.tail _ (.head _))) rfl (by omega)
        (Arm.regions_within_nil _)))

/-- Stores to the regions of a variant, to the records, to the blocks or to the frame keep the
tables. -/
theorem aes_tables_kept {c : aes_call} (hc : c.ok) {m0 m m' : Memory} (h : c.tables m0 m)
    (hm : agrees_outside [(c.out, 16 * c.n), (c.xout, c.blocks * c.rate), (c.scratch, 27904),
      (c.sp - 144#64, 144)] m m') : c.tables m0 m' := by
  have hn : c.n ≤ 1344 := by have := hc.size; omega
  have key : ∀ off, 27904 ≤ off → off + 16 ≤ 30976 + 16 * c.n →
      load128 (c.scratch + BitVec.ofNat 64 off) m' =
        load128 (c.scratch + BitVec.ofNat 64 off) m := fun off h1 h2 => by
    have ap := fun r hr => no_overlap_offset (aes_scratch_apart hc r hr) off 16 h2
    refine load128_of_agrees_outside hm _ ?_
    simp only [List.forall_mem_cons]
    exact ⟨ap _ (by simp), ap _ (by simp),
      no_overlap_symm (no_overlap_prefix_of_le h1 (by omega)), ap _ (by simp), nofun⟩
  refine ⟨agrees_outside_trans h.outside (agrees_outside_within hm ?_),
    fun i hi => (key _ (by omega) (by omega)).trans (h.F i hi),
    fun j hj => (key _ (by omega) (by omega)).trans (h.G j hj)⟩
  simp only [List.forall_mem_cons]
  exact ⟨fun _ hb => ⟨_, .head _, hb⟩, fun _ hb => ⟨_, .tail _ (.head _), hb⟩,
    fun _ ⟨i, hi, e⟩ => ⟨_, .tail _ (.tail _ (.head _)), i, Nat.lt_of_lt_of_le hi (by omega), e⟩,
    fun _ hb => ⟨_, .tail _ (.tail _ (.tail _ (.head _))), hb⟩, nofun⟩

/-- The round constants go to the records, and the first state stays. -/
theorem aes_constants_run {c : aes_call} (hc : c.ok) (v : wide_state)
    (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr [(c.scratch + 200#64, 5048)] (.run frodo_aes_constants) v fun w =>
      ∀ r, r < 24 → load64 (c.scratch + BitVec.ofNat 64 (208 * r + 200)) w.mem =
        Keccak.round_constant r := by
  refine frodo_reaches (List.forall_mem_singleton.2 (aes_part_apart hc (by omega))) ?_
  rw [frodo_state_eta v]
  wide_eval frodo_aes_constants [h14]
  refine ⟨?_, ?_⟩
  · repeat refine frodo_added_store (frodo_inside_part (.head _) (by decide) (by decide)) ?_
    exact frodo_added_nil
  · simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and,
      Nat.reduceMul, Nat.reduceAdd, load_store]
    decide +kernel

/-- Two rounds of AES on the block `x`, with the keys in three vector registers. -/
def aes_table_entry (z : BitVec 5 → BitVec 512) (x : Nat) : BitVec 128 :=
  aesenc (aesenc (BitVec.ofNat 128 x ^^^ zlane (z 1#5) 0) (zlane (z 2#5) 0)) (zlane (z 3#5) 0)

/-- The low 32 bits of a general register in a vector register. -/
theorem frodo_plow_ofNat {x : Nat} (h : x < 2 ^ 32) :
    plow 32 (zlane (zero_ext (BitVec.ofNat 64 x)) 0) = BitVec.ofNat 128 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [plow, zlane, zero_ext, bits_at, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat, Nat.mul_zero, Nat.shiftRight_zero]
  omega

/-- The list `is` stores entry `u`, whose AES input is `inc * u`, of the table at offset `off` of
the scratch. -/
def aes_table_step (is : List instruction) (off inc : Nat) : Prop :=
  ∀ (v : wide_state) (u : Nat), inc * u < 2 ^ 32 → v.regs 0#4 = BitVec.ofNat 64 (inc * u) →
    v.regs 1#4 = BitVec.ofNat 64 (16 * u) →
    let a := v.regs 14#4 + BitVec.ofNat 64 off + BitVec.ofNat 64 (16 * u)
    let w := wide_run is v
    w.ev = .Stores a 16 :: v.ev ∧
      w.mem = store128 a (aes_table_entry v.zmm (inc * u)) v.mem ∧
      w.regs 0#4 = BitVec.ofNat 64 (inc * (u + 1)) ∧ w.regs 1#4 = BitVec.ofNat 64 (16 * (u + 1)) ∧
      w.regs 14#4 = v.regs 14#4 ∧ w.regs 15#4 = v.regs 15#4 ∧
      aes_table_entry w.zmm = aes_table_entry v.zmm ∧
      w.zf = some (decide (BitVec.ofNat 64 (16 * (u + 1)) = v.regs 15#4))

/-- The steps of the two tables. -/
theorem aes_table_steps : aes_table_step frodo_aes_f 30720 1 ∧
    aes_table_step frodo_aes_g 27904 524288 := by
  have one : 0 < wlanes V128 := by decide
  refine ⟨fun v u hu h0 h1 => ?_, fun v u hu h0 h1 => ?_⟩ <;> rw [frodo_state_eta v] <;>
    unfold aes_table_entry
  · wide_eval frodo_aes_f [h0, h1, zlane_wmap2 one, zlane_wmap1 one, frodo_plow_ofNat hu, pxor,
      sign_ext, Nat.mul_add, Nat.reduceMul, BitVec.ofNat_add, BitVec.add_assoc,
        BitVec.add_comm 30720#64,
      and_self]
  · wide_eval frodo_aes_g [h0, h1, zlane_wmap2 one, zlane_wmap1 one, frodo_plow_ofNat hu, pxor,
      sign_ext, Nat.mul_add, Nat.reduceMul, BitVec.ofNat_add, BitVec.add_assoc,
        BitVec.add_comm 27904#64,
      and_self]

/-- The loop of a table of `k` entries. -/
theorem aes_table_loop {c : aes_call} (hc : c.ok) {is : List instruction} {off inc k o1 o2 : Nat}
    (hs : aes_table_step is off inc) (hk : 0 < k ∧ k ≤ 1344 ∧ off + 16 * k ≤ 30976 + 16 * c.n)
    (hinc : ∀ u, u < k → inc * u < 2 ^ 32) (v : wide_state) (h0 : v.regs 0#4 = 0#64)
    (h1 : v.regs 1#4 = 0#64) (h14 : v.regs 14#4 = c.scratch)
    (h15 : v.regs 15#4 = BitVec.ofNat 64 (16 * k)) :
    reaches c.site c.rr [(c.scratch + BitVec.ofNat 64 off, 16 * k)] (.loop o1 o2 (.run is)) v
      fun w => ∀ i, i < k → load128 (c.scratch + BitVec.ofNat 64 (off + 16 * i)) w.mem =
        aes_table_entry v.zmm (inc * i) := by
  refine reaches_imp (reaches_loop (n := k) (fun u r z m => r 0#4 = BitVec.ofNat 64 (inc * u) ∧
    r 1#4 = BitVec.ofNat 64 (16 * u) ∧ r 14#4 = c.scratch ∧ r 15#4 = BitVec.ofNat 64 (16 * k) ∧
    aes_table_entry z = aes_table_entry v.zmm ∧ Arm.blocks_mem (c.scratch + BitVec.ofNat 64 off)
      (fun i => aes_table_entry v.zmm (inc * i)) v.mem u m) hk.1 ?_
    ⟨h0, h1, h14, h15, rfl, Arm.blocks_mem_zero _ _ _⟩) fun w _ hw i hi => ?_
  · intro u x hu ⟨r0, r1, r14, r15, hz, hm⟩
    obtain ⟨e, em, s0, s1, s14, s15, sz, zf⟩ := hs x u (hinc u hu) r0 r1
    refine frodo_reaches (List.forall_mem_singleton.2 (aes_part_apart hc hk.2.2))
      ⟨?_, ⟨s0, s1, s14.trans r14, s15.trans r15, sz.trans hz, ?_⟩, ?_⟩
    · rw [e, r14]
      exact frodo_added_store (inside_offset (.head _) (by omega)) frodo_added_nil
    · rw [em, r14, hz]
      exact hm.store (by omega) _ rfl _ rfl
    · rw [zf, r15]
      refine congrArg some (decide_eq_decide.2 ?_)
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact hw.2.2.2.2.2.done i hi

/-- A word of 128 bits that is loaded to a vector register. -/
theorem frodo_zlane_loaded (x : BitVec 128) : zlane (zero_ext x) 0 = x := by
  rw [zlane_zx x (by decide)]
  exact BitVec.extractLsb'_eq_self

/-- A part of the scratch is inside what a call writes. -/
theorem aes_part_outside {c : aes_call} {off k : Nat} (h : off + k ≤ 30976 + 16 * c.n)
    {m0 m m' : Memory} (hm : agrees_outside c.ws m0 m)
    (h' : agrees_outside [(c.scratch + BitVec.ofNat 64 off, k)] m m') : agrees_outside c.ws m0 m' :=
  agrees_outside_trans hm (agrees_outside_of_part rfl (.tail _ (.tail _ (.head _))) h h')

theorem aes_tables_run {c : aes_call} (hc : c.ok) {m0 : Memory} {o1 o2 o3 o4 : Nat}
    (v : wide_state) (hm : agrees_outside c.ws m0 v.mem) (h2 : v.regs 2#4 = c.rk)
    (h9 : v.regs 9#4 = BitVec.ofNat 64 (2 * c.n)) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr [(c.scratch + 27904#64, 3072 + 16 * c.n)] (aes_tables o1 o2 o3 o4) v
      fun w => c.tables m0 w.mem := by
  have hn : 640 ≤ c.n ∧ c.n ≤ 1344 ∧ c.n % 8 = 0 := by have := hc.size; omega
  have one : 0 < wlanes V128 := by decide
  have hfr := List.forall_mem_singleton.2
    (aes_part_apart hc (show 27904 + (3072 + 16 * c.n) ≤ _ by omega))
  have key : ∀ r, r ≤ 2 → load128 (c.rk + BitVec.ofNat 64 (16 * r)) v.mem = c.key m0 r :=
    fun r hr => (load128_of_agrees_outside_offset hm (fun q hq => (hc.kept q hq).2) _
      (by omega)).trans (rkey_read _ _ (by omega)).symm
  have hrk : (c.rk, 176) ∈ c.rr := .tail _ (.head _)
  refine reaches_imp (M := fun w => (∀ i, i < c.n → load128 (c.scratch +
      BitVec.ofNat 64 (30720 + 16 * i)) w.mem = aes_F (c.key m0) i) ∧ ∀ j, 8 * j < c.n →
      load128 (c.scratch + BitVec.ofNat 64 (27904 + 16 * j)) w.mem =
        aes_G (c.key m0) (8 * j)) ?_ fun w hw h =>
    ⟨aes_part_outside (by omega) hm (runs_agrees hw), h.1, h.2⟩
  refine reaches_seq (M := fun x => x.regs 0#4 = 0#64 ∧ x.regs 1#4 = 0#64 ∧
    x.regs 15#4 = BitVec.ofNat 64 (16 * c.n) ∧ zlane (x.zmm 1#5) 0 = c.key m0 0 ∧
    zlane (x.zmm 2#5) 0 = c.key m0 1 ∧ zlane (x.zmm 3#5) 0 = c.key m0 2)
    (frodo_reaches hfr ?_) fun x hx ⟨x0, x1, x15, k0, k1, k2⟩ => ?_
  · have e : BitVec.ofNat 64 (2 * c.n) <<< 3 = BitVec.ofNat 64 (16 * c.n) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    rw [frodo_state_eta v]
    wide_eval frodo_aes_f_start [h2, h9, e, zlane_wlow one, frodo_zlane_loaded, ← key 0 (by decide),
      ← key 1 (by decide), ← key 2 (by decide), Nat.reduceMul, and_self, and_true]
    exact frodo_added_load (inside_offset hrk (by decide))
      <| frodo_added_load (inside_offset hrk (by decide))
      <| frodo_added_load (inside_start hrk (by decide)) frodo_added_nil
  have x14 := (runs_keeps_gpr hx (r := 14#4) (by decide)).trans h14
  refine reaches_seq (reaches_within (frodo_inbounds_part (by omega) (by omega) _)
    (aes_table_loop hc
    aes_table_steps.1 (k := c.n) (by omega) (fun _ _ => by omega) x x0 x1 x14 x15))
    fun y hy ⟨hF, _⟩ => ?_
  simp only [aes_table_entry, k0, k1, k2, Nat.one_mul] at hF
  have y14 := (runs_keeps_gpr hy (r := 14#4) rfl).trans x14
  have y9 := (runs_keeps_gpr hy (r := 9#4) rfl).trans
    ((runs_keeps_gpr hx (by decide)).trans h9)
  rw [← runs_keeps_vec hy (by rfl)] at k0 k1 k2
  refine reaches_seq (M := fun z => z.regs 0#4 = 0#64 ∧ z.regs 1#4 = 0#64 ∧
    z.regs 14#4 = c.scratch ∧ z.regs 15#4 = BitVec.ofNat 64 (16 * (c.n / 8)) ∧ z.mem = y.mem ∧
    zlane (z.zmm 1#5) 0 = c.key m0 0 ∧ zlane (z.zmm 2#5) 0 = c.key m0 1 ∧
    zlane (z.zmm 3#5) 0 = c.key m0 2 ^^^ aes_F (c.key m0) 0)
    (frodo_reaches hfr ?_) fun z _ ⟨z0, z1, z14, z15, zm, j0, j1, j2⟩ => ?_
  · have e : 2 * c.n = 16 * (c.n / 8) := by omega
    have f0 : load128 (c.scratch + 30720#64) y.mem = aes_F (c.key m0) 0 := hF 0 (by omega)
    rw [frodo_state_eta y]
    wide_eval frodo_aes_g_start [y14, y9, e, zlane_wmap2 one, frodo_zlane_loaded, k0, k1, k2, f0,
      pxor,
      and_self, and_true]
    exact frodo_added_load (inside_offset (.tail _ (.tail _ (.tail _ (.head _)))) (by omega))
      frodo_added_nil
  refine reaches_imp (reaches_within (frodo_inbounds_part (by omega) (by omega) _)
    (aes_table_loop hc
    aes_table_steps.2 (k := c.n / 8) (by omega) (fun _ _ => by omega) z z0 z1 z14 z15))
    fun w _ ⟨hG, hw⟩ => ⟨fun i hi => ?_, fun j hj => ?_⟩
  · rw [io_block_of_slot hw _ (by omega) (by omega) (by omega), zm]
    exact hF i hi
  · rw [hG j (by omega), aes_table_entry, j0, j1, j2, aes_G, ← Nat.mul_assoc]

/-- The scratch holds a copy of `s`, with its rows 2688 bytes apart. -/
def aes_call.copied (c : aes_call) (m0 m : Memory) : Prop :=
  ∀ k j, k < 8 → j < c.n →
    load16 (c.scratch + BitVec.ofNat 64 (6400 + 2688 * k + 2 * j)) m =
      w16 (load_list c.s (16 * c.n) m0) (k * c.n + j)

/-- A load of 32 bytes after a store to them. -/
theorem frodo_read256_same (a : BitVec 64) {i j : Nat} (h : i = j) (x : BitVec 256) (m : Memory) :
    load256 (a + BitVec.ofNat 64 i) (store256 (a + BitVec.ofNat 64 j) x m) = x :=
  h ▸ load_store_bits (n := 256) _ x m (by decide) (by decide)

/-- A load of 32 bytes after a store to others. -/
theorem frodo_read256_other (a : BitVec 64) {i j : Nat}
    (h : (i + 32 ≤ j ∨ j + 32 ≤ i) ∧ i + 32 ≤ 2 ^ 64 ∧ j + 32 ≤ 2 ^ 64) (x : BitVec 256)
    (m : Memory) :
    load256 (a + BitVec.ofNat 64 i) (store256 (a + BitVec.ofNat 64 j) x m) =
      load256 (a + BitVec.ofNat 64 i) m :=
  load_write_outside (n := 256) a m h.1 h.2.1 h.2.2

/-- A word of 256 bits through a vector register. -/
theorem frodo_through256 (x : BitVec 256) :
    (zero_ext (wlow V256 (zero_ext x)) : BitVec 256) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : i / 128 < 2 := by omega
  have h2 : i % 128 < 128 := by omega
  have h3 : i < 512 := by omega
  simp only [wlow, zero_ext, BitVec.getLsbD_setWidth, getLsbD_wjoin, getLsbD_zlane, wlanes,
    Nat.div_add_mod, hi, h1, h2, h3, decide_true, Bool.true_and]

theorem aes_copy_run {c : aes_call} (hc : c.ok) {m0 : Memory} {o1 o2 : Nat} (v : wide_state)
    (hm : agrees_outside c.ws m0 v.mem) (h6 : v.regs 6#4 = c.s)
    (h9 : v.regs 9#4 = BitVec.ofNat 64 (2 * c.n)) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own
      (.seq (.run frodo_zmm_copy_start) (.loop o1 o2 (.run frodo_zmm_copy))) v
      fun w => c.copied m0 w.mem := by
  have hn : 640 ≤ c.n ∧ c.n ≤ 1344 ∧ c.n % 16 = 0 := by have := hc.size; omega
  have hs : (c.s, 16 * c.n) ∈ c.rr := .head _
  have ho : (c.scratch + 5248#64, 22656) ∈ c.own := .tail _ (.head _)
  have pass : ∀ i j (y : BitVec 256) m, i + 32 ≤ 16 * c.n ∧ j + 32 ≤ 30976 →
      load256 (c.s + BitVec.ofNat 64 i)
        (store256 (c.scratch + BitVec.ofNat 64 j) y m) =
      load256 (c.s + BitVec.ofNat 64 i) m := fun i j y m h =>
    load_word_of_no_overlap _ _ 32 32 y m (no_overlap_of_regions
      (no_overlap_symm (aes_scratch_apart hc _ (.head _))) rfl rfl h.1 (by omega))
  refine reaches_seq (M := fun x => x.regs = upd v.regs 7#4 0#64 ∧ x.mem = v.mem)
    (frodo_reaches (aes_own_apart hc) ⟨frodo_added_nil, rfl, rfl⟩) fun x _ ⟨hr, hmx⟩ => ?_
  refine reaches_imp (reaches_loop (n := c.n / 16) (fun t r _ m =>
    r 7#4 = BitVec.ofNat 64 (32 * t) ∧ r 6#4 = c.s ∧ r 9#4 = BitVec.ofNat 64 (2 * c.n) ∧
    r 14#4 = c.scratch ∧
    (∀ i, i + 32 ≤ 16 * c.n → load256 (c.s + BitVec.ofNat 64 i) m =
      load256 (c.s + BitVec.ofNat 64 i) m0) ∧ ∀ u, u < t → ∀ k, k < 8 →
      load256 (c.scratch + BitVec.ofNat 64 (32 * u + (6400 + 2688 * k))) m =
        load256 (c.s + BitVec.ofNat 64 (32 * u + k * (2 * c.n))) m0) (by omega) ?_ ?_)
    fun w _ hw k j hk hj => ?_
  · intro t y ht ⟨r7, r6, r9, r14, hk, hcp⟩
    refine frodo_reaches (aes_own_apart hc) ?_
    rw [frodo_state_eta y]
    wide_eval frodo_zmm_copy [r7, r6, r9, r14, sign_ext, BitVec.add_assoc, ← BitVec.ofNat_add,
      frodo_through256]
    simp (disch := omega) only [pass, hk]
    refine ⟨?_, ⟨congrArg _ (by omega), trivial, trivial, trivial, fun i hi => ?_,
      fun u hu => ?_⟩, congrArg some (decide_eq_decide.2 ?_)⟩
    · repeat
        refine frodo_added_store (frodo_inside_part ho (by omega) (by omega))
          (frodo_added_load (inside_offset hs (by omega)) ?_)
      exact frodo_added_nil
    · simp (disch := omega) only [pass, hk]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
      · intro k hk
        simp (disch := omega) only [frodo_read256_other, hcp u hu k hk]
      · simp (disch := omega) only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
          implies_true, true_and, frodo_read256_same, frodo_read256_other]
        refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
          exact congrArg (fun i => load256 (c.s + BitVec.ofNat 64 i) m0) (by omega)
    · rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  · rw [hr, hmx]
    exact ⟨rfl, h6, h9, h14, fun i hi => congrArg (BitVec.ofNat 256)
      (load_nat_of_agrees_outside_offset hm (fun q hq => (hc.kept q hq).1) i 32 hi), nofun⟩
  · have hkn : k * c.n ≤ 7 * c.n := Nat.mul_le_mul_right _ (by omega)
    have e := congrArg (lane16 · (j % 16)) (hw.2.2.2.2.2 (j / 16) (by omega) k hk)
    simp only [← load16_of_load256 _ _ _ (Nat.mod_lt j (by decide)), BitVec.add_assoc,
      ← BitVec.ofNat_add] at e
    rw [w16_load_list _ _ (by omega), show 6400 + 2688 * k + 2 * j =
      32 * (j / 16) + (6400 + 2688 * k) + 2 * (j % 16) by omega, e, Nat.mul_left_comm k,
      show 2 * (k * c.n + j) = 32 * (j / 16) + 2 * (k * c.n) + 2 * (j % 16) by omega]

/-- The end of a routine that uses EVEX. -/
theorem leave_evex_run (s : site) (rr ws : List (BitVec 64 × Nat)) (v : wide_state) :
    reaches s rr ws (.run frodo_leave_evex) v fun w =>
      high_zero w.zmm ∧ w.regs = v.regs ∧ w.mem = v.mem := by
  refine reaches_run (evs := []) [] ?_ (trace_within_nil _ _) nofun fun _ =>
    ⟨?_, funext fun r => wide_run_keeps_gpr (by revert r; decide +kernel) v,
      wide_run_keeps_mem (by decide +kernel) v⟩ <;> rw [frodo_state_eta v]
  · wide_eval frodo_leave_evex [List.nil_append]
  · wide_eval frodo_leave_evex []
    exact all_of_32 nofun nofun nofun nofun nofun nofun nofun nofun nofun nofun nofun nofun nofun
      nofun nofun nofun (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The end of another routine. -/
theorem leave_vex_run (s : site) (rr ws : List (BitVec 64 × Nat)) (v : wide_state) :
    reaches s rr ws (.run frodo_leave_vex) v fun w => w.regs = v.regs ∧ w.mem = v.mem := by
  exact reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ => ⟨rfl, rfl⟩

end FrodoAsm.X86
