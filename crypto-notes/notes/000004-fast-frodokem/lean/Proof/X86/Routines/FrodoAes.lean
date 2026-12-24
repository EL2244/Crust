import Proof.X86.CountedLoop
import Proof.X86.Routines.FrodoAesRide
import Proof.X86.Routines.FrodoAesStart

/-!
# What the ten routines `frodo_aes_*` share: the run

`aes_run` is the run of `aes_prog` from what its parts do, and `aes_statements` the two statements
of a routine from it.
-/

namespace FrodoAsm.X86

open Frodo

/-! ## Arithmetic -/

/-- Two small numbers are equal where their words are. -/
theorem aes_word_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = decide (a = b) := by
  rw [decide_eq_decide, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The smaller of two numbers, without a branch. -/
theorem aes_min {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ((BitVec.ofNat 64 a - BitVec.ofNat 64 b).sshiftRight 63 &&&
      (BitVec.ofNat 64 a - BitVec.ofNat 64 b)) + BitVec.ofNat 64 b = BitVec.ofNat 64 (min a b) := by
  have hs : ∀ x : BitVec 64, x.sshiftRight 63 &&& x = if x.msb then x else 0#64 := fun x => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h63 : x.getLsbD 63 = x.msb := (BitVec.msb_eq_getLsbD_last x).symm
    rw [BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [Nat.add_zero, h63]
      cases hm : x.msb <;> simp
    · have : ¬ 63 + i < 64 := by omega
      cases hm : x.msb <;> simp [this, Nat.not_le.2 hi]
  rw [hs, BitVec.msb_eq_decide]
  apply BitVec.eq_of_toNat_eq
  split <;> rename_i h <;>
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, decide_eq_true_eq] at h ⊢ <;>
    omega

/-! ## Lists on the general registers alone -/

/-- A list that changes general registers and the zero flag, before a program. -/
theorem reaches_pure {s : site} {rr ws : List (BitVec 64 × Nat)} {is : List instruction}
    {q : prog} {v : wide_state} {R : wide_state → Prop} {r : BitVec 4 → BitVec 64}
    {zf : Option Bool} (h : wide_run is v = ⟨r, v.zmm, zf, v.mem, v.ev⟩)
    (hq : reaches s rr ws q ⟨r, v.zmm, zf, v.mem, v.ev⟩ R) :
    reaches s rr ws (.seq (.run is) q) v R :=
  reaches_seq (M := fun x => x = ⟨r, v.zmm, zf, v.mem, v.ev⟩)
    (reaches_run (evs := []) [] (by rw [h]; rfl) (trace_within_nil _ _) nofun fun _ => h)
    fun _ _ hx => hx ▸ hq

/-- Such a list alone. -/
theorem reaches_pure_last {s : site} {rr ws : List (BitVec 64 × Nat)} {is : List instruction}
    {v : wide_state} {R : wide_state → Prop} {r : BitVec 4 → BitVec 64}
    {zf : Option Bool} (h : wide_run is v = ⟨r, v.zmm, zf, v.mem, v.ev⟩)
    (hq : R ⟨r, v.zmm, zf, v.mem, v.ev⟩) : reaches s rr ws (.run is) v R :=
  reaches_run (evs := []) [] (by rw [h]; rfl) (trace_within_nil _ _) nofun fun _ => h ▸ hq

/-- The comparison at the end of a loop of steps. -/
theorem aes_compare_eq (v : wide_state) : wide_run frodo_aes_compare v =
    ⟨v.regs, v.zmm, some (decide (v.regs 7#4 = v.regs 15#4)), v.mem, v.ev⟩ := rfl

/-- The rounds of a pass. -/
theorem aes_count_eq (v : wide_state) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h9 : v.regs 9#4 = BitVec.ofNat 64 a) (h10 : v.regs 10#4 = BitVec.ofNat 64 b) :
    ∃ r zf, wide_run frodo_aes_count v = ⟨r, v.zmm, zf, v.mem, v.ev⟩ ∧ r 7#4 = 0#64 ∧
      r 9#4 = BitVec.ofNat 64 (a - min a b) ∧ r 15#4 = BitVec.ofNat 64 (5 * min a b) ∧
      r 4#4 = v.regs 4#4 ∧ r 6#4 = v.regs 6#4 ∧ r 14#4 = v.regs 14#4 := by
  have hm := aes_min ha hb
  rw [← h9, ← h10] at hm
  refine ⟨_, _, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · refine (congrArg (v.regs 9#4 - ·) hm).trans ?_
    rw [h9]
    exact ofNat_sub_ofNat_of_le (Nat.min_le_left a b)
  · refine (congrArg (fun x => x + (4#64 * x + 0#64)) hm).trans ?_
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega

/-- The numbers in the last argument. -/
theorem aes_unpack_eq (v : wide_state) {n b rate : Nat} (hn : n ≤ 1344) (hb : b ≤ 159)
    (hr : rate ≤ 168) (h9 : v.regs 9#4 = BitVec.ofNat 64 (n + 2 ^ 16 * b + 2 ^ 32 * rate)) :
    ∃ r zf, wide_run frodo_aes_unpack v = ⟨r, v.zmm, zf, v.mem, v.ev⟩ ∧
      r 0#4 = BitVec.ofNat 64 rate ∧ r 3#4 = BitVec.ofNat 64 (24 * b) ∧
      r 9#4 = BitVec.ofNat 64 (2 * n) ∧ r 14#4 = v.regs 8#4 ∧ r 4#4 = v.regs 4#4 ∧
      r 7#4 = v.regs 7#4 ∧ r 6#4 = v.regs 6#4 ∧ r 2#4 = v.regs 2#4 ∧ r 1#4 = v.regs 1#4 := by
  refine ⟨_, _, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show v.regs 9#4 >>> 32 = _
    apply BitVec.eq_of_toNat_eq
    simp only [h9, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · show (v.regs 9#4 <<< 32 >>> 48 + (2#64 * (v.regs 9#4 <<< 32 >>> 48) + 0#64)) <<< 3 = _
    have e : v.regs 9#4 <<< 32 >>> 48 = BitVec.ofNat 64 b := by
      have e1 : (n + 2 ^ 16 * b + 2 ^ 32 * rate) % 2 ^ 64 * 2 ^ 32 % 2 ^ 64 =
          (n + 2 ^ 16 * b) * 2 ^ 32 := by omega
      apply BitVec.eq_of_toNat_eq
      simp only [h9, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, e1]
      omega
    apply BitVec.eq_of_toNat_eq
    simp only [e, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul,
      Nat.shiftLeft_eq]
    omega
  · show v.regs 9#4 <<< 48 >>> 47 = _
    apply BitVec.eq_of_toNat_eq
    simp only [h9, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega

/-! ## What the memory holds between the parts -/

section
variable {c : aes_call} (hc : c.ok) {m0 : Memory} {A : List (BitVec 64)}

/-- An address in a part of a region is in the region. -/
theorem aes_in_part {a b : BitVec 64} {off k n : Nat} (hle : off + k ≤ n)
    (h : in_region b (a + BitVec.ofNat 64 off, k)) : in_region b (a, n) := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨off + i, by dsimp only at hi ⊢; omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

include hc in
/-- Stores to the regions of a variant keep the tables. -/
theorem aes_tables_own {m m' : Memory} (h : c.tables m0 m) (hm : agrees_outside c.own m m') :
    c.tables m0 m' := by
  refine aes_tables_kept hc h (agrees_outside_within hm fun r hr b hb => ?_)
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨_, List.mem_cons_self, hb⟩
  · rw [List.mem_singleton.1 hr] at hb
    exact ⟨(c.scratch, 27904), by simp, aes_in_part (off := 5248) (by omega) hb⟩

include hc in
/-- Stores of the sponge keep the tables. -/
theorem aes_tables_ridden {m m' : Memory} (h : c.tables m0 m)
    (hm : agrees_outside c.ridden m m') : c.tables m0 m' := by
  refine aes_tables_kept hc h (agrees_outside_within hm fun r hr b hb => ?_)
  rcases List.mem_cons.1 hr with rfl | hr
  · obtain ⟨i, hi, hb⟩ := hb
    exact ⟨(c.scratch, 27904), by simp, i, by dsimp only at hi ⊢; omega, hb⟩
  · refine ⟨r, ?_, hb⟩
    simp only [List.mem_cons] at hr ⊢
    rcases hr with h | h | h <;> simp only [h, true_or, or_true]

include hc in
/-- The regions of a variant are apart from those of the sponge. -/
theorem aes_own_ridden : ∀ r ∈ c.own, ∀ q ∈ c.ridden, no_overlap r q := by
  have hw := hc.written
  simp only [aes_call.ws, List.pairwise_cons, List.forall_mem_cons] at hw
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨h4, -⟩, ⟨h6, -⟩, -⟩ := hw
  simp only [aes_call.own, aes_call.ridden, List.forall_mem_cons]
  exact ⟨⟨no_overlap_prefix_right h2 _ (by omega), h1, h3, nofun⟩,
    ⟨no_overlap_symm (no_overlap_adjacent _ 5248 22656 (by omega)),
      no_overlap_offset (no_overlap_symm h4) 5248 22656 (by omega),
      no_overlap_offset h6 5248 22656 (by omega), nofun⟩, nofun⟩

/-- A store to the frame is inside the regions of the sponge. -/
theorem aes_store_ridden (m : Memory) {k : Nat} (hk : k < 18) (x : BitVec 64) :
    agrees_outside c.ridden m (c.site.store m k x) :=
  agrees_outside_store64 (n := 144) (agrees_outside_refl _ m) (8 * k) x
    (.tail _ (.tail _ (.head _))) rfl (by omega)

/-- The tables, the sponge after `g` rounds, and the words `σ` of the frame. -/
structure aes_base (c : aes_call) (m0 : Memory) (A : List (BitVec 64)) (g : Nat) (p : BitVec 64)
    (σ : Nat → BitVec 64) (m : Memory) : Prop where
  tables : c.tables m0 m
  /-- The count of rounds. -/
  bound : g ≤ 24 * c.blocks
  rider : aes_rider c A g p m
  slots : ∀ k, k < 18 → k ≠ 11 → c.site.slot m k = σ k

variable {g : Nat} {p : BitVec 64} {σ : Nat → BitVec 64}

include hc in
/-- A part of a variant, before a program. -/
theorem aes_reaches_own {q q' : prog} {v : wide_state} {M R : wide_state → Prop}
    (h : aes_base c m0 A g p σ v.mem) (hq : reaches c.site c.rr c.own q v M)
    (hq' : ∀ x, M x → aes_base c m0 A g p σ x.mem → reaches c.site c.rr c.ws q' x R) :
    reaches c.site c.rr c.ws (.seq q q') v R :=
  reaches_seq (reaches_within (aes_own_within hc) hq) fun x _ hx =>
    hq' x hx.1 ⟨aes_tables_own hc h.tables hx.2, h.bound, aes_rider_own hc h.bound h.rider hx.2,
      fun k hk hk' => (slot_of_agrees c.site hx.2 (aes_own_apart hc) k hk).trans (h.slots k hk hk')⟩

include hc in
/-- A store to the frame. -/
theorem aes_base_store {m : Memory} (h : aes_base c m0 A g p σ m) {k : Nat}
    (hk : k < 18 ∧ k ≠ 11 ∧ k ≠ 12) (x : BitVec 64) :
    aes_base c m0 A g p (upd σ k x) (c.site.store m k x) :=
  ⟨aes_tables_ridden hc h.tables (aes_store_ridden m hk.1 x), h.bound,
    aes_rider_store hc h.bound h.rider hk x, fun j hj hj' => by
      rw [slot_store _ _ _ (by omega) (by omega), h.slots j hj hj']
      rfl⟩

/-- A load from the frame, before a program. `P` does not depend on the register `s`. -/
theorem aes_get {q : prog} {v : wide_state} {R : wide_state → Prop} {r : BitVec 4} {k : Nat}
    {s : BitVec 5} {P : (BitVec 5 → BitVec 512) → Memory → Prop}
    (hs : ∀ z m a, P z m → P (upd z s a) m) (hP : P v.zmm v.mem)
    (h : aes_base c m0 A g p σ v.mem) (h4 : v.regs 4#4 = c.sp - 144#64) (hk : k < 18 ∧ k ≠ 11)
    (hq : ∀ e z, P z v.mem →
      reaches c.site c.rr c.ws q ⟨upd v.regs r (σ k), z, v.zf, v.mem, e⟩ R) :
    reaches c.site c.rr c.ws (.seq (.get r k s) q) v R := by
  refine reaches_get h4 hk.1 (by simp [aes_call.rr]) ?_
  rw [site.get, h.slots k hk.1 hk.2]
  exact hq _ _ (hs _ _ _ hP)

/-- A store to the frame, before a program. -/
theorem aes_put {q : prog} {v : wide_state} {R : wide_state → Prop} {r : BitVec 4} {k : Nat}
    (h4 : v.regs 4#4 = c.sp - 144#64) (hk : k < 18)
    (hq : ∀ e, reaches c.site c.rr c.ws q
      ⟨v.regs, v.zmm, v.zf, c.site.store v.mem k (v.regs r), e⟩ R) :
    reaches c.site c.rr c.ws (.seq (.put k r) q) v R :=
  reaches_put h4 hk (by simp [aes_call.ws]) (hq _)

/-- Stores to several words of the frame, before a program. -/
theorem aes_puts (l : List (Nat × BitVec 4)) {q : prog} {v : wide_state} {R : wide_state → Prop}
    (h4 : v.regs 4#4 = c.sp - 144#64) (hk : ∀ e ∈ l, e.1 < 18) (hn : (l.map (·.1)).Nodup)
    (hq : ∀ m e, agrees_outside [(c.sp - 144#64, 144)] v.mem m →
      (∀ e ∈ l, c.site.slot m e.1 = v.regs e.2) →
      (∀ k, k < 18 → k ∉ l.map (·.1) → c.site.slot m k = c.site.slot v.mem k) →
      reaches c.site c.rr c.ws q ⟨v.regs, v.zmm, v.zf, m, e⟩ R) :
    reaches c.site c.rr c.ws (l.foldr (fun e p => .seq (.put e.1 e.2) p) q) v R := by
  induction l generalizing v with
  | nil => exact hq _ _ (agrees_outside_refl _ _) nofun fun _ _ _ => rfl
  | cons a l ih =>
    have ha := hk a List.mem_cons_self
    obtain ⟨hna, hnl⟩ := List.nodup_cons.1 hn
    refine aes_put h4 ha fun _ => ih h4 (fun e he => hk e (.tail _ he)) hnl fun m e hm h1 h2 => ?_
    refine hq m e (agrees_outside_trans (agrees_outside_store64 (n := 144)
      (agrees_outside_refl _ _) (8 * a.1) _ (.head _) rfl (by omega)) hm)
      (List.forall_mem_cons.2 ⟨?_, h1⟩) fun k hk hk' => ?_
    · exact (h2 _ ha hna).trans ((slot_store _ _ _ (by omega) (by omega)).trans (ite_eq_left rfl))
    · exact (h2 k hk fun h => hk' (.tail _ h)).trans ((slot_store _ _ _ (by omega)
        (by omega)).trans (ite_eq_right fun h : k = a.1 => hk' (h ▸ .head _)))

/-! ## The steps of a pass -/

variable {f : aes_parts} {Done : Memory → Prop} {Left : (BitVec 5 → BitVec 512) → Prop}
  (h : aes_form f c m0 Done Left)

include hc in
/-- The index of a step tells the step. -/
theorem aes_index_eq {t t' : Nat} (ht : t ≤ h.steps) (ht' : t' ≤ h.steps) :
    decide (BitVec.ofNat 64 (t * 2 ^ f.log) = BitVec.ofNat 64 (t' * 2 ^ f.log)) =
      decide (t = t') := by
  have hn := h.numbers.2.2.1
  have hs := hc.size
  have h1 := Nat.mul_le_mul_right (2 ^ f.log) ht
  have h2 := Nat.mul_le_mul_right (2 ^ f.log) ht'
  rw [aes_word_eq (by omega) (by omega), decide_eq_decide]
  exact Nat.mul_right_cancel_iff (Nat.two_pow_pos _)

include hc in
/-- A step and the increment of the index. -/
theorem aes_step_run {u t : Nat} (hu : u < h.passes) (ht : t < h.steps) (v : wide_state)
    (hJ : c.tables m0 v.mem ∧ h.Inner u t v.zmm v.mem)
    (h7 : v.regs 7#4 = BitVec.ofNat 64 (t * 2 ^ f.log)) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (aes_step f) v fun w =>
      (c.tables m0 w.mem ∧ h.Inner u (t + 1) w.zmm w.mem) ∧
        w.regs = upd v.regs 7#4 (BitVec.ofNat 64 ((t + 1) * 2 ^ f.log)) := by
  refine reaches_seq (h.step u t v hu ht hJ.1 hJ.2 h7 h14) fun x hx hM => ?_
  have hT := aes_tables_own hc hJ.1 (runs_agrees hx)
  refine reaches_pure_last rfl ⟨⟨hT, hM.1⟩, ?_⟩
  have hsx : ∀ l, l ≤ 5 →
      (sign_ext (BitVec.ofNat 8 (2 ^ l)) : BitVec 64) = BitVec.ofNat 64 (2 ^ l) := by decide
  show upd x.regs 7#4 (x.regs 7#4 + sign_ext (BitVec.ofNat 8 (2 ^ f.log))) = _
  rw [hM.2, h7, hsx _ h.numbers.2.1, ← BitVec.ofNat_add, Nat.succ_mul]

/-- What holds before step `t` of pass `u`, with `e` the step at which a loop ends. -/
def aes_mid (A : List (BitVec 64)) (u t e g : Nat) (σ : Nat → BitVec 64) (r : BitVec 4 → BitVec 64)
    (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
  aes_base c m0 A g (r 6#4) σ m ∧ h.Inner u t z m ∧ r 7#4 = BitVec.ofNat 64 (t * 2 ^ f.log) ∧
    r 15#4 = BitVec.ofNat 64 (e * 2 ^ f.log) ∧ r 4#4 = c.sp - 144#64 ∧ r 14#4 = c.scratch

include hc in
/-- The steps that carry rounds. -/
theorem aes_rides_run (hA : A.length = 25) {u k o1 o2 o3 o4 o5 o6 : Nat} (hu : u < h.passes)
    (hk : 5 * k < h.steps) (hg : g + k ≤ 24 * c.blocks) (v : wide_state)
    (hv : aes_mid h A u 0 (5 * k) g σ v.regs v.zmm v.mem) (hz : v.zf = some (decide (0 = 5 * k))) :
    reaches c.site c.rr c.ws
      (.skip false o1 o2 <| .loop o1 o2 <| aes_ride (aes_step f) f.via o3 o4 o5 o6) v fun w =>
      aes_mid h A u (5 * k) (5 * k) (g + k) σ w.regs w.zmm w.mem := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact reaches_over hz hv
  refine reaches_into (hz.trans (congrArg some (decide_eq_false (by omega)))) ?_
  refine reaches_loop (fun i => aes_mid h A u (5 * i) (5 * k) (g + i) σ) hpos ?_ hv
  rintro i x hi ⟨hb, hI, h7, h15, h4, h14⟩
  refine reaches_imp (aes_ride_run hc hA (by omega)
    (fun j z m => c.tables m0 m ∧ h.Inner u (5 * i + j) z m)
    (fun j => BitVec.ofNat 64 ((5 * i + j) * 2 ^ f.log))
    (fun j z m m' hm hJ => ⟨aes_tables_ridden hc hJ.1 hm,
      (h.stable _ _ _ hm (aes_own_ridden hc)).2.1 _ _ _ hJ.2⟩)
    (fun z m a hJ => ⟨hJ.1, (h.spare z m a).2 _ _ hJ.2⟩)
    (fun j y hj hJ h7 h14 => aes_step_run hc h hu (t := 5 * i + j) (by omega) y hJ h7 h14)
    x ⟨hb.tables, hI⟩ h7 h14 h4 hb.rider) ?_
  rintro w - ⟨hJ, hr, w7, w4, w14, w15, wz, ws⟩
  refine ⟨⟨⟨hJ.1, by omega, hr, fun j hj hj' => (ws j hj hj').trans (hb.slots j hj hj')⟩, hJ.2, w7,
    w15.trans h15, w4.trans h4, w14⟩, ?_⟩
  rw [wz, h15, aes_index_eq hc h (by omega) (by omega)]
  exact congrArg some (decide_eq_decide.2 (by omega))

include hc in
/-- The other steps. -/
theorem aes_rest_run {u t o7 o8 : Nat} (hu : u < h.passes) (ht : t < h.steps) (v : wide_state)
    (hv : aes_mid h A u t h.steps g σ v.regs v.zmm v.mem) :
    reaches c.site c.rr c.ws (.loop o7 o8 <| .seq (aes_step f) <| .run frodo_aes_compare) v
      fun w => aes_mid h A u h.steps h.steps g σ w.regs w.zmm w.mem ∧ w.regs 6#4 = v.regs 6#4 := by
  refine reaches_imp (reaches_loop (n := h.steps - t)
    (fun i r z m => aes_mid h A u (t + i) h.steps g σ r z m ∧ r 6#4 = v.regs 6#4) (by omega) ?_
    ⟨hv, rfl⟩) fun w _ hw => by rwa [Nat.add_sub_cancel' (Nat.le_of_lt ht)] at hw
  rintro i x hi ⟨⟨hb, hI, h7, h15, h4, h14⟩, h6⟩
  refine aes_reaches_own hc hb (aes_step_run hc h hu (by omega) x ⟨hb.tables, hI⟩ h7 h14) ?_
  rintro y ⟨hJ, hr⟩ hb'
  refine reaches_pure_last (aes_compare_eq y) ?_
  dsimp only
  rw [hr]
  refine ⟨⟨⟨hb', hJ.2, rfl, h15, h4, h14⟩, h6⟩, ?_⟩
  refine congrArg some ((congrArg (fun w => decide (_ = w)) h15).trans ?_)
  exact (aes_index_eq hc h (by omega) (Nat.le_refl _)).trans (decide_eq_decide.2 (by omega))

/-! ## A pass -/

theorem aes_pos (u : Nat) : h.pos (u + 1) = h.pos 1 + u * f.advance := by
  induction u with
  | zero => rw [Nat.zero_mul]; rfl
  | succ u ih => rw [h.numbers.2.2.2.2.2.2.2.2.2.2.2 u, ih, Nat.succ_mul, Nat.add_assoc]

/-- What holds before pass `u`, with `S` the six saved registers in the frame. -/
def aes_top (A : List (BitVec 64)) (S : Nat → BitVec 64) (u : Nat) (r : BitVec 4 → BitVec 64)
    (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
  ∃ σ, aes_base c m0 A (min (24 * c.blocks) (u * ((h.steps - 1) / 5))) (σ 17) σ m ∧
    h.Outer u z m ∧ r 4#4 = c.sp - 144#64 ∧ r 14#4 = c.scratch ∧ (∀ k, k < 6 → σ k = S k) ∧
    σ 6 = c.out ∧ σ 7 = BitVec.ofNat 64 (h.pos u) ∧ σ 8 = BitVec.ofNat 64 (h.pos h.passes) ∧
    σ 9 = BitVec.ofNat 64 (24 * c.blocks - min (24 * c.blocks) (u * ((h.steps - 1) / 5))) ∧
    σ 10 = BitVec.ofNat 64 ((h.steps - 1) / 5) ∧ σ 13 = BitVec.ofNat 64 (2 * c.n) ∧
    σ 14 = BitVec.ofNat 64 (h.pos (u + 1) - h.pos u) ∧ σ 15 = c.s ∧ σ 16 = c.rk

include hc in
theorem aes_pass_run (hA : A.length = 25) {S : Nat → BitVec 64} {u o1 o2 o3 o4 o5 o6 o7 o8 : Nat}
    (v : wide_state) (hu : u < h.passes) (hv : aes_top h A S u v.regs v.zmm v.mem) :
    reaches c.site c.rr c.ws (aes_pass f o1 o2 o3 o4 o5 o6 o7 o8) v fun w =>
      aes_top h A S (u + 1) w.regs w.zmm w.mem ∧ w.zf = some (decide (u + 1 = h.passes)) := by
  obtain ⟨σ, hb, hO, h4, h14, hS, s6, s7, s8, s9, s10, s13, s14, s15, s16⟩ := hv
  obtain ⟨n1, n2, n3, -, n5, n6, n7, -, n9, n10, n11, n12⟩ := h.numbers
  have hs := hc.size
  have hP : 0 < 2 ^ f.log := Nat.two_pow_pos _
  have hst : h.steps ≤ 2 * c.n := n3 ▸ Nat.le_mul_of_pos_right _ hP
  have hst0 : 0 < h.steps := Nat.pos_of_mul_pos_right (n3 ▸ (by omega : 0 < 2 * c.n))
  have hstore := fun m k (hk : k < 18) x => h.stable _ _ _ (aes_store_ridden m hk x)
    (aes_own_ridden hc)
  generalize hg : min (24 * c.blocks) (u * ((h.steps - 1) / 5)) = g at hb s9
  have sO := fun u z m a => (h.spare z m a).1 u
  have sI := fun u t z m a => (h.spare z m a).2 u t
  refine aes_get (sO _) hO hb h4 (by omega) fun _ _ hO =>
    aes_get (sO _) hO hb h4 (by omega) fun _ _ hO => ?_
  refine aes_reaches_own hc hb (h.head u _ hu hb.tables hO s7 s16 h14) ?_
  rintro x ⟨hI, hr⟩ hb
  have x4 : x.regs 4#4 = c.sp - 144#64 := by rw [hr]; exact h4
  have x14 : x.regs 14#4 = c.scratch := by rw [hr]; exact h14
  refine aes_get (sI _ _) hI hb x4 (by omega) fun _ _ hI =>
    aes_get (sI _ _) hI hb x4 (by omega) fun _ _ hI =>
    aes_get (sI _ _) hI hb x4 (by omega) fun e z hI => ?_
  obtain ⟨r, zf, he, r7, r9, r15, r4, r6, r14⟩ := aes_count_eq
    ⟨upd (upd (upd x.regs 6 (σ 17)) 9 (σ 9)) 10 (σ 10), z, x.zf, x.mem, e⟩
    (by omega) (by omega) s9 s10
  generalize hk : min (24 * c.blocks - g) ((h.steps - 1) / 5) = k at r9 r15
  have hb1 : aes_base c m0 A g (r 6#4) σ x.mem := r6 ▸ hb
  have hshl : r 15#4 <<< ((BitVec.ofNat 8 f.log).toNat % 64) =
      BitVec.ofNat 64 (5 * k * 2 ^ f.log) := by
    rw [r15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact (op_shl_ofNat _ _).trans (by rw [Nat.mul_comm])
  have r7' : r 7#4 = BitVec.ofNat 64 (0 * 2 ^ f.log) := by rw [Nat.zero_mul]; exact r7
  refine reaches_pure he (aes_put (r4.trans x4) (by omega) fun _ => reaches_pure rfl
    (reaches_pure (aes_compare_eq _) (reaches_seq (aes_rides_run hc h hA hu (k := k) (by omega)
      (by omega) _ ⟨aes_base_store hc hb1 (by omega) _, (hstore _ _ (by omega) _).2.1 _ _ _ hI, r7',
        hshl, r4.trans x4, r14.trans x14⟩ ?_) ?_)))
  · refine congrArg some ((congr (congrArg (fun a b => decide (a = b)) r7') hshl).trans ?_)
    exact aes_index_eq hc h (by omega) (by omega)
  rintro y - ⟨hb, hI, y7, -, y4, y14⟩
  have hb := aes_base_store hc hb (k := 17) (by omega) (y.regs 6#4)
  refine aes_put y4 (by omega) fun _ => aes_get (sI _ _)
    ((hstore _ _ (by omega) _).2.1 _ _ _ hI) hb y4 (by omega) fun _ _ hI => ?_
  refine reaches_seq (aes_rest_run hc h hu (t := 5 * k) (by omega) _
    ⟨hb, hI, y7, n3 ▸ s13, y4, y14⟩) ?_
  rintro w - ⟨⟨hb, hI, -, -, w4, w14⟩, w6⟩
  rw [w6] at hb
  refine aes_get (sI _ _) hI hb w4 (by omega) fun _ _ hI =>
    aes_get (sI _ _) hI hb w4 (by omega) fun _ _ hI =>
    aes_get (sI _ _) hI hb w4 (by omega) fun _ _ hI =>
    aes_get (sI _ _) hI hb w4 (by omega) fun _ _ hI => ?_
  refine aes_reaches_own hc hb (h.fin u _ hu hb.tables hI s7 s6 s15 s13 w14) ?_
  rintro a ⟨hO, a4, a14⟩ hb
  have a4 : a.regs 4#4 = c.sp - 144#64 := a4.trans w4
  have hp1 := aes_pos h u
  have hle : h.pos u ≤ h.pos (u + 1) := by cases u with
    | zero => omega
    | succ u => rw [n12]; omega
  have hsum : σ 7 + σ 14 = BitVec.ofNat 64 (h.pos (u + 1)) := by
    rw [s7, s14, ← BitVec.ofNat_add, Nat.add_sub_cancel' hle]
  have hadv : ∀ d, d ≤ 128 → low32 (sign_ext (BitVec.ofNat 32 d)) = BitVec.ofNat 64 d := by
    decide +kernel
  refine aes_get (sO _) hO hb a4 (by omega) fun _ _ hO =>
    aes_get (sO _) hO hb a4 (by omega) fun _ _ hO =>
    aes_get (sO _) hO hb a4 (by omega) fun _ _ hO =>
    reaches_pure rfl <| aes_put a4 (by omega) fun _ =>
    aes_put a4 (by omega) fun _ => reaches_pure_last rfl ⟨?_, ?_⟩
  · have hg' : min (24 * c.blocks) ((u + 1) * ((h.steps - 1) / 5)) = g + k := by
      have : ∀ B x d : Nat, min B (x + d) = min B x + min (B - min B x) d := fun _ _ _ => by omega
      rw [Nat.succ_mul u, this, hg, hk]
    have hb := aes_base_store hc (aes_base_store hc hb (k := 7) (by omega) (σ 7 + σ 14)) (k := 14)
      (by omega) (low32 (sign_ext (BitVec.ofNat 32 f.advance)))
    rw [← hg'] at hb
    refine ⟨upd (upd (upd (upd σ 9 (r 9#4)) 17 (y.regs 6#4)) 7 (σ 7 + σ 14)) 14
      (low32 (sign_ext (BitVec.ofNat 32 f.advance))), hb,
      (hstore _ _ (by omega) _).1 _ _ ((hstore _ _ (by omega) _).1 _ _ hO), a4, a14,
      fun j hj => ?_, s6, hsum, s8, ?_, s10, s13, ?_, s15, s16⟩
    · rw [upd_ne _ _ _ _ (by omega), upd_ne _ _ _ _ (by omega), upd_ne _ _ _ _ (by omega),
        upd_ne _ _ _ _ (by omega), hS j hj]
    · rw [hg', ← Nat.sub_sub]
      exact r9
    · rw [n12, Nat.add_sub_cancel_left]
      exact hadv _ n7
  · refine congrArg some ((congr (congrArg (fun a b => decide (a = b)) hsum) s8).trans ?_)
    obtain ⟨q, hq⟩ : ∃ q, h.passes = q + 1 := ⟨h.passes - 1, by omega⟩
    have b1 : u * f.advance ≤ 1344 * 128 := Nat.mul_le_mul (by omega) n7
    have b2 : q * f.advance ≤ 1344 * 128 := Nat.mul_le_mul (by omega) n7
    rw [hq, hp1, aes_pos h q, aes_word_eq (by omega) (by omega), decide_eq_decide,
      Nat.add_left_cancel_iff, Nat.mul_right_cancel_iff n6, Nat.add_right_cancel_iff]

end

/-! ## The routine -/

theorem aes_run {f : aes_parts} {c : aes_call} (hc : c.ok) {Done : Memory → Prop}
    {Left : (BitVec 5 → BitVec 512) → Prop} {t1 t2 t3 t4 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 : Nat}
    (v : wide_state) (hv : called c.args c.sp v.regs) (h : aes_form f c v.mem Done Left) :
    reaches c.site c.rr c.ws (aes_prog f t1 t2 t3 t4 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9) v fun w =>
      abi_kept v w ∧ Left w.zmm ∧ Done w.mem ∧
        load_list c.xout (c.blocks * c.rate) w.mem =
          squeezed (memory_words c.scratch 25 v.mem) c.rate (c.blocks * c.rate) := by
  obtain ⟨h4, hargs⟩ := hv
  simp only [aes_call.args, arg_regs, List.length_cons, List.length_nil, List.take, List.map,
    List.cons.injEq] at hargs
  obtain ⟨h7, h6, h2, h1, h8, h9, -⟩ := hargs
  have hs := hc.size
  have hrate := hc.rate
  have hw := hc.written
  simp only [aes_call.ws, List.pairwise_cons, List.forall_mem_cons] at hw
  have hsf := hw.2.2.1.1
  have hlift := fun {p x M} (off k : Nat) (hk : off + k ≤ 30976 + 16 * c.n)
      (hp : reaches c.site c.rr [(c.scratch + BitVec.ofNat 64 off, k)] p x M) =>
    reaches_within (rr := c.rr) (ws := c.ws) (fun _ hin => Arm.trace_within_within hin
      (fun r h => ⟨r, h, inside_refl _ _⟩) (List.forall_mem_singleton.2
        ⟨(c.scratch, 30976 + 16 * c.n), by simp [aes_call.ws],
          FrodoAsm.inside_offset _ off k _ hk⟩)) hp
  have hnil := fun {p x M} (hp : reaches c.site c.rr [] p x M) =>
    reaches_within (rr := c.rr) (ws := c.ws) (fun _ hin => Arm.trace_within_within hin
      (fun r h => ⟨r, h, inside_refl _ _⟩) fun _ h => absurd h List.not_mem_nil) hp
  have b4 : v.regs 4#4 - 144#64 = c.sp - 144#64 := by rw [h4]
  refine reaches_pure (r := upd v.regs 4#4 (v.regs 4#4 - 144#64)) rfl ?_
  refine aes_puts [(0, 3), (1, 5), (2, 12), (3, 13), (4, 14), (5, 15)] b4 (by decide) (by decide) ?_
  intro m1 e1 a1 s1 _
  obtain ⟨r, zf, he, r0, r3, r9, r14, r4, r7, r6, r2, r1⟩ := aes_unpack_eq
    ⟨upd v.regs 4#4 (v.regs 4#4 - 144#64), v.zmm, _, m1, e1⟩ (by omega) (by omega) (by omega) h9
  refine reaches_pure he (reaches_seq (hnil (h.shape _ r9)) ?_)
  rintro x - ⟨⟨x5, x10, x11, x12, xr⟩, xm⟩
  have xm : x.mem = m1 := eq_of_agrees_outside_nil xm
  have x4 : x.regs 4#4 = c.sp - 144#64 := (xr _ (by decide)).trans (r4.trans b4)
  have x14 : x.regs 14#4 = c.scratch := (xr _ (by decide)).trans (r14.trans h8)
  have x9 := (xr 9#4 (by decide)).trans r9
  have x7 : x.regs 7#4 = c.out := (xr _ (by decide)).trans (r7.trans h7)
  have x6 : x.regs 6#4 = c.s := (xr _ (by decide)).trans (r6.trans h6)
  have x2 : x.regs 2#4 = c.rk := (xr _ (by decide)).trans (r2.trans h2)
  refine aes_puts [(6, 7), (7, 10), (8, 11), (9, 3), (10, 5), (11, 1), (12, 0), (13, 9), (14, 12),
    (15, 6), (16, 2), (17, 14)] x4 (by decide) (by decide) ?_
  intro m2 e2 a2 s2 k2
  rw [xm] at a2 k2
  have a12 := agrees_outside_trans a1 a2
  refine reaches_seq (hlift 200 5048 (by omega) (aes_constants_run hc _ x14)) ?_
  rintro y hy ⟨yc, ya⟩
  have yw : agrees_outside c.ws v.mem y.mem := agrees_outside_trans
    (agrees_outside_mono a12 (by simp [aes_call.ws])) (runs_agrees hy)
  refine reaches_seq (hlift 27904 (3072 + 16 * c.n) (by omega) (aes_tables_run hc y yw
    ((runs_keeps_gpr hy rfl).trans x2) ((runs_keeps_gpr hy rfl).trans x9)
    ((runs_keeps_gpr hy rfl).trans x14))) ?_
  rintro t ht ⟨tT, ta⟩
  have tr := fun i hi hi' => (runs_keeps_gpr ht (r := i) hi).trans (runs_keeps_gpr hy hi')
  have ts : ∀ k, k < 18 → c.site.slot t.mem k = c.site.slot m2 k := fun k hk =>
    (runs_keeps_slot ht (by decide : 18 ≤ 512) hk rfl).trans
      (runs_keeps_slot hy (by decide : 18 ≤ 512) hk rfl)
  simp only [List.forall_mem_cons] at s1 s2
  obtain ⟨s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, -⟩ := s2
  have hb : aes_base c v.mem (memory_words c.scratch 25 v.mem) 0 (c.site.slot m2 17)
      (c.site.slot m2) t.mem := by
    refine ⟨tT, Nat.zero_le _, ⟨(s17.trans x14).trans (BitVec.add_zero _).symm, fun l hl => ?_,
      fun i hi => ?_, fun b _ hb => absurd hb (Nat.not_lt_zero b), ?_, ?_⟩, fun k hk _ => ts k hk⟩
    · rw [load64_of_agrees_outside_part ta _ (by omega) (by omega) (by omega),
        load64_of_agrees_outside_part ya _ (by omega) (by omega) (by omega),
        load64_of_agrees_outside_offset a12 (List.forall_mem_singleton.2 hsf) _ (by omega),
        memory_words_eq_lanes, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]
      exact (Keccak.nth_lanes
        (fun l => load64 (c.scratch + BitVec.ofNat 64 (8 * l)) v.mem) hl).symm
    · rw [load64_of_agrees_outside_part ta _ (by omega) (by omega) (by omega), yc i hi]
    · rw [ts 11 (by omega), Nat.zero_div, Nat.zero_mul, BitVec.add_zero]
      exact s11.trans ((xr _ (by decide)).trans (r1.trans h1))
    · exact (ts 12 (by omega)).trans (s12.trans ((xr _ (by decide)).trans r0))
  refine aes_reaches_own hc hb (h.init t tT ((tr _ rfl rfl).trans x7) ((tr _ rfl rfl).trans x6)
    ((tr _ rfl rfl).trans x2) ((tr _ rfl rfl).trans x9) ((tr _ rfl rfl).trans x14)) ?_
  rintro i ⟨hO, i4, i14⟩ hb
  obtain ⟨-, -, -, n4, -, -, -, n8, n9, -⟩ := h.numbers
  refine reaches_seq (reaches_loop (aes_top h _ (c.site.slot m1)) n4
    (fun u x => aes_pass_run hc h (memory_words_length _ _ _) x)
    ⟨c.site.slot m2, by rwa [Nat.zero_mul, Nat.min_zero], hO, i4.trans ((tr _ rfl rfl).trans x4),
      i14, fun k hk => k2 k (by omega) (by simp; omega), s6.trans x7,
      by rw [n9]; exact s7.trans x10, s8.trans x11, ?_, s10.trans x5, s13.trans x9,
      by rw [n9]; exact s14.trans x12, s15.trans x6, s16.trans x2⟩) ?_
  · rw [Nat.zero_mul, Nat.min_zero]
    exact s9.trans ((xr _ (by decide)).trans r3)
  rintro w - ⟨σ, hb, hO, w4, -, hS, -⟩
  rw [Nat.min_eq_left n8] at hb
  have hD := h.done _ _ hO
  iterate 6
    refine aes_get (P := fun _ _ => True) (fun _ _ _ => id) trivial hb w4 (by omega) fun _ _ _ => ?_
  refine reaches_pure rfl (reaches_imp (hnil (h.leave _)) ?_)
  rintro z - ⟨⟨hL, hr⟩, hm⟩
  rw [eq_of_agrees_outside_nil hm]
  refine ⟨fun j hj => ?_, hL, hD, aes_rider_done hc hb.rider⟩
  have hj' : j = 4#4 ∨ j = 3#4 ∨ j = 5#4 ∨ j = 12#4 ∨ j = 13#4 ∨ j = 14#4 ∨ j = 15#4 := by
    revert j
    decide
  rw [hr]
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (congrArg (· + 144#64) w4).trans ((BitVec.sub_add_cancel _ _).trans h4.symm)
  · exact (hS 0 (by omega)).trans s1.1
  · exact (hS 1 (by omega)).trans s1.2.1
  · exact (hS 2 (by omega)).trans s1.2.2.1
  · exact (hS 3 (by omega)).trans s1.2.2.2.1
  · exact (hS 4 (by omega)).trans s1.2.2.2.2.1
  · exact (hS 5 (by omega)).trans s1.2.2.2.2.2.1

/-- The conditions of a statement are those of a call. -/
theorem aes_ok {out s rk xout scratch sp : BitVec 64} {n blocks rate pc len : Nat}
    (h : valid_n n ∧ (rate = 136 ∨ rate = 168) ∧ blocks ≤ riding_blocks n)
    (hs : separate pc len sp [(s, 16 * n), (rk, 176)]
      [(out, 16 * n), (xout, blocks * rate), (scratch, 30976 + 16 * n), (sp - 144#64, 144)]) :
    aes_call.ok ⟨pc + 4, sp, out, s, rk, xout, scratch, n, blocks, rate⟩ := by
  refine ⟨?_, h.2.1, hs.2.1, fun r hr =>
    ⟨hs.2.2 r hr _ List.mem_cons_self, hs.2.2 r hr _ (.tail _ List.mem_cons_self)⟩⟩
  rcases h with ⟨rfl | rfl | rfl, -, hb⟩
  · exact .inl ⟨rfl, hb⟩
  · exact .inr (.inl ⟨rfl, hb⟩)
  · exact .inr (.inr ⟨rfl, hb⟩)

/-- The two statements of a routine, from what the parts of its variant do. -/
theorem aes_statements {mc tmc : List (BitVec 8)} (hb : mc = [0xf3, 0x0f, 0x1e, 0xfa] ++ tmc)
    {f : aes_parts} {o t1 t2 t3 t4 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 : Nat}
    (hok : routine_ok tmc (aes_prog f t1 t2 t3 t4 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9) o 6 = true)
    {product : Nat → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Prop}
    {Left : (BitVec 5 → BitVec 512) → Prop}
    (h : ∀ (c : aes_call) (m0 : Memory), c.ok → Nonempty (aes_form f c m0
      (fun m => product c.n (load_list c.rk 176 m0) (load_list c.s (16 * c.n) m0)
        (load_list c.out (16 * c.n) m)) Left)) :
    aes_correct mc product Left ∧ aes_safe mc := by
  have hrun := fun (c : aes_call) (hc : c.ok) (v : wide_state) (hv : called c.args c.sp v.regs) =>
    (h c v.mem hc).elim (aes_run (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4) (o0 := o0) (o1 := o1)
      (o2 := o2) (o3 := o3) (o4 := o4) (o5 := o5) (o6 := o6) (o7 := o7) (o8 := o8) (o9 := o9)
      hc v hv)
  refine ⟨fun out s rk xout scratch n blocks rate S K T pc sp ra hn hs => ?_,
    fun args pc sp ra => laid_events (aes_prog f t1 t2 t3 t4 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9) o 18
      args pc (sp - 144#64) sp ra,
    fun e out s rk xout scratch n blocks rate pc sp ra args hn hs ha => ?_⟩
  · refine prog_correct (Post := fun m z m' => Left z ∧
      product n (load_list rk 176 m) (load_list s (16 * n) m)
        (load_list out (16 * n) m') ∧ load_list xout (blocks * rate) m' =
          squeezed (memory_words scratch 25 m) rate (blocks * rate))
      hb hok rfl _ _ hs.1 (fun v hv => hrun _ (aes_ok hn hs) v hv) ?_
    rintro m z m' ⟨rfl, rfl, rfl⟩ hp
    rw [lanes_of_load_list _ _ (by omega)]
    exact hp
  · subst ha
    exact prog_safe (Post := fun _ _ _ => True) hb hok rfl e hs.1 fun v hv =>
      reaches_imp (hrun _ (aes_ok hn hs) v hv) fun _ _ hw => ⟨hw.1, trivial⟩

end FrodoAsm.X86
