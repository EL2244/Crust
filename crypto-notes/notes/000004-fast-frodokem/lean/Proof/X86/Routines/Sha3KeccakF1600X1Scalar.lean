import Proof.Frodo.Contracts
import Proof.X86.Routines.FrodoAesRideLists
import Proof.X86.Routines.FrodoAesStart
import Proof.X86.Routines.Sha3KeccakF1600X1ScalarLaid

/-!
# `sha3_keccak_f1600_x1_scalar`: `_CORRECT` and `_SAFE`

Between rounds a lane is in a register, or in memory at an offset from the array `a` (before an even
round) or from the frame `f` (before an odd one). The lanes of one row are in both.
-/

namespace FrodoAsm.X86

open Frodo Keccak Wide trace_event

/-- The places of the lanes before an even round. -/
def scalar_home : List (BitVec 4 ⊕ BitVec 64) :=
  [.inr 0#64, .inr 8#64, .inr 16#64, .inr 24#64, .inl 0#4, .inr 40#64, .inr 48#64, .inr 56#64,
    .inr 64#64, .inr 72#64, .inr 80#64, .inl 3#4, .inr 96#64, .inr 104#64, .inr 112#64, .inr 120#64,
    .inr 128#64, .inl 1#4, .inr 144#64, .inr 152#64, .inl 2#4, .inr 168#64, .inr 176#64, .inl 5#4,
    .inl 8#4]

/-- The registers that have a copy of a lane in memory, before an even round. -/
def scalar_home_row : List (BitVec 4 × BitVec 64) :=
  [(9#4, 40#64), (10#4, 48#64), (11#4, 56#64), (12#4, 64#64), (13#4, 72#64)]

/-- The places of the lanes before an odd round. -/
def scalar_away : List (BitVec 4 ⊕ BitVec 64) :=
  [.inr 56#64, .inr 64#64, .inr 72#64, .inr 80#64, .inl 0#4, .inr 96#64, .inr 104#64, .inr 112#64,
    .inr 120#64, .inr 128#64, .inr 136#64, .inl 14#4, .inr 152#64, .inr 160#64, .inr 168#64,
    .inr 176#64, .inr 184#64, .inl 1#4, .inr 200#64, .inr 208#64, .inl 3#4, .inr 224#64,
    .inr 232#64, .inl 2#4, .inl 8#4]

/-- The registers that have a copy of a lane in memory, before an odd round. -/
def scalar_away_row : List (BitVec 4 × BitVec 64) :=
  [(13#4, 96#64), (5#4, 104#64), (15#4, 112#64), (12#4, 120#64), (9#4, 128#64)]

/-- The word at a place. -/
def scalar_word (p : BitVec 64) (g : BitVec 4 → BitVec 64) (m : Memory) :
    BitVec 4 ⊕ BitVec 64 → BitVec 64
  | .inl r => g r
  | .inr d => load64 (p + d) m

/-- The places `q` have the state `S`, and the registers of `c` their copies. -/
def scalar_holds (q : List (BitVec 4 ⊕ BitVec 64)) (c : List (BitVec 4 × BitVec 64)) (p : BitVec 64)
    (g : BitVec 4 → BitVec 64) (m : Memory) (S : List (BitVec 64)) : Prop :=
  q.map (scalar_word p g m) = S ∧ c.map (fun e => g e.1) = c.map fun e => load64 (p + e.2) m

/-- The list `is` loads the constant at offset `d`, and is a round from `H` to `H'`, which take the
array and the frame. -/
def scalar_round (is : List instruction) (d : BitVec 64)
    (H H' : BitVec 64 → BitVec 64 → (BitVec 4 → BitVec 64) → Memory → List (BitVec 64) → Prop) :
    Prop :=
  ∀ (v : wide_state) (rr : List (BitVec 64 × Nat)), (v.regs 7#4, 200) ∈ rr →
    (v.regs 4#4 + 56#64, 200) ∈ rr → inside (v.regs 6#4 + d) 8 rr →
    no_overlap (v.regs 7#4, 200) (v.regs 4#4, 256) →
    no_overlap (v.regs 6#4, 16) (v.regs 7#4, 200) →
    no_overlap (v.regs 6#4, 16) (v.regs 4#4, 256) →
    frodo_added rr [(v.regs 7#4, 200), (v.regs 4#4 + 56#64, 200)] v.ev (wide_run is v).ev ∧
    ∀ ir S, H (v.regs 7#4) (v.regs 4#4) v.regs v.mem S →
      load64 (v.regs 6#4 + d) v.mem = round_constant ir →
      H' (v.regs 7#4) (v.regs 4#4) (wide_run is v).regs (wide_run is v).mem (keccak_round S ir)

/-- Eight bytes of the copy of the state in the frame. -/
theorem scalar_inside {rs : List (BitVec 64 × Nat)} {f : BitVec 64} (h : (f + 56#64, 200) ∈ rs)
    {o : Nat} (ho : 56 ≤ o ∧ o ≤ 248) : inside (f + BitVec.ofNat 64 o) 8 rs := by
  rw [show o = 56 + (o - 56) by omega, ← Arm.add_ofNat_add_ofNat]
  exact inside_offset h (by omega)

/-- A state, written out. -/
theorem scalar_lanes (s : Nat → BitVec 64) : lanes s = [s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8,
    s 9, s 10, s 11, s 12, s 13, s 14, s 15, s 16, s 17, s 18, s 19, s 20, s 21, s 22, s 23,
    s 24] := rfl

/-- The orders of operands in which a list and the specification are compared: the lanes of a parity
by their index, a rotated parity second, a lane before `D`, and the product of `χ` first. -/
theorem scalar_orders (s : Nat → BitVec 64) :
    (∀ i j, j < i → s i ^^^ s j = s j ^^^ s i) ∧
    (∀ x i j, j < i → x ^^^ s i ^^^ s j = x ^^^ s j ^^^ s i) ∧
    (∀ c e : BitVec 64, BitVec.rotateLeft c 1 ^^^ e = e ^^^ BitVec.rotateLeft c 1) ∧
    (∀ c e i, e ^^^ BitVec.rotateLeft c 1 ^^^ s i = s i ^^^ (e ^^^ BitVec.rotateLeft c 1)) ∧
    (∀ a b c : BitVec 64, c ^^^ (~~~a &&& b) = (~~~a &&& b) ^^^ c) ∧
    ∀ x : BitVec 64, BitVec.rotateLeft x 0 = x :=
  ⟨fun _ _ _ => BitVec.xor_comm _ _, fun _ _ _ _ => by ac_rfl, fun _ _ => BitVec.xor_comm _ _,
    fun _ _ _ => BitVec.xor_comm _ _, fun _ _ _ => BitVec.xor_comm _ _,
    fun x => by rw [op_rol_eq x (by decide), ite_eq_left rfl]⟩

set_option maxRecDepth 8000 in
/-- The two lists of the loop are rounds. -/
theorem scalar_rounds :
    scalar_round frodo_scalar_even 0#64 (fun a _ => scalar_holds scalar_home scalar_home_row a)
      (fun _ f => scalar_holds scalar_away scalar_away_row f) ∧
    scalar_round frodo_scalar_odd 8#64 (fun _ f => scalar_holds scalar_away scalar_away_row f)
      (fun a _ => scalar_holds scalar_home scalar_home_row a) := by
  constructor <;> rintro ⟨g, z, zf, m, ev⟩ rr ha hf hc n1 n2 n3 <;>
    dsimp only at ha hf hc n1 n2 n3 <;> rw [file16_eta g] <;> try rw [BitVec.add_zero] at hc
  all_goals
    first
      | wide_eval frodo_scalar_even [load_store]
      | wide_eval frodo_scalar_odd [load_store]
    refine ⟨?_, fun ir S ⟨hS, hP⟩ hrc => ?_⟩
    · have wa : (g 7#4, 200) ∈ [(g 7#4, 200), (g 4#4 + 56#64, 200)] := .head _
      have wf : (g 4#4 + 56#64, 200) ∈ [(g 7#4, 200), (g 4#4 + 56#64, 200)] := .tail _ (.head _)
      with_reducible repeat' first
        | exact frodo_added_nil
        | refine frodo_added_store ?_ ?_
        | refine frodo_added_load ?_ ?_
      all_goals simp (disch := decide) only [inside_offset ha, inside_start ha, scalar_inside hf,
        inside_offset wa, inside_start wa, scalar_inside wf, hc]
    obtain ⟨s, rfl⟩ : ∃ s, S = lanes s := ⟨_, (lanes_nth (hS ▸ rfl)).symm⟩
    simp only [scalar_holds, scalar_word, scalar_home, scalar_home_row, scalar_away,
      scalar_away_row, scalar_lanes, List.map_cons, List.map_nil, file16_read,
      BitVec.add_zero, load_store, List.cons.injEq, and_true] at hS hP ⊢
    simp (disch := decide) only [keccak_round_lanes, hP, hS, hrc, scalar_orders s, ride_ror,
      Nat.reduceSub]

/-- The registers of the first round. -/
theorem scalar_load (v : wide_state) {rr ws : List (BitVec 64 × Nat)}
    (ha : (v.regs 7#4, 200) ∈ rr) :
    frodo_added rr ws v.ev (wide_run frodo_scalar_load v).ev ∧
      scalar_holds scalar_home scalar_home_row (v.regs 7#4) (wide_run frodo_scalar_load v).regs
        (wide_run frodo_scalar_load v).mem (memory_words (v.regs 7#4) 25 v.mem) := by
  obtain ⟨g, z, zf, m, ev⟩ := v
  dsimp only at ha
  rw [file16_eta g, memory_words_eq_lanes]
  wide_eval frodo_scalar_load []
  refine ⟨?_, .trans ?_ (scalar_lanes _).symm, ?_⟩
  · with_reducible repeat' first
      | exact frodo_added_nil
      | refine frodo_added_load ?_ ?_
    all_goals first
      | exact inside_offset ha (by decide)
      | exact inside_start ha (by decide)
  all_goals simp only [scalar_home, scalar_home_row, scalar_word, List.map_cons,
    List.map_nil, file16_read, Nat.reduceMul, BitVec.add_zero]

/-- The lanes that are in registers alone go to the array. -/
theorem scalar_store (v : wide_state) {rr : List (BitVec 64 × Nat)} :
    frodo_added rr [(v.regs 7#4, 200)] v.ev (wide_run frodo_scalar_store v).ev ∧
      memory_words (v.regs 7#4) 25 (wide_run frodo_scalar_store v).mem =
        scalar_home.map (scalar_word (v.regs 7#4) v.regs v.mem) := by
  obtain ⟨g, z, zf, m, ev⟩ := v
  rw [file16_eta g]
  -- A plan may keep no lane in a register.
  first | wide_eval frodo_scalar_store [] | simp only [frodo_scalar_store, wide_run]
  constructor
  · with_reducible repeat' first
      | exact frodo_added_nil
      | refine frodo_added_store ?_ ?_
    all_goals first
      | exact inside_offset (.head _) (by decide)
      | exact inside_start (.head _) (by decide)
  · refine ((memory_words_eq_lanes ..).trans (scalar_lanes _)).trans ?_
    simp only [scalar_home, scalar_word, List.map_cons, List.map_nil, file16_read, Nat.reduceMul,
      BitVec.add_zero, load_store]

/-- The run of a call, where `f` is the frame: seven slots and then a copy of the state. -/
theorem scalar_run {a rc sp : BitVec 64} {pc len : Nat}
    (hs : separate pc len sp [(rc, 192)] [(a, 200), (sp - 256#64, 256)])
    (v : wide_state) (hc : called [a, rc] sp v.regs) :
    reaches ⟨pc + 4, sp - 256#64, 7⟩ [(rc, 192), (a, 200), (sp - 256#64, 256)]
      [(a, 200), (sp - 256#64, 256)] sha3_keccak_f1600_x1_scalar_prog v fun w =>
        abi_kept v w ∧ (memory_words rc 24 v.mem = round_constants →
          memory_words a 25 w.mem = keccak_f (memory_words a 25 v.mem)) := by
  simp only [keccak_f_eq]
  obtain ⟨h7, h6⟩ : v.regs 7#4 = a ∧ v.regs 6#4 = rc := by simpa [arg_regs] using hc.2
  have naf : no_overlap (a, 200) (sp - 256#64, 256) := by simpa using hs.2.1
  have nca : no_overlap (rc, 192) (a, 200) := hs.2.2 _ (by simp) _ (by simp)
  have ncf : no_overlap (rc, 192) (sp - 256#64, 256) := hs.2.2 _ (by simp) _ (by simp)
  have hf : v.regs 4#4 - 256#64 = sp - 256#64 := by rw [hc.1]
  clear hs hc
  generalize sp - 256#64 = f at *
  refine reaches_imp (reaches_within (rr' := [(rc, 192), (a, 200), (f + 56#64, 200), (f, 8 * 7)])
    (ws' := [(a, 200), (f + 56#64, 200), (f, 8 * 7)])
    (fun _ h => Arm.trace_within_within h ?_ ?_) ?_) fun _ _ h => h.1
  · simp [Arm.regions_within, inside_refl, inside_prefix f 56 256,
      FrodoAsm.inside_offset f 56 200 256, -BitVec.toNat_add]
  · simp [Arm.regions_within, inside_refl, inside_prefix f 56 256,
      FrodoAsm.inside_offset f 56 200 256, -BitVec.toNat_add]
  -- A list stores to the two copies of the state alone, which are apart from the slots.
  have list : ∀ {is x} {R : wide_state → Prop},
      frodo_added [(rc, 192), (a, 200), (f + 56#64, 200), (f, 8 * 7)] [(a, 200), (f + 56#64, 200)]
        x.ev (wide_run is x).ev → R (wide_run is x) →
      reaches ⟨pc + 4, f, 7⟩ [(rc, 192), (a, 200), (f + 56#64, 200), (f, 8 * 7)]
        [(a, 200), (f + 56#64, 200), (f, 8 * 7)] (.run is) x R := fun ⟨_, e, hin⟩ hR =>
    reaches_run _ e hin (List.forall_mem_cons.2 ⟨⟨.head _,
      no_overlap_symm (no_overlap_prefix_right naf 56 (by decide))⟩,
      List.forall_mem_singleton.2
        ⟨.tail _ (.head _), no_overlap_adjacent f 56 200 (by decide)⟩⟩)
      fun _ => hR
  have slots : ∀ {l : List (BitVec 64 × Nat)} {p q}, (f, 8 * 7) ∈ p :: q :: (f, 8 * 7) :: l :=
    .tail _ (.tail _ (.head _))
  have table : ∀ m, agrees_outside [(a, 200), (f + 56#64, 200), (f, 8 * 7)] v.mem m →
      memory_words rc 24 m = memory_words rc 24 v.mem := fun m h =>
    memory_words_of_agrees_outside h rc 24 (by
      simpa using ⟨nca, no_overlap_part_right ncf 56 200 (by decide),
        no_overlap_prefix_right ncf 56 (by decide)⟩)
  -- The slots: the end of the table and the registers of the caller.
  let σ : List (BitVec 64) := [rc + 192#64, v.regs 3#4, v.regs 5#4, v.regs 12#4, v.regs 13#4,
    v.regs 14#4, v.regs 15#4]
  have small : ∀ k, decide (k < 7) = true → k < 7 := fun _ => of_decide_eq_true
  refine reaches_seq (M := fun x => x.regs 4#4 = f ∧ x.regs 0#4 = rc + 192#64 ∧ x.mem = v.mem)
    (list frodo_added_nil ⟨hf, congrArg (· + 192#64) h6, rfl⟩) fun x0 r0 ⟨g4, g0, m0⟩ => ?_
  have k0 : ∀ i, i ≠ 0#4 → i ≠ 4#4 → x0.regs i = v.regs i := fun i h h' =>
    runs_keeps_gpr r0 (by revert i; decide +kernel)
  iterate 7 refine reaches_put g4 (small _ rfl) slots ?_
  refine (?_ : ∀ x : wide_state, x.regs = x0.regs → agrees_outside [(f, 56)] v.mem x.mem →
    (∀ k, k < 7 → site.slot ⟨pc + 4, f, 7⟩ x.mem k = nth k σ) → reaches _ _ _ _ x _) _ ?_ ?_ ?_
  rotate_left
  · dsimp only [site.put]
  · dsimp only [site.put, site.store]
    iterate 7 refine agrees_outside_store64 ?_ _ _ (.head _) rfl (by decide)
    exact m0 ▸ agrees_outside_refl _ _
  · dsimp only [site.put]
    intro k hk
    iterate 7 rw [slot_store _ _ _ (by decide) (Nat.lt_trans hk (by decide))]
    simp (disch := decide) only [k0]
    revert k
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
      Nat.reduceEqDiff, ite_true, ite_false, true_and]
    exact ⟨⟨⟨⟨⟨⟨g0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  intro x1 g1 a1 s1
  have e7 : x1.regs 7#4 = a := g1 ▸ (k0 _ (by decide) (by decide)).trans h7
  obtain ⟨e2, z2⟩ := scalar_load x1 (rr := [(rc, 192), (a, 200), (f + 56#64, 200), (f, 8 * 7)])
    (ws := [(a, 200), (f + 56#64, 200)]) (e7 ▸ .tail _ (.head _))
  rw [e7, memory_words_of_agrees_outside a1 a 25 fun _ hq =>
    List.mem_singleton.1 hq ▸ no_overlap_prefix_right naf 56 (by decide)] at z2
  -- After `u` passes the state has had `2 u` rounds.
  let I (u : Nat) (g : BitVec 4 → BitVec 64) (_ : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    g 4#4 = f ∧ g 7#4 = a ∧ g 6#4 = rc + BitVec.ofNat 64 (16 * u) ∧
      agrees_outside [(a, 200), (f + 56#64, 200), (f, 8 * 7)] v.mem m ∧
      (∀ k, k < 7 → site.slot ⟨pc + 4, f, 7⟩ m k = nth k σ) ∧
      (memory_words rc 24 v.mem = round_constants →
        scalar_holds scalar_home scalar_home_row a g m (keccak (2 * u) (memory_words a 25 v.mem)))
  refine reaches_seq (M := (· = wide_run frodo_scalar_load x1)) (list e2 rfl) fun x2 r2 e =>
    reaches_seq (reaches_loop (n := 12) I (by decide) ?_
      ⟨(runs_keeps_gpr r2 (by decide)).trans (g1 ▸ g4), (runs_keeps_gpr r2 (by decide)).trans e7,
        (runs_keeps_gpr r2 (by decide)).trans (g1 ▸ (k0 _ (by decide) (by decide)).trans
          (h6.trans (BitVec.add_zero _).symm)),
        agrees_outside_trans (agrees_outside_mono a1 (by simp)) (runs_agrees r2),
        fun k hk => (runs_keeps_slot r2 (Nat.le_of_ble_eq_true rfl) hk rfl).trans (s1 k hk),
        fun _ => e ▸ z2⟩) fun w _ ⟨w4, w7, _, _, ws, wz⟩ => ?_
  rotate_left
  · obtain ⟨e3, z3⟩ := scalar_store w (rr := [(rc, 192), (a, 200), (f + 56#64, 200), (f, 8 * 7)])
    rw [w7] at e3 z3
    obtain ⟨evs, e3, hin⟩ := e3
    refine reaches_seq (M := (· = wide_run frodo_scalar_store w)) (list ⟨evs, e3,
      Arm.trace_within_within hin (fun r h => ⟨r, h, inside_refl _ _⟩)
        fun r h => ⟨r, List.mem_singleton.1 h ▸ .head _, inside_refl _ _⟩⟩ rfl)
      fun y ry e => ?_
    rw [← e] at z3
    have y4 : y.regs 4#4 = f := (runs_keeps_gpr ry (by decide)).trans w4
    have ys : ∀ k, k < 7 → site.slot ⟨pc + 4, f, 7⟩ y.mem k = nth k σ := fun k hk =>
      (runs_keeps_slot ry (Nat.le_of_ble_eq_true rfl) hk rfl).trans (ws k hk)
    iterate 6 refine reaches_get y4 (small _ rfl) (.tail _ slots) ?_
    refine list frodo_added_nil ⟨fun j hj => ?_, fun h => z3.trans (wz h).1⟩
    have hj' : j = 4#4 ∨ j = 3#4 ∨ j = 5#4 ∨ j = 12#4 ∨ j = 13#4 ∨ j = 14#4 ∨ j = 15#4 := by
      revert j
      decide
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (congrArg (· + 256#64) (y4.trans hf.symm)).trans (BitVec.sub_add_cancel _ _)
    · exact ys 1 (by decide)
    · exact ys 2 (by decide)
    · exact ys 3 (by decide)
    · exact ys 4 (by decide)
    · exact ys 5 (by decide)
    · exact ys 6 (by decide)
  rintro u x hu ⟨i4, i7, i6, im, is, iz⟩
  have near : ∀ q, no_overlap (rc, 192) q →
      no_overlap (rc + BitVec.ofNat 64 (16 * u), 16) q := fun q h =>
    no_overlap_offset h _ _ (by omega)
  have constant : ∀ i d m, i < 24 → d = 8 * i →
      agrees_outside [(a, 200), (f + 56#64, 200), (f, 8 * 7)] v.mem m →
      memory_words rc 24 v.mem = round_constants →
      load64 (rc + BitVec.ofNat 64 d) m = round_constant i := fun i d m hi hd ha h => by
    rw [round_constant_eq i hi, ← h, ← table m ha, nth_memory_words _ _ hi, hd]
  have h1 := scalar_rounds.1 x [(rc, 192), (a, 200), (f + 56#64, 200), (f, 8 * 7)]
  rw [i4, i7, i6, Arm.add_ofNat_add_ofNat] at h1
  obtain ⟨e1, z1⟩ := h1 (by simp) (by simp) (inside_offset (.head _) (by omega)) naf (near _ nca)
    (near _ ncf)
  refine reaches_seq (M := (· = wide_run frodo_scalar_even x)) (list e1 rfl) fun y ry hy => ?_
  rw [← hy] at z1
  have h2 := scalar_rounds.2 y [(rc, 192), (a, 200), (f + 56#64, 200), (f, 8 * 7)]
  rw [runs_keeps_gpr ry (r := 4#4) (by decide +kernel), runs_keeps_gpr ry (r := 7#4)
    (by decide +kernel), runs_keeps_gpr ry (r := 6#4) (by decide +kernel), i4, i7, i6,
    Arm.add_ofNat_add_ofNat] at h2
  obtain ⟨e2, z2⟩ := h2 (by simp) (by simp) (inside_offset (.head _) (by omega)) naf (near _ nca)
    (near _ ncf)
  refine reaches_seq (M := (· = wide_run frodo_scalar_odd y)) (list e2 rfl) fun w rw' hw => ?_
  rw [← hw] at z2
  have ay := agrees_outside_trans im (runs_agrees ry)
  have aw := agrees_outside_trans ay (runs_agrees rw')
  have kept : ∀ i, i = 4#4 ∨ i = 7#4 ∨ i = 6#4 → w.regs i = x.regs i := fun i hi =>
    runs_keeps_gpr (.seq ry rw') (by revert i; decide +kernel)
  have ws : ∀ k, k < 7 → site.slot ⟨pc + 4, f, 7⟩ w.mem k = nth k σ := fun k hk =>
    (runs_keeps_slot (.seq ry rw') (Nat.le_of_ble_eq_true rfl) hk rfl).trans (is k hk)
  have w4 := (kept _ (by decide)).trans i4
  have w6 : w.regs 6#4 + 16#64 = rc + BitVec.ofNat 64 (16 * (u + 1)) := by
    rw [kept _ (by decide), i6, Arm.add_ofNat_add_ofNat, Nat.mul_succ]
  refine reaches_get w4 (small _ rfl) (.tail _ slots) (list frodo_added_nil
    ⟨⟨w4, (kept _ (by decide)).trans i7, w6, aw, ws,
      fun h => z2 (2 * u + 1) _ (z1 (2 * u) _ (iz h) (constant _ _ _ (by omega) (by omega) im h))
        (constant _ _ _ (by omega) (by omega) ay h)⟩, ?_⟩)
  show some (decide (w.regs 6#4 + 16#64 = site.slot ⟨pc + 4, f, 7⟩ w.mem 0)) = _
  rw [w6, ws 0 (by decide)]
  refine congrArg some (decide_eq_decide.2 ((BitVec.add_right_inj rc).trans ?_))
  exact (by decide : ∀ u, u < 12 → (BitVec.ofNat 64 (16 * (u + 1)) = 192#64 ↔ u + 1 = 12)) u hu

/-- A call permutes the state. -/
theorem SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT :
    keccak_correct sha3_keccak_f1600_x1_scalar_mc := fun _ _ _ _ _ _ hs =>
  prog_correct sha3_keccak_f1600_x1_scalar_mc_bridge sha3_keccak_f1600_x1_scalar_ok rfl _ _ hs.1
    (Post := fun m _ m' => memory_words _ 24 m = round_constants →
      memory_words _ 25 m' = keccak_f (memory_words _ 25 m))
    (scalar_run hs) fun _ _ _ hp h => hp.1 ▸ h hp.2

/-- The events of a call do not depend on the state, and are inside the regions. -/
theorem SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE :
    keccak_safe sha3_keccak_f1600_x1_scalar_mc :=
  ⟨fun args pc sp ra =>
    laid_events sha3_keccak_f1600_x1_scalar_prog _ 7 args pc (sp - 256#64) sp ra,
    fun e _ _ _ _ _ _ hs ha => by
      subst ha
      exact prog_safe sha3_keccak_f1600_x1_scalar_mc_bridge sha3_keccak_f1600_x1_scalar_ok rfl e
        (Post := fun m _ m' => memory_words _ 24 m = round_constants →
          memory_words _ 25 m' = keccak_f (memory_words _ 25 m)) hs.1 (scalar_run hs)⟩

end FrodoAsm.X86
