import Proof.X86.MemOperands

/-!
# What a step in registers of 512 bits reads, writes and keeps

The events of `wide_step` as a function of the general registers, the memory that a run leaves
outside the regions of its stores, the registers that a list does not write, and `known_step`: the
registers that two runs agree on after a step, from those that they agree on before it, where the
addresses of the step are of such registers.
-/

namespace FrodoAsm.X86

open trace_event

/-! ## The events and the memory -/

/-- The events of an operation at the registers `r`, the latest first. -/
def wide_operation.events (r : BitVec 4 → BitVec 64) : wide_operation → List trace_event
  | .vec1 _ _ o | .vec2 _ _ _ o | .vec3 _ _ _ o | .gpr1 _ _ _ o | .gpr2 _ _ _ _ o
  | .compare _ _ _ o => wide_loads r o
  | .vstore w e _ _ => [Stores (mem_address r e) (mem_bits w / 8)]
  | .gstore e _ => [Stores (mem_address r e) 8]
  | .zeroupper | .lea _ _ | .fromvec _ _ | .other => []

/-- The events of an instruction at the registers `r`, the latest first. -/
def wide_events (r : BitVec 4 → BitVec 64) (i : instruction) : List trace_event :=
  (wide_op i).events r

/-- A step adds its events before those of the state. -/
theorem wide_step_ev (i : instruction) (v : wide_state) :
    (wide_step i v).ev = wide_events v.regs i ++ v.ev := by
  unfold wide_step wide_events
  cases wide_op i <;> rfl

/-- The events of a run, the latest first. -/
def wide_trace : List instruction → wide_state → List trace_event
  | [], _ => []
  | i :: is, v => wide_trace is (wide_step i v) ++ wide_events v.regs i

/-- A run adds its events before those of the state. -/
theorem wide_run_ev (is : List instruction) (v : wide_state) :
    (wide_run is v).ev = wide_trace is v ++ v.ev := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    show (wide_run is (wide_step i v)).ev = wide_trace is (wide_step i v) ++ _ ++ v.ev
    rw [ih, wide_step_ev, List.append_assoc]

/-- The events of a run are those that it adds. -/
theorem wide_trace_of_ev {is : List instruction} {v : wide_state} {evs : List trace_event}
    (hev : (wide_run is v).ev = evs ++ v.ev) : wide_trace is v = evs :=
  List.append_cancel_right ((wide_run_ev is v).symm.trans hev)

/-- A store inside a region leaves the memory outside the regions. -/
theorem agrees_outside_of_store_bytes {rr ws : List (BitVec 64 × Nat)} {m : Memory} {a : BitVec 64}
    {n : Nat} (y : Nat) (h : trace_within [Stores a n] rr ws) :
    agrees_outside ws m (store_nat a n y m) := by
  obtain ⟨range, hr, hc⟩ : ∃ range ∈ ws,
      inside (a, n) (range.1, range.2) :=
    h.2 a n List.mem_cons_self
  exact agrees_outside_write (agrees_outside_refl ws m) a n y hr (in_region_of_inside hc)

/-- A step whose stores are inside the regions `ws` leaves the memory outside them. -/
theorem wide_step_agrees {i : instruction} {v : wide_state} {rr ws : List (BitVec 64 × Nat)}
    (hin : trace_within (wide_events v.regs i) rr ws) :
    agrees_outside ws v.mem (wide_step i v).mem := by
  unfold wide_step
  unfold wide_events at hin
  generalize wide_op i = p at hin
  cases p with
  | vstore w e g a =>
    cases w <;> first
      | exact agrees_outside_refl ws v.mem
      | exact agrees_outside_of_store_bytes _ hin
  | gstore e a => exact agrees_outside_of_store_bytes _ hin
  | _ => exact agrees_outside_refl ws v.mem

/-- A run whose stores are inside the regions `ws` leaves the memory outside them. -/
theorem wide_trace_agrees {is : List instruction} {v : wide_state}
    {rr ws : List (BitVec 64 × Nat)} (hin : trace_within (wide_trace is v) rr ws) :
    agrees_outside ws v.mem (wide_run is v).mem := by
  induction is generalizing v with
  | nil => exact agrees_outside_refl ws v.mem
  | cons i is ih =>
    have hins := (trace_within_append _ _ rr ws).1 hin
    exact agrees_outside_trans (wide_step_agrees hins.2) (ih hins.1)

/-- `wide_trace_agrees` from the events that the run adds. -/
theorem wide_run_agrees {is : List instruction} {v : wide_state} {evs : List trace_event}
    {rr ws : List (BitVec 64 × Nat)} (hev : (wide_run is v).ev = evs ++ v.ev)
    (hin : trace_within evs rr ws) : agrees_outside ws v.mem (wide_run is v).mem :=
  wide_trace_agrees (rr := rr) (wide_trace_of_ev hev ▸ hin)

/-! ## What a list keeps -/

/-- The operation does not write the general register `r`. -/
def wide_operation.keeps_gpr (r : BitVec 4) : wide_operation → Bool
  | .gpr1 d _ _ _ | .gpr2 d _ _ _ _ | .lea d _ | .fromvec d _ => r != d
  | _ => true

/-- The operation does not write the vector register `r`. -/
def wide_operation.keeps_vec (r : BitVec 5) : wide_operation → Bool
  | .vec1 d _ _ | .vec2 d _ _ _ | .vec3 d _ _ _ => r != d
  | .zeroupper => decide (16 ≤ r.toNat)
  | _ => true

/-- The operation does not store. -/
def wide_operation.keeps_mem : wide_operation → Bool
  | .vstore _ _ _ _ | .gstore _ _ => false
  | _ => true

/-- A list keeps a general register that none of its instructions writes. -/
theorem wide_run_keeps_gpr {is : List instruction} {r : BitVec 4}
    (h : is.all (fun i => (wide_op i).keeps_gpr r) = true) (v : wide_state) :
    (wide_run is v).regs r = v.regs r := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi, hrest⟩ := Bool.and_eq_true_iff.1 h
    refine (ih hrest (wide_step i v)).trans ?_
    unfold wide_step
    dsimp only at hi
    generalize wide_op i = p at hi
    cases p <;> first | rfl | exact upd_ne _ _ _ _ (bne_iff_ne.1 hi)

/-- A list keeps a vector register that none of its instructions writes. -/
theorem wide_run_keeps_vec {is : List instruction} {r : BitVec 5}
    (h : is.all (fun i => (wide_op i).keeps_vec r) = true) (v : wide_state) :
    (wide_run is v).zmm r = v.zmm r := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi, hrest⟩ := Bool.and_eq_true_iff.1 h
    refine (ih hrest (wide_step i v)).trans ?_
    unfold wide_step
    dsimp only at hi
    generalize wide_op i = p at hi
    cases p <;> first
      | rfl
      | exact upd_ne _ _ _ _ (bne_iff_ne.1 hi)
      | exact ite_eq_right (Nat.not_lt.2 (of_decide_eq_true hi))

/-- A list without a store keeps the memory. -/
theorem wide_run_keeps_mem {is : List instruction}
    (h : is.all (fun i => (wide_op i).keeps_mem) = true) (v : wide_state) :
    (wide_run is v).mem = v.mem := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi, hrest⟩ := Bool.and_eq_true_iff.1 h
    refine (ih hrest (wide_step i v)).trans ?_
    unfold wide_step
    dsimp only at hi
    generalize wide_op i = p at hi
    cases p <;> first | rfl | exact absurd hi Bool.false_ne_true

/-! ## The registers that two runs agree on -/

/-- General registers, and whether the zero flag is among them. -/
structure known0 where
  regs : List (BitVec 4)
  /-- Whether the zero flag is among the registers. -/
  zf : Bool
  deriving DecidableEq

/-- Two states have the same values in the registers of `T`. -/
def known0.agree (T : known0) (v v' : wide_state) : Prop :=
  (∀ r : BitVec 4, r ∈ T.regs → v.regs r = v'.regs r) ∧ (T.zf = true → v.zf = v'.zf)

/-- The registers of an address are in the list. -/
def known_address (T : List (BitVec 4)) : address_form → Bool
  | Ea b none _ => T.contains b
  | Ea b (some (i, _)) _ => T.contains b && T.contains i

/-- The address of a source in memory is of registers in the list. -/
def known_load (T : List (BitVec 4)) : operand → Bool
  | InMem _ e => known_address T e
  | _ => true

/-- The value of a source is of a register in the list, or an immediate. -/
def known_source (T : List (BitVec 4)) : operand → Bool
  | GenReg i _ => T.contains i
  | InMem _ _ => false
  | _ => true

/-- The list after a write of `d`, whose value two runs agree on where `k` is true. -/
def known_write (T : List (BitVec 4)) (d : BitVec 4) (k : Bool) : List (BitVec 4) :=
  if k then (if T.contains d then T else d :: T) else T.filter (· != d)

/-- Whether the zero flag is followed and two runs agree on it, after an operation on values
that they agree on where `k` is true. -/
def known_flag (f : zero_flag) (zf k : Bool) : Bool :=
  match f with
  | .kept => zf
  | .lost => false
  | .result | .equal => k

/-- What two runs agree on after an operation, and `none` where they may differ in an address. -/
def wide_operation.known (p : wide_operation) (T : known0) : Option known0 :=
  match p with
  | .vec1 _ _ o | .vec2 _ _ _ o | .vec3 _ _ _ o => if known_load T.regs o then some T else none
  | .vstore _ e _ _ | .gstore e _ => if known_address T.regs e then some T else none
  | .zeroupper | .other => some T
  | .fromvec d _ => some ⟨known_write T.regs d false, T.zf⟩
  | .gpr1 d _ f o =>
    if known_load T.regs o then
      some ⟨known_write T.regs d (known_source T.regs o), known_flag f T.zf (known_source T.regs o)⟩
    else none
  | .gpr2 d _ f a o =>
    if known_load T.regs o then
      some ⟨known_write T.regs d (T.regs.contains a && known_source T.regs o),
        known_flag f T.zf (T.regs.contains a && known_source T.regs o)⟩
    else none
  | .compare _ f a o =>
    if known_load T.regs o then
      some ⟨T.regs, known_flag f T.zf (T.regs.contains a && known_source T.regs o)⟩
    else none
  | .lea d e => some ⟨known_write T.regs d (known_address T.regs e), T.zf⟩

/-- What two runs agree on after an instruction. -/
def known_step (i : instruction) (T : known0) : Option known0 := (wide_op i).known T

section known
variable {T : List (BitVec 4)} {r r' : BitVec 4 → BitVec 64}
  (h : ∀ i : BitVec 4, i ∈ T → r i = r' i)
include h

/-- Two runs agree on an address of registers in the list. -/
theorem known_address_sound {e : address_form} (he : known_address T e = true) :
    mem_address r e = mem_address r' e := by
  unfold known_address at he
  split at he
  · simp only [mem_address, h _ (List.contains_iff_mem.1 he)]
  · obtain ⟨hb, hi⟩ := Bool.and_eq_true_iff.1 he
    simp only [mem_address, h _ (List.contains_iff_mem.1 hb), h _ (List.contains_iff_mem.1 hi)]

/-- Two runs agree on the load of a source. -/
theorem known_load_sound {o : operand} (ho : known_load T o = true) :
    wide_loads r o = wide_loads r' o := by
  cases o with
  | InMem w e => simp only [wide_loads, known_address_sound h ho]
  | _ => rfl

/-- Two runs agree on the value of a source. -/
theorem known_source_sound {o : operand} (ho : known_source T o = true) (m m' : Memory) :
    gpr_source r m o = gpr_source r' m' o := by
  cases o with
  | GenReg i w => exact h _ (List.contains_iff_mem.1 ho)
  | InMem w e => exact absurd ho Bool.false_ne_true
  | _ => rfl

/-- Two runs agree on the registers of `known_write`. -/
theorem known_write_sound {d : BitVec 4} {k : Bool} {x x' : BitVec 64} (hx : k = true → x = x')
    (i : BitVec 4) (hi : i ∈ known_write T d k) : upd r d x i = upd r' d x' i := by
  by_cases hd : i = d
  · subst hd
    rw [upd_same, upd_same]
    cases k
    · simp [known_write] at hi
    · exact hx rfl
  · rw [upd_ne _ _ _ _ hd, upd_ne _ _ _ _ hd]
    refine h i ?_
    unfold known_write at hi
    split at hi
    · split at hi
      · exact hi
      · exact (List.mem_cons.1 hi).resolve_left hd
    · exact (List.mem_filter.1 hi).1

end known

/-- Two runs agree on the flag of `known_flag`. -/
theorem known_flag_sound {f : zero_flag} {t k : Bool} {zf zf' : Option Bool}
    {x y z x' y' z' : BitVec 64} (hz : t = true → zf = zf')
    (hk : k = true → x = x' ∧ y = y' ∧ z = z') (h : known_flag f t k = true) :
    f.after zf x y z = f.after zf' x' y' z' := by
  cases f
  · exact hz h
  · rfl
  · obtain ⟨rfl, rfl, rfl⟩ := hk h
    rfl
  · obtain ⟨rfl, rfl, rfl⟩ := hk h
    rfl

/-- Two states that agree on `T` step with the same events to states that agree on `T'`. -/
theorem known_step_sound {i : instruction} {T T' : known0} (h : known_step i T = some T')
    {v v' : wide_state} (ha : T.agree v v') :
    wide_events v.regs i = wide_events v'.regs i ∧ T'.agree (wide_step i v) (wide_step i v') := by
  unfold known_step at h
  unfold wide_events wide_step
  generalize wide_op i = p at h
  have two : ∀ {a : BitVec 4} {o : operand} (g : BitVec 64 → BitVec 64 → BitVec 64),
      (T.regs.contains a && known_source T.regs o) = true →
      v.regs a = v'.regs a ∧ gpr_source v.regs v.mem o = gpr_source v'.regs v'.mem o ∧
        g (v.regs a) (gpr_source v.regs v.mem o) = g (v'.regs a) (gpr_source v'.regs v'.mem o) := by
    intro a o g hk
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hk
    have e1 := ha.1 a (List.contains_iff_mem.1 h1)
    have e2 := known_source_sound ha.1 h2 v.mem v'.mem
    exact ⟨e1, e2, by rw [e1, e2]⟩
  cases p <;>
    simp only [wide_operation.known, Option.ite_none_right_eq_some, Option.some.injEq] at h
  case vec1 | vec2 | vec3 => exact ⟨known_load_sound ha.1 h.1, h.2 ▸ ha⟩
  case vstore | gstore =>
    exact ⟨by simp only [wide_operation.events, known_address_sound ha.1 h.1], h.2 ▸ ha⟩
  case zeroupper | other => exact ⟨rfl, h ▸ ha⟩
  case fromvec d a =>
    exact ⟨rfl, h ▸ ⟨known_write_sound (k := false) ha.1 nofun, ha.2⟩⟩
  case gpr1 d g f o =>
    have e := fun hk => congrArg g (known_source_sound (o := o) ha.1 hk v.mem v'.mem)
    exact ⟨known_load_sound ha.1 h.1, h.2 ▸ ⟨known_write_sound ha.1 e,
      known_flag_sound ha.2 fun hk => ⟨rfl, rfl, e hk⟩⟩⟩
  case gpr2 d g f a o =>
    exact ⟨known_load_sound ha.1 h.1, h.2 ▸ ⟨known_write_sound ha.1 fun hk => (two g hk).2.2,
      known_flag_sound ha.2 (two g)⟩⟩
  case compare g f a o =>
    exact ⟨known_load_sound ha.1 h.1, h.2 ▸ ⟨ha.1, known_flag_sound ha.2 (two g)⟩⟩
  case lea d e => exact ⟨rfl, h ▸ ⟨known_write_sound ha.1 (known_address_sound ha.1), ha.2⟩⟩

end FrodoAsm.X86
