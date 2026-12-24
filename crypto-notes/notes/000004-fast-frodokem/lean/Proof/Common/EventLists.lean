import Proof.Model.Events

/-!
# Lists of events inside regions

Lemmas of `trace_within` of `Proof/Model/Events.lean`: each load among a list of events is inside a
region of a list for loads, and each store is inside one of a list for stores. The lemmas are of
lists of events and of regions and do not read a state. This file imports no machine model, so
proofs of both models cite them. The names are in the namespace `FrodoAsm.Arm`.
-/

namespace FrodoAsm.Arm

open trace_event

/-! ## The loads and the stores inside the regions -/

/-- The empty list of events is in bounds. -/
theorem trace_within_nil (rr wr : List (BitVec 64 × Nat)) :
    trace_within [] rr wr :=
  ⟨nofun, nofun⟩

/-- The events with a jump before them are in bounds where they are. -/
theorem trace_within_jump {es : List trace_event} {rr wr : List (BitVec 64 × Nat)}
    (src dst : BitVec 64) (h : trace_within es rr wr) :
    trace_within (Jumps src dst :: es) rr wr :=
  ⟨fun a n he => h.1 a n ((List.mem_cons.1 he).resolve_left nofun),
    fun a n he => h.2 a n ((List.mem_cons.1 he).resolve_left nofun)⟩

/-- The events with a load before them are in bounds where they are and the load is of `k`
bytes at offset `off` of a region of `n` bytes of `rr`, inside it. -/
theorem trace_within_load {es : List trace_event} {rr wr : List (BitVec 64 × Nat)}
    {a b : BitVec 64} {n : Nat} (off k : Nat) (hr : (b, n) ∈ rr)
    (ha : a = b + BitVec.ofNat 64 off) (hle : off + k ≤ n) (h : trace_within es rr wr) :
    trace_within (Loads a k :: es) rr wr := by
  subst ha
  refine ⟨fun a' k' he => ?_, fun a' k' he => h.2 a' k' ((List.mem_cons.1 he).resolve_left nofun)⟩
  rcases List.mem_cons.1 he with e | hes
  · -- The load: it is inside `(b, n)`, a region of `rr`.
    cases e
    exact ⟨(b, n), hr, inside_offset b off k n hle⟩
  · exact h.1 a' k' hes

/-- The events with a store before them are in bounds where they are and the store is of `k`
bytes at offset `off` of a region of `n` bytes of `wr`, inside it. -/
theorem trace_within_store {es : List trace_event} {rr wr : List (BitVec 64 × Nat)}
    {a b : BitVec 64} {n : Nat} (off k : Nat) (hr : (b, n) ∈ wr)
    (ha : a = b + BitVec.ofNat 64 off) (hle : off + k ≤ n) (h : trace_within es rr wr) :
    trace_within (Stores a k :: es) rr wr := by
  subst ha
  refine ⟨fun a' k' he => h.1 a' k' ((List.mem_cons.1 he).resolve_left nofun), fun a' k' he => ?_⟩
  rcases List.mem_cons.1 he with e | hes
  · -- The store: it is inside `(b, n)`, a region of `wr`.
    cases e
    exact ⟨(b, n), hr, inside_offset b off k n hle⟩
  · exact h.2 a' k' hes

/-! ## The regions of a pass inside those of the call -/

/-- A region inside a region inside a third is inside the third. -/
theorem inside_trans {r1 r2 r3 : BitVec 64 × Nat} (h12 : inside r1 r2) (h23 : inside r2 r3) :
    inside r1 r3 := by
  intro i hi
  obtain ⟨j, hj, hij⟩ := h12 i hi
  obtain ⟨k, hk, hjk⟩ := h23 j hj
  exact ⟨k, hk, hij.trans hjk⟩

/-- `regions_within rs rs'`: each region of `rs` is inside a region of `rs'`. -/
def regions_within (rs rs' : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ rs, ∃ r' ∈ rs', inside (r.1, r.2) (r'.1, r'.2)

/-- Events that are in bounds of the regions of a pass are in bounds of the regions of the
call, where each region of the pass is inside one of the call. -/
theorem trace_within_within {es : List trace_event}
    {rr wr rr' wr' : List (BitVec 64 × Nat)} (h : trace_within es rr wr)
    (hr : regions_within rr rr') (hw : regions_within wr wr') :
    trace_within es rr' wr' := by
  refine ⟨fun a k he => ?_, fun a k he => ?_⟩
  · obtain ⟨r, hmem, hc⟩ := h.1 a k he
    obtain ⟨r', hmem', hc'⟩ := hr r hmem
    exact ⟨r', hmem', inside_trans hc hc'⟩
  · obtain ⟨r, hmem, hc⟩ := h.2 a k he
    obtain ⟨r', hmem', hc'⟩ := hw r hmem
    exact ⟨r', hmem', inside_trans hc hc'⟩

/-- The regions with one before them are within `rs'` where they are and the one is `k` bytes
at offset `off` of a region of `n` bytes of `rs'`, inside it. -/
theorem regions_within_cons {rs rs' : List (BitVec 64 × Nat)} {a b : BitVec 64} {k n : Nat}
    (off : Nat) (hr : (b, n) ∈ rs') (ha : a = b + BitVec.ofNat 64 off) (hle : off + k ≤ n)
    (h : regions_within rs rs') : regions_within ((a, k) :: rs) rs' := by
  subst ha
  intro r hmem
  rcases List.mem_cons.1 hmem with rfl | hrest
  · exact ⟨(b, n), hr, inside_offset b off k n hle⟩
  · exact h r hrest

/-- Regions that are each among the regions `rs'` are within them. -/
theorem regions_within_of_mem {rs rs' : List (BitVec 64 × Nat)}
    (h : ∀ r : BitVec 64 × Nat, r ∈ rs → r ∈ rs') : regions_within rs rs' :=
  fun (r : BitVec 64 × Nat) (hr : r ∈ rs) => ⟨r, h r hr, inside_refl _ _⟩

/-- The empty list of regions is within any list. -/
theorem regions_within_nil (rs' : List (BitVec 64 × Nat)) : regions_within [] rs' :=
  fun _ hmem => nomatch hmem

end FrodoAsm.Arm
