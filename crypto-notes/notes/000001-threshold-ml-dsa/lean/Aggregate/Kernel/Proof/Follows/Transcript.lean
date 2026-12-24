import Aggregate.Kernel.Proof.Fast.Transcript
import Aggregate.Kernel.Proof.Follows.Recorder
open Aggregate.Iop.Fidelity.Fast Aggregate.Iop.Fidelity.Fast.Transcript Aggregate.Iop.Fidelity.Transcript

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem sim_Transcript_panic {x1 : Bool} :
    Sim (@Transcript.panic R x1) (@Fast.Transcript.panic R x1) := by
  cases x1
  · exact Sim.prim (fun _ => id) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩⟩
  · exact ⟨fun _ e => (nomatch e), fun _ _ _ _ e => nomatch e⟩

theorem sim_Transcript_alloc :
    Sim (@Transcript.alloc R) (@Fast.Transcript.alloc R) := by
  exact Sim.prim (fun c => by cases c; exact id) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩⟩

theorem sim_Transcript_run {O : Ops R} {x4 : Nat} {x5 : List (Option (Lc R))} {x6 : List (Lc R)} :
    Sim (@Transcript.run R _ _ O x4 x5 x6) (@Fast.Transcript.run R _ _ _ O x4 x5 x6) := by
  have e : Fast.Transcript.run O x4 x5 x6 = ((fun s => cond (Ck.unit R x4) ((), s) ((), dead) : M R Unit) >>= fun _ =>
      andThen (unitRows O (unitCol x4 0) x5 (x6.getD 0 []) (x6.getD 1 []) (x6.getD 2 []) (x6.getD 3 [])
        (x6.getD 4 []) (x6.getD 5 []) (x6.getD 6 []) (x6.getD 7 [])) fun s => ((), s)) ∨ Ck.unit R x4 = false := by
    cases h : Ck.unit R x4
    · exact Or.inr rfl
    · refine Or.inl (funext fun s => ?_)
      unfold Fast.Transcript.run tail4
      simp only [h, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_tail, List.getD_eq_getElem?_getD]
      rfl
  rcases e with e | h
  · rw [e]
    refine Sim.bind (Sim.prim (fun c => ?_) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ => ?_) fun _ => sim_unitRows x4 x5 (fun i => x6.getD i []) ()
    · cases Ck.unit R x4 <;> simp [dead]
    · cases h : Ck.unit R x4 <;> simp only [cond_true, cond_false, dead]
      · intro e; cases e
      · intro _; exact ⟨by first | rfl | trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, o.plain, o.grp, o.lin, cons_ok h o.unit, o.ands, o.and⟩
  · unfold Fast.Transcript.run
    simp only [h, cond_false]
    exact ⟨fun _ e => (nomatch e), fun _ _ _ _ e => nomatch e⟩

theorem colsFrom_eq {O : Ops R} (id a n : Nat) :
    colsFrom O n (unitCol id a) = (List.range n).map fun l => var O (unitCol id (a + l)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg _ ((ih (a + 1)).trans (List.map_congr_left fun l _ => ?_))
    simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 l]

theorem eq_Transcript_cols {O : Ops R} : (@Fast.Transcript.cols R O) = (@Transcript.cols R O) := by
  funext id a n; exact colsFrom_eq id a n

theorem eq_Transcript_new {O : Ops R} :
    (@Fast.Transcript.new R _ O) = (@Transcript.new R _ O) := by
  delta Fast.Transcript.new Transcript.new
  try simp only [eq_add]
  all_goals rfl

theorem sim_Transcript_newConst {O : Ops R} {x3 : Nat → Lc R} {x4 : Nat} :
    Sim (@Transcript.newConst R _ O x3 x4) (@Fast.Transcript.newConst R _ O x3 x4) := by
  unfold Transcript.newConst Fast.Transcript.newConst
  try simp only [len_eq, eq_Transcript_new]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_panic
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_unit {x1 : Tr R} :
    Sim (@Transcript.unit R x1) (@Fast.Transcript.unit R x1) := by
  unfold Transcript.unit Fast.Transcript.unit
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_alloc
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_call {O : Ops R} :
    SimT (@Transcript.call R _ _ O) (@Fast.Transcript.call R _ _ _ O) := by
  unfold Transcript.call Fast.Transcript.call
  try simp only [len_eq, eq_absorbed, eq_Transcript_cols]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_run
     | with_reducible apply sim_Transcript_unit | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Transcript_callIf {O : Ops R} {x4 : Nat → Bool} :
    SimT (@Transcript.callIf R _ _ O x4) (@Fast.Transcript.callIf R _ _ _ O x4) := by
  unfold Transcript.callIf Fast.Transcript.callIf
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_call
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_put {O : Ops R} {x4 : Option (Lc R)} :
    SimT (@Transcript.put R _ _ O x4) (@Fast.Transcript.put R _ _ _ O x4) := by
  unfold Transcript.put Fast.Transcript.put
  try simp only [len_eq, eq_unitCol, eq_var]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_unit
     | with_reducible apply sim_Transcript_callIf | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Transcript_absorb {O : Ops R} {x4 : Lc R} :
    SimT (@Transcript.absorb R _ _ O x4) (@Fast.Transcript.absorb R _ _ _ O x4) := by
  unfold Transcript.absorb Fast.Transcript.absorb
  try simp only [len_eq, eq_kv]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_panic
     | with_reducible apply sim_Transcript_put | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Transcript_readK {O : Ops R} :
    SimT (@Transcript.readK R _ _ O) (@Fast.Transcript.readK R _ _ _ O) := by
  unfold Transcript.readK Fast.Transcript.readK
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_put
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_boundary {O : Ops R} :
    SimT (@Transcript.boundary R _ _ O) (@Fast.Transcript.boundary R _ _ _ O) := by
  unfold Transcript.boundary Fast.Transcript.boundary
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_callIf
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_room {O : Ops R} {x4 : Nat} :
    SimT (@Transcript.room R _ _ O x4) (@Fast.Transcript.room R _ _ _ O x4) := by
  unfold Transcript.room Fast.Transcript.room
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_callIf
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_eachT {O : Ops R} {x4 : Type} {x5 : Type} {x6 : List x4} {x7 : x4 → T R x5} {x7' : x4 → T R x5} (hx7 : ∀ y0, SimT (x7 y0) (x7' y0)) :
    SimT (@Transcript.eachT R _ _ O x4 x5 x6 x7) (@Fast.Transcript.eachT R _ _ _ O x4 x5 x6 x7') := by
  unfold Transcript.eachT Fast.Transcript.eachT
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush | with_reducible apply hx7
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem readFree_run {O : Ops R} {ι : Type} (l : List ι) (t : Tr R) (s : Sh R) (h : t.slots ≠ [])
    (k : t.slots.length + l.length ≤ 16) :
    seqT (fun _ => Transcript.readK O) l t s = (readFree O l.length t t.id t.slots.length, s) := by
  induction l generalizing t with
  | nil => cases t; simp [seqT, readFree, lit_eq', colsFrom]; rfl
  | cons i l ih =>
    have e : Transcript.readK O t s = (([(unitCol t.id t.slots.length, O.ck 1)], { t with slots := t.slots ++ [none] }), s) := by
      have a : (t.slots.length == 16) = false := by simp at k ⊢; omega
      have b : t.slots.isEmpty = false := by simpa using h
      simp only [Transcript.readK, Transcript.put, Transcript.callIf, Transcript.unit, bind, StateT.bind, a, b, pure, StateT.pure]
      simp [b, StateT.pure, StateT.bind, bind, pure, var]
    have := ih { t with slots := t.slots ++ [none] } (by simp) (by simp at k ⊢; omega)
    simp only [seqT, bind, StateT.bind, e, this, pure, StateT.pure]
    cases t
    simp [readFree, lit_eq', colsFrom, List.replicate_succ, Fast.unitCol, unitCol, Nat.add_assoc]

theorem sim_Transcript_readKs {O : Ops R} {x4 : Nat} : SimT (Transcript.readKs O x4) (Fast.Transcript.readKs O x4) := by
  refine ⟨fun t => ?_⟩
  unfold Fast.Transcript.readKs
  simp only [lit_eq']
  cases h : (Nat.ble (Nat.add t.slots.length x4) 16 && Nat.ble 1 x4)
  · exact (SimT.seqT (fun _ => sim_Transcript_readK) _).at' t
  · have h' : t.slots.length + x4 ≤ 16 ∧ 1 ≤ x4 := by simpa using h
    have e : Transcript.readKs O x4 t = (Transcript.unit t >>= fun id => pure (readFree O x4 t id t.slots.length)) := by
      funext s
      by_cases b : t.slots = []
      · obtain ⟨n, rfl⟩ : ∃ n, x4 = n + 1 := ⟨x4 - 1, by omega⟩
        obtain ⟨cap, msg, icap, src, id, slots, sq, j, called, drawn, log⟩ := t
        subst b
        have := readFree_run (O := O) ((List.range n).map Nat.succ)
          ⟨cap, msg, icap, src, s.units, [none], sq, j, called, drawn, log⟩ { s with units := s.units + 1 } (by simp)
          (by simp at h' ⊢; omega)
        rw [Transcript.readKs, List.range_succ_eq_map, seqT]
        show (match seqT (fun _ => Transcript.readK O) ((List.range n).map Nat.succ)
          ⟨cap, msg, icap, src, s.units, [none], sq, j, called, drawn, log⟩ { s with units := s.units + 1 } with
          | ((r, t), s') => (([(unitCol s.units 0, O.ck 1)] :: r, t), s')) = _
        rw [this, List.length_map, List.length_range]; rfl
      · have := readFree_run (O := O) (List.range x4) t s b (by simpa using h'.1)
        rw [Transcript.readKs, this, List.length_range, Transcript.unit, if_neg (by simpa using b)]; rfl
    rw [e]
    exact Sim.bind sim_Transcript_unit fun _ => Sim.pure _

theorem sim_Transcript_readCalls {O : Ops R} {x4 : Nat} :
    SimT (@Transcript.readCalls R _ _ O x4) (@Fast.Transcript.readCalls R _ _ _ O x4) := by
  unfold Transcript.readCalls Fast.Transcript.readCalls
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_eachT
     | with_reducible apply sim_Transcript_readKs | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem eq_Transcript_joined {O : Ops R} :
    (@Fast.Transcript.joined R _ _ O) = (@Transcript.joined R _ _ O) := by
  delta Fast.Transcript.joined Transcript.joined
  try simp only [eq_joinAt]
  all_goals rfl

theorem sim_Transcript_readE {O : Ops R} :
    SimT (@Transcript.readE R _ _ O) (@Fast.Transcript.readE R _ _ _ O) := by
  unfold Transcript.readE Fast.Transcript.readE
  try simp only [len_eq, eq_Transcript_joined]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_room
     | with_reducible apply sim_Transcript_readKs | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Transcript_readEs {O : Ops R} {x4 : Nat} :
    SimT (@Transcript.readEs R _ _ O x4) (@Fast.Transcript.readEs R _ _ _ O x4) := by
  unfold Transcript.readEs Fast.Transcript.readEs
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readE
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_block {O : Ops R} {x4 : Nat} :
    SimT (@Transcript.block R _ _ O x4) (@Fast.Transcript.block R _ _ _ O x4) := by
  unfold Transcript.block Fast.Transcript.block
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_call
     | with_reducible apply sim_Transcript_readKs | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Transcript_readList {O : Ops R} {x4 : Nat} :
    SimT (@Transcript.readList R _ _ O x4) (@Fast.Transcript.readList R _ _ _ O x4) := by
  unfold Transcript.readList Fast.Transcript.readList
  try simp only [len_eq, eq_Transcript_joined]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_boundary
     | with_reducible apply sim_Transcript_eachT | with_reducible apply sim_Transcript_block
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_readDigests {O : Ops R} {x4 : Nat} :
    SimT (@Transcript.readDigests R _ _ O x4) (@Fast.Transcript.readDigests R _ _ _ O x4) := by
  unfold Transcript.readDigests Fast.Transcript.readDigests
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_boundary
     | with_reducible apply sim_Transcript_eachT | with_reducible apply sim_Transcript_block
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_counter {O : Ops R} :
    SimT (@Transcript.counter R _ _ O) (@Fast.Transcript.counter R _ _ _ O) := by
  unfold Transcript.counter Fast.Transcript.counter
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_panic
     | with_reducible apply sim_Transcript_alloc | with_reducible apply sim_Transcript_run
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_refill {O : Ops R} {x4 : Nat} :
    SimT (@Transcript.refill R _ _ O x4) (@Fast.Transcript.refill R _ _ _ O x4) := by
  unfold Transcript.refill Fast.Transcript.refill
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_call
     | with_reducible apply sim_Transcript_counter | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Transcript_squeeze {O : Ops R} {x4 : Nat} :
    SimT (@Transcript.squeeze R _ _ O x4) (@Fast.Transcript.squeeze R _ _ _ O x4) := by
  unfold Transcript.squeeze Fast.Transcript.squeeze
  try simp only [len_eq, eq_Transcript_cols]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_panic
     | with_reducible apply sim_Transcript_refill | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Transcript_chal {O : Ops R} :
    SimT (@Transcript.chal R _ _ O) (@Fast.Transcript.chal R _ _ _ O) := by
  unfold Transcript.chal Fast.Transcript.chal
  try simp only [len_eq, eq_Transcript_joined]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_squeeze
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_chals {O : Ops R} {x4 : Nat} :
    SimT (@Transcript.chals R _ _ O x4) (@Fast.Transcript.chals R _ _ _ O x4) := by
  unfold Transcript.chals Fast.Transcript.chals
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_chal
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_chalK {O : Ops R} :
    SimT (@Transcript.chalK R _ _ O) (@Fast.Transcript.chalK R _ _ _ O) := by
  unfold Transcript.chalK Fast.Transcript.chalK
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_squeeze
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_grind {O : Ops R} {x4 : Nat} :
    SimT (@Transcript.grind R _ _ O x4) (@Fast.Transcript.grind R _ _ _ O x4) := by
  unfold Transcript.grind Fast.Transcript.grind
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_zeroK
     | with_reducible apply sim_and | with_reducible apply sim_Transcript_panic
     | with_reducible apply sim_Transcript_readK | with_reducible apply sim_Transcript_chalK
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Transcript_callsWith {O : Ops R} {x4 : Type} {x5 : Nat → List (Lc R) → x4 → M R x4} {x5' : Nat → List (Lc R) → x4 → M R x4} {x6 : Bool} {x7 : Nat} {x8 : Nat} {x9 : List (Option (Lc R))} {x10 : Nat → Lc R} {x11 : x4} (hx5 : ∀ y0 y1 y2, Sim (x5 y0 y1 y2) (x5' y0 y1 y2)) :
    Sim (@Transcript.callsWith R _ _ O x4 x5 x6 x7 x8 x9 x10 x11) (@Fast.Transcript.callsWith R _ _ _ O x4 x5' x6 x7 x8 x9 x10 x11) := by
  fun_induction Transcript.callsWith O x5 x6 x7 x8 x9 x10 x11
  all_goals
    unfold Fast.Transcript.callsWith
    try simp +zetaDelta only [*, if_true, if_false, ↓reduceIte, eq_unitCol, eq_var, eq_absorbed]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
       | with_reducible apply sim_unitA | with_reducible apply sim_flushIf | with_reducible apply hx5
       | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
       | apply SimT.mk

theorem sim_Transcript_hashWith {O : Ops R} {x4 : Type} {x5 : Nat → Lc R} {x6 : Nat} {x7 : Lc R} {x8 : List (Option (Lc R))} {x9 : Nat → List (Lc R) → x4 → M R x4} {x9' : Nat → List (Lc R) → x4 → M R x4} {x10 : x4} (hx9 : ∀ y0 y1 y2, Sim (x9 y0 y1 y2) (x9' y0 y1 y2)) :
    Sim (@Transcript.hashWith R _ _ O x4 x5 x6 x7 x8 x9 x10) (@Fast.Transcript.hashWith R _ _ _ O x4 x5 x6 x7 x8 x9' x10) := by
  unfold Transcript.hashWith Fast.Transcript.hashWith
  try simp only [len_eq, eq_add, eq_Transcript_cols]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_panic
     | with_reducible apply sim_Transcript_callsWith | with_reducible apply hx9
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

end Aggregate.Iop.Fidelity.Kernel
