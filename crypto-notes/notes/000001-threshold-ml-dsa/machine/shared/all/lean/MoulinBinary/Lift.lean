import MoulinBinary.Held
import MoulinBinary.Steady
import Processor.Image
import Small.LiftRun
/-! A binary that passes the checks carries out its program on the processor model. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir Bridge

variable {ε : Type}
/-- The transducers F of the small machine, followed by the step to what the model shows. -/
def Data.lift (D : Data) (V : Bridge.View) (F : ε → Place → List Nat → Tr) : ε → Processor.Place → List Nat → Tr :=
  Lift.shows V (Lift.op D.T D.image.bytes.toArray) F
/-- The kinds of leakage differ in length, a hash function is known by its name and number of parts, and entries lie below 2^33. -/
def Data.side (D : Data) (entries : List (String × Nat × Nat)) : Bool :=
  2 ≤ D.stack && D.image.hooks.all (fun h => h.2.2 < 30 && Lift.hook D.image.hooks h.2.1 (2 * h.2.2 + 7) == h.1) && entries.all (·.2.1 < 2 ^ 33)
variable {D : Data} {keeps : List (Nat × EntryInfo)} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {S : Source} {code : ε → Proc}
  {bare : ε → Prop} {entries : List (String × Nat × Nat)} {V : Bridge.View}

theorem Data.fine (side : D.side entries = true) (hT : Pair D.T V) : Lift.Fine D.T V (written V.T D.parts D.stack D.hooks entries code) := by
  simp only [Data.side, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at side
  exact ⟨hT, rfl, side.1.1, side.1.2⟩
theorem entry_key (hS : S.Ok) (he : ∀ e, code e ∈ S.E.map (·.2)) (e) : (key (code e).head.name, code e) ∈ S.E := by
  obtain ⟨x, hx, k⟩ := List.mem_map.1 (he e)
  rw [← k, ← hS.keys x (by simp [hx])]; exact hx
theorem Data.written_eq
    (places : S.E.all (fun x => entries.lookup x.2.head.name == (D.keep keeps x.2.head).map fun g => (g.2.1, g.1.w + g.1.w')) = true)
    (m : ∀ e, (key (code e).head.name, code e) ∈ S.E) {U} :
    Lift.binary D.T (written U D.parts D.stack D.hooks entries code) = D.keeping keeps code := by
  unfold Lift.binary written Data.keeping
  dsimp only
  congr 1; funext e
  rw [beq_iff_eq.1 (List.all_eq_true.1 places _ (m e))]
theorem lookup_lt {l : List (String × Nat × Nat)} {p : Nat × Nat → Prop} (h0 : p (0, 0)) (h : ∀ x ∈ l, p x.2) (a) : p ((l.lookup a).getD (0, 0)) := by
  cases z : l.lookup a with
  | none => exact h0
  | some x => obtain ⟨_, _, m, -⟩ := List.lookup_eq_some_iff.1 z; exact h (a, x) (by simp [m])
/-- The binary as it is written down keeps the store, and a calling program exists. -/
theorem placed (hL : Lowers (D.cfg vec)) (hS : S.Ok) (hD : D.Ok vec S) (entryInfos : S.E.all (fun x => D.keepOk keeps x.2) = true)
    (places : S.E.all (fun x => entries.lookup x.2.head.name == (D.keep keeps x.2.head).map fun g => (g.2.1, g.1.w + g.1.w')) = true)
    (small : (D.parts.map (·.1)).sum < 2 ^ 32 ∧ D.stack < 2 ^ 32 ∧ ∀ x ∈ entries, x.2.2 < 2 ^ 32) (he : ∀ e, code e ∈ S.E.map (·.2))
    (ho : ∀ e, onStore true (code e).body = true) (hb : ∀ e, D.endsOk vec (code e) = true ∨ bare e) (side : D.side entries = true)
    (hT : Pair D.T V) : let B := written V.T D.parts D.stack D.hooks entries code
    Processor.InPlace B code bare (D.lift V fun e => D.held keeps vec S (code e)) ∧ ∃ H : Processor.Caller ε, H.Ok B code := by
  have m := entry_key hS he
  refine ⟨Lift.inPlace (D.fine side hT) (D.written_eq places m ▸ holds_of hL hS hD m (fun e => List.all_eq_true.1 entryInfos _ (m e)) ho hb),
    Lift.caller hT rfl (fun e => lookup_lt (p := (·.1 < 2 ^ 33)) (by decide) (fun x k => ?_) _)
      (caller_exists _ code hD.two (unpack_lt _) ⟨length_unpack _ ▸ small.1, small.2.1,
        fun e => lookup_lt (p := (·.2 < 2 ^ 32)) (by decide) small.2.2 _⟩ fun e => ?_)⟩
  · exact of_decide_eq_true (List.all_eq_true.1 (Bool.and_eq_true_iff.1 side).2 x k)
  · have := (hS.entry _ (m e)).2.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with k | k <;> simpa using congrArg List.length k
/-- All statements for a binary as it is written down. -/
theorem held (hL : Lowers (D.cfg vec)) (hS : S.Ok) (hD : D.Ok vec S) (entryInfos : S.E.all (fun x => D.keepOk keeps x.2) = true)
    (places : S.E.all (fun x => entries.lookup x.2.head.name == (D.keep keeps x.2.head).map fun g => (g.2.1, g.1.w + g.1.w')) = true)
    (small : (D.parts.map (·.1)).sum < 2 ^ 32 ∧ D.stack < 2 ^ 32 ∧ ∀ x ∈ entries, x.2.2 < 2 ^ 32) (he : ∀ e, code e ∈ S.E.map (·.2))
    (ho : ∀ e, onStore true (code e).body = true) (hb : ∀ e, D.endsOk vec (code e) = true ∨ bare e)
    (hc : ∀ e, (code e).entryChecked = true) (side : D.side entries = true) (hT : Pair D.T V) :
    HoldsAll (written V.T D.parts D.stack D.hooks entries code) code bare (D.lift V fun e => D.held keeps vec S (code e)) :=
  have ⟨k, x⟩ := placed hL hS hD entryInfos places small he ho hb side hT
  ⟨k, steady k hc, x, served x⟩

end Small
