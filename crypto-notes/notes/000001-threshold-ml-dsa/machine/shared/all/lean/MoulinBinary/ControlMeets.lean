import MoulinBinary.ControlTwinX64
import MoulinBinary.ControlTwinA64
import MoulinBinary.Lift
import MoulinBinary.ShownOf
import MoulinBinary.Wide
import MoulinBinary.BinKit
import Small.X64Fast
import Small.A64Fast
/-! The binaries of the small program meet the statements on all ready calls. -/
namespace Threshold.Processor.Control.Twin
open Lang
open Small (Source Data EntryInfo held wide_lowers lanedM)

def src : Source := ⟨[(key "small", prog ())], [], []⟩
theorem src_ok : src.Ok := src.ok_of (by decide +kernel) rfl (by decide +kernel) nofun rfl rfl rfl
/-- For one transducer, B meets HoldsAll and the other statements that Fails names, whether or not the entry is for empty stores. -/
def Meets (B : Binary Unit) (p : Unit → Proc) : Prop := ∃ F, ∀ bare : Unit → Prop,
  HoldsAll B p bare F ∧ EndsInPlace B p bare F ∧ ShownIn B p bare F ∧ EndsShown B p bare F ∧ EndsSteady B p bare
/-- The checks that the binaries of the protocol pass. -/
def checks (D : Data) (keeps : List (Nat × EntryInfo)) (entries : List (String × Nat × Nat)) : Prop :=
  (D.fnOk D.wide src (key "small") = true ∧ D.restOk src [key "small"] = true ∧ D.entryInfoOk (prog ()) = true ∧ D.keepOk keeps (prog ()) = true ∧
    D.endsOk D.wide (prog ()) = true) ∧ (entries.lookup "small" == (D.keep keeps (prog ()).head).map fun g => (g.2.1, g.1.w + g.1.w')) = true ∧
    D.hooks.isEmpty = true ∧ D.side entries = true ∧ (D.parts.map (·.1)).sum < 2 ^ 32 ∧ D.stack < 2 ^ 32 ∧ ∀ x ∈ entries, x.2.2 < 2 ^ 32
instance (D keeps entries) : Decidable (checks D keeps entries) := by unfold checks; infer_instance
theorem meets {D keeps entries V} (h : checks D keeps entries) (hT : Small.Bridge.Pair D.T V) :
    Meets (written V.T D.parts D.stack D.hooks entries prog) prog := by
  obtain ⟨⟨a, b, c, d, e⟩, f, g, y, s⟩ := h
  have ok : D.Ok D.wide src := D.ok_with _ src (hT.imp (·.1) (·.1)) [[key "small"]] (by simpa using a) rfl b (by rw [List.isEmpty_iff.1 g]; rfl) rfl (by simpa [src] using c)
  have p : ∀ e, (prog e).entryChecked = true := fun () => by decide
  refine ⟨D.lift V fun e => D.held keeps D.wide src (prog e), fun bare => ?_⟩
  have k := held (code := prog) (bare := bare) (wide_lowers (D.cfg fun _ => none) lanedM) src_ok ok (by simpa [src] using d) (Bool.and_eq_true_iff.2 ⟨f, rfl⟩) s
    (fun _ => List.mem_cons_self) (fun _ => rfl) (fun _ => .inl e) p y hT
  exact ⟨k, Free.endsInPlace k.1, shown_in k.1 p, Free.endsShown k.1 (shown_in k.1 p), Free.endsSteady k.1 k.2.1⟩

namespace X
def data : Data := ⟨Small.X64.fast, true, parts, 512, [],
  [(1, ⟨0, 40, 16, 128, false⟩), (2, ⟨176, 40, 16, 128, false⟩), (3, ⟨336, 40, 16, 128, false⟩), (key "small", ⟨496, 384, 24, 1024, true⟩)],
  [(1, ⟨0, 41, 0⟩), (2, ⟨1, 37, 0⟩), (3, ⟨2, 37, 0⟩), (key "small", ⟨3, 37, 0x02001a000000000000000000010003000100000001000100050006⟩)],
  [(key "small", ⟨4, 125, 0, 384⟩)], [], [(key "small", 112)]⟩
def keeps : List (Nat × EntryInfo) := [(key "small", ⟨5, 88, 0, 384⟩)]
theorem checked : checks data keeps entries := by decide +kernel
theorem holds : Meets binary prog := meets (V := Small.X64.full) checked (.inl ⟨Small.X64.fast_eq, rfl⟩)
end X

namespace A
def data : Data := ⟨Small.A64.fast, false, parts, 512, [],
  [(1, ⟨0, 40, 16, 128, false⟩), (2, ⟨256, 40, 16, 128, false⟩), (3, ⟨496, 40, 16, 128, false⟩), (key "small", ⟨736, 384, 32, 1024, true⟩)],
  [(1, ⟨0, 61, 0⟩), (2, ⟨1, 57, 0⟩), (3, ⟨2, 57, 0⟩), (key "small", ⟨3, 33, 0x020012000000000000000000010003000100000001000100030006⟩)],
  [(key "small", ⟨4, 152, 0, 384⟩)], [], [(key "small", 112)]⟩
def keeps : List (Nat × EntryInfo) := [(key "small", ⟨5, 115, 0, 384⟩)]
theorem checked : checks data keeps entries := by decide +kernel
theorem holds : Meets binary prog := meets (V := Small.A64.view) checked (.inr ⟨Small.A64.fast_eq, rfl⟩)
end A

end Threshold.Processor.Control.Twin
