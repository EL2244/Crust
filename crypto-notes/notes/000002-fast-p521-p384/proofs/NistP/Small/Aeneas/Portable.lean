import NistP.Small.Aeneas.Fields
import NistP.Small.Aeneas.P384
import NistP.Small.Aeneas.P521
import NistP.Small.Aeneas.Portable.Run
import NistP.Small.Aeneas.Portable.Checks
/-! # The portable machine obeys -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp

open Port

instance (C D L R) : Decidable (Static C D L R) := by unfold Static; infer_instance

theorem Port.Static.cpu {C D L R} (s : Static C D L R) (cpu) : Static C (forCpu D cpu) L R := by
  obtain ⟨a, b, c, d, e, ⟨f, g⟩, ⟨h, i⟩, j⟩ := s
  have k (c) (hc : c < 80) : (forCpu D cpu).constants[c]? = D.constants[c]? := by simp [forCpu, List.getElem?_set_ne (show 129 ≠ c by omega), List.getElem?_set_ne (show 119 ≠ c by omega), List.getElem?_set_ne (show 109 ≠ c by omega)]
  exact ⟨a, by simpa [forCpu] using b, c, d, e, ⟨f, Slots.congr (fun c _ => k c (by omega)) g⟩, ⟨h, Slots.congr (fun c _ => by simpa using k (40 + c) (by omega)) i⟩, j⟩

instance (D) : Decidable (Port.Plain D) := by unfold Port.Plain; infer_instance

theorem unchosen {D : Dump} (h : D.choice = 0 ∧ D.constants.set 169 0 = D.constants) : D.chosen 0 = D := by
  obtain ⟨a, b⟩ := h
  rw [Dump.chosen, b, ← a]

theorem dump384 (cpu) : (kit384 cpu .P384).D = forCpu Lit.portable384 cpu := by
  simp only [kit384, show setOf .P384 cpu = 0 by simp [setOf], show choiceOf false 0 = 0 from rfl, unchosen (D := Lit.portable384) (by decide +kernel)]
theorem dump521 (cpu) : (kit521 cpu .P521).D = forCpu Lit.portable521 cpu := by
  simp only [kit521, show setOf .P521 cpu = 0 by simp [setOf], show choiceOf true 0 = 0 from rfl, unchosen (D := Lit.portable521) (by decide +kernel)]

theorem total384 : Total p384.P384.Insts.FastpWordsElement6 format384 (C := P384) :=
  ⟨fun w => by
    show p384.P384.Insts.FastpWordsElement6.set w ⦃ _ ⦄
    apply spec_mono (array_spec _ _ _ _ _ (fun _ (_ : U64) => True) (by simp [core.default.DefaultU64]) fun i hi => spec_mono (F521.index_z w i (by scalar_tac)) fun _ _ => trivial)
    exact fun r _ => .inr (by simp [wl]),
    fun a _ => spec_mono (F384.get_spec a) fun _ _ => trivial⟩
theorem total521 : Total p521.P521.Insts.FastpWordsElement9 format521 (C := P521) :=
  ⟨fun w => spec_mono (F521.set_any w) fun _ => .inl, fun a h => h.elim (fun ⟨v, r⟩ => spec_mono (arith521.get a v r) fun _ _ => trivial) (by simp [wl])⟩

theorem portable384 (cpu) (ok : (kit384 cpu .P384).D.Fine P384 (2 ^ 384)) : Obeys P384 (kit384 cpu .P384).D format384 words.run384 [119] := by
  rw [dump384] at ok ⊢
  have pl : Port.Plain Lit.portable384 := by decide +kernel
  have z : (forCpu Lit.portable384 cpu).method = 0 := show Lit.portable384.method = 0 by decide +kernel
  exact obeys arith384 total384 (fun _ _ _ h => h.2) (Static.cpu (R := 2 ^ 384) (by decide +kernel) cpu) (.plain ⟨ok, pl.1, pl.2.1, pl.2.2.2.2⟩) pl (absurd z) (fun i h => runs384 cpu i (h.resolve_right fun c => c.1 z)) (writers384 cpu)
theorem portable521 (cpu) (ok : (kit521 cpu .P521).D.Fine P521 (2 ^ 576)) : Obeys P521 (kit521 cpu .P521).D format521 words.run521 [119] := by
  rw [dump521] at ok ⊢
  have pl : Port.Plain Lit.portable521 := by decide +kernel
  have z : (forCpu Lit.portable521 cpu).method = 0 := show Lit.portable521.method = 0 by decide +kernel
  exact obeys arith521 total521 (fun _ _ _ h => h.2) (Static.cpu (R := 2 ^ 576) (by decide +kernel) cpu) (.plain ⟨ok, pl.1, pl.2.1, pl.2.2.2.2⟩) pl (absurd z) (fun i h => runs521 cpu i (h.resolve_right fun c => c.1 z)) (writers521 cpu)

theorem run_eq (f : field.Field) : system.Field.run f = match f.kind with
    | .P384 => words.run384 | .P521 => words.run521 | k => arch.assembly.machine k := by
  funext p m t i o; unfold system.Field.run; cases f.kind <;> first | rfl | simp only [other.clear_x18, bind_tc_ok]

end NistP.Small.Aeneas
