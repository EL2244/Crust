import NistP.Small.Init.HandedTuned
import NistP.Small.Init.TunedWords
import NistP.Small.Init.Met
import NistP.Small.Init.AnyMet
import NistP.Small.Clang.Neon521AnyPeer
import NistP.Small.Whole.Mulx384At65538
/-! # The premises of the statements on a curve with routines hold together -/
namespace NistP.Small.Init
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep
set_option maxRecDepth 100000

theorem met_by {C : Curve} {D : Dump} {X : Format C.p} {env p A call run st R wide all now paces w head known P0 P1 P3} (c : laid D) (sz : D.form.size = C.bytes) (t : 32 ≤ C.bytes ∧ C.bytes ≤ 72) (un : unshifted D ≤ D.form.size)
    (a : Joined env p A call run st C X D wide all now) (b : ∀ i ∈ [0, 1, 3], Prep.Joined env p A call run st C X D i wide all now) (h : Makes C X D P0 head known) (k : Prepares C X D P1 0) (q : Prepares C X D P3 3) :
    ∀ _ : Routines, Text.JoinedAt env p A call C (D.chosen w) R X wide paces ∧ Text.JoinedAny env p A call C (D.chosen w) (D.chosen w) R X wide paces → Met C (D.chosen w) R X 6 ∧ AnyMet.MetAny C (D.chosen w) R X := by
  obtain ⟨-, g, -, h0⟩ := a
  obtain ⟨-, g1, -, -, h1⟩ := b 0 (by decide)
  obtain ⟨-, g3, -, -, h3⟩ := b 3 (by decide)
  have m : MakesWith _ C X (D.chosen w) P0 head known := h0 (fun _ _ => []) 0 _ _ _ h
  have k : PreparesWith _ C X (D.chosen w) P1 0 := h1 (fun _ _ => []) 0 _ k
  have q : PreparesWith _ C X (D.chosen w) P3 3 := h3 (fun _ _ => []) 0 _ q
  rintro _ ⟨⟨-, g', -, e⟩, -, g'', -, e'⟩
  have e' := e' (fun _ _ => .replicate memoryWords 0) 0 (fun _ _ => List.length_replicate ..)
  exact ⟨⟨_, fun P a n ha z => happens (D := D.chosen w) c sz t m k (fun _ => ⟨_, _, q⟩) ha (e (fun _ _ => .replicate memoryWords 0) 0 (fun _ _ => List.length_replicate ..) P a n z)⟩,
    _, _, e'.1, fun P a short ha sh z => AnyMet.happensAny (D := D.chosen w) c sz t un m k q ha sh (e'.2 P a short z)⟩

/-- STATUS: witness: with the routines of cpu 65538 over mulx384, the premises of the theorems on the six functions hold together. -/
theorem met_tuned_mulx384 : ∃ _ : Routines, Wholes P384 (Text.Mulx384.Tuned.dump 65538).consts ∧ Met P384 (Text.Mulx384.Tuned.dump 65538) (2 ^ (64 * 6) : ℕ) formatMulx384 6 ∧ AnyMet.MetAny P384 (Text.Mulx384.Tuned.dump 65538) (2 ^ (64 * 6) : ℕ) formatMulx384 :=
  let ⟨_, hl, _⟩ := Across.met_x86
  let ⟨T, W, J⟩ := Text.joined_mulx384_65538 hl
  ⟨T, W, met_by (all_laid Seam.Mulx384.D (by simp [dumps]) Seam.Mulx384.D.constants) (by kernel_decide) (by decide +kernel) (by kernel_decide) (joined_mulx384 hl 65538) (Prep.joined_mulx384 hl 65538)
    Mulx384.Any.init65538_0 Clang.Mulx384.any_key_2_0 Clang.Mulx384.any_peer_2_0 T J⟩

/-- STATUS: witness: with the routines of cpu 65924 over neon521, the premises of the theorems on the six functions hold together. -/
theorem met_tuned_neon521 : ∃ _ : Routines, Wholes P521 (Text.Neon521.Tuned.dump 65924).consts ∧ Met P521 (Text.Neon521.Tuned.dump 65924) (2 ^ (64 * 9) : ℕ) neon521 6 ∧ AnyMet.MetAny P521 (Text.Neon521.Tuned.dump 65924) (2 ^ (64 * 9) : ℕ) neon521 :=
  let ⟨_, hl, _⟩ := Across.met_a64 _ (.head _)
  let ⟨T, W, J⟩ := Text.tuned_neon521_65924 hl
  ⟨T, W, met_by (all_laid Seam.Neon521.D (by simp [dumps]) _) (by kernel_decide) (by decide +kernel) (by kernel_decide) (joined_neon521 hl 65924 0 (.head _)) (Prep.joined_neon521 hl 65924 0 (.head _))
    ((any_neon521 65924).2 _ _ Neon521.Any.init65924_3) ((any_neon521 65924).1 _ Clang.Neon521.any_key_260_0) ((any_neon521 65924).1 _ Clang.Neon521.any_peer_260_0) T (J 65924 0 (.head _))⟩

/-- STATUS: the statement on public_key is false of the C over a curve with a wrong word CHOICE, which refuses all keys, though the routines meet their premise. -/
theorem tuned_refusing_fails : ∃ _ : Routines, Wholes P384 (Text.Mulx384.Tuned.dump 65538).consts ∧
    ¬ AnswersOver P384 (Text.Mulx384.Tuned.dump 65538) (2 ^ (64 * 6) : ℕ) formatMulx384 Text.Mulx384.Tuned.wrong65538 0 0 :=
  let ⟨T, W, m, _⟩ := met_tuned_mulx384
  ⟨T, W, m.refusing (by decide) fun Y m args x a b c d => (Text.Mulx384.Tuned.refused65538 (0, 0) (.head _) Y m args x a b c d).mono
    fun _ _ ⟨p, q, y, e, z⟩ => ⟨p, q, y, by rw [e]; simp [show (Text.untouched (Text.Mulx384.Tuned.dump 65538) 0).outs.getLast? = some (.c 1) by simp [Text.untouched], Fn.eval, Atom.eval], z⟩⟩

/-- STATUS: `JoinedAny.saved` applies to the joins with routines; here to one on each architecture. -/
theorem saved_tuned {env : Isa.Core.Env} : (Isa.Core.Loaded env X86.machine → ∃ _ : Routines, Wholes P384 (Text.Mulx384.Tuned.dump 65538).consts ∧ SavedAny env X86.machine sysV (X86.call X86.machine (X86.field "mulx384")) P384
      (Text.Mulx384.Tuned.dump 65538) (Text.Mulx384.Tuned.dump 65538) (2 ^ (64 * 6) : ℕ) formatMulx384 (X86.Routine.pacesAt (Text.Mulx384.Tuned.dump 65538) 0 0)) ∧
    (Isa.Core.Loaded env A64.machine → ∃ _ : Routines, Wholes P521 (Text.Neon521.Tuned.dump 65924).consts ∧ ∀ cpu, ∀ dit ∈ [0, 1], SavedAny env A64.machine (A64.aapcs dit) (A64.call A64.machine A64.field521) P521
      ((Text.Neon521.dump cpu).chosen ((Text.Neon521.Tuned.head 65924).getD 169 0)) (Text.Neon521.Tuned.dump 65924) (2 ^ (64 * 9) : ℕ) neon521 pacesOf) :=
  ⟨fun hl => let ⟨T, W, J⟩ := Text.joined_mulx384_65538 hl; ⟨T, W, J.2.saved ⟨_, rfl, rfl⟩ (List.all_eq_true.1 all_below _ (by simp))⟩,
    fun hl => let ⟨T, W, J⟩ := Text.tuned_neon521_65924 hl; ⟨T, W, fun cpu dit h => (J cpu dit h).2.saved ⟨_, rfl, (key_onCpu ..).trans (key_onCpu ..).symm⟩ (List.all_eq_true.1 all_below _ (by simp))⟩⟩

end NistP.Small.Init
