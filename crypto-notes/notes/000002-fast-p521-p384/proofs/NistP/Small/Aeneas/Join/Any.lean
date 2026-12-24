import NistP.Small.Aeneas.Join.Served
import NistP.Kernel.Generalise
/-! # The theorems on the builds hold for all values of the unknowns, and their premises are met together -/
namespace NistP.Small.Aeneas.Join

open _root_.Aeneas _root_.Aeneas.Std fastp Isa Isa.Core Isa.X86
set_option exponentiation.threshold 700
set_option maxRecDepth 100000
set_option Elab.async false in
generalise crate_portable crate_x86 crate_a64

/-- `Works`, in the build with these values. -/
abbrev WorksIn := @Any.NistP.Small.Aeneas.Works

/-- STATUS: at the opaque constants, the copies of the exported functions are the functions. -/
theorem copies : let o := arch.offered; let m := arch.assembly.machine; let l := system.line; let d := arch.mode; let t := @arch.code
    @Any.fastp.curve.Curve.new o m l d t = @curve.Curve.new ∧ @Any.fastp.curve.Curve.public_key o m l d t = @curve.Curve.public_key ∧ @Any.fastp.curve.Curve.ecdh o m l d t = @curve.Curve.ecdh ∧
    @Any.fastp.curve.Curve.sign o m l d t = @curve.Curve.sign ∧ @Any.fastp.curve.Curve.verify o m l d t = @curve.Curve.verify ∧
    @Any.fastp.curve.Curve.prepare_key o m l d t = @curve.Curve.prepare_key ∧ @Any.fastp.curve.Curve.verify_prepared o m l d t = @curve.Curve.verify_prepared ∧
    @Any.fastp.curve.Curve.prepare_peer o m l d t = @curve.Curve.prepare_peer ∧ @Any.fastp.curve.Curve.ecdh_prepared o m l d t = @curve.Curve.ecdh_prepared := by refls

set_option maxHeartbeats 400000 in
theorem answers_iff {C} (K : Kit C) {L} (c : curve.Curve L) : Any.NistP.Small.Aeneas.Answers arch.offered arch.assembly.machine system.line arch.mode (@arch.code) K c ↔ Answers K c := by
  obtain ⟨-, e1, e2, e3, e4, e5, e6, e7, e8⟩ := copies
  exact    ⟨@Any.NistP.Small.Aeneas.Answers.rec _ _ _ _ _ C K L c (fun _ => Answers K c) fun a b c d e f g h => by
      rw [e1] at a; rw [e2] at b; rw [e3] at c; rw [e4] at d; rw [e5] at e; rw [e6] at f; rw [e7] at g; rw [e8] at h; exact ⟨a, b, c, d, e, f, g, h⟩,
    fun ⟨a, b, c', d, e, f, g, h⟩ => by
      rw [← e1] at a; rw [← e2] at b; rw [← e3] at c'; rw [← e4] at d; rw [← e5] at e; rw [← e6] at f; rw [← e7] at g; rw [← e8] at h
      exact @Any.NistP.Small.Aeneas.Answers.mk _ _ _ _ _ C K L c a b c' d e f g h⟩

/-- STATUS: and `WorksIn` is `Works`. -/
theorem works_iff (cpu) : WorksIn arch.offered arch.assembly.machine system.line arch.mode (@arch.code) cpu ↔ Works cpu := by
  have e : let o := arch.offered; let m := arch.assembly.machine; let l := system.line; let d := arch.mode; let t := @arch.code
      Any.NistP.Small.Aeneas.at384 o m l d t = at384 ∧ Any.NistP.Small.Aeneas.at521 o m l d t = at521 ∧ @Any.NistP.Small.Aeneas.Makes o m l d t = @Makes := by refls
  unfold WorksIn Any.NistP.Small.Aeneas.Works Works
  rw [e.1, e.2.1, e.2.2]
  simp only [answers_iff]

/-- STATUS: `crate_portable` for the value 0, whatever the machines, addresses, modes and words of code are. -/
theorem any_portable (m l d t cpu) : WorksIn 0#u32 m l d t cpu := Any.NistP.Small.Aeneas.crate_portable _ m l d t rfl cpu

theorem together86 : ∃ env, ∃ m : field.Kind → Mach, Loaded env X86.machine ∧ ∀ cpu : ℕ, ∀ x ∈ kinds86, Extern env X86.machine [sysV] (entry86 X86.machine x.1) (stack86 cpu) (m x.2) := by
  obtain ⟨env, hl, h⟩ := met86
  choose run h using h
  let m (k : field.Kind) := run (entry86 X86.machine (match k with
      | .Ifma384 => "ifma384" | .Narrow384 => "ifma128384" | .Narrow521 => "ifma128521" | .Open384 => "open384" | .Avx2384 => "avx2384" | .Mulx384 => "mulx384" | .Ifma521 => "ifma521" | .Avx2521 => "avx2521" | _ => "mulx521"))
  have e : ∀ x ∈ kinds86, Extern env X86.machine [sysV] (entry86 X86.machine x.1) (stack86 65536) (m x.2) := by
    simp only [m, kinds86, List.forall_mem_cons, h, List.not_mem_nil, false_imp_iff, implies_true, and_self]
  exact ⟨env, m, hl, fun cpu x hx => (e x hx).less (by unfold stack86; omega) (by unfold stack86; cases cpu.testBit 16 <;> decide) (by unfold stack86; cases cpu.testBit 16 <;> decide)⟩

/-- STATUS: the premises of `crate_x86` hold together, for the value 35, all eight fields, the machine for public numbers and one place of the text. -/
theorem any_x86 : ∃ env m, Loaded env X86.machine ∧ (∀ x ∈ kinds86, Extern env X86.machine [sysV] (entry86 X86.machine x.1) (stack86 65536) (m x.2)) ∧ ∀ l d t cpu, WorksIn 35#u32 m l d t cpu :=
  let ⟨env, m, hl, e⟩ := together86
  ⟨env, m, hl, e _, fun l d t cpu => Any.NistP.Small.Aeneas.Join.crate_x86 _ m l d t rfl hl cpu fun x hx _ => e _ x hx⟩

theorem together64 : ∃ env, ∃ m : field.Kind → Mach, Loaded env A64.machine ∧ ∀ cpu : ℕ, ∀ x ∈ kinds64, Extern env A64.machine abis (entry64 A64.machine x.2.1) (stack64 cpu) (m x.2.2) := by
  obtain ⟨env, hl, h⟩ := met64 _ (.head _)
  choose run _ h using h
  let m (k : field.Kind) := run (entry64 A64.machine (match k with
      | .Sve384 => A64.field384s | .Words384 => A64.field384w | .Neon384 => A64.field384 | .Sve521 => A64.field521s | _ => A64.field521))
  have e : ∀ x ∈ kinds64, Extern env A64.machine abis (entry64 A64.machine x.2.1) (stack64 65536) (m x.2.2) := by
    simp only [m, kinds64, List.forall_mem_cons, h, List.not_mem_nil, false_imp_iff, implies_true, and_self]
  exact ⟨env, m, hl, fun cpu x hx => (e x hx).less (by unfold stack64; omega)
    (Nat.add_le_add_right (Nat.add_le_add_right (by unfold deep64; cases cpu.testBit 16 <;> decide) _) _)
    (by rw [stack64, stack64, Nat.add_sub_add_right, Nat.add_sub_add_right]; unfold deep64; cases cpu.testBit 16 <;> decide)⟩

/-- STATUS: the same for `crate_a64`, the value 2052 and five fields. -/
theorem any_a64 : ∃ env m, Loaded env A64.machine ∧ (∀ x ∈ kinds64, Extern env A64.machine abis (entry64 A64.machine x.2.1) (stack64 65536) (m x.2.2)) ∧ ∀ l d t cpu, WorksIn 2052#u32 m l d t cpu :=
  let ⟨env, m, hl, e⟩ := together64
  ⟨env, m, hl, e _, fun l d t cpu => Any.NistP.Small.Aeneas.Join.crate_a64 _ m l d t rfl hl cpu fun x hx _ => e _ x hx⟩

/-! ## `Obeys`, and so `Extern`, refuses wrong stand-ins -/

def filled (D : Dump) : List U64 := (D.constants ++ List.replicate (7704 - D.constants.length) 0).map fun n => ⟨.ofNat 64 n⟩
def fills (D : Dump) : Bool := (filled D).length == 7704 && D.constants.isPrefixOf (nl (filled D)) && ((filled D)[119]!).val < 16 && 1 ≤ D.form.size

theorem reads_first {C D X run free} (f : fills D) (o : Obeys C D X run free) : ∃ p m t out, ∀ (x : U8) b, run p m t (.from [x] (by scalar_tac), b) out ⦃ y => slotOf y.2.1 19 = x.val ⦄ := by
  simp only [fills, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at f
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := f
  have z : 0 ∈ D.highs 100 := by simp [Dump.highs]
  refine ⟨.from [12452098#u64, 0#u64] (by scalar_tac), .from (filled D) a, .from [] (by simp), .from [] (by simp), fun x u => WP.spec_mono (o.digest 1 d 0 z _ _ _ _ u _ ⟨?_, ⟨fun c h _ => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩) fun y h => ?_⟩
  · simp only [Slice.from_val]; exact List.prefix_rfl
  · erw [Std.Array.from_val]; obtain ⟨t, e⟩ := b; rw [← e, List.getElem?_append_left h]
  · exact Nat.div_eq_of_lt ((Std.Array.from_val (filled D) (n := 7704#usize) a).symm ▸ c)
  · exact Nat.zero_le _
  · simp [Slice.length, digestRun]
  · exact Nat.zero_le _
  · simp [Slice.length, digestRun]
  · simpa [bl, beNat] using h.1

/-- STATUS: a stand-in that does not return, ignores its first input or takes its inputs in the other order does not obey. -/
theorem refused {C D X run free} (f : fills D) (o : Obeys C D X run free) :
    (¬ ∀ p m t i out, run p m t i out = .div) ∧ (¬ ∀ p m t a a' b out, run p m t (a, b) out = run p m t (a', b) out) ∧ ¬ ∀ p m t a b out, run p m t (a, b) out = run p m t (b, a) out := by
  obtain ⟨p, m, t, out, h⟩ := reads_first f o
  let t' : Slice U8 := out
  have two (a b) (e : run p m t (.from [0#u8] (by scalar_tac), a) out = run p m t (.from [1#u8] (by scalar_tac), b) out) : False := by
    obtain ⟨y, e0, q0⟩ := WP.spec_imp_exists (h 0#u8 a)
    obtain ⟨z, e1, q1⟩ := WP.spec_imp_exists (h 1#u8 b)
    obtain rfl := Result.ok_injective (e0.symm.trans (e.trans e1))
    exact absurd (q0.symm.trans q1) (by decide)
  exact ⟨fun d => two t' t' ((d ..).trans (d ..).symm), fun d => two t' t' (d ..), fun d => two _ _ (d ..)⟩

/-- STATUS: so `Extern` fails for a stand-in that ignores its first input, shown at one entry of each text. -/
theorem extern_refuses {env run} : (Loaded env X86.machine → Extern env X86.machine [sysV] (entry86 X86.machine "ifma521") (stack86 1) run → ¬ ∀ p m t a a' b out, run p m t (a, b) out = run p m t (a', b) out) ∧
    (Loaded env A64.machine → Extern env A64.machine abis (entry64 A64.machine A64.field521) (stack64 4) run → ¬ ∀ p m t a a' b out, run p m t (a, b) out = run p m t (a', b) out) :=
  ⟨fun hl ext => (refused (by decide +kernel) (served86 (D := Lit.ifma521) (cpu := 1) (c := choiceOf true 0) false (by kernel_decide) (fit_ifma521 0 (.head _)) (no_own (env := env) (f := "ifma521") (R := 2 ^ 576) (X := X86.formatIfma521)).2
      (X86.Routine.lower (X86.serves_ifma521 hl) (X86.signs_ifma521 hl) (X86.digested_ifma521 hl)) nofun (fun v h => X86.cleans_ifma521 hl v (h.resolve_right nofun)) no_own.1 (@X86.stepped_ifma521 .none _ hl) ext)).2.1,
    fun hl ext => (refused (by decide +kernel) (served64 (D := Lit.neon521) (cpu := 4) (c := choiceOf true 0) (s := 16384) (by decide) (by kernel_decide) (fit_neon521 0 (.head _))
      (fun _ hd => A64.serves_neon521 hl 4 hd 0) (fun _ hd => A64.cleans_neon521 hl 4 hd 0) no_own64 (A64.stepped_neon521 hl 4) ext)).2.1⟩

end NistP.Small.Aeneas.Join
