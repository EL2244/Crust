import NistP.Small.A64.Whole
import NistP.Small.Served.Obeys
/-! # The two programs of a method on the AArch64 machine -/
namespace NistP.Small.A64
variable [Routines]
open Isa Isa.Core Isa.X86
variable {env : Env} {p : Program} {C : Curve} {R : ℕ} {X : Format C.p} {U : Setup} {d : Done}

theorem plan_more {p : Program} {U : Setup} {rs a b d e} (h : U.plan p rs a = some d) (k : d.units U.test p b = some e) : U.plan p rs (a ++ b) = some e := by
  unfold Setup.plan at h ⊢
  generalize Done.start _ _ = s at h ⊢
  induction a generalizing s with
  | nil => cases h; exact k
  | cons u a ih =>
    obtain ⟨t, x, y⟩ := Option.bind_eq_some_iff.1 h
    exact Option.bind_eq_some_iff.2 ⟨t, x, ih t y⟩

/-- ECDH (1) and the program for its tables (17) in the mode m: results and refusals, memory and saved registers; on secrets constant time, clearing and the order of DIT;
only instructions that the mode offers; and the run as C calls it. -/
def Plays (env : Env) (p : Program) (F : Field) (C : Curve) (R : ℕ) (X : Format C.p) (D : Dump) (m : Mode) : Prop := ∀ cpu pace, ∀ i ∈ [1, 17], let E := inMode D m.1 cpu pace; let g := call p F (E.run i)
  Keeps env p m.2 g (Promise C E X i) ∧ (g.secret → m.1.testBit 3 → UnderDit env p (aapcs m.2) g true) ∧ Offered env p g m ∧ Serves env p (aapcs m.2) (call p F) C E R X i

theorem plays (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d) {D} {groups : List (List Mode)}
    (h : groups.all fun ms => [1, 17].all (programPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms)) (le : U.le = X.le) (ok : D.Ok C R) :
    ∀ m ∈ groups.flatten, Plays env p U.F C R X D m := fun m hm cpu pace i hi => by
  have lt : i < 100 := by simp at hi; omega
  obtain ⟨ms, a, b⟩ := List.mem_flatten.1 hm
  obtain ⟨k, u, r⟩ := programPasses_sound hl P (List.all_eq_true.1 (List.all_eq_true.1 h ms a) i hi) le ok m b cpu pace
  obtain ⟨f, ⟨⟨c, v, o, t, -⟩, -, off⟩, s⟩ := r lt
  refine ⟨k, u, off, ?_⟩
  simp only [Serves, Dump.runOf, if_pos lt]
  refine ⟨f, ⟨c, ?_, o, t, by omega⟩, s⟩
  have e : (call p U.F ((inMode D m.1 cpu pace).run i)).secret = (D.run i).secret := by simp only [call, inMode, run_with]
  unfold kind at v
  cases z : (D.run i).secret <;> simp only [z, secret, public', if_true, if_false, Bool.false_eq_true] at v
  exacts [.inr ⟨v, by simp [e, z]⟩, .inl v]

end NistP.Small.A64
