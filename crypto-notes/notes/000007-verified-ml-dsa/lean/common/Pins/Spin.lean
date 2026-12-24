import Pins.SpinDef
import Pins.Layout
import Small.LiftShell
import Runs.Finite
import Signer.Stmt
import OnProgram.Static
/-! The binary that never returns has no run, and it loses the game. -/
namespace MlDsa.Pins
open Skel Skel.Dist Lang Processor Orc Signer Isa.Core
open OnProgram (entry)

theorem no_run {c : Processor.Call} {O s l} (a : s.rip.toNat ≠ c.P.back) (b : c.move O s = some (l, s)) : ¬ ∃ u, c.Runs O s u := by
  intro ⟨u, r⟩
  induction r with
  | back e => exact a e
  | stuck _ e => rw [b] at e; cases e
  | step _ e _ ih => rw [b] at e; cases e; exact ih a b
theorem spins {ε : Type} {i code e P ins junk ideal O s} (r : ((spin ε i).call code e P ins junk ideal).Ready s ins) :
    ¬ ∃ u, ((spin ε i).call code e P ins junk ideal).Runs O s u := by
  generalize hc : (spin ε i).call code e P ins junk ideal = c at r
  have he : c.entry = 0 ∧ c.I.hooks = [] ∧ c.T = (spin ε i).T ∧ c.I.bytes = (spin ε i).I.bytes := by subst hc; cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have len : 4 ≤ c.I.bytes.length := by rw [he.2.2.2]; cases i <;> (simp only [spin]; decide)
  have st : s.rip.toNat = c.P.code := by rw [r.start, he.1]; rfl
  have far : ∀ a ∈ c.P.back :: c.P.shell.drop 1, a ≠ s.rip.toNat := fun a ha h => by
    have := r.outside.2 a ha
    simp only [apart] at *; omega
  have no : (c.P.shell.drop 1).idxOf? s.rip.toNat = none := List.idxOf?_eq_none_iff.2 fun m => far _ (List.mem_cons_of_mem _ m) rfl
  have m : ∀ k < c.I.bytes.length, s.mem (s.rip + .ofNat 64 k) = .ofNat 8 (c.I.bytes.getD k 0) := fun k h => by
    have := congrArg (·.getD k 0) r.image.1
    simp only [bytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some] at this ⊢
    rw [← this, ← st, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]
  have f : ∃ (ins : Instr) (n : Nat), n ≤ 4 ∧ (c.T.fetch s.mem).code s.rip = some (ins, s.rip + .ofNat 64 n) ∧
      sem (ins.seenBy Machine.observer) = some { next := .jump (.add .next (.c (-.ofNat 64 n))) } ∧
      (Machine.listed ins = true ∧ ∀ w, Machine.plain ins w = true) ∧ ∀ e u, Machine.shadow ins e u s = s.reg Machine.parity := by
    rw [he.2.2.2] at m
    rw [he.2.2.1]
    cases i
    · refine ⟨Isa.X86.Dec.sI .jmp [.rel (-2)], 2, by decide, ?_, by decide +kernel, ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
      show (Isa.X86.decode (s.mem.bytes s.rip 15)).map _ = _
      rw [show s.mem.bytes s.rip 15 = (List.range 15).map fun k => .ofNat 8 ((spin ε false).I.bytes.getD k 0) from
        List.map_congr_left fun k y => m k (Nat.lt_succ_of_lt (List.mem_range.1 y)),
        show Isa.X86.decode _ = some (Isa.X86.Dec.sI .jmp [.rel (-2)], 2) from by simp only [spin]; decide +kernel]
      rfl
    · refine ⟨{ mn := .a .b, ops := [.rel (-4)] }, 4, by decide, ?_, by decide +kernel, ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
      have a : s.rip.toNat % 4 = 0 := by have := r.image.2; omega
      have z : s.mem s.rip = 0 := by simpa [spin] using m 0 (show 0 < 4 by decide)
      simp only [spin, Machine.a64, Isa.A64.fetch, a, if_true, z, show s.mem (s.rip + 1) = 0 from m 1 (show 1 < 4 by decide),
        show s.mem (s.rip + 2) = 0 from m 2 (show 2 < 4 by decide), show s.mem (s.rip + 3) = 0x14 from m 3 (show 3 < 4 by decide)]
      rw [show Isa.A64.decode _ = some { mn := .a .b, ops := [.rel (-4)] } from by decide +kernel]
      rfl
  obtain ⟨ins, n, hn, f, g, li, sd⟩ := f
  have k : Isa.stepM c.T.fetch Machine.observer (c.junk s).reg s = some (s, ⟨s.rip, 0, 0, false, []⟩) := by
    simp [Isa.stepM, Isa.Core.step, Env.seenBy, f, g, Micro.step, setAll, E.add, E.op2, E.c, E.eval, Src.eval, Isa.Op.eval, BitVec.add_assoc, BitVec.add_right_neg]
  refine no_run (l := [.leak [s.rip.toNat, 0, 0, 0]]) (fun h => far _ List.mem_cons_self h.symm) ?_
  unfold Call.move
  rw [no, he.2.1]
  show c.step s = _
  have := Control.offset s.rip n
  simp only [Call.step, Machine.Target.step, f, k, guard, Option.bind_eq_bind, Option.bind_some]
  rw [if_pos ⟨⟨li.1, li.2 _⟩, Control.inside_iff.2 ⟨_, List.mem_cons_self, by dsimp only; omega⟩, by simp [Machine.Rights.allow], by simp [Machine.Target.keeps]⟩, sd,
    show (fun l => if l = Machine.parity then s.reg Machine.parity else s.reg l) = s.reg from funext fun l => by split <;> simp [*]]
  rfl

theorem endless : ∀ i, let B := fun _ : Unit => spin Entry i
    (Plays B entry (Finite.calls B entry) ∧ Strict B entry (Finite.calls B entry)) ∧ ∃ H, unfit B entry ((), H) .make = 0 ∧
      ∀ X strong o, Strict B entry X → succ X strong (.ask (.make, (), H) fun _ => .ret o) = 1 := by
  intro i B
  obtain ⟨H, h⟩ := shell_exists (spin Entry i) entry (by cases i; exact .inl rfl; exact .inr rfl) (by cases i <;> decide)
    (by cases i <;> exact ⟨by decide, by decide, fun _ => ⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩⟩) (OnProgram.cases_entry (by decide +kernel))
  refine ⟨callee .., H, by unfold Signer.unfit Processor.unfit; exact if_pos ⟨h, rfl⟩, fun X s o hX => ?_⟩
  refine (lazy_eq_of_under Problems.PF.univ_ne _ (.ret true) [] ind ind fun O _ => ?_).trans (by simp only [Prog.run, E_pure, ind_true])
  rw [Prog.via, bind_assoc', under_bind, under_ret, ind_true]
  simp only [Signer.step]
  rw [under_coin, E_congr_supp (g := fun _ => 1), E_const, show (Problems.unifT Seed).mass = 1 from
    mass_unif (Problems.PF.univ_ne (α := Seed) (h := ⟨fun _ => 0⟩)), Rat.one_mul]
  intro ξ _
  have a := Problems.PF.bytesOf_length ξ
  have b : ∀ x ∈ Problems.bytesOf ξ, x < 256 := fun b hb => by obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb; exact (ξ v).isLt
  generalize Problems.bytesOf ξ = z at a b
  have r := h .keygen [[], [], [], z] (by
    simp only [List.forall_mem_cons]
    exact ⟨by simp, by simp, by simp, ⟨by omega, b⟩, nofun⟩) (by simp only [List.map_cons, List.map_nil, a]; decide +kernel)
  have n : ¬ ∃ u, (H.call (spin Entry i) entry .keygen [[], [], [], z]).Runs O (H.start .keygen [[], [], [], z]) u := spins r
  rw [gives_under ((hX ((), H) .keygen _ O n).map _)]
  simp only [Prog.via, Prog.bind]
  exact (gives_under (a := true) ((Lang.hash_gives ..).bind ((Lang.hash_gives ..).bind (show Gives O (.ret true) true from rfl))) _).trans ind_true
end MlDsa.Pins
