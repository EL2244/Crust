import LargeTables.Witness.Honest.Steps
import LargeTables.Proof.Join.Sim.Learn
import MoulinTables.Proof.Honest.Reach
import MoulinCores.Proof.Circuits.Bits

/-! # Honest runs at one point: starts of the batches of items -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame Over Sim
open MoulinTables (Row)
open MoulinCores.Circuits (Bit number)

section Engine
variable {G : Setting} {P : G.Program} {t : G.Store} {mem : G.H → G.Dg → G.Outs}
variable (P t mem) in
/-- The start with these values on sources and masks, and these bits. -/
def chosenStart (val : (ρ : G.Rg) → G.Wire ρ → G.σ → G.P ρ) (bits : (ρ : G.Rg) → G.Lift ρ → G.σ → (G.kind G.bit).Lane → G.V G.bit) : G.Vals :=
  (fun ρ x => match P.role ρ x with
    | .stored _ | .carried .. => (P.shape ρ x).values univ fun j => (P.given j t (mem j) ρ x).getD 0
    | .known y => y
    | .drawn | .kept _ => val ρ x
    | _ => 0, bits)
variable {val : (ρ : G.Rg) → G.Wire ρ → G.σ → G.P ρ} {bits : (ρ : G.Rg) → G.Lift ρ → G.σ → (G.kind G.bit).Lane → G.V G.bit}
theorem chosen_starts (h : ∀ ρ x, val ρ x ∈ (P.shape ρ x).domain) : Starts P t mem 0 (chosenStart P t mem val bits) := fun ρ x => by
  have := h ρ x
  simp only [chosenStart]
  cases P.role ρ x <;> simp [this]
theorem chosen_begins (h : ∀ ρ x, val ρ x ∈ (P.shape ρ x).domain) : P.Begins (chosenStart P t mem val bits) := by
  refine ⟨fun ρ x hx => ?_, fun ρ x y e => by simp only [chosenStart, e]⟩
  have := h ρ x
  simp only [chosenStart, Program.slice] at hx ⊢
  cases e : P.role ρ x <;> simp_all
theorem chosen_drawn {ρ x} (e : P.role ρ x = .drawn) : (chosenStart P t mem val bits).1 ρ x = val ρ x := by simp only [chosenStart, e]
theorem last_drawn {ρ x} (e : P.role ρ x = .drawn) : (P.last (chosenStart P t mem val bits)).1 ρ x = val ρ x :=
  (last_source (by simp [e]) (by simp [e])).trans (chosen_drawn e)
theorem given_of (h : ∀ ρ x, (∃ l, P.role ρ x = .stored l) ∨ (∃ ρ' g x' m, P.role ρ x = .carried ρ' g x' m) → (∀ j, (P.given j t (mem j) ρ x).isSome) ∧
    (G.kind ρ).Fits univ ((P.shape ρ x).deg G.f) fun j => (P.given j t (mem j) ρ x).getD 0) : Given P t mem := by
  have k (ρ x) : (∀ j, (P.given j t (mem j) ρ x).isSome) ∧ (G.kind ρ).Fits univ ((P.shape ρ x).deg G.f) fun j => (P.given j t (mem j) ρ x).getD 0 := by
    by_cases c : (∃ l, P.role ρ x = .stored l) ∨ ∃ ρ' g x' m, P.role ρ x = .carried ρ' g x' m
    · exact h ρ x c
    have e (j) : P.given j t (mem j) ρ x = some 0 := by
      simp only [Program.given]
      split
      · exact absurd (.inl ⟨_, ‹_›⟩) c
      · exact absurd (.inr ⟨_, _, _, _, ‹_›⟩) c
      · rfl
    simp only [e, Option.isSome_some, Option.getD_some, implies_true, true_and]
    exact (Ring.Has.zero _ _ _).fits
  exact ⟨fun j ρ x => (k ρ x).1 j, fun ρ x => (k ρ x).2⟩
end Engine

variable {p : Profile} {F : Frame p} {C' : Finset p.Party} {L : F.Layout}
/-- The point on an output, with zero points at C'. -/
theorem point_outs {s : F.Sketch} (v : F.setting.Vals) (ρ : Rg) (x : F.Wires ρ) (sh : Shaped) (e : ∃ md, s.made ρ x = some (sh, md, true)) {U : Finset F.σ}
    (hU : (F.shape ρ sh).used = U) (j : p.Party) : point ((s.program L).outs C' v 0 j) ρ x = (F.kind ρ).fill U C' (v.1 ρ x) 0 j := by
  obtain ⟨md, e⟩ := e
  rw [point, Program.outs, if_pos ⟨_, e, rfl⟩, ← hU]
  simp only [Sketch.program, e, Option.map_some, Option.getD_some]
  rfl
theorem laned_mem (ok : F.Ok) (ρ : Rg) (y : (F.kind ρ).Lane → (F.kind ρ).A) : (fun _ => (F.kind ρ).inn y) ∈ (F.shape ρ .laned).domain :=
  ((ok.shapes ρ .laned).2 _).2 fun _ => ⟨y, rfl⟩
/-- One bit in all slots and lanes, and a whole value on d wires. -/
def flat (F : Frame p) (b : Bit) : F.σ → F.bits.P := fun _ => F.bits.inn fun _ => up F b
def wholeOne (F : Frame p) (t : Fin F.bits.d) : F.σ → F.bits.P := Pi.single F.base (F.bits.whole.repr (F.toK.symm 1) t)
theorem out_flat (b : Bit) (s l) : (((F.bits.out (flat F b s) l).val : ℕ) : Bit) = b := by rw [flat, Ring.out_inn, down_up]

/-- Bits that give the nonce zero. -/
theorem exists_zero (ok : F.Ok) : (∃ b, F.wide.value b = 0) ∧ ∃ b, F.narrow.value b = 0 := by
  have a : 0 ∈ (Row.signed Row.three.wideMasses).support := MoulinTables.Honest.zero_signed (s := √Row.three.v₁) (by simp [Row.v₁, Row.v₂]) fun _ => le_rfl
  have b : 0 ∈ (Row.signed Row.three.narrowMasses).support := MoulinTables.Honest.zero_signed (s := √Row.three.v₂) (by simp [Row.v₂]) fun _ => Nat.sub_le ..
  rw [← ok.circuits.1.2, PMF.mem_support_map_iff] at a
  rw [← ok.circuits.2.1.2, PMF.mem_support_map_iff] at b
  exact ⟨a.imp fun _ h => h.2, b.imp fun _ h => h.2⟩
/-- Bits that give a kit in the support. -/
theorem exists_kit (ok : F.Ok) {k : Kit} (hk : k ∈ Kit.law.support) : ∃ (o : Fin 64 → Bit) (u : Fin 20 → Bit) (c : Fin F.kit.drawn → Bit),
    k = ⟨(number o : ℕ), ⟨number u, Over.number_lt _⟩, F.kit.coin c⟩ := by
  simp only [Kit.law, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
  obtain ⟨o, -, u, -, c, hc, rfl⟩ := hk
  rw [← ok.circuits.2.2.1.coin, PMF.mem_support_map_iff] at hc
  obtain ⟨c, -, rfl⟩ := hc
  refine ⟨fun i => MoulinCores.Circuits.bitAt o.val i, fun i => MoulinCores.Circuits.bitAt u.val i, c, ?_⟩
  simp only [MoulinCores.Circuits.number_bitAt (ZMod.val_lt o), MoulinCores.Circuits.number_bitAt u.2, ZMod.natCast_zmod_val]

end LargeTables.Witness.Honest
