import Gyre.Adaptive.Witness.Plays
import Gyre.Band.Engine.Proof.Good
import Gyre.Band.Engine.Witness.Armed
/-! # A run that wins, and a fallen dealer that deals -/
noncomputable section
namespace Gyre.Adaptive.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset
abbrev big : Setup := ⟨25, 17, 8, 8237, 50, ∅, fun _ _ => 8237⟩
theorem roomy : Gyre.Engine.Witness.Roomy big := by
  have : #(Gyre.Engine.Witness.honest big) = 25 := by decide
  exact ⟨by unfold Setup.Ok; decide, by rw [this]; decide, by rw [this]; decide, by rw [this], fun _ => by rw [this]; simp,
    fun _ => by rw [this]; simp⟩
def msgLen {p : Setup} : Statement p → ℕ
  | .vouch V => match V.getLast? with | some (.message m) => m.length | _ => 0
  | _ => 0
/-- Witness. Under a constant hash the game reaches a state, at 17 of 25, in which every part of the win holds. -/
theorem winnable (c : Out) (E : Rho → Mat) : ∃ (ω : Coins big) (s : State big) (name : Name big) (m : Bytes) (σ : Sig),
    Relation.ReflTransGen (Quiet gyre (fun _ => c) E ω) ⟨[], [], [], [], []⟩ s ∧
    Valid (fun _ => c) (name.rho, E name.rho) name.t m σ ∧ (∃ i, (s.stored i name).isSome) ∧ ¬ Excused s ∅ name m := by
  obtain ⟨ω, s, name, M, V, r, s1, o₁, o₂, P, σ, hr, -, hv, -, hs⟩ := Gyre.Engine.Witness.released (fun _ => c) E roomy []
  let L := (s.said.map fun x => msgLen x.2.2).sum + 1
  refine ⟨ω, s, name, List.replicate L 0, σ, plays gyreGood roomy.ok rfl hr, hv, ⟨0, (hs 0 (by simp)).1⟩, ?_⟩
  rintro ⟨w, B, M', V', h⟩
  obtain ⟨j, hj⟩ := card_pos.1 (lt_of_lt_of_le (by decide) h)
  simp only [mem_filter, mem_univ, true_and, notMem_empty, false_or] at hj
  replace hj := hj.2
  have := List.single_le_sum (l := s.said.map fun x => msgLen x.2.2) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hj)
  simp [msgLen, L] at this
abbrev bigB : Setup := ⟨25, 17, 8, 9336, 50, ∅, fun _ _ => 9336⟩
theorem roomyB : Gyre.Band.Engine.Witness.RoomyB bigB := by
  have : #(Gyre.Engine.Witness.honest bigB) = 25 := by decide
  exact ⟨⟨by unfold Setup.Ok; decide, by rw [this]; decide, by rw [this]; decide, by rw [this], fun _ => by rw [this]; simp,
    fun _ => by rw [this]; simp⟩, fun _ => by rw [this]; simp⟩
/-- Witness. The same for band opening, with any eight parties counted as fallen at the end. -/
theorem winnableBand (c : Out) (E : Rho → Mat) (F : Finset (Party bigB)) (hF : #F ≤ 8) :
    ∃ (ω : Coins bigB) (s : State bigB) (name : Name bigB) (m : Bytes) (σ : Sig),
    Relation.ReflTransGen (Quiet Gyre.Band.Engine.band (fun _ => c) E ω) ⟨[], [], [], [], []⟩ s ∧
    Valid (fun _ => c) (name.rho, E name.rho) name.t m σ ∧ (∃ i, (s.stored i name).isSome) ∧ ¬ Excused s F name m := by
  obtain ⟨ω, s, name, M, V, r, o₁, o₂, o₃, P, σ, hr, -, -, -, -, hv, -, hs⟩ :=
    Gyre.Band.Engine.Witness.signs (fun _ => c) E roomyB (0, 0, 0) []
  let L := (s.said.map fun x => msgLen x.2.2).sum + 1
  refine ⟨ω, s, name, List.replicate L 0, σ, plays Gyre.Band.Engine.good roomyB.room.ok rfl hr, hv, ⟨0, (hs 0 (by simp)).1⟩, ?_⟩
  rintro ⟨w, B, M', V', h⟩
  refine absurd (h.trans ((card_le_card (t := F) fun j hj => ?_).trans hF)) (by decide)
  simp only [mem_filter, mem_univ, true_and] at hj
  refine hj.2.elim id fun hj => ?_
  have := List.single_le_sum (l := s.said.map fun x => msgLen x.2.2) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hj)
  simp [msgLen, L] at this
namespace Three
abbrev p : Setup := ⟨3, 3, 1, 0, 2, ∅, fun _ _ => 0⟩
def M : Members p := fun i => some i.val
def k0 : Header p := ⟨none, 0, 0, 0⟩
def kC : Header p := ⟨some 0, 0, 0, 0⟩
def h : Party p → Option (Header p) := fun i => some (if i = 2 then kC else k0)
def x (i : Party p) : Proc p := ⟨i, .keygen, some M, [], false, some k0⟩
def s : State p := ⟨[x 0, x 1], [], [], [], []⟩
theorem pts (i j) : pointsOf (p := p) 0 M h i j = 0 := by
  funext t
  by_cases e : i = 2
  · simp [pointsOf, h, e, kC]
  · have : Coins.of (p := p) 0 i.val = 0 := by unfold Coins.of nth; split <;> rfl
    simp [pointsOf, h, e, k0, M, this, trim, Poly.at]
theorem tot (γ) : total (p := p) γ 0 = 0 := by
  have z (i) : nth (0 : Rows p Fq) i = 0 := by unfold nth; split <;> rfl
  funext k; simp [total, Ext.read, z]
/-- Witness. A fallen dealer with no process gets a header with points of its choice past an honest member. -/
theorem alive : Returns (test (Q := Empty) (R := fun _ => Unit) ⟨{2}, 0, 0⟩ 0 (x 0) univ h s)
    { s with procs := s.procs.set 0 { x 0 with view := [.dealt univ h] } } := by
  unfold test
  rw [show (x 0).members = some M from rfl, Option.elim_some, if_neg (by simp [x])]
  refine Engine.Witness.returns_seq (a := fun _ => 0) (Engine.Witness.returns_each fun i => Engine.Witness.returns_ask 0 (returns_pure.2 rfl)) ?_
  refine returns_pure.2 ?_
  rw [if_pos]
  · rfl
  refine ⟨mem_univ _, by decide, fun i => ?_⟩
  rw [if_pos (mem_univ _)]
  refine ⟨rfl, _, rfl, ?_, by dsimp only; rw [pts, tot]; split <;> simp [kC, k0]⟩
  fin_cases i
  · exact .inr ⟨0, rfl, x 0, rfl, rfl, rfl, rfl, rfl⟩
  · exact .inr ⟨1, rfl, x 1, rfl, rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨by simp, rfl, rfl⟩
end Three
end Gyre.Adaptive.Witness
