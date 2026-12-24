import Freshet.Dealing.Statement.Costs
import Freshet.Dealing.Proof.CountsAct
/-! # What the game calls for one move (proof of `MoveCalls`)

A deal or a take reads the coins, two values for each sealed lot, two for each listed opening, each lot once for each
party's holding, two values for each root, the header digest and the weights. The spares read two values for each dealer and
lot. Each other request reads fewer. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function Count

variable {G : Setting}
/-- The calls of all oracles but `H`. -/
def Point.other : Point G → Bool | .h _ => false | _ => true

section
variable {o : Point G → Bool}
theorem read_one (z : Point G) : (read z : O G z.Ans).Calls o 1 := Prog.Calls.call_one _
variable (A : Mat) (s : Fin G.U) (i : Party G) (c : Coins G)
theorem lot_one (a : Lot G) : (lot s i c a).Calls o 1 := (read_one _).bind fun _ => Prog.Calls.pure _ 0
theorem sealed_two (a : Lot G) : (sealed A s i c a).Calls o 2 :=
  (lot_one s i c a).bind fun _ => (read_one _).bind fun _ => Prog.Calls.pure _ 0
theorem listed_two (a : Lot G) : (listed s i c a).Calls o 2 := by
  unfold listed
  split
  · exact Prog.Calls.pure _ _
  · exact (lot_one s i c a).bind fun _ => (read_one _).bind fun _ => Prog.Calls.pure _ 0
theorem holding_lots (l : Party G) : (holding s i c l).Calls o G.Λ :=
  Prog.Calls.bind_le (Prog.Calls.each fun a => lot_one s i c a) (fun _ => Prog.Calls.pure _ 0) (by omega)
theorem rootOf_two (h : Holding G) (l : Party G) (m : (Fin G.reps → Fq) × (Fin G.repsE → Fq)) :
    (rootOf s i h l m).Calls o 2 :=
  Prog.Calls.bind_le (a := 1) (b := 1) (read_one (.salt s i l)) (fun _ => by exact read_one _) le_rfl
end
theorem ownRow_one {o : Point G → Bool} (s : State G) (κ : Fin G.U) (l : Party G) (d : Deal G) (v : Fin G.V) (k : Fin 4) :
    (ownRow s κ l d v k).Calls o 1 := by
  unfold ownRow
  split
  · exact Prog.Calls.map (read_one _)
  · exact Prog.Calls.pure _ _

theorem perAsk_eq (G : Setting) : G.perAsk = 2 * (G.N * G.Λ) + 4 * G.N + 4 * G.Λ + 8 := by unfold Setting.perAsk; ring

/-- **An honest party's step** calls the oracles other than `H` at most `perAsk` times. -/
theorem act_other (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) (x : Ask G) :
    (act s κ l a x).Calls Point.other G.perAsk := by
  have h0 : ∀ y : Bytes, (read (.h y) : O G Out).Calls Point.other 0 := fun _ => Prog.Calls.call_zero rfl 0
  rw [perAsk_eq]
  cases x with
  | deal =>
    simp only [act]
    split
    · exact Prog.Calls.pure _ _
    · exact Prog.Calls.mono (a := 1 + (G.Λ * 2 + (G.Λ * 2 + (G.N * G.Λ + (G.N * 2 + (1 + (1 + 0)))))))
        ((read_one _).bind fun c => (Prog.Calls.each fun b => sealed_two a.2 κ l c b).bind fun _ =>
          (Prog.Calls.each fun b => listed_two κ l c b).bind fun _ =>
          (Prog.Calls.each fun j => holding_lots κ l c j).bind fun _ =>
          (Prog.Calls.each fun j => rootOf_two κ l _ j _).bind fun _ =>
          (read_one _).bind fun _ => (read_one _).bind fun _ => Prog.Calls.pure _ 0) (by omega)
  | take i =>
    simp only [act]
    split
    · exact Prog.Calls.mono (a := 1 + (G.Λ * 2 + (G.Λ * 2 + (G.N * G.Λ + (G.N * 2 + (1 + (1 + 0)))))))
        ((read_one _).bind fun c => (Prog.Calls.each fun b => sealed_two a.2 κ i c b).bind fun _ =>
          (Prog.Calls.each fun b => listed_two κ i c b).bind fun _ =>
          (Prog.Calls.each fun j => holding_lots κ i c j).bind fun _ =>
          (Prog.Calls.each fun j => rootOf_two κ i _ j _).bind fun _ =>
          (read_one _).bind fun _ => (read_one _).bind fun _ => Prog.Calls.pure _ 0) (by omega)
    · exact Prog.Calls.pure _ _
  | give i =>
    simp only [act]
    split
    · split
      · exact Prog.Calls.mono (a := 1 + (1 + (2 + 0)))
          ((read_one _).bind fun _ => (read_one _).bind fun _ => (rootOf_two κ i _ l _).bind fun _ => Prog.Calls.pure _ 0)
          (by omega)
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | spares =>
    simp only [act]
    split
    · split
      · refine Prog.Calls.mono (a := G.N * (G.Λ * 2) + 0) (Prog.Calls.bind (Prog.Calls.each fun i => Prog.Calls.each fun b => ?_)
          fun _ => Prog.Calls.pure _ 0) (by rw [← Nat.mul_assoc]; omega)
        split
        · exact (read_one _).bind fun c => (lot_one κ i c b).bind fun _ => Prog.Calls.pure _ 0
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | key k ops =>
    simp only [act]
    split
    · split
      · refine Prog.Calls.mono (a := G.D * 1 + 0) (Prog.Calls.bind (Prog.Calls.each fun i => by exact read_one _)
          fun _ => ?_) (by show ((G.N - 1) / 3 + 1) * 1 + 0 ≤ _; omega)
        split <;> exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | table entries =>
    simp only [act]
    split
    · split
      · exact Prog.Calls.mono (a := 1 + (1 + 0))
          ((read_one _).bind fun _ => (read_one _).bind fun _ => Prog.Calls.pure _ 0) (by omega)
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | notarize v M =>
    simp only [act]
    split
    · split
      · refine Prog.Calls.mono (a := 4 * 1 + (1 + (1 + (G.N * 1 + (1 + 0)))))
          (Prog.Calls.bind (Prog.Calls.each fun _ => ownRow_one ..) fun _ => ?_) (by omega)
        split
        · exact (read_one _).bind fun _ => (read_one _).bind fun _ =>
            Prog.Calls.bind (Prog.Calls.each fun _ => by exact read_one _) fun _ =>
            (read_one _).bind fun _ => Prog.Calls.pure _ 0
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | finalize v M φ ls chks =>
    simp only [act]
    split
    · split
      · exact Prog.Calls.pure _ _
      · split
        · refine Prog.Calls.mono
            (a := 1 + (G.N * (1 + 0) + (1 + (1 + (2 * 0 + (2 * 0 + (G.N * 1 + (1 + (1 + 0)))))))))
            ((read_one _).bind fun _ => (Prog.Calls.each fun _ => (read_one _).bind fun _ => Prog.Calls.pure _ 0).bind
              fun _ => ?_) (by omega)
          split
          · refine (ownRow_one ..).bind fun _ => ?_
            split
            · exact (read_one _).bind fun _ => (Prog.Calls.digest h0 _ _).bind fun _ =>
                (Prog.Calls.challengeOf h0 _ _).bind fun _ =>
                Prog.Calls.bind (Prog.Calls.each fun _ => by exact read_one _) fun _ =>
                (read_one _).bind fun _ => (read_one _).bind fun _ => Prog.Calls.pure _ 0
            · exact Prog.Calls.pure _ _
          · exact Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | _ =>
    simp only [act]
    repeat' first | with_reducible exact Prog.Calls.pure _ _ | with_reducible apply Prog.Calls.ite | split

/-- Code of the game, run by the host, under a mark of the host's calls that follows a mark of the code's. -/
theorem calls_up {α : Type} {o : Point G → Bool} {o' : Point G ⊕ Party G × Bytes → Bool}
    (ho : ∀ z, o' (.inl z) = o z) {p : O G α} {n : ℕ} (hp : p.Calls o n) :
    (p.via fun y => (call (Sum.inl y) : Prog _ (Below G) _)).Calls o' n := by
  have := Prog.Calls.via (o' := o') (k := 1) (g := fun y => (call (Sum.inl y) : Prog _ (Below G) _))
    (fun y => (Prog.Calls.call _).mono (by rw [ho]; omega)) hp
  rwa [Nat.one_mul] at this

/-- A move under a mark of the host's calls: `c` for a call, `n` for a request and `m` for a signature. -/
theorem host_le {o : Point G → Bool} {o' : Point G ⊕ Party G × Bytes → Bool} (ho : ∀ z, o' (.inl z) = o z) {c n : ℕ}
    (hc : ∀ z, (o z).toNat ≤ c) (hs : ∀ y, (o' (.inr y)).toNat ≤ n) (a : Rho × Mat)
    (hact : ∀ s κ l x, (act s κ l a x).Calls o n) (x : Move G) (s : State G) :
    (host a x s).Calls o' (if x.isHash then c else n) := by
  cases x with
  | call z =>
    have one : ∀ z : Point G, (call (Sum.inl z) : Prog _ (Below G) _).Calls o' c := fun z =>
      (Prog.Calls.call _).mono (by rw [ho]; exact hc z)
    cases z
    case coins => exact Prog.Calls.pure _ _
    case salt =>
      simp only [host, Move.isHash, if_true]
      split
      · exact Prog.Calls.map (one _)
      · exact Prog.Calls.pure _ _
    all_goals exact Prog.Calls.map (one _)
  | submit κ i sub => exact Prog.Calls.pure _ _
  | ask κ l x =>
    simp only [host, Move.isHash, Bool.false_eq_true, if_false]
    split
    · exact Prog.Calls.pure _ _
    · exact calls_up ho (hact ..)
  | sign i m =>
    simp only [host, Move.isHash, Bool.false_eq_true, if_false]
    split
    · exact Prog.Calls.map ((Prog.Calls.call _).mono (hs _))
    · exact Prog.Calls.pure _ _

theorem host_H (a : Rho × Mat) (x : Move G) (s : State G) : (host a x s).Calls callsH (if x.isHash then 1 else 4) :=
  host_le (o := Point.isH) (fun z => by cases z <;> rfl) (fun _ => Bool.toNat_le _) (fun _ => Nat.zero_le _) a
    (fun s κ l x => act_H s κ l a x) x s
theorem host_other (a : Rho × Mat) (x : Move G) (s : State G) :
    (host a x s).Calls callsOther (if x.isHash then 1 else G.perAsk) :=
  host_le (o := Point.other) (fun z => by cases z <;> rfl) (fun _ => Bool.toNat_le _) (fun _ => Nat.zero_le _) a
    (fun s κ l x => act_other s κ l a x) x s
theorem host_sign (a : Rho × Mat) (x : Move G) (s : State G) : (host a x s).Calls Sum.isRight (if x.isHash then 0 else 1) :=
  host_le (o := fun _ => false) (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) a
    (fun _ _ _ _ => Prog.Calls.none _ _) x s

theorem perAsk_le (G : Setting) : G.perAsk ≤ G.perMove := by
  unfold Setting.perAsk Setting.perMove
  calc 2 * (G.N + 2) * (G.Λ + 2) = (G.N + 2) * (G.Λ + 2) * 2 := by ring
    _ ≤ _ := by gcongr <;> omega

/-- A call of the adversary makes at most one call in all. -/
theorem host_call (a : Rho × Mat) (z : Point G) (s : State G) : (host a (.call z) s).Calls (fun _ => true) 1 := by
  have one : ∀ z : Point G, (call (Sum.inl z) : Prog _ (Below G) _).Calls (fun _ => true) 1 := fun z => Prog.Calls.call _
  cases z
  case coins => exact Prog.Calls.pure _ _
  case salt =>
    simp only [host]
    split
    · exact Prog.Calls.map (one _)
    · exact Prog.Calls.pure _ _
  all_goals exact Prog.Calls.map (one _)
theorem moveCalls : MoveCalls := fun G => ⟨perAsk_le G, host_call, fun a x s => ⟨host_H a x s, host_other a x s, host_sign a x s⟩⟩
end Freshet.Dealing
