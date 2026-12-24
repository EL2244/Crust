import Refine.MoulinMajorityFull.KeyOnly.Proof.Code
import Refine.MoulinMajorityFull.Solvers.Proof.Circuits
import Refine.MoulinMajorityFull.Stock.Circuits.Statement
/-! # From the premise Solved to circuits and to runs of the light layers -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.ManyKeys
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Circuits
open Common Moulin.Proof
open Shared.Gauss (selfTarget)
variable {G : Setup} {k : Kit G} {N : ℕ}

theorem silent : Silent (decoding (G := G)) := fun _ s => finCombined_calls _ s
theorem adversary_reading (A : Attacker G (Forgery G)) : adversary k N (reading A) = adversaryBy k N decoding A :=
  congrArg (noAct Aim).run (KeyOnly.run_map finCombined Forgery.read A)
/-- For players that act on tables as the runs of the layers around B, the premise on the solvers is one on these players. -/
theorem solved_iff (ok : k.Ok) {B : Attacker G (Forgery G)} {D : _ → Prog _ _ _} {D₁ : ℕ → _ → Prog _ _ _}
    {D₂ : ℕ → _ → Prog _ _ _}
    (e : ∀ i, Quantum.SameOnTables (fun _ => false) ((kemLayers k N).run B i) (D i))
    (e₁ : ∀ κ i, Quantum.SameOnTables (fun _ => false) ((mlweLayers k N κ).run B i) (D₁ κ i))
    (e₂ : ∀ κ i, Quantum.SameOnTables (fun _ => true) ((sisLayers k N κ).run B i) (D₂ κ i)) {Y Z : ℝ} :
    Solved k N (reading B) Y Z ↔ cca k.K (Hosts k) k.m D ≤ Z ∧ ∀ κ < G.maxKeys, Chain.mlwe (D₁ κ) + selfTarget (D₂ κ) ≤ Y := by
  obtain ⟨ideal, -, kem, -⟩ := Solvers.solvers_named.2 G k N _ decoding ok silent
  obtain ⟨s₁, s₃, -, -, s₂⟩ := Algorithms.same_advantage
  rw [Solved, adversary_reading]
  refine and_congr (iff_of_eq (congrArg (· ≤ Z) ?_)) (forall₂_congr fun κ _ => iff_of_eq (congrArg (· ≤ Y) (congrArg₂ _ ?_ ?_)))
  · have t (own) := s₂ _ _ _ _ (ManyKeys.game k.K (Hosts k) k.m own) _ _ e
    rw [advantage, kem.1, cca, cca, t, t]
  · exact s₁ _ _ fun i σ g s u => ((ideal κ).2.2.1.1 B i σ g s).trans (e₁ κ i σ g s u)
  · exact s₃ _ _ fun i σ g s u => ((ideal κ).2.2.2.1 B i σ g s).trans (e₂ κ i σ g s u)
local instance : Nonempty (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) := ⟨([], 0, 0)⟩
theorem atCircuits (ok : k.Ok) {A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Forgery G)} {q d h M : ℕ}
    (hA : A.Caps Move.isOra 1 q d h) (hs : Sends Move.isOra A.shadow M) {claim : ℝ → ℝ → Prop} :
    AtCircuits k N A q d h M claim ↔ ∀ Y Z, Solved k N (reading A.shadow) Y Z → claim Y Z := by
  obtain ⟨ideal, -, kem, -⟩ := Solvers.solvers_named.2 G k N _ decoding ok silent
  have c := Solvers.circuit_of kem.2.1 hA hs
  have c₁ (κ) := Solvers.circuit_of (ideal κ).2.2.1.2.1 hA hs
  have c₂ (κ) := Solvers.circuit_of (ideal κ).2.2.2.2.1 hA hs
  have e (D) (D₁ : ∀ κ, _) (D₂ : ∀ κ, _) (Y Z) :=
    solved_iff ok (c.2 D).2 (fun κ => ((c₁ κ).2 (D₁ κ)).2) (fun κ => ((c₂ κ).2 (D₂ κ)).2) (Y := Y) (Z := Z)
  exact ⟨fun b Y Z s => have t := (e c.1.some (fun κ => (c₁ κ).1.some) (fun κ => (c₂ κ).1.some) Y Z).1 s; (b.2 _ _ _).2.2 Y Z t.1 t.2,
    fun b => ⟨⟨c.1, fun κ => ⟨(c₁ κ).1, (c₂ κ).1⟩⟩, fun D D₁ D₂ => ⟨c.2 D, fun κ => ⟨(c₁ κ).2 _, (c₂ κ).2 _⟩, fun Y Z hZ hY =>
      b Y Z ((e D D₁ D₂ Y Z).2 ⟨hZ, hY⟩)⟩⟩⟩
theorem overLayers (ok : k.Ok) {A : Attacker G (Forgery G)} {claim : ℝ → ℝ → Prop} :
    OverLayers k N A claim ↔ ∀ Y Z, Solved k N (reading A) Y Z → claim Y Z := forall₂_congr fun _ _ => by
  rw [solved_iff ok (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl), and_imp]
theorem classically (ok : k.Ok) {A : Attacker G (Forgery G)} {h M : ℕ} (hA : ∀ i, Law.Calls Move.isOra (A i) h)
    (hs : Sends Move.isOra A M) {claim : ℝ → ℝ → Prop} :
    Classically k N A h M claim ↔ ∀ Y Z, Solved k N (reading A) Y Z → claim Y Z :=
  let ⟨e, u⟩ := Solvers.lifted_caps G _ A h hA
  ⟨fun b => (overLayers ok).1 b.1, fun b => ⟨(overLayers ok).2 b, (atCircuits ok u (e.symm ▸ hs)).2 (e.symm ▸ b)⟩⟩
variable {P : (G : Setup) → Program G}
theorem onCode_iff : OnCode N P ↔ Stock.OnCode N P :=
  ⟨fun b G k M ok tk caps reach r Y Z =>
    ⟨fun A q d h hA hq hd hh hs => (atCircuits ok hA hs).1 ((b G k M ok tk caps reach r).1 A q d h hA hq hd hh hs) Y Z,
      fun A h hA hh hs => (classically ok hA hs).1 ((b G k M ok tk caps reach r).2 A h hA hh hs) Y Z⟩,
  fun b G k M ok tk caps reach r =>
    ⟨fun A q d h hA hq hd hh hs => (atCircuits ok hA hs).2 fun Y Z => (b G k M ok tk caps reach r Y Z).1 A q d h hA hq hd hh hs,
      fun A h hA hh hs => (classically ok hA hs).2 fun Y Z => (b G k M ok tk caps reach r Y Z).2 A h hA hh hs⟩⟩
theorem plainFor_iff {win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop} :
    PlainFor win N P ↔ Stock.PlainFor win N P :=
  ⟨fun b G k M ok tk caps reach clash r Y Z =>
    ⟨fun A q d h hA hq hd hh hs => (atCircuits ok hA hs).1 ((b G k M ok tk caps reach clash r).1 A q d h hA hq hd hh hs) Y Z,
      fun A h hA hh hs => (classically ok hA hs).1 ((b G k M ok tk caps reach clash r).2 A h hA hh hs) Y Z⟩,
  fun b G k M ok tk caps reach clash r =>
    ⟨fun A q d h hA hq hd hh hs => (atCircuits ok hA hs).2 fun Y Z => (b G k M ok tk caps reach clash r Y Z).1 A q d h hA hq hd hh hs,
      fun A h hA hh hs => (classically ok hA hs).2 fun Y Z => (b G k M ok tk caps reach clash r Y Z).2 A h hA hh hs⟩⟩
end Refine.MoulinMajorityFull.Stock.Circuits
