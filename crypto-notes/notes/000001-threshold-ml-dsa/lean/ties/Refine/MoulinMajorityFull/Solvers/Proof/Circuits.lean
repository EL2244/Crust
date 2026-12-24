import Refine.MoulinMajorityFull.Solvers.Proof.Shape
/-! # The bound read at circuits -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.Reduction MoulinMajority.ManyKeys
noncomputable section
namespace Refine.MoulinMajorityFull.Solvers
open Classical Shared.Games Moulin.Proof Common Common.Hop Quantum Quantum.Lifting
open Shared.Gauss (selfTarget)
variable {G : Setup} {α β I' Q' T : Type} {R' : Q' → Type}

theorem circuit_of [Nonempty β] {Q : Type} {R : Q → Type} {L : Layer (Party G → Bytes) R α I' R' β} {o o'} {data : L.σ → T} {fits own}
    (g : Algorithms.GrowsWithin L o o' data fits own) {A : Quantum.Attacker (Party G → Bytes) Q R α} {q d h M : ℕ}
    (hA : A.Caps o 1 q d h) (hs : Sends o A.shadow M) :
    Nonempty (Coding L o') ∧ ∀ c : Coding L o', c.Serves A q d (own M + 2 * h) := by
  obtain ⟨ans, -, host, plain, -, -, -, g⟩ := g
  obtain ⟨counts, V, f, a, code, side, w⟩ := (g A q d h M hs).1 hA
  obtain ⟨c, s, -⟩ := w (Classical.arbitrary β)
  refine ⟨⟨{ V := V, code := codes (fun y => code (R' y)) side, cut := Classical.arbitrary β
             apart := fun | .inl y, hy => c y hy | .inr z, _ => s z }⟩, fun c => ?_⟩
  have hp : Law.Pointwise o (Sum.elim o' fun _ : L.Z => true) 2 L.host := fun x t hx => ⟨_, plain _ x hx, host t x hx⟩
  obtain ⟨caps, law⟩ := core_meets L A (ok' := (Law.Plain (Sum.elim o' fun _ => true) · 2)) c.cut hp hA (fun _ u => u)
    (fun g t u => (Quantum.plain_served hp u t).mono (one_mul _).le) fun i => Law.Spends.imp (counts i).2.2.1 fun _ _ => mine_of_own
  have v := unrolls _ _ c.V _ _ _ (Sum.elim o' fun _ => true) _ c.code _ q d _ c.apart caps
  exact ⟨v.1, fun j => law j _ (v.2 j)⟩
local instance : Nonempty (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) := ⟨([], 0, 0)⟩
theorem at_circuits {win : Verdict} {N : ℕ} {P : (G : Setup) → Program G} (b : CombinedOnCodeFor win N P) : BoundAtCircuits win N P := by
  intro G k M ok tk caps reach r A q d h hA hq hd hh hs
  obtain ⟨ideal, -, kem, -⟩ := solvers_named.2 G k N _ finCombined ok finCombined_calls
  have c := circuit_of kem.2.1 hA hs
  have c₁ (κ) := circuit_of (ideal κ).2.2.1.2.1 hA hs
  have c₂ (κ) := circuit_of (ideal κ).2.2.2.2.1 hA hs
  obtain ⟨s₁, s₃, -, -, s₂⟩ := Algorithms.same_advantage
  refine ⟨⟨c.1, fun κ => ⟨(c₁ κ).1, (c₂ κ).1⟩⟩, fun D D₁ D₂ => ⟨c.2 D, fun κ => ⟨(c₁ κ).2 _, (c₂ κ).2 _⟩, fun Y Z hZ hY =>
    (b G k M ok tk caps reach r).1 A q d h hA hq hd hh hs Y Z (le_of_eq_of_le ?_ hZ) fun κ l => le_of_eq_of_le (congrArg₂ _ ?_ ?_) (hY κ l)⟩⟩
  · have t (own) := s₂ _ _ _ _ (ManyKeys.game k.K (Hosts k) k.m own) _ _ (c.2 D).2
    rw [advantage, show adversary k N = adversaryBy k N finCombined from rfl, kem.1, cca, cca, t, t]
  · exact s₁ _ _ fun i σ g s u => ((ideal κ).2.2.1.1 A.shadow i σ g s).trans (((c₁ κ).2 _).2 i σ g s u)
  · exact s₃ _ _ fun i σ g s u => ((ideal κ).2.2.2.1 A.shadow i σ g s).trans (((c₂ κ).2 _).2 i σ g s u)
theorem over_light {win : Verdict} {N : ℕ} {P : (G : Setup) → Program G} (b : CombinedOnCodeFor win N P) : BoundOverLight win N P := by
  intro G k M ok tk caps reach r A h hA hh hs Y Z hZ hY
  obtain ⟨ideal, -, kem, -⟩ := solvers_named.2 G k N _ finCombined ok finCombined_calls
  obtain ⟨s₁, s₃, -⟩ := Algorithms.same_advantage
  refine ((b G k M ok tk caps reach r).2 A h hA hh hs Y Z (le_of_eq_of_le ?_ hZ) fun κ l =>
    le_of_eq_of_le (congrArg₂ _ ?_ ?_) (hY κ l)).trans_eq (by rw [Nat.cast_zero])
  · rw [advantage, show adversary k N = adversaryBy k N finCombined from rfl, kem.1]
  · exact s₁ _ _ fun i σ g s _ => (ideal κ).2.2.1.1 A i σ g s
  · exact s₃ _ _ fun i σ g s _ => (ideal κ).2.2.2.1 A i σ g s
theorem shadow_after {Q : Type} {R : Q → Type} {S : Regs} (ψ) (p : Prog Q R α) : (after p (.ret : α → Tree S Q R α)).shadow ψ = p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)
theorem caps_after {Q : Type} {R : Q → Type} {S : Regs} (o ok) (p : Prog Q R α) (h) (c : Law.Calls o p h) :
    (after p (.ret : α → Tree S Q R α)).Caps o ok 0 0 h := by
  induction p generalizing h with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b h (c b hb)
  | ask x f ih => exact ⟨c.1, fun r => ih r _ (c.2 r)⟩
theorem lifted_caps : Lifted := fun G α A h c => by
  refine ⟨funext fun i => shadow_after _ _, ?_, fun i => caps_after _ _ _ _ (c i)⟩
  show ∑ z : (lifted A).S.Basis, ‖(1 : ℂ)‖ ^ 2 = 1
  have : Fintype.card (lifted A).S.Basis = 1 := Fintype.card_eq_one_iff.2 ⟨(Fin.elim0, Fin.elim0, ()), fun ⟨a, b, ()⟩ =>
    Prod.ext (funext fun i => i.elim0) (Prod.ext (funext fun i => i.elim0) rfl)⟩
  simp [this]
end Refine.MoulinMajorityFull.Solvers
