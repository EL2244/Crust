import Gyre.Async.Quantum.Proof.Attackers.Pair
import Gyre.Async.Quantum.Proof.Attackers.WitSpec
open Gyre.Async.Game Gyre.Async.Hashed Gyre.Async.Rule Quantum
noncomputable section
namespace Quantum.Wit
open Classical Shared.Games Common
variable {Q : Type} {R : Q → Type} {o : Q → Bool}
theorem sum_bits (a b : Prop) [Decidable a] [Decidable b] [Decidable (a ↔ b)] :
    (if ((if a then 1 else 0) + (if b then 1 else 0) : ZMod 2) = 1 then (1 : Fin 2) else 0) = if a ↔ b then 0 else 1 := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
theorem pair_stream {stem : Q → Q} {x y : Q} {t} (hx : o x) (hy : o y) (e : stem y = stem x) :
    Stream o stem 2 (pair (R := R) x y t) :=
  ⟨⟨hx, by
    rw [if_neg List.not_mem_nil]
    exact ⟨one_pos, fun r => ⟨hy, by rw [if_pos (e ▸ List.mem_singleton_self _)]; exact fun _ => trivial⟩⟩⟩,
   hx, two_pos, fun _ => ⟨hy, one_pos, fun _ => trivial⟩⟩
theorem single_plain {x : Q} {t} (hx : o x) : Law.Plain o (single (R := R) x t) 1 := ⟨hx, one_pos, fun _ => trivial⟩
theorem fixed_single (g : (x : Q) → R x) (x : Q) (t) : fixed g (single x t) = .pure (if t (g x) then 1 else 0) := rfl
theorem fixed_pair (g : (x : Q) → R x) (x y : Q) (t) : fixed g (pair x y t) = .pure (if t (g x) (g y) then 1 else 0) := rfl
end Quantum.Wit
namespace Gyre.Async.Quantum
open Classical Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Quantum.Wit
theorem Ideal.lives_of (h : ∃ p : Game.Setup K48, p.Ok ∧ Digests.Blind p) : Ideal.Lives := by
  obtain ⟨p, hp, hB⟩ := h
  obtain ⟨n, _, ⟨𝒜, c⟩, e⟩ := parity_holds Public _ _ (Call₂.Reply (L := K48)) (fun i => pair (Ideal.value i 0) (Ideal.value i 1) Eq)
    (.old (.act (.stop 0))) out Rule.oracle (_root_.Quantum.Stream Rule.oracle Rule.stem 2) rfl
    (fun _ => pair_stream rfl rfl rfl) fun _ _ _ => trivial
  exact ⟨p, 𝒜, hp, hB, n, c, fun u g => (e u g _ fun _ => fixed_pair g _ _ _).trans (congrArg (fun i => PMF.pure (out i)) (sum_bits _ _))⟩
theorem Real.lives_of (h : ∃ p : Game.Setup K48, p.Ok) : Real.Lives := by
  obtain ⟨p, hp⟩ := h
  have key ok hok := parity_holds Public _ _ (Hashed.Call.Reply (L := K48))
    ![pair (Real.value 0) (Real.value 1) Eq, single Real.node (·.1 = 0)]
    (.act (.stop 0) ⟨fun _ _ => [], fun _ => [], fun _ => []⟩) out Hashed.oracle ok rfl hok
    (Fin.forall_fin_two.2 ⟨fun _ _ => trivial, fun _ => trivial⟩)
  obtain ⟨-, -, ⟨𝒜, c⟩, e⟩ := key (fun _ => True) fun _ => trivial
  refine ⟨p, 𝒜, hp, (key _ ?_).1, c, fun u g => (e u g ![if g (Real.value 0) = g (Real.value 1) then 1 else 0,
    @ite _ ((g Real.node).1 = 0) (propDecidable _) 1 0] (Fin.forall_fin_two.2 ⟨fixed_pair g _ _ _, fixed_single g _ _⟩)).trans
    (congrArg (fun i => PMF.pure (out i)) (@sum_bits _ _ _ (propDecidable _) _))⟩
  exact Fin.forall_fin_two.2 ⟨⟨pair_stream rfl rfl rfl, ⟨2, (pair_stream (stem := Hashed.stem) rfl rfl rfl).2⟩,
      And.intro (Nat.zero_le _) fun _ => And.intro (Nat.zero_le _) fun _ => trivial⟩,
    ⟨⟨plain_stems (single_plain rfl) _, (single_plain rfl).mono one_le_two⟩, ⟨1, single_plain rfl⟩,
      And.intro le_rfl fun _ => trivial⟩⟩
end Gyre.Async.Quantum
