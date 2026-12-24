import Flurry.Statement.Setup
/-! # Flurry's game gives the adversary what it says

A bound on a game survives each change that narrows the win or makes a premise harder to meet. These claims fail under such changes. -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Strong Setup

/-- Under a certificate that passes, signatures that pass win if they outnumber the requests on their message that all honest signers bound. A request that
one honest signer did not bind, or bound on another message or key, does not count. -/
def WinCounts : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (w : ℕ) (f : Many G w)
  (d : Desk G I K) (m : Mem G), {ct : Request G | (∃ i ∈ ct.S, i ∉ G.C) ∧ ∀ i ∈ ct.S, i ∉ G.C → (i, f.r, f.msg, ct) ∈ m.revealed}.encard < f.m →
  Wins (f, True, d) True m
/-- An honest identity key signs each string that is neither a vouch nor a pair message of the list. -/
def SignsElsewhere : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) strict ek own
  (d : Desk G I K), ∀ i ∉ G.C, ∀ m, (∀ h ∈ d.h, (∀ r, m ≠ S.vouch h r) ∧ ∀ x, m ≠ S.pair h x) →
  (host S strict ek own (.other i m)).run d = (fun σ => (some σ, { d with signed := (i, m) :: d.signed })) <$> call (Sum.inr (Ext.sign i m))
/-- The counts read what they name. -/
def CountsName : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (w qS qD v : ℕ) (𝒜 : Adversary G I K w),
  (∀ i, (𝒜 i).Calls (fun x => !(x matches .core (.g _) | .core (.h _))) qS ∧
    (𝒜 i).Calls (· matches .core (.offer ..) | .core (.commit _) | .core (.enter ..)) qD ∧ (𝒜 i).Calls (· matches .core (.reveal ..)) v) → Moves 𝒜 qS qD v

theorem winCounts : WinCounts := fun G I K w f d m h => by
  refine ⟨trivial, trivial, lt_of_le_of_lt (Set.encard_le_encard fun ct c => ?_) h⟩
  obtain ⟨-, ⟨i, hi⟩, all⟩ := c
  exact ⟨⟨i, mem_sdiff.1 hi⟩, fun i hi hc => all i (mem_sdiff.2 ⟨hi, hc⟩)⟩
theorem signsElsewhere : SignsElsewhere := fun G I K S strict ek own d i hi m h => by
  have : i ∉ G.C ∧ ∀ h ∈ d.h, ¬ S.Reserved h m := ⟨hi, fun x hx c => c.elim (fun ⟨r, e⟩ => (h x hx).1 r e) fun ⟨r, e⟩ => (h x hx).2 r e⟩
  show ((test (i ∉ G.C ∧ ∀ h ∈ d.h, ¬ S.Reserved h m) >>= fun _ => signs i m : Act (Desk G I K) (Below G I K) _).run d) = _
  unfold test
  rw [if_pos this]
  rfl
theorem countsName : CountsName := fun G I K w qS qD v 𝒜 h i => by
  refine ⟨?_, ?_, ?_⟩
  · convert (h i).1 using 2 with x; rcases x with x | _ | _ | _ | _ <;> first | rfl | (cases x <;> rfl)
  · convert (h i).2.1 using 2 with x; rcases x with x | _ | _ | _ | _ <;> first | rfl | (cases x <;> rfl)
  · convert (h i).2.2 using 2 with x; rcases x with x | _ | _ | _ | _ <;> first | rfl | (cases x <;> rfl)
end Flurry.Wit
