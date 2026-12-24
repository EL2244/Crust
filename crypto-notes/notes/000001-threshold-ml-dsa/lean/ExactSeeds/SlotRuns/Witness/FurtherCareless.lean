import ExactSeeds.SlotRuns.Witness.FurtherMacs
import ExactSeeds.SlotRuns.Proof.TopApproved
/-! # The claim on approvals speaks of the mark alone

`Approved` says how to read the mark "signed". It says nothing on points, MACs or secrecy. It also holds for parties that keep the rules on items and
runs, test nothing, and send the key `s₁` in the clear. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open Protocol (State)
open ExactSeeds.Proof (leaves_mono leaves_serve exists_honest)
open Proof.Approval (Keeps Good good_memory)
open Shares.Witness (leaves_bind Goes voted)

/-- Parties that let each sum of MACs and of Verdict pass. Each of their messages holds `s₁` modulo `q` at the places of Release, with no pad or
cover. -/
def careless {Γ : Profile} {G : Engine Γ} (ρ : Rule) {Q : Type} {R : Q → Type} (C : Finset G.H) (cap : ℕ) (hash : Bytes → Prog Q R Out)
    (a : Rho × Mat) (s : Pair) : G.Side ρ Q R (State Γ.N (Held ρ)) where
  rules := memory ρ C cap hash a s
  macs _ _ _ st := pure (0, st)
  admits _ _ _ _ st := pure (True, st)
  passes _ _ _ _ st := pure (True, st)
  sends _ _ _ _ st := pure ((fun _ x => match x with | .plain .long (.release i) => (s.1 i : Fq) | _ => 0, 0), st)
/-- **Control.** The text of `Approved` holds with these parties in place of those of the statement. -/
theorem approved_careless (H : Bytes → Out) (E : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (α : Type) (B : G.Caller ρ (.plain H E) α) (V : Γ.Valid) (hC : #C ≤ Γ.f) :
    Leaves (fun r : α × G.Mem ρ × State Γ.N (Held ρ) => ∀ m ∈ r.2.2.signed, ∃ S : Finset G.H, #S = Γ.approvers ∧
        (∀ j ∈ S, j ∉ C → m ∈ (r.2.2.party j).approves) ∧ ∃ j ∈ S, j ∉ C)
      (B.serve (front (·.elim) call (fun y => pure (H y)) (a, image a.2 s) (careless ρ C cap (fun y => pure (H y)) a s))
        (Mem.start G ρ, State.start (Held.empty ρ))) := by
  have K : Keeps (Good C) (careless (G := G) (Q := G.Hash) (R := Hash.Ans) ρ C cap (fun y => pure (H y)) a s) :=
    ⟨good_memory _ a s, fun _ _ _ _ => id, fun _ _ _ _ _ => id, fun _ _ _ _ _ => id, fun _ _ _ _ _ => id⟩
  refine leaves_mono (leaves_serve (I := fun s => Good C s.2) (K.front _ _ _ _) B ⟨fun _ _ hx => (nomatch hx), fun _ hx => nomatch hx⟩)
    fun y i m hm => ?_
  obtain ⟨S, c, k⟩ := i.2 m hm
  exact ⟨S, c, k, exists_honest hC (by have := V.approvers; omega)⟩
/-- **These parties give the key away.** Among three holders, a short program gets a message that holds `s₁` modulo `q`, while no holder has
approved a message and none is signed. -/
theorem careless_shows {σ : Slots} {G : Engine (voted σ)} {ρ : Rule} (x : Picks G ρ) (W : World) {cap : ℕ} (a : Rho × Mat) (s : Pair)
    (l : 0 < G.most) (cp : 1 ≤ cap) :
    Leaves (fun y => (∃ m, y.1 = .sent m ∧ ∀ i, m.1 ⟨0, l⟩ (.plain .long (.release i)) = modq s.1 i) ∧
        (∀ j, (y.2.2.party j).approves = []) ∧ y.2.2.signed = [])
      (endsOver W (a, image a.2 s) (careless ρ {0} cap (hashIn G W) a s) (x.opening W >>= fun _ => asks W (.approved 2 0 0))) := by
  have k : Picks.Orderly cap a s (careless ρ {0} cap (hashIn G W) a s) := ⟨rfl, fun _ _ _ _ => ⟨_, rfl⟩⟩
  refine leaves_bind (k := fun r => pure r.1) (x.opening_waits _ k l cp (fun g g₀ o h T => ?_) _) fun _ h => h
  exact Goes.plain (k := pure) ((x.acts_admitted _ k _ g g₀ h rfl).trans rfl)
    ⟨⟨_, rfl, fun _ => rfl⟩, (x.admitted_unsigned h).1, (x.admitted_unsigned h).2.2.2⟩
end ExactSeeds.SlotRuns.Witness
