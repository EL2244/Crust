import Refine.MoulinMajorityFull.Proof.JoinLinkedSpec
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.RunOf
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {r : RunOf G} {t : MoulinMajority.Task G} {d : Duty G} {l l' : List (ℕ × Bytes × Bytes)}

def Writes (r : RunOf G) (l : List (ℕ × Bytes × Bytes)) (d : Duty G) (t : MoulinMajority.Task G) : Prop := r.kind = 1 ∨ r.kind = 4 →
  d.point = G.point r.party ∧ d.origin = r.origin ∧ newHome t = some (G.committee r.party) ∧
  (∃ x ∈ l, x.1 = G.committee r.party ∧ x.2.1 = d.committee ∧ x.2.2 = r.storedUnder) ∧ (r.kind = 1 → r.origin = []) ∧
  (r.kind = 4 → r.origin.length = 64 ∧ ∃ S key ρ, t = .reshare S key ρ ∧ key.rho = r.rho ∧ key.t = r.t ∧
    (∃ x ∈ l, x.1 = key.committee ∧ x.2.2 = r.parts.getD 3 []) ∧
    S = (G.members key.committee).filter fun i => (r.parts.getD 4 []).tail.contains (.ofNat 256 (G.point i)))
theorem Writes.mono (h : r.Writes l d t) (sub : ∀ x ∈ l, x ∈ l') : r.Writes l' d t := fun a =>
  let ⟨a1, a2, a3, ⟨x, hx, a4⟩, a5, a6⟩ := h a
  ⟨a1, a2, a3, ⟨x, sub x hx, a4⟩, a5, fun b =>
    let ⟨b1, S, key, ρ, b2, b3, b4, ⟨y, hy, b5⟩, b6⟩ := a6 b; ⟨b1, S, key, ρ, b2, b3, b4, ⟨y, sub y hy, b5⟩, b6⟩⟩
theorem Writes.congr (h : r.Writes l d t) {r' : RunOf G} (kind : r'.kind = r.kind) (seat : r'.party = r.party)
    (parts : r'.parts = r.parts) (home : r'.storedUnder = r.storedUnder) (origin : r'.origin = r.origin)
    (key : r.kind = 4 → r'.rho = r.rho ∧ r'.t = r.t) : r'.Writes l d t := fun a => by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h (kind ▸ a)
  rw [kind, seat, parts, home, origin]
  exact ⟨a1, a2, a3, a4, a5, fun b => by rw [(key b).1, (key b).2]; exact a6 b⟩
theorem Writes.heard (h : r.Writes l d t) (X : Tables) (c p : Bytes) : (r.heard X c p).Writes l d t := by
  refine h.congr ?_ ?_ ?_ ?_ ?_ fun k4 => ?_ <;> unfold RunOf.heard RunOf.keyed <;> dsimp only <;> split_ifs <;>
    first | rfl | exact ⟨rfl, rfl⟩ | omega
theorem Writes.kept (h : r.Writes l d t) (X : Tables) (c p m : Bytes) : ((r.heard X c p).kept t m).Writes l d t := by
  refine (h.heard X c p).congr ?_ ?_ ?_ ?_ ?_ fun _ => ?_ <;> unfold RunOf.kept <;> split_ifs <;>
    first | rfl | exact ⟨rfl, rfl⟩

end Refine.MoulinMajorityFull.RunOf
