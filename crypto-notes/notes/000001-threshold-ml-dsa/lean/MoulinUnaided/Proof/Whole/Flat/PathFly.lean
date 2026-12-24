import MoulinUnaided.Proof.Whole.Committees.PathSeats
import MoulinUnaided.Proof.Whole.Flat.Spare
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit.Even.Fly
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Common.Hop (leaves_bind)
open MoulinUnaided.Whole.Pairwise (Given)
open MoulinUnaided.Whole.Pairwise.OnHosts (Public Host Up)
open MoulinUnaided.Whole.DigestLayer (Naming)
open MoulinUnaided.Whole.Lines (Early)
open Moulin.Proof.Box (X)

variable {G : Setup} {k : Kit G} {ρ : ℕ}
  {p : Public k.N} {h : Party G → Option (Host k.N)} {l : Fin (0 + 1)}
attribute [local irreducible] Leaves

variable {b : Bytes} {r : Committee}

theorem early (room : Room k) (pass : Passes k p b r) : let ρ := k.number (k.index b) (r.shape p)
    (G.on ρ \ G.C).Nonempty ∧ ∀ l : Fin 127, #(r.shape p).C ≤ l.val → Early (.upTo l) G ρ := by
  intro ρ
  obtain ⟨sh, -, -⟩ := facts room pass
  have c := sh.counts (room.1.2 ρ).1
  have ne : (G.on ρ \ G.C).Nonempty := by
    rw [sdiff_nonempty]
    intro sub
    have := c.2
    rw [inter_eq_left.2 sub, c.1] at this
    have := pass.2.1.2.1
    have := pass.2.1.2.2.2.2.2
    omega
  exact ⟨ne, fun l hl => Lines.served G l ρ _ room.1 sh hl ne⟩
end MoulinUnaided.Whole.Committees.Wit.Even.Fly
