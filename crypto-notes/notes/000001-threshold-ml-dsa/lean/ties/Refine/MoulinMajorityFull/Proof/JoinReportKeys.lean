import Refine.MoulinMajorityFull.Proof.JoinReportMadeWire
import MoulinMajority.Model.Bytes.Names
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables) (ch : Pick) {s : OnState G}

theorem keysMade_init (h : s.1.2.2 = GameState.init) (e : s.1.1.stored = []) : KeysMade s := by
  unfold KeysMade; rw [h, e]; exact ⟨⟨nofun, nofun, nofun⟩, nofun⟩
theorem keysMade_wire (h : KeysMade s) (x : ByteMove G) (f : Feed) :
    KeysMade (joined (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1) :=
  have u := Rooting.wire_made (k := k) (X := X) (ch := ch) x s.1.1 (s.1.2.2, s.2) f ⟨h.1, nofun, h.2⟩; ⟨u.1, u.2.2⟩
theorem Numbered.no_eq {z : GameState G} {a b : KeyInfo} (ha : Numbered z a) (hb : Numbered z b) (e : a.keyNo = b.keyNo) : a.runNo = b.runNo := by
  have lt {a b : KeyInfo} (ha : Numbered z a) (hb : Numbered z b) (h : a.runNo < b.runNo) : a.keyNo < b.keyNo := by
    obtain ⟨⟨x, hx, m⟩, u⟩ := ha
    rw [u, hb.2]
    refine lt_of_lt_of_le ?_ (List.Sublist.countP_le (List.take_sublist_take_left (Nat.succ_le_of_lt h)))
    rw [List.take_add_one, Option.mem_def.1 hx, List.countP_append]
    simp [m]
  rcases lt_trichotomy a.runNo b.runNo with h | h | h
  exacts [absurd e (lt ha hb h).ne, h, absurd e (lt hb ha h).ne']
theorem keyOf_of_matches (h : KeysMade s) (m : ByteMove.Matches s.1.1 (s.1.2.2.2.stored.map fun y => (y.1, y.2.1))) :
    ∀ y ∈ s.1.2.2.2.stored, ∀ y' ∈ s.1.2.2.2.stored, y.2.1.keyNo = y'.2.1.keyNo → y.2.1.rho = y'.2.1.rho ∧ y.2.1.t = y'.2.1.t := by
  intro y hy y' hy' e
  obtain ⟨z, hz, n, a1, a2, a3⟩ := h.1.1 y hy
  obtain ⟨z', hz', n', b1, b2, b3⟩ := h.1.1 y' hy'
  have wire {z} (hz : z ∈ s.1.2.2.2.stored) : ∃ x ∈ s.1.1.stored, x.2.2.1 = z.2.1 := by
    obtain ⟨x, hx, u⟩ := List.mem_map.1 (m.1 ▸ List.mem_map_of_mem (f := fun y : Party G × KeyInfo × Vals => (y.1, y.2.1)) hz :
      (z.1, z.2.1) ∈ s.1.1.stored.map fun x => (x.1, x.2.2.1))
    exact ⟨x, hx, congrArg Prod.snd u⟩
  obtain ⟨x, hx, u⟩ := wire hz
  obtain ⟨x', hx', u'⟩ := wire hz'
  have same : z.2.1 = z'.2.1 := u ▸ u' ▸ (m.2 x hx x' hx').1.1 ((m.2 x hx x' hx').2.2 (by
    rw [u, u']; exact n.no_eq n' (a1.trans (e.trans b1.symm))))
  exact ⟨a2.symm.trans (same ▸ b2), a3.symm.trans (same ▸ b3)⟩
end Refine.MoulinMajorityFull
