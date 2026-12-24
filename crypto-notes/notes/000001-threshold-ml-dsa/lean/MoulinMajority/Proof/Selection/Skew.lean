import MoulinMajority.Proof.Selection.Large
import MoulinMajority.Proof.Selection.Reg
import MoulinMajority.Proof.Selection.SkewNote
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem marked_sub {L K : Finset (Party G)} {p : Selector G} (hLK : L ⊆ K) (hI : p.Inv ρ L) (hH : p.Held ρ K)
    (hs : p.suspects = []) : p.marked ⊆ K := fun i hi => by
  rcases mem_marked.1 hi with h | h | h
  · exact hLK (hI.named i h).1
  · exact hH.queue i h
  · simp [hs] at h

theorem countSkew : CountSkew := by
  intro G ρ L K n p hG hne hLK hKon hL hK hk hsk hlife
  have hLon : #(L ∩ G.members ρ) ≤ G.f ρ := (card_le_card inter_subset_left).trans hL
  have hI := life_inv hG hLon (life_univ hlife)
  have hH := life_held wideNames hG hne hLK hKon hL hK hlife
  have hKe : #K ≤ #(G.members ρ) - G.threshold ρ := by omega
  have hR : RegStep := regStep
  rcases lifeSkew_of hR G ρ L K n p hG hne hLK hKon hL hK hk hsk hlife with ⟨-, hs, -, hr⟩ | ⟨-, -, h1 | ⟨-, h1, hr⟩⟩ |
      ⟨hs, -, n0, hn0, hn0n, hr⟩
  · have := regAcc_le hLK hI (marked_sub hLK hI hH hs) hKe hsk hr; omega
  · omega
  · have hIc : (clean p).Inv ρ L := ⟨hI.named, hI.nodup, hI.pairs, hI.pairsNodup, hI.matched, hI.apart⟩
    have hmc : (clean p).marked ⊆ K := marked_sub hLK hIc ⟨hH.queue, fun _ => rfl, hH.stuck, hH.few⟩ rfl
    have := regAcc_le hLK hIc hmc hKe hsk hr; omega
  · have := regAcc_le hLK hI (marked_sub hLK hI hH hs) hKe hsk hr; omega
end MoulinMajority.Bound
