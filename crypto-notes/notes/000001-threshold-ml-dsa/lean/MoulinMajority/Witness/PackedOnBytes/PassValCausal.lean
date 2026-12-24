import MoulinMajority.Proof.Packed.FlowCausal
import MoulinMajority.Proof.Packed.ShapeAll
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Val
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Frame

theorem causal_pts {G : Setup} {t : Task G} (ok : Ok t) (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) (o o' : PartyState G) (go : Goes t γ (n - 1))
    (hk : o.streams = o'.streams) (hd : 3 ≤ n → o.dither = o'.dither) (pts : ∀ b x, x < place t b n → Packed.points t i o b x = Packed.points t i o' b x) :
    (sentAt t γ i n).body o = (sentAt t γ i n).body o' := by
  have late (h : 11 ≤ n) : vals t i o = vals t i o' := by unfold vals; rw [points_sight ok pts h]
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  · rw [sentAt_one l]
  · rw [sentAt_two]; cases o; cases o'; cases hk; rfl
  · rw [sentAt_three]
    dsimp only
    rw [field_sight ok pts hk (hd le_rfl) le_rfl, showing_sight pts hk]
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have lt : rest t false + e < top t false := by
      rw [top_false, start_11]; have := List.mem_range.1 he; unfold roots at this; omega
    have p : Plain t (place t false 3) (plainValue t e) := fun v v' h => h _ (by rw [place_three]; unfold top at lt; simp at lt; omega) (.inl lt)
    exact ⟨fun _ _ _ => rfl, fun q hq => by rw [List.mem_singleton.1 hq]; exact ⟨p, p⟩⟩
  · have sh := shapes G t ok γ (go 3 (by omega))
    rw [sentAt_show l l']
    dsimp only
    rw [showing_sight pts hk _ (sh.shows n (mem_Icc.2 ⟨by omega, by omega⟩)),
      audit_sight ok pts (hd (by omega)) (by omega) (test_three.1 (go 3 (by omega))).2]
    by_cases h7 : n = 7
    swap
    · rw [if_neg h7, if_neg h7]
    subst h7
    have : (fun j : ℕ => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o))) = fun j : ℕ => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o')) := by
      funext j
      rcases e : (crossRelations t (γ 3))[j]? with _ | x
      · simp only [Option.elim]
      obtain ⟨h1, h2⟩ := sh.spent x (List.mem_of_getElem? e)
      simp only [Option.elim]
      exact onPoints_sight (kept_sight pts h1) fun p m => ⟨kept_sight pts (h2 p m).1, kept_sight pts (h2 p m).2⟩
    rw [this, PartyState.padded, PartyState.padded, hk]
  · rw [sentAt_eleven]
    dsimp only
    rw [showing_sight pts hk _ ((shapes G t ok γ (go 3 (by omega))).shows 11 (by simp))]
  · simp only [sentAt_twelve, listSent, late (by omega), points_sight ok pts (by omega)]
  · simp only [sentAt_thirteen, sumSent, late (by omega), hk]
  · simp only [sentAt_fourteen, listSent, late (by omega)]
  · simp only [sentAt_fifteen, sumSent, late (by omega), hk]
  · simp only [sentAt_sixteen, listSent, late (by omega)]
  · simp only [sentAt_seventeen, listSent, gate, fitOf, late (by omega), points_sight ok pts (by omega)]
  · rw [sentAt_lock l]
end MoulinMajority.ByteMove.PkWit.Pass.Val
