import Refine.MoulinBlock.Proof.ShorterRounds
/-! # Key generation and resharing have one layout and one program at both sizes -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Classical Function _root_.Moulin _root_.Block.Joined.Layout
open _root_.MoulinUnaided (Layout.placing)
open _root_.MoulinBlock.Engine (Setup)

theorem base_uses {k : Kind} (hk : k.Deals) (p) : ((kindDown k).base p).Uses (kindDown k) := by
  rcases hk with rfl | rfl
  · exact .inl rfl
  · rcases p with (x | l | x) | l
    exacts [nofun, ⟨trivial, Nat.zero_lt_succ _⟩, .inr (.inl ⟨x, rfl⟩), .inr (.inr ⟨rfl, l, rfl⟩)]
theorem shrinks (G : Setup) (k : Kind) (r dst) (hk : k.Deals) : Shrinks (G := G) (Hands k) ((placing k).layout k r dst)
    ((Layout.placing (kindDown k)).layout (kindDown k) r dst) := by
  obtain ⟨a, b, -, -, c, d, e⟩ := down_lists hk
  have sq (s) (u : s.Uses (kindDown k)) := at_up hk (p := .sign s) ⟨u, u⟩
  refine ⟨⟨by rcases hk with rfl | rfl <;> rfl, ⟨a, a.ge.trans c⟩, ⟨?_, ?_⟩, funext fun p => ?_, fun p x => ⟨?_, ?_⟩⟩, fun cells g y => ?_⟩
  · show k.pairs.map _ = ((kindDown k).pairs.map _).map _
    rw [← b, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨l, l'⟩ := e p hp
    exact Prod.ext (Fin.ext (show p.1 % 656 = p.1 % 176 by omega)) (Fin.ext (show p.2 % 656 = p.2 % 176 by omega))
  · exact (List.length_map _).trans_le (b ▸ d.le)
  · exact (congrArg _ (base_up (V := ⟨k, r, 0, 0, fun _ _ => true, 0⟩) hk _).symm).trans (spot_up hk (base_uses hk _))
  · rintro ⟨s, u, h⟩
    obtain ⟨s, rfl⟩ := sign_onto hk u
    have u := (sign_uses hk s).1 u
    have h := (sq s u).symm.trans h
    exact ⟨_, congrArg Prod.fst h, s, u, Prod.ext rfl (congrArg Prod.snd h :)⟩
  · rintro ⟨p, rfl, s, u, h⟩
    exact ⟨upSign s, (sign_uses hk s).2 u, (sq s u).trans (by rw [h]; rfl)⟩
  · let w (s) := uncurry (cellsDown cells) ((Layout.placing (kindDown k)).at (kindDown k) (.sign s))
    let V : View := ⟨k, r, fun s => uncurry cells ((placing k).at k (.sign s)), fun l p => g l (spotNo p), signsOf y, 0⟩
    have same : squares w V = w := funext fun s => by
      rcases s with ⟨i, j⟩ | ⟨_ | _ | c, i, j⟩ | _ | _ | _ | _
      case qm => exact congrArg (uncurry cells) (at_sign hk (s := .qm i j) (congrArg (Nat.nth · (20 * i + j)) (free_eq hk)))
      case bit.cand.key =>
        exact congrArg (uncurry cells) (at_sign hk (s := .bit (.cand (.key c)) i j)
          (congrArg (Nat.nth · (30720 + 44 * c + 2 * i + j)) (free_eq hk)))
      all_goals rfl
    have e : down w V = ⟨kindDown k, r, w, fun l p => g l (spotNo p), 0⟩ := by rw [down, same]; rfl
    have at' (s) (u : s.Uses (kindDown k)) : V.sq (upSign s) = (down w V).sq s := by rw [e]; exact congrArg (uncurry cells) (sq s u)
    have test : V.Squares ↔ (down w V).Squares := ⟨fun a s u => at' s u ▸ a _ ((sign_uses hk s).2 u), fun a s u => by
      obtain ⟨s, rfl⟩ := sign_onto hk u
      have u := (sign_uses hk s).1 u
      exact (at' s u).symm ▸ a s u⟩
    have last : (kindDown k).last = k.last := by rcases hk with rfl | rfl <;> rfl
    show Same _ (if V.Squares then steps _ dst _ 4 V else _) (if _root_.MoulinUnaided.Layout.View.Squares ⟨kindDown k, r, w, _, 0⟩ then
      _root_.MoulinUnaided.Layout.steps _ dst _ 4 ⟨kindDown k, r, w, _, 0⟩ else _)
    rw [← e, last]
    by_cases q : V.Squares
    · rw [if_pos q, if_pos (test.1 q)]; exact same_steps dst _ 4 V hk le_rfl
    · rw [if_neg q, if_neg (mt test.2 q)]; exact Option.Rel.none
theorem programs : Programs := ⟨shrinks, fun Z C R ⟨t⟩ h => by
  cases t
  · rfl
  · exact (not_block h rfl).elim
  · rfl, fun f => ⟨narrow_up f, fun h => share_up h f⟩⟩
end Refine.MoulinBlock.Shorter
