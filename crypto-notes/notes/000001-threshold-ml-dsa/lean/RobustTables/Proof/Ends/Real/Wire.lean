import RobustTables.Proof.Ends.Real.Defs

/-! # A move on messages, in the game with early draws and beside the real board -/
noncomputable section
namespace RobustTables.Ends.Real
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinTables.Wire.Ends (State Inv Keeps commitJob post)
open MoulinTables.Wire.Ends.Real (low Both Noises hostBy commitBy below above Rel below_step below_send both_bind both_map send_commit)
open Firm Boards
variable {p : Profile} {X : Firm p} {g : Bytes → Out} (N : Drawing X.R) {C C' : Finset p.Party} {Q : ℕ} {key : Key}

theorem wire_step (x : Wire.Move X.R) (u) (s : State X.R) (B T) (h : Rel g C key u (s, B, T)) :
    Coupled (fun a b => a.1 = b.1.1 ∧ Rel g C key a.2 (b.1.2, b.2)) 1 0 (hostBy g C C' Q key (soonBy N C) (.inr x) u)
      (lawWith (below g C C') (outerBy N C C' Q key x s) (B, T)) := by
  have K : Keeps (R := X.R) C C' Q g key := Wire.Ends.partKeeps p X.R C C' Q g key
  have old (hx : ∀ j a, x ≠ .commit j a) : Coupled (fun a b => a.1 = b.1.1 ∧ Rel g C key a.2 (b.1.2, b.2)) 1 0
      (hostBy g C C' Q key (soonBy N C) (.inr x) u) (lawWith (below g C C') (outerBy N C C' Q key x s) (B, T)) := by
    have c := Wire.Ends.Real.step K (.inr x) u (s, B, T) h
    have e₁ : hostBy g C C' Q key (soonBy N C) (.inr x) u = (hostBy g C C' Q key (Wire.Ends.Real.soon C C') (.inr x) u).map id := by
      rw [PMF.map_id]; cases x <;> first | rfl | exact (hx _ _ rfl).elim
    have e₂ : outerBy N C C' Q key x s = Wire.Ends.outerMove C C' Q key x s := by cases x <;> first | rfl | exact (hx _ _ rfl).elim
    rw [← PMF.map_id (hostBy g C C' Q key (Wire.Ends.Real.soon C C') (.inr x) u)] at c
    rw [e₁, PMF.map_id, e₂]
    exact Coupled.of_map c
  cases x with
  | commit j a =>
    obtain ⟨rfl, i, z⟩ := h
    dsimp only at i z
    simp only [hostBy, commitBy, outerBy]
    split
    swap
    · simp only [lawWith_pure]; exact .pure ⟨rfl, rfl, i, z⟩
    rename_i w
    rw [lawWith_seq, below_step, PMF.bind_map]
    refine both_bind _ fun o ho => ?_
    simp only [comp_apply]
    split
    swap
    · simp only [lawWith_pure]; exact .pure ⟨rfl, rfl, i, z⟩
    rename_i ha
    have one (y) (hy : y = s.noise ∨ a ∉ s.desk.book.committed ∧ ∃ z, y = update s.noise a z) :
        Coupled (fun (a : Option (Message X.R) × _) (b : (Option (Message X.R) × _) × _) => a.1 = b.1.1 ∧ Rel g C key a.2 (b.1.2, b.2)) 1 0
        ((lawWith (low g) (send C C' (s.desk.setting []) (values key s.vault) (y a j) j (.commit a)) T).map fun u =>
          (some ⟨.commit a, u.1⟩, (({ s.desk with book := o.1.2, committed := insert (j, a) s.desk.committed }, s.vault), u.2), y))
        (lawWith (below g C C') (do
          let u ← post (.inr (.send j (.commit a) (commitJob s.desk s.vault (y a) a)))
          pure (some (⟨.commit a, u⟩ : Message X.R), ({ s with
            desk := { s.desk with book := o.1.2, committed := insert (j, a) s.desk.committed }, noise := y } : State X.R))) (B, T)) := by
      obtain ⟨al, next⟩ := K.commit s B j a i w o ho ha y hy
      have e := send_commit C C' key s.desk s.vault (y a) j a
      rw [bind_pure_comp, lawWith_map, below_send g C C' al, PMF.map_comp, ← e]
      exact both_map _ fun u => ⟨rfl, rfl, next _ rfl, z⟩
    rw [soonBy]
    split
    · rw [PMF.pure_map, PMF.pure_bind, pure_bind]; exact one _ (.inl rfl)
    · rename_i n
      rw [PMF.map_comp, PMF.bind_map, bind_map_left, lawWith_sample_seq]
      exact both_bind _ fun v _ => one _ (.inr ⟨n, v, rfl⟩)
  | _ => exact old nofun

theorem partKeeps : PartKeeps := fun _ _ _ N _ _ _ _ x s B T i z o ho =>
  let ⟨_, _, h⟩ := partner_right (wire_step N x _ s B T ⟨rfl, i, z⟩) o ho
  h.2

end RobustTables.Ends.Real
