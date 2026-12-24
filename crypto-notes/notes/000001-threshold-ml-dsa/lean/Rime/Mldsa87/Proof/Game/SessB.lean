import Rime.Mldsa87.Proof.Game.SessKeep
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Sess
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Masked
open Function (update update_self update_of_ne update_eq_self)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W}

theorem kept_sign {P st L} {lk : ℕ × ℕ → Link ρ W} {m hd l salt c} (h : Kept g P st L lk m hd) (hl : L.revealed (m, hd) = some l)
    (o : (lk (m, l)).other = some ((hd, salt), some c)) :
    Kept g P { st with revealed := update st.revealed hd none } L (update lk (m, l) { lk (m, l) with other := none }) m hd := by
  refine ⟨h.offered, fun l' hl' => ?_, fun v hv => ?_, fun hv l' hl' salt => ?_, fun v hv => ?_, fun _ l' hl' salt c => ?_⟩
  · have := h.offer l' hl'
    rcases at_link (lk := lk) (m := m) (l := l) (l' := l') with ⟨rfl, -⟩ | ⟨-, e⟩
    · rw [this.2] at o; cases o
    · exact e ▸ this
  · obtain ⟨l', hl', salt, o', a⟩ := h.committed v hv
    rcases at_link (lk := lk) (m := m) (l := l) (l' := l') with ⟨rfl, -⟩ | ⟨-, e⟩
    · rw [o'] at o; cases o
    · exact ⟨l', hl', salt, e ▸ o', a⟩
  · rcases at_link (lk := lk) (m := m) (l := l) (l' := l') with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [nofun, h.uncommitted hv l' hl' salt]
  · simp at hv
  · obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
    rw [update_self]; nofun
theorem sign (lg : Plan.Logged) {k : Counts} (m hd sd) : Moves g k (.request m (.sign hd sd)) := by
  intro O Rep γ s L b F F' h hF _
  have K := h.kept m hd
  cases hP : s.processes[m]? with
  | none =>
    rw [up_none hP]; simp only [relay]
    split
    · rw [mean_map, low_none γ (h.procs ▸ hP)]; exact hF _ _ _ _ h
    · rw [mean_pure]; exact hF _ _ _ _ h
  | some P =>
  rw [up_some hP]
  cases hr : (s.kept m).revealed hd with
  | none =>
    rw [upper_sign_none _ _ _ hr, avg_pure]; simp only [relay, notes, List.map_nil, upper_same]
    split
    · rename_i l hl
      rw [mean_map, low_some γ (h.procs ▸ hP), lower_sign_none _ _ _ _ (K.unrevealed hr l hl), avg_pure]
      simp only [notes, List.map_nil, lower_same]; exact hF _ _ _ _ h
    · rw [mean_pure]; exact hF _ _ _ _ h
  | some y =>
    obtain ⟨v, c⟩ := y
    obtain ⟨l, hl, salt, o, a, ha, hv⟩ := K.revealed _ hr
    obtain rfl : P = a := Option.some.inj (hP.symm.trans ha)
    have hl : L.revealed (m, hd) = some l := hl
    obtain rfl := valued.1 hv
    simp only [relay, hl]
    rw [upper_sign _ _ _ hr, avg_pure, mean_map, low_some γ (h.procs ▸ hP), lower_sign _ _ _ _ o, avg_pure]
    refine hF _ _ _ _ (h.change (kept_sign K hl o) (fun u hu => ⟨rfl, rfl, update_of_ne hu ..⟩) (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (keyed_old o) nofun ⟨le_rfl, h.used fun e => by rw [e] at o; cases o⟩ ((lg _ _ _ _ h.logs).1 _))

theorem kept_gone {P st L} {lk : ℕ × ℕ → Link ρ W} {m hd l salt} (h : Kept g P st L lk m hd) (hl : L.committed (m, hd) = some l)
    (o : (lk (m, l)).other = some ((hd, salt), none)) :
    Kept g P { st with committed := update st.committed hd none } L (update lk (m, l) { lk (m, l) with other := none }) m hd := by
  refine ⟨h.offered, fun l' hl' => ?_, fun v hv => ?_, fun _ l' hl' salt => ?_, fun v hv => ?_, fun hv l' hl' salt c => ?_⟩
  · have := h.offer l' hl'
    rcases at_link (lk := lk) (m := m) (l := l) (l' := l') with ⟨rfl, -⟩ | ⟨-, e⟩
    · rw [this.2] at o; cases o
    · exact e ▸ this
  · simp at hv
  · obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
    rw [update_self]; nofun
  · obtain ⟨l', hl', salt, o', a⟩ := h.revealed v hv
    rcases at_link (lk := lk) (m := m) (l := l) (l' := l') with ⟨rfl, -⟩ | ⟨-, e⟩
    · rw [o'] at o; cases o
    · exact ⟨l', hl', salt, e ▸ o', a⟩
  · rcases at_link (lk := lk) (m := m) (l := l) (l' := l') with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [nofun, h.unrevealed hv l' hl' salt c]
theorem kept_bound {P st L} {lk : ℕ × ℕ → Link ρ W} {m hd l salt v c} (h : Kept g P st L lk m hd)
    (hl : L.committed (m, hd) = some l) (o : (lk (m, l)).other = some ((hd, salt), none)) (hv : ∃ a ∈ P, Valued g a hd salt v) :
    Kept g P { st with committed := update st.committed hd none, revealed := update st.revealed hd (some (v, c)) }
      { L with revealed := update L.revealed (m, hd) l } (update lk (m, l) { lk (m, l) with other := some ((hd, salt), some c) })
      m hd := by
  refine ⟨h.offered, fun l' hl' => ?_, fun v hv => ?_, fun _ l' hl' salt => ?_, fun y hy => ?_, fun hv => ?_⟩
  · have := h.offer l' hl'
    rcases at_link (lk := lk) (m := m) (l := l) (l' := l') with ⟨rfl, -⟩ | ⟨-, e⟩
    · rw [this.2] at o; cases o
    · exact e ▸ this
  · simp at hv
  · obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
    rw [update_self]; nofun
  · obtain rfl : (v, c) = y := by simpa using hy
    exact ⟨l, update_self .., salt, by rw [update_self], hv⟩
  · simp at hv
theorem reveal (lg : Plan.Logged) {k : Counts} (fits : ∀ s : State ρ W, ¬ Over k s → Fits k s.log)
    (rm : ∀ (l l' : Log ρ W) gid, Logs l l' → ∀ j S ct msg, Fits k ((gid, j, .bind S ct msg) :: l) →
      (room (G := setting ρ W) l' gid).bind ct) (m hd S cms sum ctx msg) :
    Moves g k (.request m (.reveal hd S cms sum ctx msg)) := by
  intro O Rep γ s L b F F' h hF dead
  have K := h.kept m hd
  cases hP : s.processes[m]? with
  | none =>
    rw [up_none hP]; simp only [relay]
    split
    · rw [mean_map, low_none γ (h.procs ▸ hP)]; exact hF _ _ _ _ h
    · rw [mean_pure]; exact hF _ _ _ _ h
  | some P =>
  rw [up_some hP]
  cases hr : (s.kept m).committed hd with
  | none =>
    rw [upper_reveal_none _ _ _ hr, avg_pure]; simp only [relay, notes, List.map_nil, upper_same]
    split
    · rename_i l hl
      rw [mean_map, low_some γ (h.procs ▸ hP), lower_reveal_none _ _ _ _ (K.uncommitted hr l hl), avg_pure]
      simp only [notes, List.map_nil, lower_same]; exact hF _ _ _ _ h
    · rw [mean_pure]; exact hF _ _ _ _ h
  | some v =>
    obtain ⟨l, hl, salt, o, a, ha, hv⟩ := K.committed _ hr
    obtain rfl : P = a := Option.some.inj (hP.symm.trans ha)
    have hl : L.committed (m, hd) = some l := hl
    have used : L.next ≤ L.next ∧ l < L.next := ⟨le_rfl, h.used fun e => by rw [e] at o; cases o⟩
    obtain rfl := valued.1 hv
    simp only [relay, hl]
    rw [upper_reveal _ _ _ hr, avg_pure, mean_map, low_some γ (h.procs ▸ hP), lower_reveal _ _ _ _ o, avg_pure]
    dsimp only
    by_cases c1 : P.2.i ∈ S.1 ∧ ctx.length < 256
    swap
    · simp only [if_neg c1, notes, List.map_nil, upper_same, lower_same]; exact hF _ _ _ _ h
    simp only [if_pos c1]
    by_cases c2 : cms P.2.i = (Hop.eval (answers g P.2) (values P.1 P.2.toShare hd salt)).commit
    swap
    · rw [if_neg c2, if_neg (fun e => c2 e.1)]
      exact hF _ _ _ _ (h.change (kept_gone K hl o) (fun u hu => ⟨rfl, update_of_ne hu .., rfl⟩) (fun _ _ => ⟨rfl, rfl, rfl⟩)
        (keyed_old o) nofun used ((lg _ _ _ _ h.logs).1 _))
    rw [if_pos c2]
    refine (_root_.em (Over k _)).elim (fun out => (dead _ _ out).le.trans zero_le) fun live => ?_
    rw [if_pos ⟨c2, rm _ _ _ h.logs _ _ _ _ (fits _ live)⟩]
    exact hF _ _ _ _ (h.change (kept_bound K hl o ⟨P, hP, hv⟩) (fun u hu => ⟨rfl, update_of_ne hu .., update_of_ne hu ..⟩)
      (fun _ hy => ⟨rfl, rfl, update_of_ne hy ..⟩) (keyed_old o) (fun _ _ e => by cases e; rfl) used ((lg _ _ _ _ h.logs).1 _))
end Rime.Mldsa87.MaskedForm.Model.Sess
