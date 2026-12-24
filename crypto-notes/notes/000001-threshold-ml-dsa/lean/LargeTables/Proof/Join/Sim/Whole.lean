import LargeTables.Proof.Join.Sim.Step

/-! # The middle game and the translator on true values agree -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Desk Stock Named Move With keyPoints still)
open MoulinTables (Name Item Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key} {dealer : Bool}

theorem odds_le {x y : O F Prop} (c : Paired (fun a b => a → b) (fun a => ¬ a) x y) : odds x ≤ odds y := by
  have e (x : O F Prop) : odds x = mean (lawWith (ro law) x fun _ => none) fun r => ind r.1 := by
    rw [Over.odds, ← mean_ind_true, MoulinCores.Blur.lazy_ro, mean_map]
  rw [e, e]
  simpa using c _ (ro law) (fun _ => none) (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _) fun a b r =>
    r.elim (fun r => ind_mono r.1) fun r => (ind_neg r).le.trans zero_le
/-- The stock after the ideal key step. -/
def opening (key : KeyOnly.Key) : Stock F.rings := { desk := { book := { key := shownKey key, keyed := True } } }
theorem wired_key : (wiredAll C C' N ν key [.key] ({} : Stock F.rings)).Same (pure (opening key)) := by
  have e : wiredAll C C' N ν key [.key] ({} : Stock F.rings) = sample (.pure (shownKey key, ({} : Vault p))) >>= fun r =>
      pure { desk := { book := { key := r.1, keyed := True } }, vault := r.2 } := by
    simp only [wiredAll, wiredO, Wire.turn, Wire.Stock.asks, Book.step, if_false]; rfl
  rw [e]; exact Prog.Same.sample_pure _ _
theorem link_first (hK : KeyTest key.2) : Link C C' X key dealer ({} : F.Home) {} (fun _ => none) ({} : F.Home).desk (opening key) :=
  ⟨reach_first, rfl, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, nofun, by simp only [opening, shownKey, if_pos hK]; rfl, nofun, rfl, nofun,
    fun _ _ e => absurd rfl e, ⟨nofun, nofun⟩, nofun, fun _ => ⟨fun _ _ _ => ⟨id, rfl⟩, nofun⟩⟩
theorem stays (ok : Setup F X C C') (x : Move' F) (m : Mid F) (b : Bad C C' X key dealer m) :
    Lands (fun r => Bad C C' X key dealer r.2) (middle C C' N X ν dealer key x m) :=
  (middle_moves dealer key x m b.1).mono fun _ mv =>
    ⟨b.1.step ok rewrites_star mv, fun so => b.2 (b.1.sound_of ok rewrites_star (by cases dealer <;> rfl) mv so)⟩
theorem runs_paired (ok : Setup F X C C') (hK : KeyTest key.2) {α : Type} (P : Acts F α) :
    Paired (fun a b => a.1 = b.1 ∧ Rel C C' X key dealer a.2 b.2) (fun a => Bad C C' X key dealer a.2) (runM C C' N X ν dealer key P)
      (runR C C' N X ν key dealer (star C' dealer key) P) := by
  refine Paired.same (y := whole P (right C C' N X ν key dealer (star C' dealer key)) (({}, {}), opening key)) ?_ (.refl _) (wired_key.left _)
  unfold runM Over.whole
  refine (Paired.serve (Inv := Rel C C' X key dealer) (Bad := Bad C C' X key dealer) (fun z m r h => ?_) (fun z m b => ?_) P).2 _ _ ⟨_, rfl, link_first hK⟩
  · rcases z with z | x
    · exact Paired.map ((Paired.refl (Lost := fun _ => False) _).mono (fun _ _ e => .inl ⟨e, h⟩) fun _ e => e.elim)
    · obtain ⟨s, f, d⟩ := m; obtain ⟨r, w⟩ := r; obtain ⟨D, rfl, h⟩ := h
      exact h.step ok hK x
  · rcases z with z | x
    · exact Lands.map (Lands.all _ fun _ => b)
    · exact stays ok x m b
end Sim
open Sim Over
open MoulinTables (KeyTest)

theorem stepSim : StepSim := fun p F X C C' N ν dealer key P ok _ => by
  refine odds_le ?_
  by_cases hK : KeyTest key.2
  · refine (runs_paired ok hK P).bind ?_ fun a b => Lands.map (Lands.all _ fun _ e => b.2 e.2)
    rintro ⟨m, s, f, d⟩ ⟨_, _, w⟩ ⟨rfl, D, rfl, h⟩
    dsimp only at h ⊢
    by_cases so : Sound key dealer f s
    swap; · exact Paired.lost (Lands.map (Lands.all _ fun _ e => so e.2)) _
    have so' : Sound key dealer f { s with desk := D } := by simpa only [Sound, h.copy] using so
    rcases hk : s.desk.book.key with _ | k
    · exact Paired.lost (by simp only [winsL, hk]; exact fun e => e.1) _
    obtain rfl := h.pub k hk
    have ns : ¬ s.split := by
      cases dealer
      · exact ((so.resolve_left (by simp)).2.2 _ hk).2
      · exact (h.reach.2.dealt key rfl).2.1
    have sg : w.desk.book.signed = s.desk.book.signed := by rw [h.desk]; rfl
    simp only [winsL, hk, winsR, map_bind, map_pure]
    exact Paired.after _ fun _ => Paired.pure (.inl fun e => ⟨⟨(e.1.resolve_left ns).1, by simp [h.wireKey], sg ▸ (e.1.resolve_left ns).2⟩, so'⟩)
  · refine Paired.lost ((reach_runM ok dealer key P).bind fun r h => ?_) _
    rcases hk : r.2.1.desk.book.key with _ | k
    · simp only [winsL, hk]; exact fun e => e.1
    refine Lands.map (Lands.all _ fun _ e => ?_)
    cases dealer
    · obtain ⟨j, g, st⟩ := (h.2.made rfl).2.1 (.inl (by simp [hk]))
      exact hK ((e.2.resolve_left (by simp)).2.1 ((h.2.made rfl).2.2 j _ st).1).1
    · have := (h.2.dealt key rfl).2.2.1
      simp [hk, shownKey, hK] at this

end LargeTables.Run
