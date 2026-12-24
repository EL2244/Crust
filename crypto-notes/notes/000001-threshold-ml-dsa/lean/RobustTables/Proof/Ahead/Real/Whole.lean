import RobustTables.Proof.Ahead.Real.Moves

/-! # The real game is the caller in the third mode, given the salts in cells -/
noncomputable section
namespace RobustTables.Ahead.RealGame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (coupled_maps)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {τ : Type} {g : Values X} {φ : Formed p} {s : St X τ}

theorem Sound.stay {x : X.Move} {s' : St X τ} (b : Base C s.1.front s.2.1) (w : Grows C x s.1 s.2.1 s.2.2.1 s'.1 s'.2.1 s'.2.2.1) {j c}
    (e : Sound C' g s.1.front s.2.2.1 j c) : Sound C' g s'.1.front s'.2.2.1 j c := by
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 e.1
  have a := (w.names _ _ hm).trans hm.symm
  have n := w.nonces _ (b.made _ e.1)
  have o := w.points _ e.1
  refine ⟨a ▸ e.1, ?_⟩
  have := e.2
  cases c <;> simp only [subject] at a n o <;> simpa only [HoldsAt, Front.at', a, n, o] using this
theorem Inv.next {x : X.Move} (i : Inv C C' g φ s) {l : x.Reply × X.State × τ} {r : x.Reply × St X τ} (a : Post C C' g x φ s l r)
    (b : Base C r.2.1.front r.2.2.1) (w : Grows C x s.1 s.2.1 s.2.2.1 r.2.1 r.2.2.1 r.2.2.2.1) : ∃ φ', l.2 = back φ' r.2 ∧ Inv C C' g φ' r.2 := by
  obtain ⟨-, φ', e, a₁, a₂, a₃, a₄⟩ := a
  refine ⟨φ', e, b, a₁.trans i.set, fun j y u v => ?_, fun j c u => ((a₄ j c u).elim (i.told j c) id).stay i.base w⟩
  rcases w.busy j _ u with z | z
  · rw [a₂ j y z, i.salts j y z v, (w.formed j y (.inr fun q => by rw [q] at z; rcases z with z | z | z <;> cases z)).1]
  · exact a₃ j y z.1 z.2 v

theorem real_salts (k : Keeps) (a : Salts) : Real := by
  intro p X C C' Q ε ν key α A test τ h t F
  rw [mean_lawWith_seq, a p X C C' Q ε ν key α A τ h t F, mean_map]
  refine drawn_le ν _ _ _ _ fun g => ?_
  rw [caller, via_bind', via_serve', fixed_seq, mean_bind, fixed_serve, fixed_serve]
  have start : Inv C C' g 0 (({}, {}, {}, t) : St X τ) :=
    have idle : ¬ Busy .fresh := by rintro (u | u | u) <;> cases u
    ⟨⟨fun _ _ u => (idle u).elim, fun _ u => (u rfl).elim, fun _ _ u => (idle (.inr u)).elim, nofun, nofun, nofun⟩, rfl, fun _ _ u => (idle u).elim, nofun⟩
  have sim : MoulinCores.Sim (fun (l : X.State × τ) (s : St X τ) => ∃ φ, l = back φ s ∧ Inv C C' g φ s)
      (fun x s => fixed g (salted C C' Q h key x s)) fun x s => fixed g ((Ahead.beside C C' Q h .real key x s).via (onTables ν C)) := by
    rintro x _ s ⟨φ, rfl, i⟩
    rcases x with z | x
    · refine (congrArg₂ (Coupled _ 1 0) (fixed_map g _ _) (ev_map ν C g _ _)).mpr ?_
      rw [fixed_sample, show ev ν C g (sample (h z s.2.2.2)) = h z s.2.2.2 from PMF.bind_pure _]
      exact coupled_maps _ fun r _ => ⟨rfl, φ, rfl, i.base, i.set, i.salts, i.told⟩
    · refine (coupled_on (post_move ν C C' Q h g key F i x) (ends_fixed g ((k p X C C' Q ε τ h .real key x s F i.base).via _))).mono
        (fun l r e => ⟨e.1.1, i.next e.1 e.2.1 e.2.2⟩) le_rfl le_rfl
  refine (sim.run A ⟨0, rfl, start⟩ _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by rw [one_mul, add_zero])
  rintro ⟨a, l⟩ ⟨b, s⟩ e
  dsimp only at e
  obtain ⟨rfl, φ, rfl, -⟩ := e
  refine le_of_eq ?_
  rw [via_map, via_sample, fixed_map, fixed_sample, mean_map]; rfl

end RobustTables.Ahead.RealGame
