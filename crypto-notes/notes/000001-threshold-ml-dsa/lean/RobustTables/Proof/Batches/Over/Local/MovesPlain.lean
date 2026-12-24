import RobustTables.Proof.Batches.Over.Local.MovesClose

/-! # The moves that name no stream and start no run -/
noncomputable section
namespace RobustTables.Batch.Over.Near
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinTables.Run.Local (flat onto)
open MoulinCores (coupled_seq coupled_maps)
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {α β γ δ : Type}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {ω : Drawn F} {as : Tags (F.setting C C')}
variable {s : Copy Y E} {f : (F.setting C C').Func} {m : E.Sim}

/-- Equal replies and close copies. -/
abbrev Both (ω : Drawn F) (as : Tags (F.setting C C')) (a b : α × Copy Y E) : Prop := a.1 = b.1 ∧ Close ω as a.2 b.2
theorem moved_cp (c : Close ω as s (re s f m)) (x : Y.firm.Move) : Cp N g key (Both ω as) (s.moved x) ((re s f m).moved x) := by
  have hm {h : Home Y} (e : h.fixed = s.home.fixed) (r : h.runs = s.home.runs) : Close ω as { s with home := h } { re s f m with home := h } :=
    c.home e (r ▸ c.runs)
  have other (x : Y.firm.Move) : Cp N g key (Both ω as) ((fun r => (some r, s.note x)) <$> relay x) ((fun r => (some r, (re s f m).note x)) <$> relay x) :=
    .maps _ fun _ => ⟨rfl, hm rfl rfl⟩
  cases x with
  | ask z =>
    cases z with
    | leaf a j t u => exact .maps _ fun _ => ⟨rfl, c⟩
    | root b j l => exact .maps _ fun _ => ⟨rfl, c⟩
    | _ => exact other _
  | pass j b K => exact .ite (fun _ => .maps _ fun _ => ⟨rfl, hm rfl rfl⟩) fun _ => .pure ⟨rfl, c⟩
  | hold j y => exact .ite (fun _ => .maps _ fun _ => ⟨rfl, c⟩) fun _ => .pure ⟨rfl, c⟩
  | commit j a =>
    refine .maps _ fun r => ⟨rfl, ?_⟩
    dsimp only
    cases r.join with
    | none => exact c
    | some y => exact hm rfl rfl
  | audit j a =>
    refine .seq _ fun r => ?_
    cases r with
    | none => exact .pure ⟨rfl, c⟩
    | some y => exact .maps _ fun _ => ⟨rfl, hm rfl rfl⟩
  | _ => exact other _
theorem post_cp (q : QuietPar) (c : Close ω as s (re s f m)) (j n z) :
    Cp N g key (Both ω as) (s.move X (.post j n z)) ((re s f m).move X (.post j n z)) := by
  refine (Cp.engine (engOn_quiet q c g.hash (.inr (z.ask j n)) (by cases z <;> trivial))).bind ?_
  rintro ⟨a, u⟩ ⟨_, u'⟩ ⟨rfl, d, e⟩
  dsimp only at d e ⊢
  split
  · refine .ite (fun _ => .seq _ fun _ => .seq _ fun _ => .pure ⟨rfl, ?_⟩) fun _ => .pure ⟨rfl, d⟩
    exact d.home (by rw [e]) (fun j n rid o h => d.runs j n rid o (by rw [e]; exact h))
  · exact .pure ⟨rfl, d⟩
theorem collect_cp (c : Close ω as s (re s f m)) (j n) : Cp N g key (Both ω as) (s.move X (.collect j n)) ((re s f m).move X (.collect j n)) := by
  simp only [Copy.move]
  rcases h : s.home.runs j n with _ | ⟨rid, o⟩
  · exact .pure ⟨rfl, c⟩
  refine .ite (fun _ => ?_) fun _ => .pure ⟨rfl, c⟩
  obtain ⟨a, e, e'⟩ := engOn_result (X := X) c g.hash j n
  refine (Cp.engine (Rel := fun r r' => r = (a, s) ∧ r' = (a, re s f m)) (by rw [e, e']; exact Coupled.pure ⟨rfl, rfl⟩)).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  have nm : (re s f m).names X rid o = s.names X rid o := by
    unfold Copy.names
    rw [c.known (P := o.program (X.layout o)) (c.runs j n rid o h), show (re s f m).func.records = s.func.records by rw [c.func]; rfl]
  dsimp only
  split
  · rw [nm]
    exact .seq _ fun _ => .seq _ fun _ => .seq _ fun _ => .pure ⟨rfl, c.home rfl c.runs⟩
  · exact .pure ⟨rfl, c⟩
theorem move_cp (q : QuietPar) {s' : Copy Y E} (c : Close ω as s s') (x : Turn Y E) (h₁ : ∀ a b d, x ≠ .fix a b d) (h₂ : ∀ a b, x ≠ .read a b)
    (h₃ : ∀ a b, x ≠ .start a b) : Cp N g key (Both ω as) (s.move X x) (s'.move X x) := by
  obtain ⟨f, m, rfl⟩ : ∃ f m, s' = re s f m := ⟨_, _, c.same⟩
  cases x with
  | fix a b d => exact (h₁ _ _ _ rfl).elim
  | read a b => exact (h₂ _ _ rfl).elim
  | start a b => exact (h₃ _ _ rfl).elim
  | hash z => exact Cp.engine ((engOn_quiet q c g.hash (.inl z) trivial).mono (fun _ _ r => ⟨r.1, r.2.1⟩) le_rfl le_rfl)
  | key named => exact .ite (fun _ => .pure ⟨rfl, c⟩) fun _ => .seq _ fun k => .seq _ fun _ => .pure ⟨rfl, c.keyed True k⟩
  | draw j =>
    refine .ite (fun _ => .pure ⟨rfl, c⟩) fun _ => (Cp.engine (engOn_draw c g.hash j)).map ?_
    rintro ⟨a, u⟩ ⟨_, u'⟩ ⟨rfl, d, e⟩
    refine ⟨rfl, ?_⟩
    dsimp only at d e ⊢
    split
    · exact d.home (by rw [e]) (fun j n rid o h => d.runs j n rid o (by rw [e]; exact h))
    · exact d
  | post j n z => exact post_cp q c j n z
  | collect j n => exact collect_cp c j n
  | cover a => exact .pure ⟨rfl, c⟩
  | move x => exact .ite (fun _ => moved_cp c x) fun _ => .pure ⟨rfl, c⟩

end RobustTables.Batch.Over.Near
