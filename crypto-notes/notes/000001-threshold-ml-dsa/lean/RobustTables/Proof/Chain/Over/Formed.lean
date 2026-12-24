import RobustTables.Proof.Chain.Over.FormedAsks
import RobustTables.Proof.Chain.Over.FormedHosts
import RobustTables.Proof.Ahead.Pairs

/-! # The right side has its short form -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {α β σ : Type}
namespace Form
variable {X : Rules F C C'} {N : ℕ} {code : F.Dg → Bytes} {g : Fns Y E} {sd : Side R C σ} {key : Key} {ε : ℝ}

/-- Code of the translator of batches that makes no pass runs as in the game with the ideal run. -/
theorem law_passed {x : Batch.Relay Y E α} (h : Asks Allowed Any x) (w : Y.firm.State) (T : R.Track) (b : Prop × Cut) (u : σ) :
    lawWith (hostS N g sd key) (passed x) ((w, T, b), u) = (runR N g key x w).map fun r => (r.1, (r.2, T, b), u) := by
  refine h.run (H := hostR N g key) (fun w => ((w, T, b), u)) ?_ w
  rintro ((z | y) | z | z) ok w
  · exact (law_relay ..).trans ((host_hash ..).trans (PMF.pure_map (fun r : Out × Y.firm.State => (r.1, (r.2, T, b), u)) (_, w)).symm)
  · refine (law_relay ..).trans (host_move _ _ _ _ _ (fun M _ play => ?_) ?_)
    all_goals cases y <;> first | rfl | exact ok.elim
  · exact (law_own ..).trans (PMF.pure_map (fun r : _ × Y.firm.State => (r.1, (r.2, T, b), u)) (_, w)).symm
  · exact (law_own ..).trans (PMF.pure_map (fun r : _ × Y.firm.State => (r.1, (r.2, T, b), u)) (_, w)).symm
theorem act_batch (x : Batch.Turn Y E) (rides : Rides x) (r : HallR E R σ) :
    actR X N code g sd key (.batch x) r = (right X N g key x r.1).map fun a => (a.1, a.2, r.2) := by
  have e : move X code (.batch x) (r.1.1, r.2.K) = (fun a => (a.1, a.2, r.2.K)) <$> passed (R := R) (r.1.1.move X x) := by
    cases x
    case cover => exact rides.elim
    case move y => cases y <;> first | rfl | exact rides.elim
    all_goals rfl
  rw [actR, e, lawWith_map, law_passed (asks_move _ x rides), Batch.Over.right, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl
theorem form_batch (k) (x : Batch.Turn Y E) (rides : Rides x) (r : HallR E R σ) :
    formBy code g sd key k (.batch x) r = (k x r.1).map fun a => (a.1, a.2, r.2) := by
  cases x
  case cover => exact rides.elim
  case move y => cases y <;> first | rfl | exact rides.elim
  all_goals rfl
/-- A move of the run that is passed on, and changes no note of the translator. -/
theorem act_relay (x : R.Turn C) (r : HallR E R σ) : (lawWith (hostS N g sd key) ((·, r.1.1, r.2.K) <$> relay (E := E) (.inr (.inr x)))
    ((r.1.2, r.2.track, r.2.broken, r.2.cut), r.2.side)).map
      (fun a => (a.1.1, (a.1.2.1, a.2.1.1), (⟨a.1.2.2, a.2.1.2.1, a.2.1.2.2.1, a.2.2, a.2.1.2.2.2⟩ : Rest R σ))) =
      inGame g sd key x r := by
  rw [lawWith_map, law_relay, PMF.map_comp, ← run_inGame (N := N)]
  rfl
theorem act_run (x : R.Turn C) (r : HallR E R σ) : actR X N code g sd key (.run x) r = runBy code g sd key x r := by
  cases x with
  | ask z => exact act_relay (.ask z) r
  | fix k => exact act_relay (.fix k) r
  | offer b o =>
    simp only [actR, move, runBy]
    split_ifs
    · rw [lawWith_map, lawWith_seq, law_relay, host_leave, PMF.pure_bind, ← act_relay (N := N), lawWith_map]; rfl
    · exact PMF.pure_map ..
  | root j b ρ =>
    simp only [actR, move, runBy]
    split_ifs
    · exact act_relay (.root j b ρ) r
    · exact PMF.pure_map ..
  | reply j b y =>
    simp only [actR, move, runBy]
    split_ifs
    · rw [lawWith_map, law_relay, PMF.map_comp, ← run_inGame (N := N), PMF.map_comp]; rfl
    · exact PMF.pure_map ..
  | list j b l =>
    simp only [actR, move, runBy]
    split_ifs
    · rw [lawWith_map, law_relay, PMF.map_comp, ← run_inGame (N := N), PMF.map_comp]; rfl
    · exact PMF.pure_map ..
  | start j b x =>
    simp only [actR, move, runBy]
    by_cases a : Runs r.1.1.home j b
    swap
    · rw [if_neg a, if_neg fun h => a h.1]; exact PMF.pure_map ..
    rw [if_pos a, lawWith_seq, law_passed (asks_engine _ _), runR_engine, engOn, eng_result, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    dsimp only
    by_cases c : ∃ out, r.1.1.func.stand j (r.1.1.home.under j b) = .passed out ∧ x = code out.digest
    · obtain ⟨out, e, c⟩ := c
      rw [if_pos ⟨out, by rw [e], c⟩, if_pos ⟨a, out, e, c⟩]
      exact act_relay (.start j b x) r
    · rw [if_neg, if_neg fun h => c h.2]
      · exact PMF.pure_map ..
      rintro ⟨out, e, d⟩
      refine c ⟨out, ?_, d⟩
      generalize r.1.1.func.stand j (r.1.1.home.under j b) = z at e
      cases z <;> cases e
      rfl
theorem act_told (j c) (r : HallR E R σ) (h : Pairs.Whole C C'.1 key g.right r.1.2) :
    actR X N code g sd key (.told j c) r = .pure (j ∉ C ∧ c.elim (· ∈ r.1.2.1.told j) (· ∈ r.1.2.2.1.told j), r) := by
  obtain ⟨⟨s, G, W, V⟩, K, T, b, u, D⟩ := r
  simp only [actR, move]
  by_cases a : j ∈ C
  · rw [if_pos a, show (j ∉ C ∧ c.elim (· ∈ G.told j) (· ∈ W.told j)) = False from eq_false fun h => h.1 a]; exact PMF.pure_map ..
  rw [if_neg a]
  have one {t : PMF Prop} {m : Prop} (e : m → t = .pure True) : t.map (fun t => t ∧ (j ∈ C ∨ m)) = .pure (j ∉ C ∧ m) := by
    by_cases d : m
    · rw [e d, PMF.pure_map]; exact congrArg _ (propext ⟨fun _ => ⟨a, d⟩, fun _ => ⟨trivial, .inr d⟩⟩)
    · rw [show (fun t : Prop => t ∧ (j ∈ C ∨ m)) = const _ (j ∉ C ∧ m) from funext fun t => propext ⟨fun h => (h.2.elim a d).elim, fun h => (d h.2).elim⟩]
      exact PMF.map_const ..
  rcases c with c | c
  · rw [Sum.elim_inl, lawWith_map, law_relay, host_move _ _ _ _ _ (fun _ _ _ => rfl) rfl, Firm.move, fixed_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    have := congrArg (PMF.map fun t : Prop => (t, (((s, G, W, V), ⟨K, T, b, u, D⟩) : HallR E R σ))) (one (m := c ∈ G.told j) fun m => (h.2.told j c m).2)
    rw [PMF.map_comp, PMF.pure_map] at this
    exact this
  · rw [Sum.elim_inr, lawWith_map, law_relay, host_move _ _ _ _ _ (fun _ _ _ => rfl) rfl]
    have e : Firm.move C C'.1 N key (.late (.judge j c)) (G, W, V) =
      (fun r => (r.1, G, r.2)) <$> lift ((fun t => (t ∧ (j ∈ C ∨ c ∈ W.told j), W, V)) <$> c.holds C'.1 key W.desk V j) := rfl
    have d (m : c ∈ W.told j) : fixed g.right (lift (V := Ahead.Val) (c.holds C'.1 key W.desk V j)) = .pure True :=
      (Pairs.fixed_rear (X := Y.firm) g.right _).trans (by rw [Pairs.gives_holds, PMF.pure_map, eq_true (h.1.told j c m).2])
    rw [Over.fixed_lift] at d
    rw [e, fixed_map, Over.fixed_lift, fixed_map, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    have := congrArg (PMF.map fun t : Prop => (t, (((s, G, W, V), ⟨K, T, b, u, D⟩) : HallR E R σ))) (one (m := c ∈ W.told j) d)
    rw [PMF.map_comp, PMF.pure_map] at this
    exact this
theorem rides_or (x : Batch.Turn Y E) : Rides x ∨ (∃ a, x = .cover a) ∨ ∃ j b K, x = .move (.pass j b K) := by
  cases x
  case cover a => exact .inr (.inl ⟨a, rfl⟩)
  case move y => cases y <;> first | exact .inl trivial | exact .inr (.inr ⟨_, _, _, rfl⟩)
  all_goals exact .inl trivial
theorem act_form (x : Act E R) (r : HallR E R σ) (h : Pairs.Whole C C'.1 key g.right r.1.2) :
    formBy code g sd key (right X N g key) x r = actR X N code g sd key x r := by
  cases x with
  | batch x =>
    rcases rides_or x with a | ⟨a, rfl⟩ | ⟨j, b, K, rfl⟩
    · rw [form_batch _ x a, act_batch x a]
    all_goals
      show PMF.pure _ = PMF.map _ (PMF.pure _)
      rw [PMF.pure_map]
  | run x => exact (act_run x r).symm
  | told j c => exact (act_told j c r h).symm

/-! ## The invariant of the game is kept -/
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem whole_right (ok : Y.firm.Ok ε) (x : Batch.Turn Y E) (r : Right Y E) (h : Pairs.Whole C C'.1 key g.right r.2) :
    ∀ a ∈ (right X N g key x r).support, Pairs.Whole C C'.1 key g.right a.2.2 := by
  intro a m
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  refine lawWith_inv (Inv := Pairs.Whole C C'.1 key g.right) ?_ _ h y hy
  rintro ((z | x) | z | z) w h r e
  · rwa [(PMF.mem_support_pure_iff ..).1 e]
  · exact Pairs.move_keeps ok x w h e
  all_goals rwa [(PMF.mem_support_pure_iff ..).1 e]
theorem whole_inGame (x : R.Turn C) (r : HallR E R σ) (h : Pairs.Whole C C'.1 key g.right r.1.2) :
    ∀ a ∈ (inGame g sd key x r).support, Pairs.Whole C C'.1 key g.right a.2.1.2 := by
  intro a m
  obtain ⟨⟨⟨y, T, _ | z⟩, u⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exacts [h, ⟨h.1, h.2.note (Set.empty_subset _) (.pass ..)⟩]
theorem whole_form (ok : Y.firm.Ok ε) (x : Act E R) (r : HallR E R σ) (h : Pairs.Whole C C'.1 key g.right r.1.2) :
    ∀ a ∈ (formBy code g sd key (right X N g key) x r).support, Pairs.Whole C C'.1 key g.right a.2.1.2 := by
  have stay {β : Type} (v : β) : ∀ a ∈ (PMF.pure (v, r)).support, Pairs.Whole C C'.1 key g.right a.2.1.2 := fun a m => by
    rwa [(PMF.mem_support_pure_iff ..).1 m]
  cases x with
  | batch x =>
    rcases rides_or x with a | ⟨a, rfl⟩ | ⟨j, b, K, rfl⟩
    · rw [form_batch _ x a]
      intro y m
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact whole_right ok x r.1 h z hz
    · exact stay _
    · exact stay _
  | told j c => exact stay _
  | run x =>
    have both {β : Type} {c : Prop} [Decidable c] {μ : PMF (β × HallR E R σ)} (v : β) (e : ∀ a ∈ μ.support, Pairs.Whole C C'.1 key g.right a.2.1.2) :
        ∀ a ∈ (if c then μ else PMF.pure (v, r)).support, Pairs.Whole C C'.1 key g.right a.2.1.2 := by
      split_ifs
      exacts [e, stay v]
    have maps (z : R.Turn C) (f : z.Reply × HallR E R σ → z.Reply × HallR E R σ) (e : ∀ a, (f a).2.1.2 = a.2.1.2) :
        ∀ a ∈ ((inGame g sd key z r).map f).support, Pairs.Whole C C'.1 key g.right a.2.1.2 := fun y m => by
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      rw [e]; exact whole_inGame z r h w hw
    cases x with
    | ask z => exact whole_inGame (.ask z) r h
    | fix k => exact whole_inGame (.fix k) r h
    | offer b o => exact both _ (whole_inGame (.offer b _) (r.1, _) h)
    | start j b x => exact both _ (whole_inGame (.start j b x) r h)
    | root j b ρ => exact both _ (whole_inGame (.root j b ρ) r h)
    | reply j b y => exact both _ (maps (.reply j b y) _ fun _ => rfl)
    | list j b l => exact both _ (maps (.list j b l) _ fun _ => rfl)
end Form
open Form

theorem formed : Formed := by
  intro p F Y C C' E R _ _ X code N ε t g σ sd u key P
  have first : Pairs.Whole C C'.1 key g.right (startR (E := E) (R := R) u).1.2 := ⟨Pairs.sound_first, Pairs.Before.first⟩
  rw [chanceR, chanceR, chance, chance, lawWith_congr (Inv := fun r : HallR E R σ => Pairs.Whole C C'.1 key g.right r.1.2)
    (h' := hostBy g.right (actR X N code g sd key)) ?_ ?_ P first]
  · rintro (z | x) r h
    exacts [rfl, act_form x r h]
  · rintro (z | x) r h a m
    · rwa [(PMF.mem_support_pure_iff ..).1 m]
    · exact whole_form t.joined.fine.ok x r h a m

end RobustTables.Chain.Onto
