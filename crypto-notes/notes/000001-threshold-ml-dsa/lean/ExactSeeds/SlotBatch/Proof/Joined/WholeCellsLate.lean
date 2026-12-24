import ExactSeeds.SlotBatch.Proof.Joined.WholeCellsTools
import ExactSeeds.SlotBatch.Proof.Joined.KeyCountsGuess
/-! # The whole protocol: hidden streams that are drawn label by label -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Cells
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call KCall hiddenKeys dress)
open SeedEngine.Setup.Setting (Serves Wire Look Draw gate onNames wiredSimulator Joint beneath)
open SeedEngine.Setup.Proof (lawWith_fetch)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {P : SeedEngine.Setup.Setting} {T : Serves S.E Y.keying P}
  {F : P.Dg → Y.keying.Fn} {W : P.Wiring} {ε : Type} (e : (c : S.E.Call) → ε → PMF (Call.Ans S.E c × ε))

/-- After the call that names streams, a further such call does not read its table. -/
structure Once (Fixed : ε → Prop) : Prop where
  stays : ∀ c z, Fixed z → ∀ r ∈ (e c z).support, Fixed r.2
  sets : ∀ t z, ∀ r ∈ (e (.fix t) z).support, Fixed r.2
  still : ∀ t t' z, Fixed z → e (.fix t) z = e (.fix t') z

abbrev Other (Y : S.Keyring) := S.E.KeyName × Y.keying.Other
/-- The calls of an environment that names keys, on the streams `g`. -/
def early (g : Y.keying.Streams) : (c : KCall Y.keying ⊕ P.Draw) → Draws P × ε →
    PMF (Two (KCall.Ans Y.keying) (Draw.Ans P) c × Draws P × ε) :=
  under (fun c z => lawWith e (dress {S.E.plus} (Classical.arbitrary _) g c) z) (keeps (Draw.law P))
/-- A read under a key that is not hidden. -/
def stray : KCall Y.keying ⊕ P.Draw → Bool
  | .inl (.read a _) => decide (a ∉ hiddenKeys {S.E.plus})
  | _ => false
/-- The table that is named to the engine. -/
def tableOf (g : Y.keying.Streams) (k : Y.keying.Named) (p : S.E.Program) : S.E.Table := SeedEngine.Setting.Answers.table fun u =>
  Y.read₀ p u (if u.key ∈ hiddenKeys {S.E.plus} then g (.inl u) else k.at (Classical.arbitrary _) (.inl u))
theorem early_run (g : Y.keying.Streams) {c : S.E.Call} (h : ∀ t, c ≠ .fix t) (u : Draws P × ε) :
    early e g (.inl (.run c)) u = (e c u.2).map fun r => (r.1, u.1, r.2) := by
  have : dress {S.E.plus} (Classical.arbitrary _) g (.run c) = call c := by cases c <;> first | rfl | exact absurd rfl (h _)
  simp only [early, under, keeps, lawWith_map, lawWith_call, this, PMF.map_comp]
  rfl
theorem early_skip (g : Y.keying.Streams) (t) (u : Draws P × ε) : early e g (.inl (.run (.fix t))) u = .pure ((), u) := by
  simp only [early, under, keeps, lawWith_map, lawWith_call, dress, lawWith_pure, PMF.pure_map]
theorem early_fix (g : Y.keying.Streams) (k) (u : Draws P × ε) :
    early e g (.inl (.fix k)) u = (e (.fix (tableOf g k)) u.2).map fun r => (r.1, u.1, r.2) := by
  simp only [early, under, keeps, lawWith_map, lawWith_call, dress, PMF.map_comp]
  rfl
theorem early_read (g : Y.keying.Streams) (a x) (u : Draws P × ε) : early e g (.inl (.read a x)) u =
    .pure (if a ∈ hiddenKeys {S.E.plus} then some (g (.inr (a, x))) else none, u) := by
  simp only [early, under, keeps, lawWith_map, lawWith_call, dress, lawWith_pure, PMF.pure_map]
theorem early_draw (g : Y.keying.Streams) (z) (u : Draws P × ε) :
    early e g (.inr z) u = (ro (Draw.law P) z u.1).map fun r => (r.1, r.2, u.2) :=
  (congrArg (PMF.map _) (lawWith_fetch _ (Draw.law P) z u.1 u.2)).trans (PMF.map_comp _ _ _)

variable {e} {Fixed : ε → Prop}
theorem late_eq (o : Once e Fixed) {α : Type} (φ : α → ℝ≥0∞)
    {D : Prog (KCall Y.keying ⊕ P.Draw) (Two (KCall.Ans Y.keying) (Draw.Ans P)) α} (hD : D.Calls stray 0) (d : Draws P) (z : ε) :
    mean (unif Y.keying.Streams) (fun g => mean (lawWith (early e g) D (d, z)) fun r => φ r.1) =
      mean (lawWith (under e (soil Y)) D ((d, fun _ => none), z)) fun r => φ r.1 := by
  have fix (c : S.E.Call) : (∃ t, c = .fix t) ∨ ∀ t, c ≠ .fix t := by
    by_cases h : ∃ t, c = .fix t
    exacts [.inl h, .inr fun t c => h ⟨t, c⟩]
  refine (mean_joined (V' := fun y : Other Y => Y.keying.Out y.2) _).trans (eager_lazy (μ := unif Y.keying.Streams)
    (h := fun g t => early e (joined (V' := fun y : Other Y => Y.keying.Out y.2) g t)) (h' := under e (soil Y))
    (mk := fun u h => ((u.1, h), u.2)) (Fixed := fun u => Fixed u.2) ?_ ?_ ?_ φ hD (d, z) fun _ => none)
  · rintro ((c | k | ⟨a, x⟩) | y) h
    · obtain ⟨t, rfl⟩ | n := fix c
      · refine .inl ⟨fun u => .pure ((), u), fun _ _ _ => early_skip .., fun u h => ?_⟩
        simp only [under, soil, floor, map_pure, lawWith_pure, PMF.pure_map]
      · refine .inl ⟨_, fun _ _ _ => early_run e _ n _, fun u h => ?_⟩
        have : floor Y call (.inl (.run c)) u.1 = (·, u.1) <$> call c := by cases c <;> first | rfl | exact absurd rfl (n _)
        simp only [under, soil, this, lawWith_map, lawWith_call, PMF.map_comp]
        rfl
    · refine .inr (.inr ⟨fun g u => (e (.fix (tableOf g k)) u.2).map fun r => (r.1, u.1, r.2), fun _ _ _ => early_fix ..,
        fun u h => ?_, fun g u r hr => ?_⟩)
      · simp only [under, soil, floor, lawWith_map, lawWith_sample_seq, lawWith_call, PMF.map_comp, PMF.map_bind]
        rfl
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact o.sets _ _ y hy
    · have a' : a ∈ hiddenKeys {S.E.plus} := by simpa [stray] using h
      refine .inr (.inl ⟨(a, x), some, fun _ _ _ => (early_read ..).trans (by rw [if_pos a']; rfl), fun u h => ?_⟩)
      simp only [under, soil, lawWith_map, lawWith_fetch, PMF.map_comp]
      rfl
    · refine .inl ⟨_, fun _ _ _ => early_draw .., fun u h => ?_⟩
      simp only [under, soil, floor, lawWith_map, lawWith_fetch, PMF.map_comp]
      rfl
  · rintro g g' t ((c | k | ⟨a, x⟩) | y) u h
    · obtain ⟨t, rfl⟩ | n := fix c
      exacts [(early_skip ..).trans (early_skip ..).symm, (early_run e _ n _).trans (early_run e _ n _).symm]
    · rw [early_fix, early_fix, o.still _ _ _ h]
    · simp only [early_read, joined]
    · exact (early_draw ..).trans (early_draw ..).symm
  · rintro g t ((c | k | ⟨a, x⟩) | y) u h r hr
    · obtain ⟨t, rfl⟩ | n := fix c
      · rw [early_skip, PMF.mem_support_pure_iff] at hr
        exact hr ▸ h
      · rw [early_run e _ n] at hr
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact o.stays _ _ h y hy
    · rw [early_fix] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact o.stays _ _ h y hy
    · rw [early_read, PMF.mem_support_pure_iff] at hr
      exact hr ▸ h
    · rw [early_draw] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact h

theorem names_quiet (c) (s) : (onNames T F Wire.opens (wiredSimulator W) {S.E.plus} c s).Calls stray 0 := by
  rcases c with c | n | ⟨c, runs⟩ | ⟨i, m, a, x⟩
  · refine .map (KeyCounts.quiet_via (fun _ => ?_) _)
    exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · simp only [onNames]
    split_ifs with h
    · exact ⟨by simp only [stray, h, not_true, decide_false]; rfl, fun _ => trivial⟩
    · trivial

/-- The layers below an environment of set-up and engine, as one host. -/
theorem serve_rooted {α : Type} (A : Joint Y.keying P (Wire W) Wire.Ans α) (f : Front Y W) (h : Hid Y) :
    (fun y => (y.1.1.1, (⟨y.1.1.2, y.1.2, y.2.1⟩ : Front Y W), y.2.2)) <$>
      ((A.serve (gate T (R := Two (Two Wire.Ans Look.Ans) SeedEngine.Setup.Setting.Down.Ans) (fun c => .ask (.inl c) .ret)
        fun c => .ask (.inr c) .ret) f.gate).serve (onNames T F Wire.opens (wiredSimulator W) {S.E.plus}) f.step).serve
        (soil Y) (f.draws, h) = A.serve (rooted Y T F W) (f, h) := by
  induction A using Prog.induction_do generalizing f h with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ← ih]
  | hc x k ih =>
    simp only [serve_seq, serve_call, rooted, bind_map_left, _root_.map_bind, ← ih]
    rfl

/-- The ideal world of the set-up over an engine, on uniform streams. -/
theorem mean_beneath (o : Once e Fixed) (A : Joint Y.keying P (Wire W) Wire.Ans Prop) (z : ε) :
    mean (unif Y.keying.Streams) (fun g => mean (lawWith e ((beneath T F Wire.opens (wiredSimulator W) {S.E.plus} A).via
      (dress {S.E.plus} (Classical.arbitrary _) g)) z) fun r => ind r.1) =
    mean (Front.start Y W) fun f => mean (lawWith (under e (rooted Y T F W)) A ((f, fun _ => none), z)) fun r => ind r.1 := by
  simp only [lawWith_via, beneath, mean_lawWith_sample_seq, aside, mean_lawWith_map, Front.start, mean_map]
  rw [mean_comm]
  refine congrArg _ (funext fun s => ?_)
  refine (congrArg _ (funext fun g => mean_lawWith_serve _ _ _ _ _ fun r => ind r.1.1)).trans ?_
  refine (late_eq o ind (Prog.Calls.map ((Prog.Calls.serve (o := fun _ => false) (k := 0) (fun x s => names_quiet x s)
    (Prog.Calls.none _ 0) _).mono le_rfl)) _ z).trans ?_
  refine Eq.trans ?_ (mean_lawWith_serve _ _ _ _ _ fun r => ind r.1.1)
  rw [← serve_rooted, mean_lawWith_map, mean_lawWith_map]
  refine Eq.trans ?_ (mean_lawWith_serve _ _ _ _ _ _).symm
  rfl
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Cells
