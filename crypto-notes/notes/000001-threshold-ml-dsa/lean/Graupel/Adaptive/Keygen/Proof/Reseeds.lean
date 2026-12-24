import Graupel.Adaptive.Keygen.Proof.Reseeds.Lift
/-! # After the ideal key generation, under adaptive corruption: the seed of the table may depend on ρ -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Seeding
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.IdealKeygen (seeded)
open Graupel.IdealKeygen.Seeding (liftKeys)
open Graupel.Keygen.Whole (seeds)
open Graupel.Tamper (Short)
open Graupel.Tamper.Release (Answered)
attribute [local irreducible] Short
variable {E : Evaluator} (blind : IdealKeygen.Blind E) {F : Primitives E} {T N : ℕ} (s : Key) (g : (z : Query) → z.Ans)

/-! ## One answer -/
/-- The state of the game with the other seed. Before the change, the handle is h. -/
def lift (h : Digest) (u : After.Play F T N) : After.Play F T N :=
  ⟨u.chosen, u.changed, liftKeys s u.κ, liftConfig s (if u.changed then none else some h) u.g, u.record⟩
/-- Before the change, the keys rest on the table that the adversary knows. -/
def Tracks (w : Table) (u : After.Play F T N) (b : IdealKeygen.Bodies) : Prop :=
  ¬ u.changed → (∀ b', IdealKeygen.fill b' u.κ.table = IdealKeygen.fill b' w) ∧ (u.chosen → u.κ.table = IdealKeygen.fill b w)
abbrev answer := After.answer After.ideal F T N Answered
theorem oracle_eq (z : Query) (u : After.Play F T N) :
    Common.fixed g (answer (.inl (.inl (.oracle z))) u) = .pure (g z, u) := by
  obtain ⟨_, _ | _, _, _, _⟩ := u <;> rfl
theorem mem_map {α β : Type} {f : α → β} {p : Prog Query Query.Ans α} {y : β} (m : y ∈ (Common.fixed g (f <$> p)).support) :
    ∃ a, f a = y := by
  rw [fixed_map] at m
  obtain ⟨a, -, e⟩ := (PMF.mem_support_map_iff ..).1 m
  exact ⟨a, e⟩
theorem still {α β : Type} {g' : (z : Query) → z.Ans} {f : α → β} {a : α} {b : β} (e : f a = b) :
    Common.fixed g' (.ret b) = (Common.fixed g (.ret a)).map f := e ▸ (PMF.pure_map f a).symm
theorem draw_lift (c : IdealKeygen.Choice) (κ : Keys) : After.ideal.draw c (liftKeys s κ) = After.ideal.draw c κ := by
  have law : c.draw (liftKeys s κ) = (c.draw κ).map (liftKeys s) := by
    simp only [IdealKeygen.Choice.draw, bind, pure, PMF.map_bind, PMF.pure_map]; rfl
  exact (congrArg (PMF.map After.parts) law).trans (PMF.map_comp ..)
variable (w : Table) (h : Digest)
include blind in
theorem answer_lift (x : After.Call After.ideal F T N) (u : After.Play F T N) (b : IdealKeygen.Bodies) (tr : Tracks w u b) :
    ∃ (x' : After.Call After.ideal F T N) (f : After.Reply After.ideal F T N x' → After.Reply After.ideal F T N x × IdealKeygen.Bodies),
      exchange T N F s w x b = f <$> call x' ∧ Common.fixed (turned s w.seed g) (answer x (lift s h u)) =
        (Common.fixed g (answer x' u)).map (fun r => ((f r.1).1, lift s h r.2)) ∧
      ∀ r ∈ (Common.fixed g (answer x' u)).support, Tracks w r.2 (f r.1).2 := by
  have ora (z z' : Query) (f : z'.Ans → z.Ans) (e : f (g z') = turned s w.seed g z) :
      Common.fixed (turned s w.seed g) (answer (.inl (.inl (.oracle z))) (lift s h u)) =
        (Common.fixed g (answer (.inl (.inl (.oracle z'))) u)).map (fun r => (f r.1, lift s h r.2)) ∧
      ∀ r ∈ (Common.fixed g (answer (.inl (.inl (.oracle z'))) u)).support, Tracks w r.2 b := by
    rw [oracle_eq, oracle_eq, PMF.pure_map, e]
    exact ⟨rfl, fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact tr⟩
  obtain ⟨b₀, b₁, κ, c, l⟩ := u
  rcases x with ((z | ⟨i, run, x⟩ | i | ⟨_, x⟩) | d) | ch
  · rcases z with z | z
    swap; · exact ⟨_, _, rfl, ora (.inr z) (.inr z) id rfl⟩
    cases z
    case halvesSk y => exact ⟨_, _, rfl, ora (.inl (.halvesSk y)) (.inl (.halvesSk (Equiv.swap s w.seed y))) id rfl⟩
    case halvesOk y => exact ⟨_, _, rfl, ora (.inl (.halvesOk y)) (.inl (.halvesOk (Equiv.swap s w.seed y))) id rfl⟩
    all_goals exact ⟨_, _, rfl, ora (.inl _) (.inl _) id rfl⟩
  · refine ⟨.inl (.inl (.step i run x)), (·, b), rfl, ?_⟩
    cases b₁
    · exact ⟨(PMF.pure_map (fun r : _ × After.Play F T N => (r.1, lift s h r.2)) (none, ⟨b₀, false, κ, c, l⟩)).symm,
        fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact tr⟩
    refine ⟨?_, fun r m => ?_⟩
    · refine (fixed_map ..).trans ((congrArg _ (step_lift s w.seed g blind i run x c)).trans
        (Eq.symm ((congrArg _ (fixed_map ..)).trans ?_)))
      simp only [PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun r => congrArg (fun y => (r.1, (⟨b₀, true, _, _, y ++ l⟩ : After.Play F T N)))
        (entries_lift s blind κ c (.step i run x) r.1).symm)
    · obtain ⟨y, rfl⟩ := mem_map g m
      exact fun u => (u rfl).elim
  · refine ⟨.inl (.inl (.corrupt i)), _, rfl, ?_⟩
    by_cases ok : (model F T N).corruptible c.log i ∧ ¬ c.log.Corrupt i
    all_goals
      have e (h') : (model F T N).answer (.corrupt i) (liftConfig s h' c) = _ := corrupt_lift s i h' c
      have e' : (model F T N).answer (.corrupt i) c = pure _ := congrArg pure (by first | exact if_pos ok | exact if_neg ok)
      rw [e'] at e
      cases b₁
      · have a : answer (.inl (.inl (.corrupt i))) (lift s h ⟨b₀, false, κ, c, l⟩) = _ := congrArg (fun p => _ <$> _ <$> p) (e (some h))
        have a' : answer (.inl (.inl (.corrupt i))) ⟨b₀, false, κ, c, l⟩ = _ := congrArg (fun p => _ <$> _ <$> p) e'
        rw [a, a']
        exact ⟨still g (by rfl), fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact tr⟩
      · have a : answer (.inl (.inl (.corrupt i))) (lift s h ⟨b₀, true, κ, c, l⟩) = _ := congrArg (fun p => _ <$> p) (e none)
        have a' : answer (.inl (.inl (.corrupt i))) ⟨b₀, true, κ, c, l⟩ = _ := congrArg (fun p => _ <$> p) e'
        rw [a, a']
        exact ⟨still g (by rfl), fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact tr⟩
  · exact x.elim
  · refine ⟨.inl (.inr { d with handle := some (After.handle F T N d (d.table (IdealKeygen.fill b (seeded s w)))) }), (·, b), rfl, ?_⟩
    cases b₀
    · cases b₁ <;> exact ⟨still g (by rfl), fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact tr⟩
    cases b₁
    swap; · exact ⟨still g (by rfl), fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact tr⟩
    refine ⟨still g ?_, fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact fun u => (u rfl).elim⟩
    have := (tr nofun).2 rfl
    obtain ⟨_, _, _, _, _, _⟩ := κ
    cases this
    rfl
  · refine ⟨.inr ch, fun r => (r, r.getD b), rfl, ?_⟩
    cases b₀
    swap; · exact ⟨still g (by rfl), fun r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact tr⟩
    refine ⟨?_, fun r m => ?_⟩
    · refine (fixed_map ..).trans ((congrArg _ ((Proof.Text.fixed_sample ..).trans (draw_lift s ch κ))).trans (Eq.symm
        ((congrArg _ ((fixed_map ..).trans (congrArg _ (Proof.Text.fixed_sample ..)))).trans (PMF.map_comp ..))))
    · obtain ⟨y, rfl⟩ := mem_map g m
      exact fun u => ⟨(tr u).1, fun _ => (tr u).1 _⟩

/-! ## The whole game -/
variable (k : Count)
/-- The game from the keys, the shares and the keys of pairs on. -/
def onKeys (A : After.Adversary After.ideal F T N) (κ : Keys) (x : Party → RQ) (K : Party × Party → Key) : Prog Query Query.Ans Prop :=
  (A (IdealKeygen.fill 0 κ.table, fun _ => none)).serve answer
    ⟨false, false, κ, dealt T N F κ.table (F.hash (.sharing κ.table.toPublished T N)) x K, []⟩ >>= fun r => verdict T N F k r.1 r.2
/-- The game after ρ and the seed are drawn. -/
def onSeeds (ρ seed : Key) (A : After.Adversary After.ideal F T N) : Prog Query Query.Ans Prop := do
  let M ← call (R := Query.Ans) (.inl (.expandA ρ)); let a ← call (R := Query.Ans) (.inl (.halvesSk seed))
  let a' ← call (R := Query.Ans) (.inl (.halvesOk seed))
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  let x ← sample (sharing T ok); let K ← sample (unif (Party × Party → Key))
  onKeys k A ⟨⟨⟨ρ, image M s, seed, b, b'⟩, M, a, a'⟩, s, Γ, g, sk, ok⟩ x K
/-- The adversary reseeded, once it has drawn s. -/
def shown (A : After.Adversary After.ideal F T N) : After.Adversary After.ideal F T N := fun y =>
  Prod.fst <$> (A (seeded s y.1, fun _ => none)).serve (exchange T N F s y.1) 0
include blind in
theorem keys_eq (A : After.Adversary After.ideal F T N) (κ x K) :
    Common.fixed (turned s κ.table.seed g) (onKeys k A (liftKeys s κ) x K) = Common.fixed g (onKeys k (shown s A) κ x K) :=
  serve_lift (lift := lift s (F.hash (.sharing (seeded s κ.table).toPublished T N))) (last := verdict T N F k)
    (Inv := Tracks (IdealKeygen.fill 0 κ.table))
    (answer_lift blind s g (IdealKeygen.fill 0 κ.table) _) (fun f u => by
      refine (fixed_map ..).trans (Eq.trans ?_ (fixed_map ..).symm)
      refine (congrArg _ (goal_lift s κ.table.seed g k _ u.record f u.g)).trans (congrArg (PMF.map · _) (funext fun v => ?_))
      exact congrArg (fun z => u.changed ∧ z ∧ v) (by unfold Short; rfl))
    (A (seeded s (IdealKeygen.fill 0 κ.table), fun _ => none))
    ⟨false, false, κ, dealt T N F κ.table (F.hash (.sharing κ.table.toPublished T N)) x K, []⟩ 0 fun _ => ⟨fun _ => rfl, nofun⟩
omit g in
theorem lazy_eq {p q : Prog Query Query.Ans Prop} (e : ∀ g, Common.fixed g p = Common.fixed g q) :
    lazy Query.law p (fun _ => none) True = lazy Query.law q (fun _ => none) True :=
  have : ∀ z : Query, Countable z.Ans := by
    rintro (z | ⟨_, ⟨_, _, m, _⟩ | _ | ⟨_, _, u, _⟩⟩)
    · cases z <;> infer_instance
    · cases m <;> infer_instance
    · infer_instance
    · cases u <;> infer_instance
  le_antisymm (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).le)
    (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).ge)
omit g in
include blind in
theorem seeds_eq (t ρ) (A : After.Adversary After.ideal F T N) : lazy Query.law (onSeeds k ρ s A) (fun _ => none) True =
    lazy Query.law (onSeeds k ρ t (shown s A)) (fun _ => none) True := by
  rw [← lazy_turn s t]
  refine lazy_eq fun g => ?_
  have ask {β : Type} (g : (z : Query) → z.Ans) (z : Query) (f : z.Ans → Prog Query Query.Ans β) :
      Common.fixed g (call z >>= f) = Common.fixed g (f (g z)) := rfl
  rw [fixed_turn, onSeeds, onSeeds, ask, ask, ask, ask, ask, ask,
    show turned s t g (.inl (.halvesSk s)) = g (.inl (.halvesSk t)) from congrArg (fun y => g (.inl (.halvesSk y))) (Equiv.swap_apply_left ..),
    show turned s t g (.inl (.halvesOk s)) = g (.inl (.halvesOk t)) from congrArg (fun y => g (.inl (.halvesOk y))) (Equiv.swap_apply_left ..)]
  iterate 9 refine congrArg (PMF.bind _) (funext fun _ => ?_)
  exact keys_eq blind s g k A ⟨⟨⟨ρ, _, t, _, _⟩, _, _, _⟩, _, _, _, _, _⟩ _ _
end Seeding
open Classical Common Common.Threshold Seeding Graupel.Keygen.Whole

theorem reseeds : Reseeds := fun T N E F k A blind => by
  have tied : tied T N F k A = (lazy Query.law (sample (unif Key) >>= fun ρ => sample (seeds ρ) >>= fun s =>
      onSeeds k ρ s A) (fun _ => none) True).toReal := congrArg (fun p : PMF Prop => (p True).toReal) (Out.law_random ..)
  have plain (B) : after T N F k B = (lazy Query.law (sample (unif Key) >>= fun ρ => sample (unif Key) >>= fun s =>
      onSeeds k ρ s B) (fun _ => none) True).toReal := by
    refine (congrArg (fun p : PMF Prop => (p True).toReal) (Out.law_random ..)).trans (congrArg ENNReal.toReal (lazy_eq fun g => ?_))
    iterate 9 refine congrArg (PMF.bind _) (funext fun _ => ?_)
    symm
    exact Eq.trans (PMF.bind_map (unif (Fin (T - 1) → RQ)) _ _) rfl
  rw [tied, plain]
  refine congrArg ENNReal.toReal ?_
  have later (ρ t) : lazy Query.law (onSeeds k ρ t (reseeded T N F A)) (fun _ => none) True =
      lazy Query.law (sample (seeds ρ) >>= fun s => onSeeds k ρ t (shown s A)) (fun _ => none) True := by
    refine lazy_eq fun g => ?_
    refine Eq.trans ?_ (show (seeds ρ).bind (fun s => Common.fixed g (onSeeds k ρ t (shown s A))) = _ from rfl)
    iterate 9 refine Eq.trans (congrArg (PMF.bind _) (funext fun _ => ?_)) (PMF.bind_comm ..)
    rfl
  have draw {β : Type} (μ : PMF β) (f : β → Prog Query Query.Ans Prop) : lazy Query.law (sample μ >>= f) (fun _ => none) True =
    ∑' b, μ b * lazy Query.law (f b) (fun _ => none) True := PMF.bind_apply ..
  simp only [draw, later]
  refine tsum_congr fun ρ => congrArg _ ?_
  simp only [fun s t => (seeds_eq blind s k t ρ A).symm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end Graupel.Adaptive.Keygen
