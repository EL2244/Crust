import Graupel.Flat.Tamper.Seeds.Proof.Steps
/-! # Flat Graupel with a tied seed: the two games have one chance -/
noncomputable section
namespace Graupel.Flat.Tamper.Seeds
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (Short mm mb bm)
open Graupel.Flat.Witness (Conf random_eq carryEvent)
open scoped ENNReal
attribute [local irreducible] Short
variable {E : Evaluator} (blind : Blind E) (s t : Key) (g : (z : Oracle) → z.Ans) {f : Key → Key} {G : Drawing} {F : Primitives E}
  {T N : ℕ} (C : Finset Party)

theorem plain (win : Goal (scheme F T N) (Forgery types)) (A) :
    chance (fun _ => unif Key) G F T N C win A = Keygen.chance G F T N C win A := rfl
attribute [local irreducible] deal step
def liftNow (u : Bool × Bool × Conf (rehashed f F) T N) : Bool × Bool × Conf F T N := (u.1, u.2.1, lift f F u.2.2)
theorem answer_oracle (z) (u : Bool × Bool × Conf F T N) :
    fixed g (Keygen.answer G F T N C (.inl (.inl (.oracle z))) u) = .pure (g z, u) := by
  obtain ⟨_ | _, _ | _, _⟩ := u <;> rfl
theorem turn_fixed {Q σ : Type} {R : Q → Type} (up : (z : Oracle) → Prog Q R z.Ans) (h : (x : Q) → σ → Prog Oracle Oracle.Ans (R x × σ)) (u)
    (e : ∀ z, fixed g ((up z).serve h u) = .pure (g z, u)) (z) : fixed g ((turn s t up z).serve h u) = .pure (turned s t g z, u) := by
  rcases z with (z | _ | _ | _ | _ | _) | z <;> exact e _
theorem serve_one {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Prog Oracle Oracle.Ans (R x × σ)) (x u) :
    (call x : Prog Q R _).serve h u = h x u := bind_pure (h x u)
theorem changed_lift (d t W) : changed d (again f t) W = again f (changed d t W) := rfl
theorem moved_keys (d : Graupel.Tamper.Change) (κ) : d.moved (liftKeys f κ) = liftKeys f (d.moved κ) := rfl
theorem state_lift (d X t i) (u : State E) : state F T N C d X (again f t) i (liftState f u) =
    liftState f (state (rehashed f F) T N C d X t i u) := rfl
theorem config_lift (d W) (c : Conf (rehashed f F) T N) : config F T N C d W (lift f F c) = lift f F (config (rehashed f F) T N C d W c) := by
  exact congrArg (fun u => (⟨liftLog f F ⟨changed d c.log.pub W, c.log.events⟩, u, liftKeys f (d.moved c.shared)⟩ : Conf F T N))
    (funext fun i => state_lift C d (ringElement (Keys.ok c.shared)) (changed d c.log.pub W) i (c.state i))
theorem short_lift (κ : Keys) : Short (liftKeys f κ) = Short κ := by unfold Short; rfl
include blind in
theorem answer_exchange (x : Keygen.Call G F T N) (u) : fixed (turned s t g) (Keygen.answer G F T N C x (liftNow u)) =
    (fixed g ((exchange f G F T N s t x).serve (Keygen.answer G (rehashed f F) T N C) u)).map fun r => (r.1, liftNow r.2) := by
  obtain ⟨b₀, b₁, c⟩ := u
  have still {β : Type} (r : β) (v : Bool × Bool × Conf (rehashed f F) T N) :
      PMF.pure (r, liftNow v) = (PMF.pure (r, v)).map fun r => (r.1, liftNow r.2) := (PMF.pure_map (fun r : β × _ => (r.1, liftNow r.2)) (r, v)).symm
  rcases x with ((z | ⟨i, r, x⟩ | i | ⟨_, x⟩) | d) | ch
  · refine (answer_oracle ..).trans (Eq.trans (still ..) (congrArg _ (turn_fixed s t g
      (fun z => call (R := Keygen.Reply G (rehashed f F) T N) (.inl (.inl (.oracle z)))) _ _ (fun z => ?_) z).symm))
    exact (congrArg (fixed g) (serve_one ..)).trans (answer_oracle ..)
  · refine Eq.trans ?_ (congrArg (fun p => (fixed g p).map _) 
      (serve_one (Keygen.answer G (rehashed f F) T N C) (.inl (.inl (.step i r x))) _).symm)
    cases b₀; · exact still ..
    cases b₁; · exact still none (true, false, c)
    refine (Hop.fixed_map ..).trans ((congrArg _ ((Hop.fixed_map ..).trans (congrArg _ (answer_lift blind s t g i r x c)))).trans
      (Eq.symm ((congrArg _ ((Hop.fixed_map ..).trans (congrArg _ (Hop.fixed_map ..)))).trans ?_)))
    refine ((PMF.map_comp ..).trans (PMF.map_comp ..)).trans (Eq.symm (((PMF.map_comp ..).trans (PMF.map_comp ..)).trans ?_))
    rfl
  · refine Eq.trans ?_ (congrArg (fun p => (fixed g p).map _) 
      (serve_one (Keygen.answer G (rehashed f F) T N C) (.inl (.inl (.corrupt i))) _).symm)
    cases b₀; · exact still ..
    cases b₁; · exact still none (true, false, c)
    simp only [Keygen.answer, Tamper.answer, liftNow, Model.answer, true_or, if_true]
    erw [if_neg fun h => h.1, if_neg fun h => h.1]
    exact still none (true, true, c)
  · exact x.elim
  · refine Eq.trans ?_ (congrArg (fun p => (fixed g p).map _) 
      (serve_one (Keygen.answer G (rehashed f F) T N C) (.inl (.inr d)) _).symm)
    cases b₀; · exact still ..
    cases b₁; swap; · exact still () (true, true, c)
    refine Eq.trans (b := .pure ((), liftNow (true, true, config (rehashed f F) T N C d
      (g (.inl (.inr (place d (rehashed f F).name c.log.pub)))) c))) ?_ (still ..)
    exact congrArg (fun y => PMF.pure ((), true, true, y)) (config_lift C d _ c)
  · refine Eq.trans ?_ (congrArg (fun p => (fixed g p).map _) 
      (serve_one (Keygen.answer G (rehashed f F) T N C) (.inr ch) _).symm)
    cases b₀
    swap; · exact still ..
    refine (Hop.fixed_map ..).trans (Eq.symm ((congrArg _ (Hop.fixed_map ..)).trans ((PMF.map_comp ..).trans ?_)))
    rw [Proof.Text.fixed_sample, Proof.Text.fixed_sample]; rfl
variable (G F T N) in
/-- The run from a state on. -/
def rest (win : Goal (scheme F T N) (Forgery types)) (p : Prog (Keygen.Call G F T N) (Keygen.Reply G F T N) (Forgery types))
    (u : Bool × Bool × Conf F T N) : Prog Oracle Oracle.Ans Prop :=
  p.serve (Keygen.answer G F T N C) u >>= fun r => (fun won => r.2.2.1 ∧ Short r.2.2.2.shared ∧ won) <$> win r.1 r.2.2.2
variable {win : Goal (scheme F T N) (Forgery types)} {win' : Goal (scheme (rehashed f F) T N) (Forgery types)}
  (wins : ∀ s t g a c, fixed (turned s t g) (win a (lift f F c)) = fixed g (win' a c))
include blind wins
theorem rest_lift (p) : ∀ u, fixed (turned s t g) (rest G F T N C win p (liftNow u)) =
    fixed g (rest G (rehashed f F) T N C win' (p.via (exchange f G F T N s t)) u) := by
  induction p with
  | ret a =>
    intro u
    show fixed _ ((fun won => u.2.1 ∧ Short (liftKeys f u.2.2.shared) ∧ won) <$> win a (lift f F u.2.2)) =
      fixed g ((fun won => u.2.1 ∧ Short u.2.2.shared ∧ won) <$> win' a u.2.2)
    rw [Hop.fixed_map, Hop.fixed_map, wins]
    exact congrArg (fun z => PMF.map (fun won => u.2.1 ∧ z ∧ won) _) (short_lift _)
  | draw q k ih => exact fun u => congrArg q.bind (funext fun c => ih c u)
  | ask x k ih =>
    intro u
    have r₁ : rest G F T N C win (.ask x k) (liftNow u) = Keygen.answer G F T N C x (liftNow u) >>= fun r =>
      rest G F T N C win (k r.1) r.2 := Law.bind_assoc ..
    have r₂ : rest G (rehashed f F) T N C win' ((Prog.ask x k).via (exchange f G F T N s t)) u =
        (exchange f G F T N s t x).serve (Keygen.answer G (rehashed f F) T N C) u >>= fun r =>
          rest G (rehashed f F) T N C win' ((k r.1).via (exchange f G F T N s t)) r.2 :=
      (congrArg (· >>= _) (Law.serve_bind ..)).trans (Law.bind_assoc ..)
    rw [r₁, r₂, Hop.fixed_bind, Hop.fixed_bind, answer_exchange blind, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1 r.2)
omit blind wins
variable (G F T N) in
/-- The game after ρ and the seed are drawn. -/
def onSeeds (win : Goal (scheme F T N) (Forgery types)) (A : Keygen.Adversary G F T N) (ρ seed : Key) : Prog Oracle Oracle.Ans Prop := do
  let up (z : Fixed) : Prog Oracle Oracle.Ans z.Ans := call (Sum.inl (Sum.inr z))
  let M ← up (.expandA ρ); let a ← up (.halvesSk seed); let a' ← up (.halvesOk seed)
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  let pub : Published := ⟨ρ, image M s, seed, b, b'⟩
  let t ← expand up F.name pub
  let z ← sample (zeroShares T); let K ← sample (unif (Party × Party → Key))
  let y := begin F T N C t (Flat.dealt F T N t (fun i => ringElement ok + z i) K)
  rest G F T N C win (A (Keygen.hide y.1)) (false, false, ⟨y.2.1, y.2.2, (⟨⟨pub, M, a, a'⟩, s, Γ, g, sk, ok⟩ : Keys)⟩)
theorem chance_seeds (seeds) (win : Goal (scheme F T N) (Forgery types)) (A) : chance seeds G F T N C win A =
    (∑' ρ, unif Key ρ * ∑' s, seeds ρ s * lazy Oracle.dist (onSeeds G F T N C win A ρ s) (fun _ => none) True).toReal := by
  refine (congrArg (fun p : PMF Prop => (p True).toReal) (Out.law_random ..)).trans (congrArg _ ?_)
  refine Eq.trans (b := lazy Oracle.dist (sample (unif Key) >>= fun ρ => sample (seeds ρ) >>= onSeeds G F T N C win A ρ)
    (fun _ => none) True) rfl ((PMF.bind_apply ..).trans (tsum_congr fun ρ => congrArg _ (PMF.bind_apply ..)))
include blind wins in
theorem seeds_eq (ρ) (A : Keygen.Adversary G F T N) : lazy Oracle.dist (onSeeds G F T N C win A ρ (f ρ)) (fun _ => none) True =
    lazy Oracle.dist (onSeeds G (rehashed f F) T N C win' (reseeded f G F T N A) ρ t) (fun _ => none) True := by
  rw [← lazy_turn (f ρ) t]
  suffices e : ∀ g, fixed g ((onSeeds G F T N C win A ρ (f ρ)).via (turn (f ρ) t call)) =
      fixed g (onSeeds G (rehashed f F) T N C win' (reseeded f G F T N A) ρ t) by
    have := random_eq e
    rw [Env.Pr, Env.Pr, Out.law_random, Out.law_random] at this
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 this
  intro g
  have ask {β : Type} (g : (z : Oracle) → z.Ans) (z : Oracle) (k : z.Ans → Prog Oracle Oracle.Ans β) :
    fixed g (call z >>= k) = fixed g (k (g z)) := rfl
  have sk : turned (f ρ) t g (.inl (.inr (.halvesSk (f ρ)))) = g (.inl (.inr (.halvesSk t))) :=
    congrArg (fun y => g (.inl (.inr (.halvesSk y)))) (Equiv.swap_apply_left ..)
  have ok : turned (f ρ) t g (.inl (.inr (.halvesOk (f ρ)))) = g (.inl (.inr (.halvesOk t))) :=
    congrArg (fun y => g (.inl (.inr (.halvesOk y)))) (Equiv.swap_apply_left ..)
  have zm : turned (f ρ) t g (.inl (.inr (.zMatrix (f ρ)))) = g (.inl (.inr (.zMatrix t))) :=
    congrArg (fun y => g (.inl (.inr (.zMatrix y)))) (Equiv.swap_apply_left ..)
  rw [fixed_turn, onSeeds, onSeeds, ask, ask, ask, ask, ask, ask, sk, ok]
  iterate 7 refine congrArg (PMF.bind _) (funext fun _ => ?_)
  have wide (g : (z : Oracle) → z.Ans) (name pub) (k : Table → Prog Oracle Oracle.Ans Prop) :
      fixed g (expand (fun z => call (Sum.inl (Sum.inr z))) name pub >>= k) = fixed g (k ⟨⟨pub, g (.inl (.inr (.expandA pub.ρ))),
        g (.inl (.inr (.halvesSk pub.seed))), g (.inl (.inr (.halvesOk pub.seed)))⟩, g (.inl (.inr (.wMatrix (name pub)))),
        g (.inl (.inr (.zMatrix pub.seed)))⟩) := rfl
  refine (wide ..).trans (Eq.trans ?_ (wide ..).symm)
  dsimp only
  rw [sk, ok, zm]
  iterate 2 refine congrArg (PMF.bind _) (funext fun _ => ?_)
  refine Eq.trans ?_ (rest_lift blind (f ρ) t g C wins _ _)
  have ev : C.toList.map (Event.corrupt (S := scheme F T N)) =
      (C.toList.map (Event.corrupt (S := scheme (rehashed f F) T N))).map (carryEvent F) := by rw [List.map_map]; rfl
  refine congrArg (fixed _) (congrArg₂ (rest G F T N C win) (congrArg A (Prod.ext rfl (funext fun i => ?_)))
    (congrArg (fun l => (false, false, (⟨⟨_, l⟩, _, _⟩ : Conf F T N))) ev))
  by_cases m : i ∈ C <;> simp only [Keygen.hide, begin, m, if_true, if_false] <;> rfl
include blind wins in
theorem tied_eq (A : Keygen.Adversary G F T N) : chance (fun ρ => .pure (f ρ)) G F T N C win A =
    Keygen.chance G (rehashed f F) T N C win' (reseeded f G F T N A) := by
  rw [← plain, chance_seeds, chance_seeds]
  refine congrArg _ (tsum_congr fun ρ => congrArg _ ?_)
  simp only [← seeds_eq blind _ C wins ρ A, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [tsum_eq_single (f ρ) fun s h => by rw [PMF.pure_apply_of_ne _ _ h, zero_mul], PMF.pure_apply_self, one_mul]
theorem exchanges : Exchanges := fun f G E F T N C A blind => by
  refine ⟨tied_eq blind C (fun s t g => goal_lift s t g) A, tied_eq blind C (fun s t g => padded_lift s t g) A, fun qH M few y => ?_⟩
  have keep (c : Keygen.Call G F T N → Bool) (c' : Keygen.Call G (rehashed f F) T N → Bool)
      (same : ∀ s t x, Law.Calls c' (exchange f G F T N s t x) (c x).toNat) (s t) {α : Type}
      (p : Prog (Keygen.Call G F T N) (Keygen.Reply G F T N) α) : ∀ n, Law.Calls c p n → Law.Calls c' (p.via (exchange f G F T N s t)) n := by
    induction p with
    | ret a => exact fun _ _ => trivial
    | draw q k ih => exact fun n u y m => ih y n (u y m)
    | ask y k ih =>
      intro n u
      have := Hop.calls_add (same s t y) fun r => ih r _ (u.2 r)
      rwa [Nat.add_sub_cancel' u.1] at this
  have one (b : Bool → Bool) (s t x) : Law.Calls (fun y => b (onBelow (onBelow Move.isOracle) y)) (exchange f G F T N s t x)
      (b (onBelow (onBelow Move.isOracle) x)).toNat := by
    rcases x with ((z | _ | _ | ⟨_, x⟩) | _) | _
    · rcases z with (z | _ | _ | _ | _ | _) | z <;> exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact x.elim
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
  exact ⟨keep _ _ (one id) _ _ _ _ (few _).1, keep _ _ (one (!·)) _ _ _ _ (few _).2⟩
/-- Some function in the support of a law gives at least its chance, and some function gives at most its chance. -/
theorem between (seeds : Key → PMF Key) (win : Goal (scheme F T N) (Forgery types)) (A : Keygen.Adversary G F T N) :
    (∃ f : Key → Key, (∀ ρ, f ρ ∈ (seeds ρ).support) ∧ chance seeds G F T N C win A ≤ chance (fun ρ => .pure (f ρ)) G F T N C win A) ∧
    ∃ f : Key → Key, chance (fun ρ => .pure (f ρ)) G F T N C win A ≤ chance seeds G F T N C win A := by
  let v (ρ s) := lazy Oracle.dist (onSeeds G F T N C win A ρ s) (fun _ => none) True
  choose f m top using fun ρ => Set.exists_max_image _ (v ρ) (Set.toFinite _) (seeds ρ).support_nonempty
  choose f' m' low using fun ρ => Set.exists_min_image _ (v ρ) (Set.toFinite _) (seeds ρ).support_nonempty
  have one (ρ x) : ∑' s, PMF.pure x s * v ρ s = ∑' s, seeds ρ s * v ρ x := by
    rw [tsum_eq_single x fun s h => by rw [PMF.pure_apply_of_ne _ _ h, zero_mul], PMF.pure_apply_self, one_mul,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have fin (p : Key → PMF Key) : ∑' ρ, unif Key ρ * ∑' s, p ρ s * v ρ s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.tsum_le_tsum fun ρ => mul_le_of_le_one_right' ((ENNReal.tsum_le_tsum fun s =>
      mul_le_of_le_one_right' (PMF.coe_le_one ..)).trans_eq (PMF.tsum_coe _))).trans_eq (PMF.tsum_coe _))
  have le {ρ} {x y : Key → ℝ≥0∞} (h : ∀ s ∈ (seeds ρ).support, x s ≤ y s) : ∑' s, seeds ρ s * x s ≤ ∑' s, seeds ρ s * y s :=
    ENNReal.tsum_le_tsum fun s => by
      by_cases u : s ∈ (seeds ρ).support
      exacts [mul_le_mul_right (h s u) _, by rw [not_not.1 u, zero_mul, zero_mul]]
  refine ⟨⟨f, m, ?_⟩, f', ?_⟩ <;> rw [chance_seeds, chance_seeds] <;>
    refine ENNReal.toReal_mono (fin _) (ENNReal.tsum_le_tsum fun ρ => mul_le_mul_right ?_ _)
  exacts [(le (top ρ)).trans_eq (one ..).symm, (one ..).trans_le (le (low ρ))]
theorem sum_map {R : Type} (coin : PMF R) (h : R → Key) (v : Key → ℝ≥0∞) :
    ∑' s, (coin.map h) s * v s = ∑' r, coin r * v (h r) := by
  simp only [PMF.map, PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [tsum_eq_single (h r) fun s e => by rw [Function.comp, PMF.pure_apply_of_ne _ _ e, mul_zero, zero_mul]]
  rw [Function.comp, PMF.pure_apply_self, mul_one]
theorem mean_form {R : Type} [Fintype R] (coin : PMF R) (g : R → Key → Key) (win : Goal (scheme F T N) (Forgery types))
    (A : Keygen.Adversary G F T N) : chance (fun ρ => coin.map (g · ρ)) G F T N C win A =
      ∑ r, (coin r).toReal * chance (fun ρ => .pure (g r ρ)) G F T N C win A := by
  let v (ρ s) := lazy Oracle.dist (onSeeds G F T N C win A ρ s) (fun _ => none) True
  let w (r : R) := ∑' ρ, unif Key ρ * v ρ (g r ρ)
  have one (ρ x) : ∑' s, PMF.pure x s * v ρ s = v ρ x := by
    rw [tsum_eq_single x fun s h => by rw [PMF.pure_apply_of_ne _ _ h, zero_mul], PMF.pure_apply_self, one_mul]
  have fin (r) : w r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.tsum_le_tsum fun ρ => mul_le_of_le_one_right' (PMF.coe_le_one ..)).trans_eq (PMF.tsum_coe _))
  have e1 : ∑' ρ, unif Key ρ * ∑' s, (coin.map (g · ρ)) s * v ρ s = ∑' r, coin r * w r := by
    simp only [sum_map, w, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun r => tsum_congr fun ρ => mul_left_comm ..
  have e2 (r) : chance (fun ρ => .pure (g r ρ)) G F T N C win A = (w r).toReal :=
    (chance_seeds ..).trans (congrArg ENNReal.toReal (tsum_congr fun ρ => congrArg _ (one ..)))
  rw [chance_seeds]
  refine (congrArg ENNReal.toReal e1).trans ?_
  rw [tsum_fintype, ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (fin r)]
  exact Finset.sum_congr rfl fun r _ => by rw [ENNReal.toReal_mul, e2]
theorem laws' : Laws := fun _ _ _ _ _ C win A => ⟨fun _ _ coin g => mean_form C coin g win A, plain C win A⟩
end Graupel.Flat.Tamper.Seeds
