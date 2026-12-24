import Glaze.Game.Quantum.Proof.Wire.ShortTop
/-! # The solvers at the end, with short answers for commitments: the claims -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Classical Function JointTest _root_.Quantum OnEngine Raising
open MoulinUnaided.EngineWire (Suite)
open Sess (Costs row_sizes)
open Sessions.Paid Pool.Clerked
open JointTest.Quantum (lastPair lastCheck lastTarget firstKnown firstMoved)
namespace Short

section
variable {I Q α J G β Z Z₀ Y γ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {V₀ : Z₀ → Type} {U : Y → Type}
/-- Each call goes on as two calls at most. -/
def Twice (τ : (z : Z₀) → Prog Z V (V₀ z)) : Prop := ∀ z, Law.Plain (fun _ => true) (τ z) 2
theorem plain_sent {e : Z → Y} {m : (z : Z) → U (e z) → V z} {p : Prog Z V γ} {n : ℕ} (h : Law.Plain (fun _ => true) p n) :
    Law.Plain (fun _ => true) (p.via fun z => Prog.ask (R := U) (e z) fun v => .ret (m z v)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact h.elim
  | ask z k ih => exact ⟨rfl, h.2.1, fun v => ih _ (h.2.2 _)⟩
variable {τ : (z : Z₀) → Prog Z V (V₀ z)}
theorem Twice.own (u : Twice τ) : Twice (own τ U) := by
  rintro (y | z)
  exacts [⟨rfl, two_pos, fun _ => trivial⟩, plain_sent (U := Two U V) (e := .inr) (m := fun _ v => v) (u z)]
theorem Twice.wider (u : Twice τ) : Twice (wider τ U) := by
  rintro (z | y)
  exacts [plain_sent (U := Two V U) (e := .inl) (m := fun _ v => v) (u z), ⟨rfl, two_pos, fun _ => trivial⟩]
variable (τ) (μ : (z : Z) → PMF (V z))
/-- The layer that holds the oracles at the end of the route. -/
def passing : Layer I (Two R V₀) α I R α := ⟨Unit, Z, V, μ, fun i => pure (i, ()), fun x s => (·, s) <$> own τ R x, fun a _ => pure a⟩
theorem run_passing (B : I → Prog (Q ⊕ Z₀) (Two R V₀) α) : (passing τ μ).run B = fun i => aside μ ((B i).via (own τ R)) := funext fun i => by
  refine congrArg (aside μ) ?_
  show (B i).serve (fun x s => (·, s) <$> own τ R x) () >>= _ = _
  rw [Lifting.serve_via (fun _ => own τ R)]; exact (bind_map_left ..).trans (bind_pure _)
variable {τ}
theorem profile_passing (u : Twice τ) (o : Q → Bool) : (passing (I := I) (α := α) (R := R) τ μ).Profile (Sum.elim o fun _ => true) o (max · 2) := by
  rintro (x | z) s hx
  · exact ⟨.ask (.inl x) .ret, rfl, fun k => ⟨hx, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨_, rfl, fun k => weigh_plain ((u z).mono (le_max_right ..))⟩
theorem flat_passing (u : Twice τ) (c : Q → ℕ) : Sessions.Paid.Flat (passing (I := I) (α := α) (R := R) τ μ) c 1 (Sum.elim c fun _ => 2) 0 :=
  ⟨fun _ => trivial, fun | .inl _, _ => ⟨le_rfl, fun _ => trivial⟩ | .inr z, _ => Costs.map (costs_onRight (p := 1) (u z).calls), fun _ _ => trivial⟩
/-- The circuit around the routed adversary is the circuit with the route in its layer. -/
theorem through_passing (A : Attacker I (Q ⊕ Z₀) (Two R V₀) α) (L : Layer I R α J RG β) :
    Attacker.through ⟨A.S, A.start, fun x => reroute (own τ R) (A.tree x)⟩ ((holding' μ).comp L) = A.through ((passing τ μ).comp L) := by
  have one {δ : Type} (p : Prog (Q ⊕ Z) (Two R V) δ) (s : L.σ) : p.serve ((holding' (I := I) (α := α) μ).comp L).host ((), s) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((·, ()) <$> p).serve (L.inner V) s := by
    induction p generalizing s with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
    | ask x k ih =>
      show (_ <$> (L.inner V x s >>= _)) >>= _ = _ <$> (L.inner V x s >>= _)
      generalize L.inner V x s = w
      induction w with
      | ret y => exact ih y.1 y.2
      | draw l f ih' => exact congrArg (Prog.draw l) (funext ih')
      | ask y f ih' => exact congrArg (Prog.ask y) (funext ih')
  refine congrArg (Attacker.mk _ _) (funext fun j => congrArg (_root_.Quantum.after _) (funext fun y => (serve_reroute ..).trans ?_))
  exact congrArg (Tree.serve · _ _ _) (funext₂ fun x s => one _ s.2)
theorem circuit_passing (A : Attacker I (Q ⊕ Z₀) (Two R V₀) α) (N : Layer I R α J RG β) {a ok q d n} (u : (A.through ((passing τ μ).comp N)).Within a ok q d n ∧
      ∀ i, Same (((passing τ μ).comp N).run A.shadow i) (aside ((passing τ μ).comp N).ν ((A.through ((passing τ μ).comp N)).shadow i))) :
    let B : Attacker I (Q ⊕ Z) (Two R V) α := ⟨A.S, A.start, fun x => reroute (own τ R) (A.tree x)⟩; let L := (holding' μ).comp N
    (B.through L).Within a ok q d n ∧ ∀ i, Same (L.run B.shadow i) (aside L.ν ((B.through L).shadow i)) := by
  intro B L
  have tree : B.through L = A.through ((passing τ μ).comp N) := through_passing μ A N
  have run : L.run B.shadow = ((passing τ μ).comp N).run A.shadow := by
    simp only [L]
    rw [composes, composes, Quantum.Whole.run_holding, run_passing]
    exact congrArg N.run (funext fun i => congrArg (aside μ) (shadow_reroute ..))
  have e : (B.through L).tree = (A.through ((passing τ μ).comp N)).tree := funext fun j => by
    have := through_passing μ A N (τ := τ)
    exact congrFun (eq_of_heq (Attacker.mk.inj this).2.2) j
  refine ⟨⟨⟨u.1.1.1, fun j => e ▸ u.1.1.2 j⟩, fun j => e ▸ u.1.2 j⟩, fun i => ?_⟩
  rw [run, tree]; exact u.2 i
end

variable {Γ : Setting} (n : Numbers) (Qr : ℕ) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (j : Party Γ.ρ) (M : ℕ)
theorem solver_same {X X' : Adversary (scheme₂ Γ) (Forgery (types Γ))} (e : ∀ x, Same (X x) (X' x)) {J β : Type} (pre : J → PMF (Deal Γ.ρ × Public))
    (last : Bytes × Sig → Public → P β) (i) : Prog.Same (JointTest.Quantum.solver n.counts pre last (player (lowered n M) C U j (realize C n.Qa n.Qs Qr X)) i)
      (JointTest.Quantum.solver n.counts pre last (player (lowered n M) C U j (realize C n.Qa n.Qs Qr X')) i) := by
  have := same_run ((plain (realizer n Qr C)).comp (solver (lowered n M) C U j pre last)) e i
  rwa [composes, composes, Quantum.Whole.run_realizer, Quantum.Whole.run_realizer, Quantum.Whole.run_solver, Quantum.Whole.run_solver] at this
variable {U}
theorem hardness_same {B B' : Deal Γ.ρ → Public → P (Bytes × Sig)} (e : ∀ o a, Prog.Same (B o a) (B' o a)) :
    keyOnly (shownDeal U) B = keyOnly (shownDeal U) B' ∧ hardness U B = hardness U B' := by
  have acc (o a t) : Prog.Same (accepting B o a t) (accepting B' o a t) := .left (e _ _) _
  have target (known : PMF (Deal Γ.ρ)) : World.rom.stmsis65 (solving known B) = World.rom.stmsis65 (solving known B') :=
    Prog.Same.pr (.right _ fun a => .right _ fun t => .left (.right _ fun o => .left (e _ _) _) _) _
  refine ⟨JointTest.Proof.pr_same (.right _ fun a => .right _ fun y => .left (e _ _) _), ?_⟩
  unfold hardness
  split_ifs
  · refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (Prog.Same.pr ?_ _) (Prog.Same.pr ?_ _)) (target _)
    · exact .right _ fun a => .right _ fun y => .right _ fun o => acc _ _ _
    · exact .right _ fun a => .right _ fun y => .right _ fun o => acc _ _ _
  · refine congrArg (_ * ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) (JointTest.Proof.pr_same ?_) (JointTest.Proof.pr_same ?_)) (target _))
    · exact .right _ fun a => .right _ fun y => .right _ fun o => acc _ _ _
    · exact .right _ fun a => .right _ fun y => .right _ fun t => .right _ fun o => acc _ _ _
/-- The advantages of a forger, read on runs that act as its solvers. -/
theorem named_of {A : (Γ.test U n.Z).Player (Bytes × Sig)} {run : ∀ J β : Type, (J → PMF (Deal Γ.ρ × Public)) → (Bytes × Sig → Public → P β) → J → P β}
    (kept : ∀ {J β : Type} (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β) (e : ℕ), (∀ r k, Law.Calls (fun _ => true) (last r k) e) →
      ∀ i, Prog.Same (JointTest.Quantum.solver n.counts pre last A i) (run _ _ pre last i)) : let B := (Γ.test U n.Z).forger n.counts A
    keyOnly (shownDeal U) B = keyOnly (shownDeal U) (curry (run _ _ .pure lastPair)) ∧ hardness U B = hardnessBy U run := by
  intro B
  obtain ⟨-, calls, forms⟩ := JointTest.Quantum.solvers (Γ.test U n.Z) n.counts
  obtain ⟨f₀, -, f₂, f₃⟩ := forms A
  have k₀ {J : Type} (pre : J → PMF (Deal Γ.ρ × Public)) := kept pre lastPair 0 fun r k => (calls r k).1
  have k₁ {J : Type} (pre : J → PMF (Deal Γ.ρ × Public)) := kept pre lastCheck 4 fun r k => (calls r k).2.1
  have k₂ {J : Type} (pre : J → PMF (Deal Γ.ρ × Public)) := kept pre lastTarget 3 fun r k => (calls r k).2.2
  have target (known : PMF (Deal Γ.ρ)) : World.rom.stmsis65 (solving known B) =
      World.rom.stmsis65 (curry (run _ _ (firstKnown known) lastTarget)) :=
    Prog.Same.pr (.right _ fun a => .right _ fun t => .left (Prog.Same.trans (f₂ _ _ _) (k₂ _ _)) _) _
  refine ⟨JointTest.Proof.pr_same (.right _ fun a => .right _ fun y => .left (Prog.Same.trans (f₀ _ _) (k₀ _ _)) _), ?_⟩
  unfold hardness hardnessBy
  split_ifs
  · refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (Prog.Same.pr ?_ _) (Prog.Same.pr ?_ _)) (target _)
    · exact .right _ fun a => .right _ fun y => Prog.Same.trans (f₃ _ Deal.secret _ _) (k₁ _ _)
    · exact .right _ fun a => .right _ fun y => Prog.Same.trans (f₃ _ Deal.secret _ _) (k₁ _ _)
  · have grid (r a b) : Prog.Same (do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) (run _ _
        (fun y : Pair × Public => (toOpen U y.1).map fun o => (o.1, y.2.1, y.2.2 + image y.2.1.2 o.2)) lastCheck (r, a, b)) :=
      (Sessions.moved_form (T := Γ.test U n.Z) n.counts A (toOpen U) r a b).trans (k₁ _ (r, a, b))
    refine congrArg (_ * ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) (JointTest.Proof.pr_same ?_) (JointTest.Proof.pr_same ?_)) (target _))
    · exact .right _ fun a => .right _ fun y => grid _ _ _
    · exact .right _ fun a => .right _ fun y => .right _ fun t => grid _ _ _
theorem twice_points {P : MoulinUnaided.EngineWire.Tosses.Plan} : Twice (points P).route := by
  rintro (_ | _ | _ | _)
  exacts [short_points.1 .., ⟨rfl, two_pos, fun _ => trivial⟩, short_points.2.1 .., short_points.2.2 ..]
/-- `WholeSolvers` around an adversary whose own oracles are read through a route of two calls. -/
theorem solvers_routed {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} {τ : (z : Z₀ ⊕ _) → Prog Z V (Two V₀ (Mine₂.Ans (Γ := Γ)) z)} (u : Twice τ) (μ : (z : Z) → PMF (V z))
    (row : Γ.ρ ∈ rows) {𝒜 : Quantal (scheme₂ Γ) V₀} {q d h m : ℕ} (c : 𝒜.Counts q d (h + 2 ^ 21 * m) (2 ^ 5 * m)) {J β : Type} (pre : J → PMF (Deal Γ.ρ × Public))
    (last : Bytes × Sig → Public → P β) (e : ℕ) (he : ∀ r k, Law.Calls (fun _ => true) (last r k) e) : let ℬ := routed τ (clerked C 𝒜)
    let L := (holding' μ).comp ((plain (realizer n Qr C)).comp (solver (lowered n m) C U j pre last)); let all (_ : Bytes ⊕ L.Z) := true
    L.run ℬ.shadow = JointTest.Quantum.solver n.counts pre last (player (lowered n m) C U j (realize C n.Qa n.Qs Qr (ℬ.plays μ))) ∧
    (ℬ.through L).Within all (fun f => Law.Plain all f 2 ∧ Law.Calls Sum.isLeft f 1) q d (2 * h + 2 ^ 33 * (m + 1) + (64 * (n.L + 1) + 2) * n.Qa + e) ∧
    ∀ i, Same (L.run ℬ.shadow i) (aside L.ν ((ℬ.through L).shadow i)) := by
  intro ℬ L all
  obtain ⟨hK, hN⟩ := row_sizes row
  obtain ⟨I, f⟩ := Quantum.Whole.fund_solver (lowered n m) C U j pre last row he
  let N := (plain (realizer n Qr C)).comp (solver (lowered n m) C U j pre last)
  have main := Quantum.Whole.circuit (clerked C 𝒜) ((passing τ μ).comp N) (n := 2 * h + 2 ^ 33 * (m + 1) + (64 * (n.L + 1) + 2) * n.Qa + e)
    (Pass.profile_comp (profile_passing μ u passed) (Pass.profile_comp (Quantum.Whole.profile_realizer n Qr C)
      (Quantum.Whole.profile_solver (lowered n m) C U j pre last))) le_rfl (by norm_num) (caps_clerked hN c)
    ((flat_passing μ u _).comp ((Quantum.Whole.flat_realizer n Qr C row (2 ^ 18) 1).comp f))
    (fun x => Costs.of_le (fun | .inl _ => le_rfl | .inr _ => le_rfl) (Quantum.Whole.costs_messages C hN c _ x)) (by simp only [poolReads, lowered]; omega)
  refine ⟨?_, circuit_passing μ (clerked C 𝒜) N main⟩
  simp only [L]
  rw [composes, composes, Quantum.Whole.run_holding, Quantum.Whole.run_realizer, Quantum.Whole.run_solver]; rfl
end Short
open Short

theorem shortCells : ShortCells := fun G Φ => by
  have a : Nat.card Moulin.Engine.Piece = 2 ^ 512 := Nat.card_eq_fintype_card.trans MoulinUnaided.EngineWire.card_piece
  exact ⟨fun _ _ => a, fun _ _ => (Nat.card_congr Φ.enc).symm.trans a, fun _ _ => rfl, fun _ => rfl⟩
theorem shortSame : ShortSame := by
  intro Γ D oneKey k C R n Qr Φ r Z V ν 𝒜
  refine ⟨plays_same r 𝒜 ν, fun U j M => ?_⟩
  intro B B'
  obtain ⟨-, -, forms⟩ := JointTest.Quantum.solvers (Γ.test U n.Z) n.counts
  have e (o a) : Prog.Same (B o a) (B' o a) := Prog.Same.trans ((forms _).1 o a)
    (Prog.Same.trans (solver_same n Qr C U j M (plays_same r 𝒜 ν) _ _ _) (Prog.Same.symm ((forms _).1 o a)))
  exact ⟨e, hardness_same e⟩
attribute [local irreducible] stacked strippedShort in
theorem shortSolvers_at {Γ : Setting} {D : Draws Γ.ρ Γ.R} {oneKey k C R n Qr} {Φ : Suite (setup Γ C R)} (r U j) {Z : Type} {V : Z → Type} (ν)
    (𝒜 : Networked (All.model D oneKey k n Qr) Φ V) {q d h l} (u : AllCounts 𝒜 q d h l) (row : Γ.ρ ∈ rows) {J β : Type} (pre : J → PMF (Deal Γ.ρ × Public))
    (last : Bytes × Sig → Public → P β) (e : ℕ) (he : ∀ r k, Law.Calls (fun _ => true) (last r k) e) :
    let ℬ := stacked n Qr C (strippedShort r 𝒜 ν); let μ := stackedLaw (strippedShortLaw (Φ := Φ) r ν)
    let L := (holding' μ).comp ((plain (realizer n Qr C)).comp (solver (lowered n (2 * l)) C U j pre last)); let all (_ : Bytes ⊕ L.Z) := true
    L.run ℬ.shadow = JointTest.Quantum.solver n.counts pre last (player (lowered n (2 * l)) C U j (realize C n.Qa n.Qs Qr (ℬ.plays μ))) ∧
    (ℬ.through L).Within all (fun f => Law.Plain all f 2 ∧ Law.Calls Sum.isLeft f 1) q d
      (2 * (h + 520 * l) + 2 ^ 33 * (2 * l + 1) + (64 * (n.L + 1) + 2) * n.Qa + e) ∧
    ∀ i, Same (L.run ℬ.shadow i) (aside L.ν ((ℬ.through L).shadow i)) := by
  obtain ⟨hK, hN⟩ := row_sizes row
  have := solvers_routed n Qr C j (U := U) (τ := road (D := D) (oneKey := oneKey) (k := k) (n := n) (Qr := Qr) (V := V) r (points Φ.plan))
    twice_points.wider.own.wider.wider.wider (stackedLaw (strippedShortLaw (Φ := Φ) r ν)) row
    (Argument.Reduce.measuring_counts C n.Qa n.Qs Qr hN hK (Game.Argument.eight_le row) (free_counts r 𝒜 ν u)) pre last e he
  rw [stacked_short]
  unfold stacked
  exact this
theorem shortSolvers : ShortSolvers := fun _ _ _ _ _ _ _ _ _ r U j _ _ _ ν 𝒜 _ _ _ _ _ _ u _ fit _ _ pre last e he =>
  shortSolvers_at r U j ν 𝒜 u fit.row pre last e he
theorem shortNamed : ShortNamed := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d h l m _ u _ fit B run
  refine named_of n fun pre last e he i => Prog.Same.trans (Prog.Same.symm (solver_same n Qr C U j _ (plays_same r 𝒜 ν) pre last i)) ?_
  obtain ⟨eq, -, same⟩ := shortSolvers_at r U j ν 𝒜 u fit.row pre last e he
  exact eq ▸ same i
attribute [local irreducible] allTotal OnWire.forgery joinedBound hardnessBy hardness JointTest.keyOnly wholeCircuit wholeForger byBorn in
theorem shortAssembled_of (hS : AllSecure) (hN : ShortNamed) (hP : AllPlayed) : ShortAssembled := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V cV ν 𝒜 q d h l m sub u b e fit tame e0 e1 meets L run T Bound
  obtain ⟨s₁, s₂, -⟩ := hS Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m sub u b e fit tame e0 e1 meets
  obtain ⟨n₁, n₂⟩ := hN Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m sub u b fit
  have w := (hP Γ _ _ C R Φ r Z V ν 𝒜 q d h l u).2.2.2 T
  exact ⟨w.symm.trans_le (n₁ ▸ s₁), w.symm.trans_le (n₂ ▸ s₂)⟩
end Glaze.Game.Quantum.Tossing
