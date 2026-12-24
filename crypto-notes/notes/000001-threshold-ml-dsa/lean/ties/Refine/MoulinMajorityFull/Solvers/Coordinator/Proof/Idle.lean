import Refine.MoulinMajorityFull.Solvers.Coordinator.Statement
import Refine.MoulinMajorityFull.Proof.LevelSplitOra
import Refine.MoulinMajorityFull.Proof.LevelStopGain
import Refine.MoulinMajorityFull.Proof.LevelWhole
import MoulinMajority.Proof.RealXRows
import Common.Threshold.Proof.Fixed
import Common.Tools.Law
import Quantum.Lift.Proof.Layers
/-! # The verdict does not read the attacker's output, and an output that wins nothing leaves the lattice solvers idle -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.ManyKeys MoulinMajority.Reduction
noncomputable section
namespace Refine.MoulinMajorityFull.Blame
open Classical Finset Shared.Games Moulin.Proof Common Shared.Games.Lifted Refine.MoulinMajorityFull.Coordinator Refine.MoulinMajorityFull.Level
variable {G : Setup}

theorem layer_leaves {I Q α β I' Q' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' β) (P : α → Prop) (P' : β → Prop)
    (hl : ∀ a s, P a → Leaves P' (L.last a s)) (A : I → Common.Prog Q R α) (hA : ∀ y, Leaves P (A y)) (i : I') : Leaves P' (L.run A i) := by
  unfold Layer.run aside
  refine leaves_bind' (leaves_serve_fst _ _ _ ?_) fun r hr => hr
  refine leaves_any' _ fun y => leaves_bind' (leaves_serve_fst _ (A y.1) y.2 (hA y.1)) fun r hr => ?_
  exact hl r.1 r.2 hr
theorem odds_zero (p : Closed Bool) (h : Leaves (· = false) p) : Common.odds p = 0 := by
  have : fixed (fun _ => ()) p true = 0 := by
    by_contra e
    exact absurd (Threshold.Witness.leaves_support _ p h true ((PMF.mem_support_iff _ _).2 e)) (by decide)
  rw [Common.odds, this]; rfl
theorem step_met (k : Kit G) (n : ℕ) (a₀ : OnBytes.Aim) (A : CombinedAdversary G) (hA : ∀ i, Leaves (· = a₀) (A i)) (i) :
    Leaves (fun e : End G => e.1 = a₀) (met k n A i) := by
  have := layer_leaves (meeting k (coordinator (G := G) n) OnBytes.Aim) (· = a₀) (fun e : End G => e.1 = a₀) (fun a s h => h) A hA i
  rw [meeting_run] at this
  exact this
theorem step_front (k : Kit G) (w : Win) (B : (Party G → Bytes) → Common.Prog (Approvals.Call G) Approvals.Reply (End G))
    (hB : ∀ i, Leaves (fun e : End G => e.1 = .inl w) (B i)) (i) :
    Leaves (fun o : Approvals.LayerOutput G (End G) => o.2.1.2 = w) ((Approvals.approvalLayer k fun o : End G => tested o.1).run B i) :=
  layer_leaves _ _ _ (fun ⟨a, b⟩ s h => by cases h; exact rfl) B hB i
theorem step_low (k : Kit G) (κ : ℕ) (bad : Pair) (hb : ¬ InRange bad) (B : ByteAdversary G Win) (a₃ : ∀ i, Leaves (· = Win.key 0 bad) (B i)) :
    Chain.mlwe ((toMLWE G.caps).run ((keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (MoulinMajority.reduced (k := k) B))))) +
    Shared.Gauss.selfTarget ((toSelfTarget G.caps).run ((keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (MoulinMajority.reduced (k := k) B))))) = 0 := by
  have z := ByteMove.rows_silent G k κ B fun i => Shared.Gauss.Core.leaves_weaken (a₃ i) fun r hr => by rw [hr]; exact fun e => by cases e
  have a₄ : ∀ i, Leaves (· = Win.key 0 bad) (MoulinMajority.reduced (k := k) B i) := fun i =>
    ByteMove.run_leaves (ByteMove.reducer k Win) _ (fun _ _ h => h) B a₃ i
  rw [z, add_zero]
  generalize MoulinMajority.reduced (k := k) B = B₄ at a₄
  let P (o : Box.Output) : Prop := o.forgery = none ∧ ∀ g ∈ o.guesses, g.2 = bad
  have a₅ := layer_leaves (simulator G) _ P (fun a s h => by
    cases h
    refine ⟨rfl, fun g hg => ?_⟩
    obtain ⟨y, -, e⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hg)
    rw [← e]) _ a₄
  generalize (simulator G).run B₄ = B₅ at a₅
  have a₆ := layer_leaves (oneKey G.caps κ) _ P (fun a s h => ⟨by rw [h.1]; rfl, fun g hg => by
    obtain ⟨y, u, e⟩ := List.mem_map.1 hg
    rw [← e]; exact h.2 y (List.mem_filter.1 u).1⟩) _ a₅
  generalize (oneKey G.caps κ).run B₅ = B₆ at a₆
  have a₇ := layer_leaves (keyFree G.caps) _ (fun o => o.1 = none ∧ ∀ g ∈ o.2, g = bad) (fun a s h => ⟨by rw [h.1]; rfl, fun g hg => by
    obtain ⟨y, u, e⟩ := List.mem_map.1 hg
    rw [← e]; exact h.2 y (List.mem_filter.1 u).1⟩) _ a₆
  generalize (keyFree G.caps).run B₆ = B₇ at a₇
  have a₈ := layer_leaves (toMLWE G.caps) _ (· = false) (fun ⟨f, l⟩ s h => by
    obtain ⟨rfl, h⟩ := h
    refine leaves_via' _ _ ?_
    unfold Chain.ending
    cases s.named with
    | none => exact rfl
    | some m =>
      show (false || decide _) = false
      rw [Bool.false_or, decide_eq_false_iff_not]
      exact fun ⟨g, hg, e⟩ => hb (h g hg ▸ e.1)) _ a₇
  generalize (toMLWE G.caps).run B₇ = B₈ at a₈
  rw [Chain.mlwe, odds_zero _ (leaves_any' _ fun _ => leaves_any' _ fun _ => a₈ _), odds_zero _ (leaves_any' _ fun _ => a₈ _)]
  simp
theorem out_of_range : ¬ InRange ((fun _ => 5, 0) : Pair) := fun h =>
  absurd ((Finset.le_sup (f := fun _ : Fin (5 * 256) => (5 : ℤ).natAbs) (mem_univ 0)).trans h.1) (by decide)
/-- Around an attacker whose output wins nothing, both lattice solvers have the advantage 0. -/
theorem lattice_zero (k : Kit G) (n κ : ℕ) (A : CombinedAdversary G) :
    let D := (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (MoulinMajority.reduced (k := k) fun i =>
      (·.2.1.2) <$> front k n (fun j => (fun _ => noWin) <$> A j) i)))
    Chain.mlwe ((toMLWE G.caps).run D) + Shared.Gauss.selfTarget ((toSelfTarget G.caps).run D) = 0 :=
  have quiet (j) : Leaves (· = noWin) ((fun _ => noWin) <$> A j) := leaves_any' (f := fun _ => pure noWin) (A j) fun _ => rfl
  step_low k κ _ out_of_range _ fun i => leaves_bind' (step_front k _ _ (step_met k n noWin _ quiet) i) fun _ hr => hr

theorem bind_eq_of {α β : Type} {p : PMF α} {K : α → PMF β} {μ : PMF β} (h : ∀ a ∈ p.support, K a = μ) : p.bind K = μ := by
  rw [← PMF.bind_const p μ]
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases e : p a = 0
  · rw [e, zero_mul, zero_mul]
  · rw [h a e]
theorem state_kept {β σ Z : Type} {V : Z → Type} (H : (y : ByteMove G ⊕ Z) → σ → PMF (Two ByteMove.Reply V y × σ))
    (hH : ∀ x t, ByteMove.isOra x → ∃ v, H (.inl x) t = .pure (v, t)) (t : σ) : ∀ p : Prog (ByteMove G) ByteMove.Reply β,
    Law.Calls (!ByteMove.isOra ·) p 0 → ∀ y ∈ (lawWith H (p.via fun x => .ask (.inl x) .ret) t).support, y.2 = t
  | .ret _, _ => fun y hy => by cases (PMF.mem_support_pure_iff _ _).1 hy; rfl
  | .draw _ f, c => fun y hy => let ⟨b, hb, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy; state_kept H hH t (f b) (c b hb) y e
  | .ask x f, c => fun y hy => by
    have o : ByteMove.isOra x := by simpa using c.1
    obtain ⟨v, e⟩ := hH x t o
    replace hy : y ∈ ((H (.inl x) t).bind fun r => lawWith H ((f r.1).via fun x => .ask (.inl x) .ret) r.2).support := hy
    rw [e, PMF.pure_bind] at hy
    exact state_kept H hH t (f v) (by simpa using c.2 v) y hy
/-- The last step of the game gives the verdict on the coordinator's end, whatever the attacker names. -/
theorem last_blind (k : Kit G) (level : ℕ) (X : Tables) (o : EndOn G) (s : (Level.whole k level).σ) :
    fixed (tabW k level X) (Hop.raise ((Level.whole k level).last o s)) =
      .pure (o.2.1.elim false fun x => decide (BlameFailsOn level x s.2.1.2.2.2)) := by
  rw [fixed_raise, tabW_both]
  refine (fixed_comp_last' (approvalLayerOn k) (gameOn k level) _ _ o s.1 s.2).trans (bind_eq_of fun y hy => ?_)
  have c : Law.Calls (!ByteMove.isOra ·) (OnBytes.tested o.1 s.1) 0 := (small_tested (G := G) (o.1, none, false) s.1).2.1
  have e := state_kept _ (fun x t h => by
    cases x
    case ora z => exact ⟨_, tabAns_ans1 _ ▸ onBytes_ora k _ X z t⟩
    case fn f => exact ⟨_, tabAns_ans1 _ ▸ onBytes_fn k _ X f t⟩
    all_goals cases h) s.2 _ (Law.calls_map.2 c) y hy
  have a : y.1.1 = o := lawWith_leaves (P := fun r : Approvals.LayerOutput G (EndOn G) => r.1 = o)
    (leaves_via' _ _ (leaves_any' (f := fun r => pure (o, r.1.getD (false, .shareModQ 0 0), r.2)) (OnBytes.tested o.1 s.1) fun _ => rfl)) s.2 y hy
  refine (fixed_onBytes_last k _ X y.1 y.2).trans ?_
  rw [lostOn, a, e]
  rfl
theorem meet_map {α γ β : Type} (k : Kit G) (f : α → γ) (p : Prog (OnBytes.Play G) Play.Reply α) (H : CoordinatorProg G (β × List ℕ)) :
    meet k (f <$> p) H {} = (meet k p H {}).bind fun r => .ret (f r.1, r.2) := by
  have a := meet_eq k H (f <$> p) (Node.root H, {})
  have b := meet_eq k H p (Node.root H, {})
  rw [Node.rest_root] at a b
  rw [a, b]
  show Prog.bind (Prog.serve _ (Prog.bind _ fun a => .ret (f a)) _) _ = _
  rw [serve_bind_ret, Law.bind_assoc, Law.bind_assoc]
  rfl
theorem chance_blind (k : Kit G) (level n : ℕ) (C : Tables → Code G Aeneas.Std.Result) (r : Rest) (f : OnBytes.Aim → OnBytes.Aim)
    (A : CombinedAdversary G) : chanceOn k level n C r (fun i => f <$> A i) = chanceOn k level n C r A := by
  refine congrArg upper (funext fun d => congrArg (fun p : PMF Bool => p true) ?_)
  unfold Game.play Hop.play metOn
  rw [Lifted.fixed_bind', Lifted.fixed_bind']
  refine congrArg _ (funext fun y => ?_)
  beta_reduce
  rw [meet_map, serve_bind_ret, Lifted.fixed_bind', Lifted.fixed_bind', Common.fixed_bind', PMF.bind_bind]
  refine congrArg _ (funext fun z => ?_)
  exact (PMF.pure_bind _ _).trans ((last_blind ..).trans (last_blind k level _ z.1 z.2).symm)
theorem muted_shadow (A : Attacker G) : (muted A).shadow = fun i => (fun _ => noWin) <$> A.shadow i := funext fun j => by
  show ((A.tree j).serve (fun x s => (·, s) <$> call x) (fun _ _ => pure noWin) ()).shadow A.start = _
  rw [← Quantum.shadow_serve_eq _ (Quantum.every_true _ fun f => Quantum.stays_of_eq fun s => ⟨f, Quantum.Lifting.serve_pass f s⟩),
    Quantum.Lifting.serve_pass, Law.map_bind]
  rfl
theorem muted_caps {A : Attacker G} {q d h : ℕ} (c : A.Caps Play.isOra 1 q d h) : (muted A).Caps Play.isOra 1 q d h := by
  have := (Quantum.Lifting.around_meets A (fun i => pure (i, ())) (fun _ _ => pure noWin) (n₁ := 0) (n₂ := 0) c
    (fun _ => trivial) fun _ _ => trivial).1
  rwa [Nat.zero_add] at this
end Refine.MoulinMajorityFull.Blame
