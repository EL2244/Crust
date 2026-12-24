import Ml87.ShortLived.Proof.ManyTop
-- A copy of `ShortLived.Proof.ManyJudged` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # One step for an adversary that gives its own verdict

The embedding of `ShortLived.Proof.ManyEmbed` serves any output. Here the last test is the verdict, which reads nothing. -/
noncomputable section
namespace ShortLived.Many.Plan
open Common ShortLived ShortLived.Many ShortLived.Steps Classical Function
variable (S : Signer) (W : Widths)

abbrev Said := Prop × ℕ × Bytes × List Sig
def embedT (U j : ℕ) (𝒜 : Judged S) : Env.Adversary S Prop := fun a => do
  let r ← (𝒜 a).serve (embedHost S W U j a) ⟨fun _ => none, 0⟩
  pure r.1.1
def testT : Env.Test Prop := fun x _ _ => pure x
variable {S W} {U j : ℕ} (a : Rho × Mat)

theorem envT_game (𝒜 : Judged S) (s : Pair) :
    ((embedT S W U j 𝒜 a).serve (Env.step S a) (⟨s, none, 0, fun _ => none⟩, fun _ => none) >>= fun r =>
      (testT r.1 r.2.1.t (Env.digests r.2.1.sessions)).via (look r.2.2)) =
    (𝒜 a).serve (combR S W U j a) (φR S s j Desk.empty) >>= fun r => pure r.1.1 := by
  have e0 : φR S s j (Desk.empty (S := S)) = (⟨fun _ => none, 0⟩, (⟨s, none, 0, fun _ => none⟩, fun _ => none)) := by
    simp only [φR, Desk.empty, Option.map_none, ite_self, st0]
  rw [e0, embedT, serve_seq, serve_serve_pair, bind_map_left]
  simp only [LawfulMonad.bind_assoc, serve_pure, pure_bind]
  rfl
theorem embedsT_one (𝒜 : Judged S) : Pr (hybT S W U (j + 1) 𝒜) = Env.chance S testT (embedT S W U j 𝒜) := by
  unfold hybT Env.chance Env.game
  apply ShortLived.Steps.pr_of_same
  refine Prog.Same.right _ fun a => ?_
  rw [show (fun s => (embedT S W U j 𝒜 a).serve (Env.step S a) (⟨s, none, 0, fun _ => none⟩, fun _ => none) >>= fun r =>
      (testT r.1 r.2.1.t (Env.digests r.2.1.sessions)).via (look r.2.2)) =
      fun s => (𝒜 a).serve (combR S W U j a) (φR S s j Desk.empty) >>= fun r => pure r.1.1 from funext (envT_game a 𝒜),
    map_eq_pure_bind]
  exact ((stage1 a (𝒜 a) Desk.empty invR_empty (fun r => pure r.1.1) (fun r => pure r.1.1) fun o d _ => Prog.Same.refl _).trans
    (Prog.Same.right _ fun v => stage2 a (𝒜 a) Desk.empty invR_empty v _ fun o d _ => Prog.Same.refl _)).trans
    (each_one_same S.share _)

def envRunT (𝒜 : Judged S) (p : Fixed) : Prg Prop :=
  (embedT S W U j 𝒜 a).serve (Env.simHost S a p) .empty >>= fun r =>
    (testT r.1 (r.2.t.map (·.1)) (Env.digests r.2.sessions)).via (look r.2.table)
theorem envRunT_eq (p0 : Fixed) (𝒜 : Judged S) (p : Fixed) : envRunT (W := W) (U := U) (j := j) a 𝒜 p =
    (𝒜 a).serve (combS S W U j a p0) (φS S (some p) j Desk.empty) >>= fun r => pure r.1.1 := by
  have e0 : φS S (some p) j (Desk.empty (S := S)) = (⟨fun _ => none, 0⟩, (Sim.empty, some p)) := by
    simp only [φS, Desk.empty, Option.map_none, ite_self, Sim.empty]
  have e1 : envRunT (W := W) (U := U) (j := j) a 𝒜 p = (embedT S W U j 𝒜 a).serve (envSt S a p0) (Sim.empty, some p) >>= fun r =>
      (testT r.1 (r.2.1.t.map (·.1)) (Env.digests r.2.1.sessions)).via (look r.2.1.table) := by
    rw [serve_envSt, bind_map_left]; rfl
  rw [e1, e0, embedT, serve_seq, serve_serve_pair, bind_map_left]
  simp only [LawfulMonad.bind_assoc, serve_pure, pure_bind]
  rfl
theorem embedsT_sim (mk : ℕ → Prg (Slot S × Vec 7 ℤ)) (mkj : Prg Fixed) (g : Bytes → Out)
    (hmk : ∀ i, i ≠ j → mk i = makeAt S W (j + 1) i)
    (hmj : mk j = (fun p => (Slot.sim p none (fun _ => none), (0 : Vec 7 ℤ))) <$> mkj) (𝒜 : Judged S) :
    fixed (V := fun _ => Out) g ((·.1.1) <$> (𝒜 a).serve (simHost S U a mk) .empty) =
      fixed (V := fun _ => Out) g (mkj >>= envRunT (W := W) (U := U) (j := j) a 𝒜) := by
  let p0 : Fixed := ⟨fun o => (o, o), fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  rw [← fixed_via_byG g g, ← fixed_via_byG g g (mkj >>= _)]
  refine Prog.Same.fixed_eq ?_ g
  rw [map_eq_pure_bind, via_bind, via_bind, via_serve]
  refine ((stage1S a p0 mk mkj g hmk hmj (𝒜 a) Desk.empty invS_empty _
      (fun r => (pure r.1.1 : Prg Prop).via (byG g)) fun o d _ => Prog.Same.refl _).trans
    (Prog.Same.right _ fun v => stage2S a p0 mk mkj g hmk hmj (𝒜 a) Desk.empty invS_empty v _ fun o d _ => Prog.Same.refl _)).trans
    ((each_one_same _ _).trans (Prog.Same.trans (Prog.Same.right _ fun p => ?_) (Prog.Same.left (via_byG_same g mkj) _).symm))
  rw [envRunT_eq a p0, via_bind, via_serve]
theorem toKeyT_fixed (g : Bytes → Out) (σ0 : ℝ × ℝ) (𝒜 : Judged S) (b : Vec 8 Fq) :
    fixed (V := fun _ => Out) g (Env.toKeyEnv testT W σ0 (embedT S W U j 𝒜) a b) =
      fixed (V := fun _ => Out) g (toKeyT W σ0 U j 𝒜 a b) := by
  have e : Env.toKeyEnv testT W σ0 (embedT S W U j 𝒜) a b =
      splitValues S W σ0 b a >>= envRunT (W := W) (U := U) (j := j) a 𝒜 := by
    simp only [Env.toKeyEnv, splitValues, LawfulMonad.bind_assoc, pure_bind]; rfl
  rw [e]
  refine (embedsT_sim a _ (splitValues S W σ0 b a) g (fun i hi => ?_) ?_ 𝒜).symm
  · unfold makeAt
    by_cases c : i < j
    · simp only [if_pos c, if_pos (show i < j + 1 by omega)]
    · simp only [if_neg c, if_neg hi, if_neg (show ¬ i < j + 1 by omega)]
  · simp only [lt_irrefl, if_false, if_true, splitSlot, splitValues, _root_.map_bind, map_pure]
theorem embedsT (σ0 : ℝ × ℝ) (𝒜 : Judged S) :
    mlweG σ0 (Env.toKeyEnv testT W σ0 (embedT S W U j 𝒜)) = mlweG σ0 (toKeyT W σ0 U j 𝒜) ∧
    Pr (Env.simGame S testT (embedT S W U j 𝒜) (Env.ideal S W)) = Pr (hybT S W U j 𝒜) := by
  refine ⟨congrArg₂ (· - ·) ?_ ?_, ?_⟩
  · refine (Ladder.rom_pr _).trans (Eq.trans (pr_of_fixed fun g => ?_) (Ladder.rom_pr _).symm)
    exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun s => toKeyT_fixed a g σ0 𝒜 _))
  · refine (Ladder.rom_pr _).trans (Eq.trans (pr_of_fixed fun g => ?_) (Ladder.rom_pr _).symm)
    exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun s => toKeyT_fixed a g σ0 𝒜 _))
  · refine pr_of_fixed fun g => congrArg (PMF.bind _) (funext fun a => ?_)
    refine (embedsT_sim a (makeAt S W j) (Env.ideal S W a) g (fun i hi => makeAt_succ hi) ?_ 𝒜).symm
    simp only [makeAt, lt_irrefl, if_false, idealSlot, Env.ideal, _root_.map_bind, map_pure]

/-! ## Counts and rules -/
theorem embedT_calls {c : Env.Move S.X S.Off → Bool} {h wr : ℕ} (mk : Marks c h wr) (𝒜 : Judged S) {q : ℕ}
    (hp : h = 0 ∨ (𝒜 a).Calls Move.isHash q) : (embedT S W U j 𝒜 a).Calls c (h * q + S.cap * (5 * h + wr) * U) :=
  Prog.Calls.bind (b := 0) (held_start (S := S) ▸ serve_calls mk (𝒜 a) hp _ fun _ _ => rfl) fun _ => trivial
theorem leaves_testT {Q : Type} {R : Q → Type} (p : Prog Q R Prop) :
    Leaves (fun x => ∀ t ss, (testT x t ss).Calls (fun _ => true) 0) p := by
  induction p with
  | ret x => exact fun _ _ => trivial
  | draw l g ih => exact ih
  | ask x g ih => exact ih
variable (S W U j) in
def embedLayerT : Layer (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) Said (Rho × Mat)
    (Env.Move.Reply (X := S.X) (Off := S.Off)) Prop where
  σ := (Rho × Mat) × Outer S
  Z := Empty
  V := Nothing
  ν e := e.elim
  first a := pure (a, a, ⟨fun _ => none, 0⟩)
  host x s := Quantum.up ((fun r => (r.1, s.1, r.2)) <$> embedHost S W U j s.1 x s.2)
  last out _ := pure out.1
theorem embedLayerT_run (𝒜 : Judged S) : (embedLayerT S W U j).run 𝒜 = embedT S W U j 𝒜 := by
  funext a
  have e := Layers.serve_under (Z := Empty) (V := Nothing)
    (fun x (s : (Rho × Mat) × Outer S) => (fun r => (r.1, s.1, r.2)) <$> embedHost S W U j s.1 x s.2) (𝒜 a) (a, ⟨fun _ => none, 0⟩)
  rw [Layers.serve_const (fun (c : Rho × Mat) x s => embedHost S W U j c x s)] at e
  exact (congrArg (fun u => aside _ (Prog.bind u _)) e).trans ((Quantum.aside_up_bind ..).trans (Law.map_bind ..))
theorem embedLayerT_mine (p : Prog (Move S.X S.Off) Move.Reply Said) (s : (Rho × Mat) × Outer S) (hs : Under U s.2)
    {n : ℕ} (hn : held U 1 0 s.2 ≤ n) : (embedLayerT S W U j).Mine Move.isHash (onBelow Env.Move.isHash) p s n := by
  induction p generalizing s n with
  | ret x => trivial
  | draw l g ih => exact fun b _ => ih b s hs hn
  | ask x g ih =>
    show if _ then _ else _
    split
    · exact fun r => ih r s hs hn
    · rename_i hx
      obtain ⟨k, hk, c1, c2⟩ := host_pays (W := W) (j := j) (a := s.1) marks_hash x (by simpa using hx) s.2 hs
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (hk.trans hn)
      exact (spends_left (P := fun r : _ × (Rho × Mat) × Outer S => Under U r.2.2 ∧ held U 1 0 r.2.2 + k ≤ held U 1 0 s.2)
        (Layers.calls_up c1.map.law) (Layers.leaves_up (Layers.leaves_fmap c2)) m).imp fun r m' hr => ih r.1 r.2 hr.2.1 (by omega)
theorem embedT_rules (𝒜 : Judged S) (v : Rules) (hv : v.Bounds Move.isHash 𝒜) :
    (v.under id (5 * U * S.cap)).Bounds Env.Move.isHash (embedT S W U j 𝒜) := by
  rw [← embedLayerT_run]
  exact Hop.rulesPass _ _ _ _ _ _ _ _ (embedLayerT S W U j) _ _ _ (embedLayer_profile (W := W) (U := U) (j := j))
    ⟨((0, 0), ⟨fun _ => none, 0⟩)⟩ 𝒜 v _
    (fun a => embedLayerT_mine (𝒜 a) (a, ⟨fun _ => none, 0⟩) (fun _ _ => rfl) (by rw [held_start]; nlinarith)) hv

/-! ## The step -/
theorem stepT : StepT := by
  intro S W σ0 eS μ U j fit split _ 𝒜 q hq
  have hμ : 0 ≤ μ := fit.mass_nonneg
  obtain ⟨e2, e3⟩ := embedsT (W := W) (U := U) (j := j) σ0 𝒜
  have r := Env.realToIdeal S W σ0 eS μ fit split Prop testT (embedT S W U j 𝒜) (calls S U q 0) 0
    (fun a => (embedT_calls a marks_counts 𝒜 (.inr (hq a))).mono (by simp only [calls]; nlinarith)) fun a => leaves_testT _
  rw [embedsT_one, ← e3, ← e2]
  simpa using r
theorem stepTRules : StepTRules := by
  intro S W σ0 eS μ U j fit split _ 𝒜 v hv
  obtain ⟨e2, e3⟩ := embedsT (W := W) (U := U) (j := j) σ0 𝒜
  have r := Env.realToIdealRules S W σ0 eS μ fit split Prop testT (embedT S W U j 𝒜) (U * S.cap) 0 _
    (fun a => ((embedT_calls (q := 0) a marks_write 𝒜 (.inl rfl)).mono (by nlinarith)).law) (fun a => leaves_testT _)
    (embedT_rules 𝒜 v hv)
  rw [embedsT_one, ← e3, ← e2]
  refine r.trans (le_of_eq ?_)
  simp only [Rules.under, id]
  rw [show 4 * S.cap + 0 + 4 + 1 * (5 * U * S.cap) = 5 * U * S.cap + 4 * S.cap + 4 by omega]
  push_cast; rfl
end ShortLived.Many.Plan
