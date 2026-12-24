import Glaze.Game.Quantum.Proof.Pool.LaidUp
import Glaze.Game.Proof.Argument.Argues.Tools
import Common.Hops.Main
import Common.OracleGames.Proof.Move
/-! # The game is world zero -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Laying
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat SecSt BaseSt Point upper coinLayer calling base)
open Hybrid.Lay renaming Sim → Paired
open Hybrid.Lay (Cp Host put put_self put_ne ro_eq TopSt)
open Sess (Runs)
variable {Γ : Setting} {α β Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} {g : Values V Γ} {K : Hybrid.Lay.Keys Γ} {tr : Bytes}

/-- The call is no step of a pool. -/
def Other (x : Mid Γ ⊕ Bytes) : Prop := ∀ i τ id y, x ≠ .inl (.pool i τ id y)
theorem other_within (k i run sent x o) : Runs Other (fun _ => True) (Hybrid.within (Γ := Γ) k i run sent x o) := by
  refine .map ((Runs.serve (J := fun _ => True) (fun y s _ _ => ?_) (.all _) trivial).mono (fun _ => id) fun _ _ => trivial)
  cases y with
  | respond =>
    exact .map (.bind (Runs.each (P := fun _ _ => True) fun _ => .ite (fun _ => .call nofun) fun _ => trivial) fun _ _ => trivial)
  | _ => exact .via (fun y _ => by rcases y with (y | y) | y <;> exact .call nofun) (.all _)
variable (C Qa Qr g K) in
abbrev topLeft := under (left g) (layers C Qa Qr K)
variable (C Qa Qr g) in
abbrev topRight := under (right g) (middle C Qa Qr 0)
variable {s : Kept Γ × Unit} {t : Under Γ × Unit}
theorem above_call (x) (ok : ∀ i τ id y, x = .inl (.pool i τ id y) → τ = tr) (h : Above tr K s.1 t.1) :
    Paired (topLeft C Qa Qr g K) (topRight C Qa Qr g) (call x) s (call x) t fun a s b t => a = b ∧ Above tr K s.1 t.1 :=
  .under_left (.under_right (above_middle x ok h))
theorem above_same {p : Hybrid.Top Γ α} (e : Runs Other (fun _ => True) p) (h : Above tr K s.1 t.1) :
    Paired (topLeft C Qa Qr g K) (topRight C Qa Qr g) p s p t fun a s b t => a = b ∧ Above tr K s.1 t.1 :=
  (Hybrid.Lay.Sim.run (Inv := fun s t => Above tr K s.1 t.1) (fun x _ _ ok h => above_call x (fun _ _ _ _ e => (ok _ _ _ _ e).elim) h) (runs e) h).mono
    fun _ _ _ _ e => ⟨e.1, e.2.2⟩
theorem above_stepping (k : Public) (i run x o) (h : Above (take 64 (g (.inl (.inl (.inl k.pk.encode))))) K s.1 t.1) :
    Paired (topLeft C Qa Qr g K) (topRight C Qa Qr g) (Hybrid.stepping k i run x o) s (Hybrid.stepping k i run x o) t
      fun a s b t => a = b ∧ Above (take 64 (g (.inl (.inl (.inl k.pk.encode))))) K s.1 t.1 := by
  have pool (id : B32) (x : In₂ Γ) (p : Hybrid.Top Γ (Said₂ Γ × Hybrid.Own Γ)) (e : p = do
      if (← Hybrid.mid (.look i id)) = none then pure (Said₂.inner .refused, o) else
      (·.getD (.inner .refused), o) <$> Hybrid.mid (.pool i (take 64 (← Hybrid.hash k.pk.encode)) id x)) :
      Paired (topLeft C Qa Qr g K) (topRight C Qa Qr g) p s p t fun a s b t => a = b ∧ Above (take 64 (g (.inl (.inl (.inl k.pk.encode))))) K s.1 t.1 := by
    subst e
    refine .seq (above_call _ nofun h) ?_
    rintro v s _ t ⟨rfl, h⟩
    refine .ite Iff.rfl (fun _ => .pure ⟨rfl, h⟩) fun _ => ?_
    refine .left_pure (a := g (.inl (.inl (.inl k.pk.encode)))) (s' := s) ?_ (.right_pure (b := g (.inl (.inl (.inl k.pk.encode)))) (t' := t) ?_ ?_)
    · refine (lawWith_call ..).trans ?_
      simp only [under, layers, lawWith_map, PMF.map_comp]; exact (congrArg (PMF.map _) (left_old g (.hash _))).trans (PMF.pure_map ..)
    · refine (lawWith_call ..).trans ?_
      simp only [under, middle, lawWith_map, PMF.map_comp]; exact (congrArg (PMF.map _) (right_ground g _)).trans (PMF.pure_map ..)
    · exact .map ((above_call _ (fun _ _ _ _ e => by cases e; rfl) h).mono fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩)
  rcases x with x | x
  · exact above_same (.map (other_within ..)) h
  cases x with
  | pool1 => exact above_same ((other_within ..).bind fun _ _ => .ite (fun _ => .map (.call nofun)) fun _ => trivial) h
  | pool2 id x | pool3 id x | pool4 id x | pool5 id x | pool6 id x => exact pool id _ _ rfl
  | pool7 id x => exact .seq (pool id _ _ rfl) fun _ _ _ _ e => above_same (.map (other_within ..)) e.2
  | commit | reveal | score => exact above_same (.map (other_within ..)) h
  | prove => exact above_same ((other_within ..).bind fun _ _ => .ite (fun _ => trivial) fun _ => .map (.call nofun)) h
  | answer =>
    refine above_same (.bind (P := fun _ => True) (.call_bind nofun fun _ => ?_) fun _ _ => .map (other_within ..)) h
    split; exacts [.call_bind nofun fun _ => trivial, trivial]
theorem other_oracles (y) : Runs Other (fun _ => True) (Hybrid.oracles (Γ := Γ) y) := by rcases y with y | y | y <;> exact .call nofun
theorem above_calling (k : Public) (x y) (h : Above (take 64 (g (.inl (.inl (.inl k.pk.encode))))) K s.1 t.1) :
    Paired (topLeft C Qa Qr g K) (topRight C Qa Qr g) (calling C Qa Qs Qr k x y) s (calling C Qa Qs Qr k x y) t
      fun a s b t => a = b ∧ Above (take 64 (g (.inl (.inl (.inl k.pk.encode))))) K s.1 t.1 := by
  cases x with
  | oracle z => exact above_same (.map (other_oracles z)) h
  | corrupt => exact .pure ⟨rfl, h⟩
  | ideal => exact above_same (.map (.call nofun)) h
  | step => exact .ite Iff.rfl (fun _ => .map ((above_stepping k _ _ _ _ h).mono fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩)) fun _ => .pure ⟨rfl, h⟩
/-- At fixed tables, a win in the layers is a win in world zero. -/
theorem laid_fixed (u : Setup Γ) (p) : Paired (left g) (right g) (laidRun C Qa Qs Qr u p) () ((world C Qa Qs Qr 0 u).run p) () fun a _ b _ => a → b := by
  let tr := take 64 (g (.inl (.inl (.inl u.key.pk.encode))))
  refine .seq (P := fun a _ b _ => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Above tr u.2.2 a.2.2 b.2.2) (.serve_left (.serve_right ?_)) ?_
  · refine (Hybrid.Lay.Sim.run (Inv := fun s t => s.1.1 = t.1.1 ∧ Above tr u.2.2 s.1.2 t.1.2) (fun x s t _ i => .under_left (.under_right ?_)) (.all _)
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, by simp [world]⟩).mono fun _ _ _ _ e => ⟨e.1, e.2.2⟩
    obtain ⟨⟨y, s⟩, _⟩ := s; obtain ⟨⟨_, t⟩, _⟩ := t; obtain ⟨rfl, i⟩ := i
    rcases x with x | z
    · exact .map (.serve_left (.serve_right ((above_calling u.key x y i).mono fun _ _ _ _ e => ⟨by rw [e.1], by rw [e.1], e.2⟩)))
    · exact sure (left_old g _) (right_ground g _) ⟨rfl, rfl, i⟩
  · rintro ⟨f, y, s⟩ _ ⟨_, _, t⟩ _ ⟨rfl, rfl, i⟩
    exact .map (.serve_left (.serve_right ((above_same (.via (fun y _ => other_oracles y) (.all _)) i).mono fun _ _ _ _ e a => ⟨e.1 ▸ a, i.2.2.good⟩)))

/-! ## The tables are oracles of the world -/
def back : Spot Γ Z → Old Γ Z
  | .inl (.inl (.inl y)) => .hash y | .inl (.inl (.inr z)) | .inl (.inr (.inr (.inl (.inl z)))) => .ora z | .inl (.inr (.inl z)) => .own z
  | .inl (.inr (.inr (.inl (.inr z)))) => if keyed z then .pub z else .toss z | .inl (.inr (.inr (.inr z))) => if keyed z then .toss z else .pub z
  | .inr c => .com (c.1, c.2.1, c.2.2.getD 0)
theorem back_place : LeftInverse (back (Γ := Γ) (Z := Z)) place := by
  rintro (z | z | p | z | y | z) <;> first | rfl | (cases z <;> rfl)
theorem law_place (ν : (z : Z) → PMF (V z)) (y : Old Γ Z) :
    (Common.laws (Pool.laws ν) (fun _ : Cell₂ Γ => Common.unif Dig) (place y)).map (fetched y) = y.law ν := by
  rcases y with z | z | p | z | y | z <;> first | exact PMF.map_id _ | (cases z <;> exact PMF.map_id _)
theorem fixed_through {X X' : Type} {W : X → Type} {W' : X' → Type} {h : Host X W Unit} (G : (x : X') → W' x) (k : (x : X) → Prog X' W' (W x))
    (e : ∀ x, lawWith (Env.fixed G).answer (k x) () = h x ()) (p : Prog X W Prop) :
    fixed G (p.via k) True = mean (lawWith h p ()) fun r => ind r.1 := by
  rw [fixed_eq_lawWith, ← mean_ind_true, mean_map]
  exact congrArg (mean · _) ((lawWith_via k p _).trans (congrArg (lawWith · p ()) (funext₂ fun x _ => e x)))
theorem game_le (n : Numbers) (ν : (z : Z) → PMF (V z)) (A : _ → Prog (Move (scheme₂ Γ) ⊕ Z) (Two Move.Reply V) (Forgery (types Γ))) :
    advantage₂ C n Qr (fun x => aside ν (A x)) ≤
    (Env.random (Old.law ν)).Pr (sample (setup Γ) >>= fun u => laidRun C n.Qa n.Qs Qr u (A (handed C u))) := by
  have env : (world₂ Γ).env = Env.random Hybrid.Lay.laws :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
  simp only [advantage₂, Model.adv]
  rw [env, Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one ..) ?_
  simp only [mean_lawWith_sample_seq, Model.game, Model.play, LawfulMonad.bind_assoc, pure_bind, Env.random, mean_pure]
  refine le_of_le_of_eq (mean_mono _ fun a _ => mean_mono _ fun d _ => mean_mono _ fun K _ =>
    ((Hybrid.Lay.sim_playing _ a d K).event (E' := fun b => b.1) fun _ _ e => e ▸ id).trans
      ((sim_laid A (a, d, K)).event (E' := fun b => b.1) fun _ _ e => e ▸ id)) ?_
  simp only [setup, Bind.bind, Pure.pure, mean_bind, mean_pure]
  rfl
theorem _root_.Glaze.Game.Quantum.Pool.laid : Laid := by
  intro Γ C n Qr Z V _ ν 𝒜 q d h M _ _ _
  refine (game_le n ν 𝒜.shadow).trans ?_
  let μ := Common.laws (Pool.laws (Γ := Γ) ν) fun _ : Cell₂ Γ => Common.unif Dig
  have a (p : Prog (Spot Γ Z) (Spot.Ans V) Prop) :
      lazy (Pool.laws ν) (aside (fun _ : Cell₂ Γ => Common.unif Dig) p) (fun _ => none) = lazy μ p fun _ => none := by
    refine (moved _ _ _ _ _ _ _ p _ _).trans ?_
    congr 1 <;> funext c <;> cases c <;> rfl
  have e (p : On V Γ Prop) := Hop.tables.1 _ _ _ _ _ (Old.law ν) μ place fetched p back_place.injective (law_place ν)
  unfold truly
  simp only [Env.Pr, Env.law_random]
  have le (p q : Prog (Spot Γ Z) (Spot.Ans V) Prop) (h : ∀ g, fixed g p True ≤ fixed g q True) :
      (lazy μ p (fun _ => none) True).toReal ≤ (lazy μ q (fun _ => none) True).toReal := by
    simpa only [Env.Pr, Env.law_random, add_zero] using Argument.Host.random_le μ p q le_rfl fun g _ =>
      (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (h g)).trans_eq (add_zero _).symm
  rw [← e]
  refine (le _ (sample (setup Γ) >>= fun u => ((world C n.Qa n.Qs Qr 0 u).run (𝒜.shadow (handed C u))).via fun
    | .hash c => call (Sum.inr c) | .extract _ => pure none | .other x => call (Sum.inl x)) fun g => ?_).trans_eq ?_
  · rw [via_bind, via_sample]
    refine le_of_eq_of_le (PMF.bind_apply ..) (le_of_le_of_eq (ENNReal.tsum_le_tsum fun u => mul_le_mul_right ?_ _) (PMF.bind_apply ..).symm)
    refine le_of_eq_of_le (fixed_through (h := left g) g (fun z => fetched z <$> call (place z)) (fun _ => PMF.pure_bind ..) _)
      (le_of_le_of_eq ?_ (fixed_through (h := right g) g _ (fun x => by cases x <;> first | exact PMF.pure_bind .. | rfl) _).symm)
    exact (laid_fixed u _).event fun _ _ e => e
  · exact congrArg (fun l : PMF Prop => (l True).toReal) (congrArg (setup Γ).bind (funext fun u => (a _).symm))

end Glaze.Game.Quantum.Pool.Laying
