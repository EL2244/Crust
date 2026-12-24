import Cost.Proof.Forward
import Cost.Proof.Mldsa.Vectors
import Common.Ladder.Proof.Convolve
import Common.Tools.StatDistBind
/-! # The reduction that adds noise to an instance of MLWE

Given code that draws each coefficient, the reduction draws a pair, adds its image to the challenge and runs the
distinguisher. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Ladder
open Classical Common Common.Ladder Val Cost.Mldsa Finset
open Data (code)
open scoped ENNReal

/-- The advantage moves by at most the distance between two distributions of the secret. -/
theorem mlwe_near (W : World) (χ χ' : PMF Pair) (D : W.Distinguisher (Vec 6 Fq)) :
    |W.mlwe χ D - W.mlwe χ' D| ≤ statDist χ χ' := by
  have one (χ χ' : PMF Pair) : W.env.Pr (do let a ← W.matrix; D a (image a.2 (← sample χ))) ≤
      W.env.Pr (do let a ← W.matrix; D a (image a.2 (← sample χ'))) + statDist χ χ' :=
    pr_le_add_const _ (statDist_nonneg _ _) fun s => win_bind_le_add_const _ _ s _ fun r _ => by
      rw [win_sample_bind, win_sample_bind, ofReal_statDist]
      exact mean_le_add_excess χ χ' fun _ => win_le_one _ _ _
  have h := one χ χ'; have h' := one χ' χ
  rw [statDist_comm] at h'
  unfold World.mlwe lwe
  rw [abs_le]; constructor <;> linarith
theorem small_instance (i : Instance) : (code i).size ≤ 2 ^ 18 := (Small.out i).trans (by decide +kernel)
theorem brief_prop (O : Oracles) {I : Type} (A : I → Prog O.Q O.R Prop) : O.Brief A 2 := fun i => by
  induction A i with
  | ret a => exact Small.out a
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
/-- The instance with the image of d added. -/
def moved (i : Instance) (d : Pair) : Instance := (i.1, i.2 + image i.1.2 d)
abbrev noise : Rep Pair := both (table (sized 40)) (table (sized 40))
theorem moved_made : Made 6000 fun c => ∀ E (i : Instance) (d : Pair) w, noise d w →
    Ev E (pair (code i) w) (moved i d) (sized (2 ^ 18)) c 313000000 :=
  ⟨_, fun E i d w p => by
    have one (y : Fq) : sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
    have hA : Ev E (pair (code i) w) i.1.2 _ (.comp .snd (.comp .fst .fst)) 5 :=
      ⟨_, _, rfl, listed_code (listed_code (listed_code one)) i.1.2, le_rfl⟩
    have ht : Ev E (pair (code i) w) i.2 _ (.comp .snd .fst) 3 := ⟨_, _, rfl, listed_code one i.2, le_rfl⟩
    have ha : Ev E (pair (code i) w) i.1 (sized 220000) (.comp .fst .fst) 3 :=
      ⟨_, _, rfl, ⟨rfl, (Small.out i.1).trans (by decide +kernel)⟩, le_rfl⟩
    have tA : Ev E (pair (code i) w) i.1.2 mat _ _ :=
      hA.load fun _ => Ev.load inferInstance fun _ => Ev.load inferInstance fun _ => inferInstance
    have tt : Ev E (pair (code i) w) i.2 (vec 6) _ _ := ht.load fun _ => inferInstance
    have h1 : Ev E (pair (code i) w) d.1 (table (sized 40)) (.comp .fst .snd) 3 := ⟨_, _, rfl, p.1, le_rfl⟩
    have h2 : Ev E (pair (code i) w) d.2 (table (sized 40)) (.comp .snd .snd) 3 := ⟨_, _, rfl, p.2, le_rfl⟩
    have h3 : Ev E (pair (code i) w) (i.2 + (i.1.2.app (modq d.1) + modq d.2)) (vec 6) _ _ := inferInstance
    exact ((ha.two h3.store).as fun _ ⟨_, _, e, u, u'⟩ => by
      have : pair (code i.1) (code (i.2 + image i.1.2 d)) = code (moved i d) := rfl
      rw [e, u.1, u']; exact ⟨this, this ▸ small_instance _⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- The code draws the coefficient at each place from its distribution. -/
def Draws (n : ℕ) (ν : Fin n → PMF ℤ) (c : Code) (k : ℕ) : Prop := ∀ (O : Oracles) v (i : Fin n),
  Ex O.library 0 O.port (pair v (num i)) (sample (ν i)) (sized 40) c k
theorem each_draws {n k : ℕ} {ν : Fin n → PMF ℤ} {c : Code} (h : Draws n ν c k) (O : Oracles) (v : Val) :
    Ex O.library 0 O.port v (sample (each n ν)) (table (sized 40)) (times (.num n) (.num 0) (eachBody c))
      (n * (k + 4 * n.size + 28) + wd n + 12) := by
  have : Fixed n := ⟨⟩
  refine Ex.alike (alike_each n ν) (Ex.each (N := n) (s := fun _ => sized 40) (hk := ⟨evFixedUpto⟩) (h := fun i => ?_))
  rw [i.ok.1]; exact h O v i.a
/-- The reduction, its length and its steps. -/
theorem widens {ν₁ ν₂ c₁ c₂ k₁ k₂} (h₁ : Draws (5 * 256) ν₁ c₁ k₁) (h₂ : Draws (6 * 256) ν₂ c₂ k₂) :
    ∃ M : Reduction, M.size ≤ c₁.size + c₂.size + 6200 ∧ ∀ (O : Oracles) env matrix (D : (O.world env matrix).Distinguisher (Vec 6 Fq)) T,
      314000000 + 1280 * k₁ + 1536 * k₂ ≤ T → O.Runs Instance Prop M (joined D) T ∧ ∀ χ,
      (O.world env matrix).mlwe (conv χ (indep₂ ν₁ ν₂)) D = (O.world env matrix).mlwe χ fun a t => O.run Prop M (joined D) (a, t) := by
  let d₁ := times (.num (5 * 256)) (.num 0) (eachBody c₁); let d₂ := times (.num (6 * 256)) (.num 0) (eachBody c₂)
  let draw : Code := .comp (.comp (.pair (.comp .snd .fst) .snd) (.pair .id (.comp d₂ .fst))) (.pair .id d₁)
  refine ⟨passOn (.comp (.pair moved_made.code (.num 0)) (.pair .id draw)) .fst, ?_, fun O env matrix D T hT => ?_⟩
  · have := (inferInstance : Sized moved_made.code 6000).out
    have s : Nat.size 1280 = 11 ∧ Nat.size 1536 = 11 := by decide +kernel
    simp only [size_passOn, Code.size, draw, d₁, d₂, Nat.size_zero, Nat.size_one, Nat.reduceMul, s]; omega
  have pairs (v : Val) : Ex O.library 0 O.port v (sample (indep₂ ν₁ ν₂)) noise draw (1280 * k₁ + 1536 * k₂ + 210000) := by
    have a := each_draws h₁ O v
    have b (z : Held (table (sized 40) : Rep (Vec 5 ℤ))) : Ex O.library 0 O.port (pair v z.w)
        ((z.a, ·) <$> sample (each _ ν₂)) noise _ _ :=
      Ex.map (s := fun _ => noise) (h := (each_draws h₂ O v).after (c' := .fst) rfl) (h' := fun y =>
        (⟨pair z.w y.w, 5, rfl, ⟨z.ok, y.ok⟩, le_rfl⟩ : Ev O.library (pair (pair v z.w) y.w) (z.a, y.a) noise
          (.pair (.comp .snd .fst) .snd) 5))
    have s : Nat.size 1280 = 11 ∧ Nat.size 1536 = 11 := by decide +kernel
    refine (Ex.alike ((alike_bind _ _).trans (Alike.bind_right _ fun x => alike_map _ _))
      (Ex.bind (f := fun _ => noise) (h := a) (h' := b)) (.mute _ fun _ _ => trivial)).mono (fun _ _ => id) ?_
    simp only [wd_eq, Nat.reduceMul, s]; omega
  have H := passes (O := O) (I' := Instance) (S := any) (b := 2) (w := 2) (T := T) (n' := fun _ => 1)
    (first := fun i => (fun d => (moved i d, ())) <$> sample (indep₂ ν₁ ν₂)) (last := fun (a : Prop) _ => pure a) (c' := .fst)
    small_instance (fun i => Ex.map (s := fun _ => both (sized (2 ^ 18)) any) (h := pairs (code i)) (h' := fun z =>
      ((moved_made.spec O.library i z.a z.w z.ok).two (ev_num 0 1)).as fun _ ⟨_, _, e, u, _⟩ => e ▸ ⟨u, trivial⟩))
    (fun a _ t _ => Ex.pure (h := ⟨_, _, rfl, ⟨rfl, Small.out a⟩, le_rfl⟩)) (fun k hk => by omega) (brief_prop O (joined D))
  refine ⟨H.1, fun χ => (mlwe_conv _ χ _ D).trans (mlwe_same fun a t => ((H.2 (a, t)).trans (.of_eq ?_)).symm)⟩
  exact congrArg (Prog.draw _) (funext fun d => Sim.bind_ret _)
end Cost.Ladder
