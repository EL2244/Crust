import Glaze.Game.Proof.Line.BitsSwap
import Glaze.Game.Proof.Line.All
/-! # The round and the sampler on fair bits -/
noncomputable section
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Heavy Classical
open Finset hiding image
open Cost Cost.Val
open Cost.Nilas (lib ex_bind')
open Data (code)
open scoped ENNReal
variable {α Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v : Val} {k k' k'' : Cost.Code} {b m m' n : ℕ} {ρ : Row} {r : Rep α}

/-- From a certificate to the run, at any library. -/
theorem ran_on [Data α] [Nonempty α] [Inj α] {p : PMF α} {c : Cost.Code} (h : Ex E 0 shut v (sample p) (fun x w => w = code x) c n) :
    (fixed (fun _ => num 0) (run E c v)).map (fun r => decode r.1) = p ∧
    ∀ r ∈ (fixed (fun _ => num 0) (run E c v)).support, Cost.Codes α r.1 ∧ r.2 ≤ n := by
  have s := h.out
  refine ⟨(eq_of_le fun x => ?_).symm, fun y hy => let ⟨x, j, e, l⟩ := sim_paths s _ y hy; ⟨⟨x, e.symm⟩, by omega⟩⟩
  have point {γ : Type} (q : PMF γ) (f : γ → α) : q.map f x = Common.avg q fun y => if f y = x then 1 else 0 := by
    rw [PMF.map_apply, Common.avg]; exact tsum_congr fun y => by by_cases e : x = f y <;> simp [e, @eq_comm _ (f y)]
  have := s.law (g := fun x (_ : Unit) => x.elim) (g' := fun _ (_ : Unit) => PMF.pure (num 0, ())) (Rel := fun _ _ => True) (fun x => x.elim)
    (F := fun y => if y.1 = x then 1 else 0) (G := fun y => if decode y.1.1 = x then 1 else 0) (fun _ => by split_ifs <;> simp) 0 () () trivial
    fun y z j _ _ e _ => by rw [e.1, decode_code]; simp
  rw [fixed_eq, PMF.map_comp, point]
  refine le_trans (le_of_eq ?_) (le_self_add.trans this)
  rw [← point (f := Prod.fst)]
  simp [sample, lawWith, PMF.map_bind, PMF.pure_map]

theorem ex_yes {P : Prop} {p : Prog Q R α} (h : Ev E v P (sized b) k m) (e : P) (h' : Ex E 0 J v p r k' m') : Ex E 0 J v p r (.ite k k' k'') (m + m' + 1) :=
  ⟨Sim.test h (fun _ _ _ => h'.out.mono fun _ _ _ ⟨a, b⟩ => ⟨a, by simp only; omega⟩) fun _ _ g => (g e).elim⟩
theorem ex_no {P : Prop} (h : Ev E v P (sized b) k m) (e : ¬ P) : Ex E 0 J v (sample (pure none : PMF (Option α))) (fun x w => maybe r x w) (.ite k k' (.num 0)) (m + 1 + 1) :=
  have z : Ex E 0 J v (sample (pure none : PMF (Option α))) (maybe r) (.num 0) 1 := Ex.alike (.sure _ _) (Ex.pure (h := ⟨_, _, rfl, rfl, le_rfl⟩))
  ⟨Sim.test h (fun _ _ g => (e g).elim) fun _ _ _ => z.out.mono fun _ _ _ ⟨a, b⟩ => ⟨a, by simp only; omega⟩⟩
theorem ex_loop_on {p : PMF (Option α)} {last : α} (h : Ex E 0 J v (sample p) (maybe r) k m) (h' : Ev E v last r k' m') :
    Ex E 0 J v (sample (Heavy.loop p (pure last) n)) r (loopCode n k k') (n * (m + n.size + 11) + m' + n.size + 60) :=
  ((ex_loopOn h h').after (c' := .pair (.num n) .id) (k := n.size + 1 + 1 + 1) rfl).mono (fun _ _ => id) (by omega)

/-- Rounds within `2⁻²¹⁹` cover at the remainder of the exact rounds. -/
theorem covers_near {ρ : Row} (hρ : ρ ∈ rows) {once : _ → _ → _ → _ → _} (last : _ → _ → _ → _ → _)
    (near : ∀ C h e c, 1 ≤ h → h ≤ ρ.m → h + #C = ρ.T → Fit c → Common.excess (oneRound (ρ := ρ) C e c h) (once C e c h) ≤ 2⁻¹ ^ 219) {n : ℕ} (hn : n = 2 ^ 20) :
    CoversUpTo (1 + 0.274 / 2 ^ 72) (2⁻¹ ^ 272) fun C e c h => loop (once C e c h) (last C e c h) n := ⟨by positivity, fun C h e c h1 hm hT f => by
  obtain ⟨M, le, u⟩ := under_all hρ C e c h1 hm hT
  have r := resembles_of (near C h e c h1 hm hT f)
  have ab : ENNReal.ofReal (2⁻¹ ^ 11) + .ofReal (1 - 2⁻¹ ^ 11) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_sub_cancel, ENNReal.ofReal_one]
  have ε : M * 2⁻¹ ^ 219 ≤ .ofReal (2⁻¹ ^ 280) := (mul_le_mul_left le _).trans (by
    rw [small_eq, ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨spill, cover, sum⟩ := covers_of (W := .ofReal (1 + 0.274 / 2 ^ 72 - 1)) (s := once C e c h) (m := M * 1)
    (u.rest_of (k := 1) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le) (by simpa only [one_mul] using r.1)) (by
      rw [mul_one]
      refine (mul_le_mul_right r.2 _).trans ?_
      rw [mul_add]
      refine (add_le_add (u.accepted.trans (room hρ C e c h1 hm hT)) ε).trans ?_
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)) ab (by
      rw [mul_one]
      refine (mul_le_mul_left le _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num) (last C e c h) n
  refine ⟨spill, cover, sum.trans ((add_le_add_right (add_le_add (lost_le le) ε) _).trans ?_)⟩
  rw [small_eq, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_sub_cancel_left]
  refine ENNReal.ofReal_le_ofReal ?_
  have b : (1 - 2⁻¹ ^ 11 : ℝ) ^ 2 ^ 11 ≤ 2⁻¹ := by
    refine (pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg _) _).trans ?_
    rw [← Real.exp_nat_mul, show ((2 ^ 11 : ℕ) : ℝ) * -(2⁻¹ ^ 11) = -1 by norm_num, Real.exp_neg]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have := pow_le_pow_left₀ (by positivity) b 512
  rw [← pow_mul, show 2 ^ 11 * 512 = n by omega] at this
  generalize (1 - 2⁻¹ ^ 11 : ℝ) ^ n = x at *
  nlinarith⟩

/-- The part of the round that draws, on what is ready. -/
def CoreCode : Prop := ∀ ρ ∈ rows, Cost.Made 22824000 fun k => ∀ x c h u, Fit c → ready ρ (x, c, h) u →
  Plays u ((partBy ρ h (meansOf x c)).bind (drawOf x c h)) (fun x w => w = code x) k 921000000000000000
theorem coreCode (law : MassNear) (mass : MassCode) (sl : SlopeCode) (pa : PartCode) (pt : PointCode) (ss : ScoresCode) (turn : TurnedCode)
    (tw : TwistCode) (sc : ScoreCode) : CoreCode := fun ρ hρ =>
  have pa : Cost.Made (2 ^ 18) _ := pa ρ hρ
  ⟨_, fun x c h u f q Q R J =>
    (Ex.alike (alike_bind _ _) (ex_bind' (r := fun (j : Fin 3) t => t = num j) (Ex.from ((⟨_, _, rfl, q.2.2.1, le_rfl⟩ : Ev lib u () (fun _ t => t = num h) (.comp .snd .snd) 3).two
        ((means_made hρ law mass sl).spec lib _ c h u f q)) fun _ ⟨_, b, e, e', g⟩ => e ▸ e' ▸ (pa.spec h q.2.2.2 _ b g Q R J).mono (fun _ _ t => t.1) le_rfl)
      fun j => j.ok ▸ (draw_made hρ pt ss turn tw sc).spec _ c h u j.a f q Q R J)).mono maybe_code (by norm_num),
    Sized.out.trans (by decide +kernel)⟩
/-- The round on bits. -/
theorem fair_made (core : CoreCode) (hρ : ρ ∈ rows) : Cost.Made (2 ^ 32 - 2 ^ 10) fun k => ∀ (C : Finset (Party ρ)) e c h, Occurs C c h →
    ∃ q : PMF (Option (Drawn ρ)), Ex bits 0 shut (input C e c h) (sample q) (fun x w => w = code x) k (2 ^ 70 - 2 ^ 20 + 2 ^ 18 * (input C e c h).size) ∧
      Common.excess (roundBy C e c h) q ≤ 2⁻¹ ^ 220 := by
  have core : Cost.Made 22824000 _ := core ρ hρ
  refine ⟨.comp (.ite (entries_made hρ).code (.comp (onBits core.code) (ready_made hρ).code) (.num 0)) (read_made hρ).code, fun C e c h o => ?_,
    Sized.out.trans (by decide +kernel)⟩
  obtain ⟨w, i, run₁, p, le₁⟩ := ((read_made hρ).spec bits C e c h (o.most.trans (rows_small ρ hρ).2.1) o.fit).out
  have test := (entries_made hρ).spec bits _ _ w p
  by_cases all : ∀ l ∈ C, ∃ y ∈ e l, Small ρ c y
  · obtain ⟨u, j, run₂, p', le₂⟩ := ((ready_made hρ).spec bits _ C e c h w p all).out
    obtain ⟨q, play, near⟩ := onBits_plays (core.spec _ c h u o.fit p')
    refine ⟨q, ((ex_yes test all (play.after run₂)).after run₁).mono (fun _ _ => id) (by omega), ?_⟩
    rw [round_eq all]
    refine near.trans ?_
    rw [small_eq, small_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · refine ⟨pure none, ((ex_no (r := fun x w => w = code x) test all).after run₁).mono maybe_code (by omega), ?_⟩
    rw [roundBy, if_neg all]
    exact (excess_self _).le.trans zero_le

theorem onBits_of (law : RoundNear) (core : CoreCode) : OnBits := fun ρ hρ => by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ 20 := ⟨_, rfl⟩
  have sn : n.size = 21 := by rw [hn, Nat.size_pow]
  have one (C : Finset (Party ρ)) h e c (h1 : 1 ≤ h) (hm : h ≤ ρ.m) (hT : h + #C = ρ.T) (f : Fit c) : Ex bits 0 shut (input C e c h) (sample (gives bits (fair_made core hρ).code C e c h (Option (Drawn ρ))))
      (fun x w => w = code x) (fair_made core hρ).code (2 ^ 70 - 2 ^ 20 + 2 ^ 18 * (input C e c h).size) ∧
      Common.excess (oneRound C e c h) (gives bits (fair_made core hρ).code C e c h _) ≤ 2⁻¹ ^ 219 := by
    obtain ⟨q, play, near⟩ := (fair_made core hρ).spec C e c h ⟨hρ, h1, hm, hT, f⟩
    have e' : gives bits (fair_made core hρ).code C e c h _ = q := (ran_on play).1
    rw [e']
    refine ⟨play, (excess_triangle _ _ _).trans ((add_le_add (law ρ C e c h ⟨hρ, h1, hm, hT, f⟩) near).trans ?_)⟩
    rw [small_eq, small_eq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have key (C : Finset (Party ρ)) h e c (h1 : 1 ≤ h) (hm : h ≤ ρ.m) (hT : h + #C = ρ.T) (f : Fit c) : Ex bits 0 shut (input C e c h) (sample (loop (gives bits (fair_made core hρ).code C e c h _) (pure default) n))
      (fun x w => w = code x) (loopCode n (fair_made core hρ).code (last_made hρ).code) (2 ^ 90 + 2 ^ 38 * (input C e c h).size) :=
    (ex_loop_on ((one C h e c h1 hm hT f).1.mono (fun x w u => by subst u; cases x; exacts [rfl, ⟨rfl, rfl⟩]) le_rfl)
      ((last_made hρ).spec bits _)).mono (fun _ _ => id) (by rw [sn, hn]; omega)
  have cover : CoversUpTo (1 + 0.274 / 2 ^ 72) (2⁻¹ ^ 272) (coded bits ρ ⊤ (loopCode n (fair_made core hρ).code (last_made hρ).code)).heavy := by
    have := covers_near hρ (once := fun C e c h => gives bits (fair_made core hρ).code C e c h _) (fun _ _ _ _ => pure default)
      (fun C h e c h1 hm hT f => (one C h e c h1 hm hT f).2) hn
    refine ⟨this.1, fun C h e c h1 hm hT f => ?_⟩
    have e' : (coded bits ρ ⊤ (loopCode n (fair_made core hρ).code (last_made hρ).code)).heavy C e c h = _ := (ran_on (key C h e c h1 hm hT f)).1
    rw [e']; exact this.2 C h e c h1 hm hT f
  refine ⟨_, _, ⟨Sized.out.trans (by norm_num), fun C h e c h1 hm hT f r hr => let ⟨a, b⟩ := (ran_on (one C h e c h1 hm hT f).1).2 r hr; ⟨a, b.trans (by omega)⟩⟩,
    ⟨Sized.out.trans (by rw [sn]; norm_num), fun C h e c h1 hm hT f => (ran_on (key C h e c h1 hm hT f)).2⟩, fun C h e c h1 hm hT f => ⟨?_, ?_⟩, cover, serving hρ cover⟩
  · rw [statDist_comm]
    exact (statDist_le_iff (by positivity)).2 ((one C h e c h1 hm hT f).2.trans_eq (small_eq 219))
  · exact (ran_on (key C h e c h1 hm hT f)).1.trans (congrArg (loop _ (pure (default : Drawn ρ))) hn)

theorem core : CoreCode := coreCode massNear massCode slopeCode partCode pointCode (scoresCode normalCode (freeCode ditherCode))
  (turnedCode massNear normalCode longCode startCode (chainCode wordsCode signCode) staysCode (scoreCode vectorCode slopeCode)) twistCode
  (scoreCode vectorCode slopeCode)
theorem onFairBits : OnBits := onBits_of law core
theorem failsOnBits : FailsOnBits := by
  have ff := failingFails
  refine ⟨⟨by decide, ff.1.2⟩, fun near => ff.2.2 ?_⟩
  have g : ∀ (C : Finset (Party rows[11])) h e c, gives bits (.num 0) C e c h (Option (Drawn rows[11])) = pure none := by
    intro C h e c
    have : (decode (num 0) : Option (Drawn rows[11])) = none := decode_code (none : Option (Drawn rows[11]))
    show PMF.map _ (PMF.pure _) = _
    rw [PMF.pure_map]; exact congrArg PMF.pure this
  have cov := covers_near (ρ := rows[11]) (List.getElem_mem _) (once := fun C e c h => gives bits (.num 0) C e c h _) (fun _ _ _ _ => pure default)
    (fun C h e c a b d f => by
      have := near C h e c a b d f
      rw [statDist_comm] at this
      exact ((statDist_le_iff (by positivity)).1 this).trans_eq (small_eq 219).symm) (n := 2 ^ 20) rfl
  have lp : ∀ (r : ℕ) (l : PMF (Drawn rows[11])), loop (pure none) l r = l := by
    intro r l; induction r with
    | zero => rfl
    | succ r ih => show PMF.bind (PMF.pure none) _ = _; rw [PMF.pure_bind]; exact ih
  simpa only [g, lp] using cov

end Glaze.Game.Line
