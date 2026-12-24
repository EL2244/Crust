import Glaze.Game.Quantum.Proof.Sessions.Lifts
import Glaze.Game.Proof.Figures.Reading
import Quantum.Lift.Proof.PrfBlocks
/-! # Sessions against quantum calls: Born's rule, the named circuits, and the bound in numbers -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Function Classical JointTest _root_.Quantum _root_.Quantum.Lifting Paid
open JointTest.Quantum (firstKnown firstMoved lastPair lastCheck lastTarget)

theorem pr_byBorn {J G : Type} {RG : G → Type} {E : Env G RG} (M : Mixture E fun _ => true) {B : Attacker J G RG Prop} {c k q d h}
    (u : B.Meets c (Law.Plain (fun _ => true) · k) q d h) (i : J) : E.Pr (B.shadow i) = byBorn M B i := by
  refine congrArg ENNReal.toReal (.trans ?_ (born _ _ _ _ _ _ M _ _ _ _ _ _ i (fun p : Prop => if p then 1 else 0) u))
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
theorem pr_beside {J Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (M : Mixture (World.romWith ν).env fun _ => true)
    {B : Attacker J (Bytes ⊕ Z) (Two (fun _ => Out) V) Prop} {c k q d h} (u : B.Meets c (Law.Plain (fun _ => true) · k) q d h) (i : J) :
    Pr (aside ν (B.shadow i)) = byBorn M B i := by
  refine (World.rom_pr _).symm.trans ((Prf.pr_aside _ _ _).trans (.trans ?_ (pr_byBorn M u i)))
  exact congrArg (fun μ => (Env.random (R := Two (fun _ : Bytes => Out) V) μ).Pr _) (funext fun z => by cases z <;> rfl)
theorem played : Played := by
  intro Γ n C 𝒜 q d h u
  refine ⟨fun M => ?_, fun U j J pre last i => ⟨advantages.2.1 _ _ _ _, fun M => ?_⟩⟩
  · have pw := (met Γ n).2.2.1
    have run : (model Γ n.Qa n.Qs).game C ((model Γ n.Qa n.Qs).unapproved 0) 𝒜.shadow = (gameCode n C).run 𝒜.shadow () := by
      refine .trans (Law.bind_assoc ..) (.trans ?_ (Law.map_bind ..).symm)
      refine congrArg _ (funext fun ⟨a, b, c⟩ => ?_)
      exact congrArg (fun f => (Prog.serve (model Γ n.Qa n.Qs).answer (𝒜.shadow (a, f)) _).bind _) (funext fun i => by congr)
    have alike : Alike ((gameCode n C).run 𝒜.shadow ()) ((𝒜.inside (gameCode n C)).shadow ()) := by
      refine (congrArg (Alike _) (shadow_after _ _ 𝒜.start)).mpr ?_
      exact Alike.bind_right _ fun y => shadow_serve _ (u.2 y.1) (fun f v => stays_plain pw v) _ _
    have meets : (𝒜.inside (gameCode n C)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
      ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served pw v s) _⟩
    exact (congrArg (world Γ).env.Pr run).trans ((Prog.Same.pr (same_of_alike alike) _).trans (pr_byBorn M meets ()))
  · have meets : (𝒜.through (solver n C U j pre last)).Meets (fun _ => false) (Law.Plain (fun _ => true) · 2) q d 0 :=
      ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => (oneHash_solver n C U j pre last f s v).1) _⟩
    exact pr_beside M meets i

theorem moved_form {T : JointTest.Test} (N) (A : T.Player (Bytes × Sig)) {J : Type} (known : J → PMF (T.Open × Pair)) (r a t) :
    Prog.Same (do let o ← sample (known r); accepting (T.forger N A) o.1 a (t + image a.2 o.2)) (JointTest.Quantum.solver N
      (fun y : J × Public => (known y.1).map fun o => (o.1, y.2.1, y.2.2 + image y.2.1.2 o.2)) lastCheck A (r, a, t)) :=
  (Prog.Same.sample_map (known r) (fun o => ((o.1, a, t + image a.2 o.2) : T.Open × Public))
    fun y => T.forger N A y.1 y.2 >>= fun r => accepts call 55 (Public.pk y.2) r.1 r.2).symm
theorem namedCircuits : NamedCircuits := by
  intro Γ n C U j 𝒜 q d h row c B
  obtain ⟨-, calls, forms⟩ := JointTest.Quantum.solvers (Γ.test U n.Z) n.counts
  obtain ⟨f₀, -, f₂, f₃⟩ := forms (player n C U j 𝒜.shadow)
  have kept {J β : Type} (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β) (e : ℕ)
      (few : ∀ r k, Law.Calls (fun _ => true) (last r k) e) : KeepsSlots n C U j 𝒜 q d h pre last e ∧
        ∀ i, Prog.Same (JointTest.Quantum.solver n.counts pre last (player n C U j 𝒜.shadow) i) (circuitOf n C U j 𝒜 pre last i) := by
    obtain ⟨run, lifts⟩ := solvers Γ n C U j J β pre last e row few
    obtain ⟨w, same, -⟩ := lifts 𝒜 q d h c
    exact ⟨w, fun i => run 𝒜.shadow ▸ same i⟩
  have k₀ {J : Type} (pre : J → PMF (Deal Γ.ρ × Public)) := kept pre lastPair 0 fun r k => (calls r k).1
  have k₁ {J : Type} (pre : J → PMF (Deal Γ.ρ × Public)) := kept pre lastCheck 4 fun r k => (calls r k).2.1
  have k₂ {J : Type} (pre : J → PMF (Deal Γ.ρ × Public)) := kept pre lastTarget 3 fun r k => (calls r k).2.2
  have target (known : PMF (Deal Γ.ρ)) : World.rom.stmsis65 (solving known B) =
      World.rom.stmsis65 (curry (circuitOf n C U j 𝒜 (firstKnown known) lastTarget)) :=
    Prog.Same.pr (.right _ fun a => .right _ fun t => .left (Prog.Same.trans (f₂ _ _ _) ((k₂ _).2 _)) _) _
  refine ⟨JointTest.Proof.pr_same (.right _ fun a => .right _ fun y => .left (Prog.Same.trans (f₀ _ _) ((k₀ _).2 _)) _), ?_,
    fun J pre => ⟨(k₀ pre).1, (k₁ pre).1, (k₂ pre).1⟩⟩
  unfold hardness hardnessAt
  split_ifs
  · refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (Prog.Same.pr ?_ _) (Prog.Same.pr ?_ _)) (target _)
    · exact .right _ fun a => .right _ fun y => Prog.Same.trans (f₃ _ Deal.secret _ _) ((k₁ _).2 _)
    · exact .right _ fun a => .right _ fun y => Prog.Same.trans (f₃ _ Deal.secret _ _) ((k₁ _).2 _)
  · have grid (r a b) : Prog.Same (do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) (circuitOf n C U j 𝒜
        (fun y : Pair × Public => (toOpen U y.1).map fun o => (o.1, y.2.1, y.2.2 + image y.2.1.2 o.2)) lastCheck (r, a, b)) :=
      (moved_form (T := Γ.test U n.Z) n.counts (player n C U j 𝒜.shadow) (toOpen U) r a b).trans ((k₁ _).2 (r, a, b))
    refine congrArg (_ * ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) (JointTest.Proof.pr_same ?_) (JointTest.Proof.pr_same ?_)) (target _))
    · exact .right _ fun a => .right _ fun y => grid _ _ _
    · exact .right _ fun a => .right _ fun y => .right _ fun t => grid _ _ _
theorem allJoined_of (h₁ : ToKeyOnly) (h₂ : ToLattices) : AllJoined := by
  intro Γ n C U j 𝒜 q d h M fit sub c v m Bounded
  obtain ⟨a, b, k⟩ := namedCircuits Γ n C U j 𝒜 q d h fit.row c
  have g := (met Γ n).1 𝒜 q d h c
  have e := (played Γ n C 𝒜 q d h c.1).1 M
  simp only [Bounded, ← e, ← a, ← b]
  exact ⟨h₁ Γ n C U j _ v fit sub g, h₂ Γ n C U j _ v fit sub g, k⟩

set_option exponentiation.threshold 6000 in
theorem readAtCaps : ReadAtCaps := by
  intro n q d h m x caps hq hd hh hM hm hx hs v
  obtain ⟨figs, ha, hb, hL, hL', -, hR⟩ := caps
  obtain ⟨-, p, c, f⟩ := sizes n q d h m hq hd hh hM hm ha hL'
  obtain ⟨q', hq'⟩ : ∃ q', q' + 2 ^ 16 * (n.qM + 1) = own n := ⟨(2 ^ 18 - 2 ^ 16) * (n.qM + 1), by unfold own; omega⟩
  have w : own n ≤ 2 ^ 99 := by unfold own; omega
  have c0 : 0 ≤ JointTest.Quantum.clash (atCore n v) n.counts n.moves := add_nonneg (le_max_right ..) (by positivity)
  have f0 : 0 ≤ JointTest.Quantum.fresh (atCore n v) (n.figures m) n.counts n.moves := by unfold JointTest.Quantum.fresh; positivity
  let n' : Numbers := { n with q := q' }
  have e : n'.calls = own n := hq'
  have r := Qty.reading n' m (x + JointTest.Quantum.clash (atCore n v) n.counts n.moves)
    ⟨figs, ha, hb, hL, hL', e ▸ w.trans (by norm_num), hR⟩ hm (add_nonneg hx c0) hs
  have es := Qty.es_mem.1
  have hZ : 0 ≤ n.Z := by rw [figs.1]; positivity
  have hα : 0 ≤ 1 - 1 / n.α := by rw [figs.2.2.2.2]; norm_num
  have lp : 0 ≤ loopFactor (n.figures m) n.L := zero_le_one.trans (Qty.loop_mem (n := n) hL hm).1
  have w' : (own n : ℝ) ≤ 2 ^ 99 := by exact_mod_cast w
  have a' : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  have m' : (m : ℝ) ≤ 7 := by exact_mod_cast hm
  have up : bound n v m x ≤ n'.bound m (x + JointTest.Quantum.clash (atCore n v) n.counts n.moves) + 8 / 2 ^ 2896 := by
    have t : 0 ≤ freshTerm (n.figures m) n.counts (own n) n.moves := by
      simp only [freshTerm, Numbers.figures]; positivity
    have s := mul_le_mul (show (m : ℝ) + 1 ≤ 8 by linarith) f f0 (by norm_num)
    have t' := mul_nonneg (show (0 : ℝ) ≤ m + 1 by positivity) t
    have big : (n.Z * Numbers.es ^ m) ^ n.Qa * Real.exp (n.Qs * n.price m) * (loopFactor (n.figures m) n.L ^ n.Qa * n.R *
        (x + n.Qa * n.spill + JointTest.Quantum.clash (atCore n v) n.counts n.moves)) ^ (1 - 1 / n.α) ≤
        (n.Z * Numbers.es ^ m) ^ n.Qa * Real.exp (n.Qs * n.price m) * (loopFactor (n.figures m) n.L ^ n.Qa * n.R *
        (x + JointTest.Quantum.clash (atCore n v) n.counts n.moves + n.Qa * n.spill +
          (own n + 2 ^ 8 * (n.L + 2) * n.moves + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α) := by
      have : (0 : ℝ) ≤ (own n + 2 ^ 8 * (n.L + 2) * n.moves + 4) ^ 2 / 2 ^ 513 := by positivity
      have k : 0 ≤ loopFactor (n.figures m) n.L ^ n.Qa * n.R := by positivity
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg k (by positivity))
        (mul_le_mul_of_nonneg_left (by linarith only [this]) k) hα) (by positivity)
    simp only [bound, Numbers.bound, Numbers.small, e]
    refine le_trans (add_le_add_right big _) ?_
    show _ ≤ 3 * (own n : ℝ) ^ 2 / 2 ^ 513 + (m + 1 + m.choose 2) * own n / 2 ^ 256 +
      (m + 1) * (2⁻¹ ^ 219 + freshTerm (n.figures m) n.counts (own n) n.moves) +
      n.Qa * (m * (n.long + Numbers.es ^ 2 * n.fail) + Numbers.es ^ m * n.tail) +
      (n.Z * Numbers.es ^ m) ^ n.Qa * Real.exp (n.Qs * n.price m) * (loopFactor (n.figures m) n.L ^ n.Qa * n.R *
        (x + JointTest.Quantum.clash (atCore n v) n.counts n.moves + n.Qa * n.spill +
          (own n + 2 ^ 8 * (n.L + 2) * n.moves + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α) + 8 / 2 ^ 2896
    linarith only [s, t']
  rw [e] at r
  have mx : max (2⁻¹ ^ 192 : ℝ) (x + JointTest.Quantum.clash (atCore n v) n.counts n.moves + n.Qa * n.spill + (own n + 2 ^ 102) ^ 2 / 2 ^ 513) ≤
      max (2⁻¹ ^ 192) (x + n.Qa * n.spill + 1 / 2 ^ 181) := max_le_max_left _ (by
    have : ((own n : ℝ) + 2 ^ 102) ^ 2 / 2 ^ 513 ≤ (2 ^ 99 + 2 ^ 102) ^ 2 / 2 ^ 513 := by gcongr
    have z : ((2 : ℝ) ^ 99 + 2 ^ 102) ^ 2 / 2 ^ 513 + 1 / 2 ^ 182 ≤ 1 / 2 ^ 181 := by norm_num
    linarith only [this, z, c])
  have small : 7.2 * (n.Qa : ℝ) / 2 ^ 165 + 2⁻¹ ^ 215 + 3 * (own n : ℝ) ^ 2 / 2 ^ 513 + 29 * own n / 2 ^ 256 + 8 / 2 ^ 2896 + 1 / 2 ^ 123 ≤ 1 / 2 ^ 90 :=
    le_trans (b := 7.2 * 2 ^ 72 / 2 ^ 165 + 2⁻¹ ^ 215 + 3 * (2 ^ 99) ^ 2 / 2 ^ 513 + 29 * 2 ^ 99 / 2 ^ 256 + 8 / 2 ^ 2896 + 1 / 2 ^ 123)
      (by gcongr) (by norm_num)
  have last := mul_le_mul_of_nonneg_left mx (show 0 ≤ (2 : ℝ) ^ (0.47 : ℝ) * n.R by positivity)
  have r' : n'.bound m (x + JointTest.Quantum.clash (atCore n v) n.counts n.moves) ≤ 7.2 * (n.Qa : ℝ) / 2 ^ 165 + 2⁻¹ ^ 215 +
    3 * (own n : ℝ) ^ 2 / 2 ^ 513 + 29 * own n / 2 ^ 256 + 2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192 : ℝ)
      (x + JointTest.Quantum.clash (atCore n v) n.counts n.moves + n.Qa * n.spill + (own n + 2 ^ 102) ^ 2 / 2 ^ 513) := r
  linarith only [up, r', p, small, last]

theorem depths : Depths := by
  intro n h x
  have root {y b : ℝ} (hb : 0 ≤ b) (h : y ≤ b ^ 2) : √y ≤ b := Real.sqrt_le_iff.2 ⟨hb, h⟩
  have form (q d m : ℕ) : x q d m = 2 * √(d * q * (m.choose 2 / 2 ^ 256)) + 2 * √(d * q * (1 / 2 ^ 256)) := by
    simp only [x, rootTerm, sharp, Gains.quantum, Nat.cast_one, one_mul]
  have top (q d m : ℕ) (s : ℝ) (hs : 0 ≤ s) (hm : m ≤ 7) (dq : (d : ℝ) * q ≤ s ^ 2 * 2 ^ 256) : x q d m ^ 2 ≤ 125.5 * s ^ 2 := by
    have c' : (m.choose 2 : ℝ) ≤ 21 := by exact_mod_cast (Nat.choose_le_choose 2 hm).trans (by decide)
    have r₁ := root (y := d * q * (m.choose 2 / 2 ^ 256)) (b := 4.6 * s) (by positivity)
      ((mul_le_mul dq (div_le_div_of_nonneg_right c' (by positivity)) (by positivity) (by positivity)).trans (by nlinarith [sq_nonneg s]))
    have r₂ := root (y := d * q * (1 / 2 ^ 256)) (b := s) hs ((mul_le_mul_of_nonneg_right dq (by positivity)).trans (by linarith))
    rw [form]
    refine le_trans (b := (2 * (4.6 * s) + 2 * s) ^ 2) (by gcongr) (by nlinarith [sq_nonneg s])
  have low (q d : ℕ) (s : ℝ) (dq : s ^ 2 * 2 ^ 256 ≤ (d : ℝ) * q * 21) : 2 * s ≤ x q d 7 := by
    have a : s ≤ √(d * q * ((Nat.choose 7 2 : ℕ) / 2 ^ 256)) := Real.le_sqrt_of_sq_le (by
      rw [show Nat.choose 7 2 = 21 from rfl]; push_cast; linarith)
    rw [form]; linarith [Real.sqrt_nonneg ((d : ℝ) * q * (1 / 2 ^ 256))]
  refine ⟨fun q hq m hm => ⟨fun d hd b hb => ?_, fun d hd => ?_⟩, ?_, ?_, fun q hq => ?_, fun q hq m => ?_⟩
  · have q' : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
    have d' : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd
    have t := top q d m (1 / 2 ^ 32) (by positivity) hm ((mul_le_mul d' q' (by positivity) (by positivity)).trans (by norm_num))
    have s : √b ^ 2 ≤ 1 / 2 ^ 33 := by rw [Real.sq_sqrt']; exact max_le hb (by positivity)
    refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [sq_abs, mul_pow, mul_pow]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left t (by positivity)) s (by positivity) (by positivity)).trans (by norm_num)
  · have q' : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
    have d' : (d : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hd
    exact (top q d m (1 / 2 ^ 16) (by positivity) hm ((mul_le_mul d' q' (by positivity) (by positivity)).trans (by norm_num))).trans (by norm_num)
  · have a := low (2 ^ 128) (2 ^ 64) (4 / 2 ^ 32) (by norm_num)
    have b : (1 / 2 ^ 17 : ℝ) ≤ √(1 / 2 ^ 33) := Real.le_sqrt_of_sq_le (by norm_num)
    exact le_trans (by norm_num) (mul_le_mul (mul_le_mul_of_nonneg_left a zero_le_two) b (by positivity) 
      (mul_nonneg zero_le_two (le_trans (by positivity) a)))
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) (low (2 ^ 128) (2 ^ 96) (4 / 2 ^ 16) (by norm_num)) 2)
  · have q' : (2 ^ 125 : ℝ) ≤ q := by exact_mod_cast hq
    have := mul_le_mul q' q' (by positivity) (by positivity)
    exact le_trans (by norm_num) (low q q (1 / 2) (by linarith))
  · have q' : (2 ^ 127 : ℝ) ≤ q := by exact_mod_cast hq
    have := mul_le_mul q' q' (by positivity) (by positivity)
    have a : (1 / 2 : ℝ) ≤ √(q * q * (1 / 2 ^ 256)) := Real.le_sqrt_of_sq_le (by linarith)
    rw [form]; linarith [Real.sqrt_nonneg ((q : ℝ) * q * (m.choose 2 / 2 ^ 256))]

end Glaze.Game.Quantum.Sessions
