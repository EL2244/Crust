import Sylvanite.Proof.Math.Quantum.PrfAtCore
import Sylvanite.Proof.Math.Quantum.AimDefs
/-! Pseudorandomness and password guessing when the first search stops only where it can hit. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf Sylvanite.Cost
open Quantum hiding hon
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {M : Reg Bytes}
  {α : Type}

theorem qaim_le (k : Numbers) {a₁ a₂ s₁ s₂ : ℝ≥0∞} {u e a h s n : ℕ} (he : 0 < e)
    (h₁ : s₁ ≤ rt u * (rt (k.K * (a₁ + (1 + 1) / 2 ^ num(level))) + rekeying u h))
    (h₂ : s₂ ≤ rt u * (rt (k.K * (a₂ + (h / e + 1) / 2 ^ num(level))) + rekeying u h)) :
    extracting s n + (2 * a * s₁ + 2 * e * s₂) ≤ k.qaim a₁ a₂ u e a h s n := by
  rw [Numbers.qaim]
  have e0 : (e : ℝ≥0∞) ≠ 0 := by exact_mod_cast he.ne'
  have x : e * rt (k.K * (a₂ + (h / e + 1) / 2 ^ num(level))) ≤
      e * rt (k.K * a₂) + rt (k.K * (e * (h + e) / 2 ^ num(level))) := by
    grw [mul_add k.K, rt_add_le, mul_add, ← rt_sq_mul e (k.K * (_ / _))]
    refine add_le_add le_rfl (le_of_eq (congrArg rt ?_))
    have : (e : ℝ≥0∞) * (h * (e : ℝ≥0∞)⁻¹) = h := by
      rw [mul_left_comm, ENNReal.mul_inv_cancel e0 (by simp), mul_one]
    simp only [div_eq_mul_inv]
    calc _ = k.K * (e * (e * (h * (e : ℝ≥0∞)⁻¹) + e) * (2 ^ num(level))⁻¹) := by ring
      _ = _ := by rw [this]
  rw [add_comm (extracting s n), one_add_one_eq_two] at *
  refine add_le_add ?_ le_rfl
  generalize rekeying u h = y at *
  calc _ ≤ 2 * a * (rt u * (rt (k.K * (a₁ + 2 / 2 ^ num(level))) + y)) +
        2 * e * (rt u * (rt (k.K * (a₂ + (h / e + 1) / 2 ^ num(level))) + y)) := by gcongr
    _ = 2 * rt u * (a * rt (k.K * (a₁ + 2 / 2 ^ num(level))) +
        e * rt (k.K * (a₂ + (h / e + 1) / 2 ^ num(level))) + (a + e) * y) := by ring
    _ ≤ 2 * rt u * (a * rt (k.K * (a₁ + 2 / 2 ^ num(level))) +
        (e * rt (k.K * a₂) + rt (k.K * (e * (h + e) / 2 ^ num(level)))) + (a + e) * y) := by gcongr
    _ = _ := by ring

namespace QPrf
theorem advB_aim {u : ℕ} {d : (C.suite N).ServerKey} {M : Reg (TQ C N)} {A₁ : Rest M α} {dl cm qa}
    {X : QExtractor C N u} (hX : X.Sound (C.suite N).RelCl dl cm) {ks sec}
    (hA : Lite wAim (A₁ (shown ks)) qa) : (advB T X d A₁ ks sec).Cost wK qa := by
  let ω : Q₂ C N → ℕ := fun | .inl (.h2 ..) | .inl (.hc ..) => 1 | _ => 0
  have v : Comp.Cost (Sum.elim (weight 1 (Sum.elim (fun _ => 0) ω)) fun _ => 0)
      (advV T (A₁ (shown ks))) qa :=
    local_adv (toV C N).keep (w := fun q => wAim (.inr q : TQ C N))
      (by rintro (((_ | _ | _ | _ | _ | _) | q | q) | q) <;> exact (Cost.ask _).map _)
      (local_adv (lay C N) (w := wAim) (by
        rintro (q | q); exacts [(Cost.ask _).mono (Nat.zero_le _), (Cost.ask _).map _])
        (Cost.mono_weight (by rintro (((I | q) | q) | g) <;> exact le_rfl) hA) _) _
  refine (cost_corruptAll (fun _ => rfl) _).bind' (fun _ => Cost.sim (cost_step hX _ 1 le_rfl _)
    (Cost.subst ?_ v) _) (Nat.zero_add _).le
  rintro (((I | q) | (q | q)) | q)
  iterate 3 exact Cost.ask (R := SumR OpR (VR C N u _)) _
  · refine (Cost.ask (R := SumR OpR (VR C N u _)) _).mono ?_
    rcases q with (_ | _ | _ | _ | _ | _) | _ <;> exact le_rfl
  refine (cost_transC T _ _ _ _ _ (fun _ => 0) ?_ ?_ ?_ q).liftR <;> (intros; exact le_rfl)
end QPrf

section
open Points Function Seeding
namespace QPrf
variable {u : ℕ} {d : (C.suite N).ServerKey} {X : QExtractor C N (u + 1)} {M : Reg (TQ C N)}
  {α : Type} {Xk : (C.suite N).pk.Sim} {Y : PMF Xk.Z} {rs : P.MatA → PMF (C.suite N).H.RA}
  {K cc cv qL qE qV : ℕ} [Nonempty (Fin (C.suite N).P.m)]
  (h : PrfHyp T Xk Y rs K cc cv) (hX : X.Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  {A₁ : Rest M α} (hL : ∀ m, Lite wLite (A₁ m) qL) (hE : ∀ m, Calls (A₁ m) Srv.wEval qE)
  (hV : ∀ m, Calls (A₁ m) Srv.wValue qV)
variable {Pt : Points (R1 (C.suite N) (u + 1)) (Grp (C.suite N) (u + 1)) P.F}
  (hg : Pt.grp = fun p => (p.1, p.2.1)) (hp : Pt.pt = fun _ => (C.suite N).H.toX) (hd : Decrypts d)
include h hX hL hE hV hg hp hd

open Classical in
/-- The bound on the real game with the first search among `a` calls. -/
theorem real_aim {s n e a qa : ℕ} [NeZero a] [NeZero e] (hA : ∀ m, Lite wAim (A₁ m) qa)
    (ha : qa + qE ≤ a) (hx : Extracts T d X A₁ (extractingHalf s n))
    (hn : qL + 2 ^ 9 * (qE + 1) + 2 * qV ≤ n) (he : qE ≤ e) (E) :
    rt (Pr ((typ T).fresh.real (newKeys (u + 1) >>= A₁)) E) ≤ rt (okVal T d X Pt A₁ E) +
      (extracting s n + (2 * a * rt (Ex (phase T (u + 1)) (sumP T d X A₁ false a)) +
        2 * e * rt (Ex (phase T (u + 1)) (sumP T d X A₁ true e)))) := by
  have hg1 : ∀ r : α × X.τ, (if X.ok r.2 ∧ E r.1 then 1 else 0 : ℝ≥0∞) ≤ 1 := fun _ => by
    split_ifs <;> simp
  have sm := small_few h hn le_rfl
  set ε₁ := Consts.wideMax P
  set s' := rt (Suite.QPrf.zeroErr (qL + qE + qE + 2 * qV) ε₁ (64 * ε₁)) +
    openErr (3 * (qL + qE)) (P.nMain * qE) ε₁
  have sc : ∀ (c : ℝ≥0∞) x, rt (c ^ 2 * x) = c * rt x := fun c x => by rw [rt_mul, rt_of_sq]
  have e3 : ∀ f g : _ → ℝ≥0∞, rt (Ex (phase T (u + 1)) fun o => (s' + (rt (f o) + rt (g o))) ^ 2) ≤
      s' + (rt (Ex (phase T (u + 1)) f) + rt (Ex (phase T (u + 1)) g)) := fun f g => by
    refine (rt_Ex_le_const (g := fun o => (rt (f o) + rt (g o)) ^ 2) (d := s') _ fun o _ => by
      rw [rt_of_sq, rt_of_sq, add_comm]).trans ?_
    rw [add_comm]; gcongr
    exact rt_Ex_le _ fun o _ => by rw [rt_of_sq]
  let v₄ := fun (o : List (Made C N) × _) Z =>
    val4Z T X (Par.real T d Pt) A₁ o.1 (fun r => if X.ok r.2 ∧ E r.1 then 1 else 0) Z o.2
  have key := rt_Ex_le (phase T (u + 1))
    (f := fun o => if Distinct (u + 1) o.1 then Pr (realLaw (sks (u + 1) d o.1)
      (advB T X d A₁ o.1 (secs (u + 1) o.1)) o.2) (fun r => X.ok r.2 ∧ E r.1) else 0)
    (g := fun o => if Distinct (u + 1) o.1 then Ex (PMF.uniformOfFintype _) (v₄ o) else 0)
    (e := fun o => (s' + (rt ((2 * a) ^ 2 * sumP T d X A₁ false a o) +
      rt ((2 * e) ^ 2 * sumP T d X A₁ true e o))) ^ 2) fun o ho => by
      split_ifs with c
      swap; · exact le_self_add
      rw [rt_of_sq, sc, sc, ← add_assoc]
      exact real_le_four' (B := advB T X d A₁ o.1 (secs (u + 1) o.1)) (n := qE) (v := qV) (N₁ := a) (N₂ := e)
        (sks (u + 1) d o.1) (sks_inj c d) (sks_decrypts T ho hd) h.spread (advB_lite hX (hL _) (hE _))
        (advB_aim hX (hA _))
        ((advB_eval T hX (hE _)).mono_weight (by rintro ((_ | _) | _ | (_ | _ | _)) <;> exact le_rfl))
        ((advB_value T hX (hV _)).mono_weight (by rintro ((_ | _) | _ | (_ | _ | _)) <;> exact le_rfl))
        (phase_clear ho _) ha he hg hp (fun r => X.ok r.2 ∧ E r.1) (v₄ := v₄ o) fun Z =>
          ((mean_at4 (V := Par.real T d Pt) o.1 hg1 Z o.2).congr fun H => Eq.symm (by
            convert ideal_eq_run4 (keysOf (sks (u + 1) d o.1)) (symsOf (sks (u + 1) d o.1)) Pt Z
              (o.2.overlay H) (fun r => if X.ok r.2 ∧ E r.1 then 1 else 0)
              (advB T X d A₁ o.1 (secs (u + 1) o.1)) using 1 <;>
            first | rfl | (unfold at4; congr))).congr fun H => by congr 1; funext r; congr
  replace key := key.trans (add_le_add le_rfl (e3 _ _))
  simp only [Quantum.ex_const_mul, sc] at key
  have two : extractingHalf s n + n * rt n / 2 ^ num(digestBits / 2 - 6) ≤ extracting s n := by
    grw [extractingHalf, extracting, add_assoc, div_eq_mul_inv _ (2 ^ num(digestBits / 2 - 6)), div_eq_mul_inv _ (2 ^ num(digestBits / 2 - 7)),
      ← two_pow_inv_le (a := num(digestBits / 2 - 6)) (b := num(digestBits / 2 - 7)) 2 1 (by norm_num) rfl]
    exact le_of_eq (by ring)
  grw [hx E, key, ← two, ← sm]
  exact le_of_eq (by simp only [okVal, v₄]; ac_rfl)

end QPrf
end

namespace Setting.PrfKit
variable (κ : T.PrfKit) (ρ E Y c pub)

variable {ρ E Y c pub} [Nonempty (Fin (C.suite N).P.m)] {K b b' cc cv : ℕ} (ho : T.Outer b)
  (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv)
  (hX : ∀ u, (κ.X u).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  (hU : (T.thin ρ E Y c pub).KeyHyp K)
include ho h hX hU

/-- The real game against any law `μ` that R4 exceeds on no event by more than `z` in amplitude. -/
theorem core_aim {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} {qH qL u qU qE qF qV qS qN s n : ℕ}
    {e a : ℕ+} {l qa : ℕ} (hB : SrvBound B qH (u + 1) qU qE qF qV qS qN) (hL : Lite wLite B qL) (he : qE ≤ e)
    (hA : ∀ m, Lite wAim (T.restFrom [] B m) qa) (ha : qa + qE ≤ a)
    (wl : qL + 2 ^ 11 * qE + 2 ^ 3 * (qF + qV) + 2 ^ 12 * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ l)
    (hx : n ≤ 2 ^ num(digestBits) → Extracts T (standIn κ.π) (κ.X (u + 1)) (rest B) (extractingHalf s n))
    (w : qH + 2 ^ 43 * (u + 1) + 2 ^ 11 * qE + 2 ^ 3 * (qF + qV) + 2 ^ 39 * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ n)
    (hLH : qL ≤ qH) {r₁ r₂} (h₁ : κ.Stops ρ E Y c pub u B false a r₁)
    (h₂ : κ.Stops ρ E Y c pub u B true e r₂) {μ : PMF α} {z}
    (hμ : ∀ W, rt (κ.four u B W) ≤ rt (Pr μ W) + z) :
    Amp (Numbers.qaim ⟨K, b, b'⟩ (hardSum P ((T.thin ρ E Y c pub).playWith r₁))
      (hardSum P ((T.thin ρ E Y c pub).playWith r₂)) (u + 1) e a l s n + z) 0
      (T.sch.fresh.real (T.slimHat (u + 1) B)) μ := by
  intro W
  by_cases hn : n ≤ 2 ^ num(digestBits)
  swap; · exact (Privacy.Pr_le_one _ _).trans (le_add_right (one_le_pow₀
            (le_add_left (le_add_right (le_add_left (one_le_extracting _ hn))))))
  have s₀ := ho.slimBoundFrom hB
  have li := restFrom_lite ho hB hL
  have ev := fun L m => (s₀ L m).eval
  have va := fun L m => (s₀ L m).value
  have n1 := Nat.mul_le_mul_right qS ho.cores.main.2
  obtain ⟨_, _, -, -, -, hk, -⟩ := h.key
  have hl : qL + 2 ^ 10 * qE + 3 * qV + 3 * 2 ^ 10 * qS + 2 ^ 5 * qN + 2 ^ 9 * (qE + 1) +
      2 * (qF + qV + P.nMain * qS) ≤ l := by clear hx hn; omega
  have y : qL + 2 ^ 10 * qE + 3 * qV + 3 * 2 ^ 10 * qS + 2 ^ 5 * qN + 2 ^ 9 * (qE + 1) +
      2 * (qF + qV + P.nMain * qS) ≤ n := by clear hx hn; omega
  have hT := Nat.add_le_add_right hl (2 ^ 43 * (u + 1))
  have st := fun two (m : ℕ+) (hm : qE ≤ m) r (hr : κ.Stops ρ E Y c pub u B two m r) =>
    have f := fun L => family_lite (T := T) (d := standIn κ.π) (hX _) (li L) (ev L) (va L) h.spread
      h.fold two m hm
    sumP_steps h (hX _) (li []) (ev []) (va []) hl two m hm (Thin.steps hU hr
      (fun L => after_bounded (fun ks i => (f L ks i).1) (family_sym (hX _) two m (ev L)))
      (fun L => after_ideal fun ks i => (f L ks i).2)
      (le_of_add_le_left (b := 256) (by
        rw [afterT, show P.keyTries = 256 from hk.tries]; exact after_le h.cpk hT))
      (counts_le hk.slots hT).1 (guess_few h hl two m))
  have r := real_aim (d := standIn κ.π) (Pt := κ.points _) (n := n) (s := s) (e := e) (a := a) h (hX _)
    (li []) (ev []) (va []) rfl rfl (standIn_decrypts T _) hA ha (hx hn) y he W
  have q := qaim_le (s := s) (n := n) (e := e) (a := a) (h := l) ⟨K, b, b'⟩ e.pos
    (st false a (by omega) _ h₁) (st true e he _ h₂)
  rw [add_zero]
  refine le_sq_of_rt_le (r.trans ((add_le_add (hμ W) q).trans (le_of_eq ?_)))
  ac_rfl

theorem guess_aim (hκ : κ.Calm cc cv) (ht : T.QTightCores b) (hk : T.SimKey b) (good)
    {A : (Qrom M).Adv Pw (Pw.Ans ℕ) Bytes} {g p n u U} {e a : ℕ+} {qa}
    (x₀ : Within A Pw.srvCalls Pw.cliCalls n) (hu : n.key = u + 1) (he : n.eval ≤ e)
    (hA : ∀ m, Lite wAim (T.restFrom [] (pwPrf T.sim g p (upA T.β.lower askStr A)) m) qa)
    (ha : qa + n.eval ≤ a) (w : n.work + 2 ^ 11 * n.session ≤ U) {r₁ r₂}
    (h₁ : κ.Stops ρ E Y c pub u (pwPrf T.sim g p (upA T.β.lower askStr A)) false a r₁)
    (h₂ : κ.Stops ρ E Y c pub u (pwPrf T.sim g p (upA T.β.lower askStr A)) true e r₂) :
    ((T.sch.lower T.β.lower).play good (Qrom M)).pw g p A ≤
      (rt p + Numbers.qaim ⟨K, b, b'⟩ (hardSum P ((T.thin ρ E Y c pub).playWith r₁))
        (hardSum P ((T.thin ρ E Y c pub).playWith r₂)) n.key e a n.few n.heard U) ^ 2 +
      Numbers.qseen ⟨K, b, b'⟩ n U + Numbers.qvictim ⟨K, b, b'⟩ n U := by
  obtain ⟨qH, qK, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ := n
  obtain rfl : qK = u + 1 := hu
  have w' := w
  simp only [Count.work] at w'
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have n4 := Nat.mul_le_mul_right mF hF
  have a' := Setting.Outer.pwBound (T := T) x₀
  have hB := pwPrf_bound hC a' g p
  have hB' : SrvBound _ (qH + (2 ^ 9 * mL + 2 ^ 38 * mS + 2 ^ 5 * mF)) _ _ _ _ _ _ _ :=
    { hB with hash := Comp.Cost.mono hB.hash (by dsimp only; omega) }
  have co := κ.core_aim (b' := b') (e := e) (a := a) (n := U)
    (l := Count.few ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩)
    (s := Count.heard ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩) ho h hX hU hB'
    (pwPrf_lite ho a' g p) he hA ha (by simp only [Count.few]; omega)
    (fun hn => κ.extracts_heard ho hκ h (hX _) hB' (pwPrf_hushed a' g p) (by simp only [Count.loud]; omega)
      (by simp only [Count.proved, Count.few]; omega) (by simp only [Count.proved, Count.few]; omega)
      (by clear hn; simp only [Count.proved, Count.few]; omega) (by clear hn; dsimp only; omega) hn)
    (by dsimp only; omega) (by dsimp only; omega)
    h₁ h₂ (z := 0) fun W => le_add_right (rt_mono
      (okVal_le (hX _) rfl (fun m => slimRest_slim ..) (κ.phys _) W))
  rw [add_zero] at co
  have x := amp_via (X₀ := κ.inner M (u + 1)) (κ.steady _) hB.key (near_fit (k := ⟨K, b, b'⟩)
    (g := Count.light ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ 13 + 2 ^ 39 * mS) (U := U) ho ht hB'
    (by simp only [Count.light]; omega) (by dsimp only; omega)) co
  rw [zero_add] at x
  exact (pwAdv_up T.sch (askStr_lower T.β) g p A).trans_le ((pw_amp _ (T.qpointwise M) g p _ x).trans
    (add_le_add le_rfl (pwSim_sharp (k := ⟨K, b, b'⟩) ho ht hk x₀ (by omega) g p)))

end Setting.PrfKit
end Sylvanite.Final
