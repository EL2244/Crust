import Sylvanite.Proof.Math.Leak.QStopReal
import Sylvanite.Proof.Math.Leak.QHeeds
import Sylvanite.Proof.Math.Quantum.AimCore
import Sylvanite.Proof.Math.Quantum.AimList
/-! The bounds of Proof/Math/Quantum/Aim{Core,List}.lean with leakage. -/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Quantum hiding hon
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {kept : Leak.Kept C N}

namespace QPrf
open Suite Suite.QPrf QPrfL Function Model Scheme Leak Seeding Points
variable {u : ℕ} {d : (C.suite N).ServerKey} {X : QExtractor C N (u + 1)} {M : Reg (TQ C N)}
  {α : Type} {Xk : (C.suite N).pk.Sim} {Y : PMF Xk.Z} {rs : P.MatA → PMF (C.suite N).H.RA}
  {K cc cv qL qE qV : ℕ} [Nonempty (Fin (C.suite N).P.m)]
  (h : PrfHyp T Xk Y rs K cc cv) (hy : KeyHyp L T kept)
  (hX : X.Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  {A₁ : Rest M α} (hL : ∀ m, Lite wLite (A₁ m) qL) (hE : ∀ m, Calls (A₁ m) Srv.wEval qE)
  (hV : ∀ m, Calls (A₁ m) Srv.wValue qV)

variable {Pt : Points (R1 (C.suite N) (u + 1)) (Grp (C.suite N) (u + 1)) P.F}
  (hg : Pt.grp = fun p => (p.1, p.2.1)) (hp : Pt.pt = fun _ => (C.suite N).H.toX) (hd : Decrypts d)
include h hy hX hL hE hV hg hp hd

open Classical in
theorem real_aimK {s n e a qa : ℕ} [NeZero a] [NeZero e] (hA : ∀ m, Lite wAim (A₁ m) qa)
    (ha : qa + qE ≤ a) (hx : ExtractsK L T d X A₁ (extractingHalf s n))
    (hn : qL + 2 ^ 9 * (qE + 1) + 2 * qV ≤ n) (he : qE ≤ e) (E) :
    rt (Pr ((typK L T).fresh.real (newKeys (u + 1) >>= A₁)) E) ≤ rt (okValK L T d X Pt A₁ E) +
      (extracting s n + (2 * a * rt (Ex (phaseK L T (u + 1)) (sumP T d X A₁ false a)) +
        2 * e * rt (Ex (phaseK L T (u + 1)) (sumP T d X A₁ true e)))) := by
  have hg1 : ∀ r : α × X.τ, (if X.ok r.2 ∧ E r.1 then 1 else 0 : ℝ≥0∞) ≤ 1 := fun _ => by
    split_ifs <;> simp
  have sm := small_few h hn le_rfl
  set ε₁ := Consts.wideMax P
  set s' := rt (Suite.QPrf.zeroErr (qL + qE + qE + 2 * qV) ε₁ (64 * ε₁)) +
    openErr (3 * (qL + qE)) (P.nMain * qE) ε₁
  have sc : ∀ (c : ℝ≥0∞) x, rt (c ^ 2 * x) = c * rt x := fun c x => by rw [rt_mul, rt_of_sq]
  have e3 : ∀ f g : _ → ℝ≥0∞, rt (Ex (phaseK L T (u + 1)) fun o => (s' + (rt (f o) + rt (g o))) ^ 2) ≤
      s' + (rt (Ex (phaseK L T (u + 1)) f) + rt (Ex (phaseK L T (u + 1)) g)) := fun f g => by
    refine (rt_Ex_le_const (g := fun o => (rt (f o) + rt (g o)) ^ 2) (d := s') _ fun o _ => by
      rw [rt_of_sq, rt_of_sq, add_comm]).trans ?_
    rw [add_comm]; gcongr
    exact rt_Ex_le _ fun o _ => by rw [rt_of_sq]
  let v₄ := fun (o : List (Made C N) × _) Z =>
    val4Z T X (parK L T d Pt) A₁ o.1 (fun r => if X.ok r.2 ∧ E r.1 then 1 else 0) Z o.2
  have key := rt_Ex_le (phaseK L T (u + 1))
    (f := fun o => if Distinct (u + 1) o.1 then Pr (realLaw (sks (u + 1) d o.1)
      (advB T X d A₁ o.1 (secs (u + 1) o.1)) o.2) (fun r => X.ok r.2 ∧ E r.1) else 0)
    (g := fun o => if Distinct (u + 1) o.1 then Ex (PMF.uniformOfFintype _) (v₄ o) else 0)
    (e := fun o => (s' + (rt ((2 * a) ^ 2 * sumP T d X A₁ false a o) +
      rt ((2 * e) ^ 2 * sumP T d X A₁ true e o))) ^ 2) fun o ho => by
      split_ifs with c
      swap; · exact le_self_add
      rw [rt_of_sq, sc, sc, ← add_assoc]
      exact real_le_four' (B := advB T X d A₁ o.1 (secs (u + 1) o.1)) (n := qE) (v := qV) (N₁ := a) (N₂ := e)
        (sks (u + 1) d o.1) (sks_inj c d) (sks_decryptsK hy.makes ho hd) h.spread (advB_lite hX (hL _) (hE _))
        (advB_aim hX (hA _))
        ((advB_eval T hX (hE _)).mono_weight (by rintro ((_ | _) | _ | (_ | _ | _)) <;> exact le_rfl))
        ((advB_value T hX (hV _)).mono_weight (by rintro ((_ | _) | _ | (_ | _ | _)) <;> exact le_rfl))
        ((phaseK_support hy.makes o ho).2.1.clear _) ha he hg hp (fun r => X.ok r.2 ∧ E r.1) (v₄ := v₄ o) fun Z =>
          ((mean_at4 (V := parK L T d Pt) o.1 hg1 Z o.2).congr fun H => Eq.symm (by
            convert ideal_eq_run4 (keysOf (sks (u + 1) d o.1)) (symsOf (sks (u + 1) d o.1)) Pt Z
              (o.2.overlay H) (fun r => if X.ok r.2 ∧ E r.1 then 1 else 0)
              (advB T X d A₁ o.1 (secs (u + 1) o.1)) using 1 <;>
            first | rfl | (unfold at4; congr))).congr fun H => by congr 1; funext r; congr
  replace key := key.trans (add_le_add le_rfl (e3 _ _))
  simp only [ex_const_mul, sc] at key
  have two : extractingHalf s n + n * rt n / 2 ^ num(digestBits / 2 - 6) ≤ extracting s n := by
    grw [extractingHalf, extracting, add_assoc, div_eq_mul_inv _ (2 ^ num(digestBits / 2 - 6)), div_eq_mul_inv _ (2 ^ num(digestBits / 2 - 7)),
      ← two_pow_inv_le (a := num(digestBits / 2 - 6)) (b := num(digestBits / 2 - 7)) 2 1 (by norm_num) rfl]
    exact le_of_eq (by ring)
  grw [hx E, key, ← two, ← sm]
  exact le_of_eq (by simp only [okValK, v₄]; ac_rfl)

end QPrf

namespace QPrfL
open Model Scheme Bridge Suite Suite.QPrf QPrf Leak Setting Seeding
variable {M : Reg Bytes} {α : Type}

section
variable (κ : T.PrfKit) [Nonempty (Fin (C.suite N).P.m)] {K b b' cc cv : ℕ}
  (ho : OuterL L T b) (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv) (hy : KeyHyp L T kept)
  (hX : ∀ u, (κ.X u).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
include ho h hy hX

theorem core_aimL {B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} {qH qL u qU qE qF qV qS qN s n : ℕ}
    {e a : ℕ+} {l qa : ℕ} (hB : SrvBound B qH (u + 1) qU qE qF qV qS qN) (hL : Lite wLite B qL) (he : qE ≤ e)
    (hA : ∀ m, Lite wAim (restL L T B m) qa) (ha : qa + qE ≤ a)
    (wl : qL + 2 ^ 11 * qE + 2 ^ 3 * (qF + qV) + 2 ^ 12 * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ l)
    (hx : n ≤ 2 ^ num(digestBits) → ExtractsK L T (standIn κ.π) (κ.X (u + 1)) (restL L T B) (extractingHalf s n))
    (w : qH + 2 ^ 43 * (u + 1) + 2 ^ 11 * qE + 2 ^ 3 * (qF + qV) + 2 ^ 39 * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ n)
    (hLH : qL ≤ qH) {x₁ x₂} (h₁ : Sums L κ K u B l false a x₁) (h₂ : Sums L κ K u B l true e x₂)
    {μ : PMF α} {z} (hμ : ∀ W, rt (fourL L κ u B W) ≤ rt (Pr μ W) + z) :
    Amp (Numbers.qaim ⟨K, b, b'⟩ x₁ x₂ (u + 1) e a l s n + z) 0
      ((typK L T).fresh.real (newKeys (u + 1) >>= restL L T B)) μ := by
  intro W
  by_cases hn : n ≤ 2 ^ num(digestBits)
  swap; · exact (Privacy.Pr_le_one _ _).trans (le_add_right (one_le_pow₀
            (le_add_left (le_add_right (le_add_left (one_le_extracting _ hn))))))
  have sl := OuterL.slimmed (k := ⟨K, b, b'⟩) ho hB
  have n1 := Nat.mul_le_mul_right qS ho.cores.main.2
  have r := real_aimK (d := standIn κ.π) (Pt := κ.points _) (n := n) (s := s) (e := e) (a := a) h hy (hX _)
    (lightL (k := ⟨K, b, b'⟩) ho hB hL).lite sl.eval sl.value rfl rfl
    (standIn_decrypts T _) hA ha (hx hn) (by clear hx hn; omega) he W
  have q := qaim_le (s := s) (n := n) (e := e) (a := a) (h := l) ⟨K, b, b'⟩ e.pos h₁ h₂
  rw [add_zero]
  refine le_sq_of_rt_le (r.trans ((add_le_add (hμ W) q).trans (le_of_eq ?_)))
  ac_rfl

theorem random_aimL (hκ : CalmL κ cc cv) (good) {Q' : Type} {R' : Q' → Type} [DecidableEq Q']
    [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)] {Y : QSim (RB Bytes Block) R' M Shown}
    {A : (Qrom M).Adv Srv (Srv.Ans Shown) Bool} {n σ u U} {e a : ℕ+} {qa} (x₀ : AtServers A n)
    (hz : Heeds A n σ) (hu : n.key = u + 1) (he : n.eval ≤ e)
    (hA : ∀ m, Lite wAim (restL L T (upA T.β.lower askStr A) m) qa) (ha : qa + n.eval ≤ a)
    (w : n.work + 2 ^ 11 * n.session ≤ U) {x₁ x₂}
    (h₁ : Sums L κ K u (upA T.β.lower askStr A) n.few false a x₁)
    (h₂ : Sums L κ K u (upA T.β.lower askStr A) n.few true e x₂)
    (hf : Pr (phaseK L T (u + 1)) (fun o => failed (u + 1) o.1 ≠ []) ≤ (u + 1 : ℕ) * (1 / 2 ^ 230))
    (hi : ∀ W, madeL L κ u (upA T.β.lower askStr A) W ≤
      Pr (((T.SL L).lower T.β.lower).ideal Y.simulator A) W) :
    let d := Numbers.qaim ⟨K, b, b'⟩ x₁ x₂ (u + 1) e a n.few σ U + rt n.key / 2 ^ 115
    let S := (T.SL L).lower T.β.lower
    (S.play good (Qrom M)).servers A ≤ (rt (S.ideal Y.simulator A true) + d) ^ 2 +
      Numbers.qseen ⟨K, b, b'⟩ n U ∧
    gap ((S.play good (Qrom M)).servers A) (S.ideal Y.simulator A true) ≤
      2 * d + Numbers.qseen ⟨K, b, b'⟩ n U := by
  obtain ⟨qH, qK, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ := n
  obtain rfl : qK = u + 1 := hu
  obtain ⟨_, _, z₁, z₂, z₃⟩ := hz
  simp only [Count.work] at w
  have a' := qboundL (T := T) x₀
  have c := core_aimL κ (b' := b') (e := e) (a := a) (n := U)
    (l := Count.few ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩)
    (s := σ) ho h hy hX a'
    (a'.hash.lite wLite_le) he hA ha (by simp only [Count.few]; omega)
    (fun hn => extracts_byL κ hy ho hκ h (hX _) a' (hushedL_lite (lite_up z₁ _)) (hushedL_lite (lite_up z₂ _)) z₃
      (by dsimp only; omega) (by simp only [Count.proved, Count.few]; omega)
      (by clear hn; simp only [Count.proved, Count.few]; omega) (by clear hn; dsimp only; omega) hn)
    (by dsimp only; omega) le_rfl h₁ h₂ fun W =>
      (fourL_le_made κ hf _ W).trans (add_le_add (rt_mono (hi W)) le_rfl)
  have near := near_fitL (k := ⟨K, b, b'⟩)
    (g := Count.light ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ 13 + 2 ^ 39 * mS) (U := U) ho a'
    (by simp only [Count.light]; omega) (by dsimp only; omega)
  rw [← real_up (T.SL L) (askStr_lower T.β)] at near
  have x : Amp _ _ (((T.SL L).lower T.β.lower).real A) _ := fun F =>
    (near F).1.trans (add_le_add ((c F).trans_eq (add_zero _)) le_rfl)
  have y := x (· = true)
  rw [pr_true_eq, pr_true_eq] at y
  exact ⟨y, adv_le_of_close x.close⟩

theorem guess_aimL (hκ : CalmL κ cc cv) (hk : T.SimKeyL L b) (good)
    {A : (Qrom M).Adv Pw (Pw.Ans Shown) Bytes} {g p n σ u U} {e a : ℕ+} {qa}
    (x₀ : Within A Pw.srvCalls Pw.cliCalls n) (hz : Heeds A n σ) (hu : n.key = u + 1) (he : n.eval ≤ e)
    (hA : ∀ m, Lite wAim (restL L T (pwPrf (T.XL L) g p (upA T.β.lower askStr A)) m) qa)
    (ha : qa + n.eval ≤ a) (w : n.work + 2 ^ 11 * n.session ≤ U) {x₁ x₂}
    (h₁ : Sums L κ K u (pwPrf (T.XL L) g p (upA T.β.lower askStr A)) n.few false a x₁)
    (h₂ : Sums L κ K u (pwPrf (T.XL L) g p (upA T.β.lower askStr A)) n.few true e x₂) :
    (((T.SL L).lower T.β.lower).play good (Qrom M)).pw g p A ≤
      (rt p + Numbers.qaim ⟨K, b, b'⟩ x₁ x₂ (u + 1) e a n.few σ U) ^ 2 +
      Numbers.qseen ⟨K, b, b'⟩ n U + Numbers.qvictim ⟨K, b, b'⟩ n U := by
  obtain ⟨qH, qK, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ := n
  obtain rfl : qK = u + 1 := hu
  obtain ⟨_, _, z₁, z₂, z₃⟩ := hz
  have w' := w
  simp only [Count.work] at w'
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have n4 := Nat.mul_le_mul_right mF hF
  have a' := pwBoundL (T := T) x₀
  have hB := pwPrf_bound hC a' g p
  have hB' : SrvBound _ (qH + (2 ^ 9 * mL + 2 ^ 38 * mS + 2 ^ 5 * mF)) _ _ _ _ _ _ _ :=
    { hB with hash := Comp.Cost.mono hB.hash (by dsimp only; omega) }
  have c := core_aimL κ (b' := b') (e := e) (a := a) (n := U)
    (l := Count.few ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩)
    (s := σ) ho h hy hX hB'
    (pwPrf_liteL ho a' g p) he hA ha (by simp only [Count.few]; omega)
    (fun hn => extracts_byL κ hy ho hκ h (hX _) hB' (pwPrf_weighed ho.cores.ok ofClient_le (lite_up z₁ _) a'.start g p)
      (pwPrf_weighed ho.cores.ok ofQuery_le (lite_up z₂ _) a'.start g p) z₃ (by dsimp only; omega) (by simp only [Count.proved, Count.few]; omega)
      (by clear hn; simp only [Count.proved, Count.few]; omega) (by clear hn; dsimp only; omega) hn)
    (by dsimp only; omega) (by dsimp only; omega) h₁ h₂ (z := 0) fun W => le_add_right (rt_mono
      (fourL_le κ hX _ (OuterL.slimmed (k := ⟨K, b, b'⟩) ho hB').slim W))
  rw [add_zero] at c
  have x := amp_via (prfSim_steady (κ.phys _)) hB.key (near_fitL (k := ⟨K, b, b'⟩)
    (g := Count.light ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ 13 + 2 ^ 39 * mS) (U := U) ho hB'
    (by simp only [Count.light]; omega) (by dsimp only; omega)) c
  rw [zero_add] at x
  exact (pwAdv_up (T.SL L) (askStr_lower T.β) g p A).trans_le ((pw_amp _ (T.qpointwise M) g p _ x).trans
    (add_le_add le_rfl (victim_leL (k := ⟨K, b, b'⟩) ho hk x₀ (by omega) _)))

end

variable {u : ℕ} {E : (C.suite N).cl.Thin}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F} {hT : TS.Tags T}
  {d : (C.suite N).ServerKey} {K₁ : Type} [LinearOrder K₁] (κ : (M.on (TS.inD T u E M)).D ↪ K₁) {n : ℕ}

open Classical in
theorem thin_aimL (hs : Single T.β E) (h₁ : TS.Singles T) {dl cm}
    (hX : (E.qext _ _ _ : QExtractor C N u).Sound (C.suite N).RelCl dl cm) (hρ : ∀ x, (ρ x).Det)
    (hPt : ∀ p, Pt.grp p = (p.1, p.2.1)) {A : (Qrom M).Adv Srv (Srv.Ans Shown) α}
    (hu : Calls A Srv.wKey u) {q} (hq : Aims A q) (hn : 6 * q < n) (W : α → Prop)
    (hl : ∀ O, TS.gameOf T E T.β.read Pt hT d (mkK L T) (restSL L T (upA T.β.lower askStr A)) W O =
      TS.gameOf T E ρ Pt hT d (mkK L T) (restSL L T (upA T.β.lower askStr A)) W O) :
    (Ex (phaseK L T u) fun o => if Distinct u o.1 ∧ failed u o.1 = [] then
      Ex (PMF.uniformOfFintype _) fun Z => val4Z T (E.qext _ _ _) (parK L T d Pt)
        (restL L T (upA T.β.lower askStr A)) o.1
        (fun r => if (E.qext _ _ _ : QExtractor C N u).ok r.2 ∧ W r.1 then 1 else 0) Z o.2 else 0) ≤
    Pr (((T.SL L).lower T.β.lower).ideal
      (thinOuterL L T u (TS.thinSimOf T E ρ Pt hT d κ n (mkK L T))).simulator A) W := by
  rw [ideal_thinL (TS.thinSim_steady κ) hu, ← restFromL_nil]
  refine TS.thin_ge_of κ hs h₁ hX hρ hPt (fun _ => Retell.calls_tell _ (slimRest_slim ..) _)
    (fun m => ?_) hn W hl
  refine (ops_tell (M' := T.qmodel M) _ (Qrom M).cost (TS.ops_slimRest (M' := T.qmodel M) (Qrom M).cost
    hq.ops _) m).mono_weight ?_
  rintro (((_ | _) | _) | _) <;> exact le_rfl

end QPrfL
end Sylvanite.Final
