import Sylvanite.Proof.Math.Leak.QRedBase
import Sylvanite.Proof.Math.Leak.QHeeds
/-! The search bounds with leakage, for any program that realizes the search. -/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrfL
open Sylvanite.Comp hiding pure
open Quantum hiding hon
open Model Scheme Bridge Suite Suite.QPrf QPrf Leak Setting Function Sylvanite.Cost
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {kept : Kept C N}

section
variable {u : ℕ} {d : (C.suite N).ServerKey} {X : QExtractor C N (u + 1)} {M : Reg (TQ C N)} {α : Type}
  {Xk : (C.suite N).pk.Sim} {Y : PMF Xk.Z} {rs : P.MatA → PMF (C.suite N).H.RA}
  {K cc cv qL qE qV l : ℕ} [Nonempty (Fin (C.suite N).P.m)] {p x a : ℝ≥0∞} {E : α → Prop}

variable (L T kept X d) in
/-- As `seeker`. -/
noncomputable abbrev seekerK (A : Fin (u + 1) → Rest M α) (E : α → Prop) :=
  afterK L T kept d (winFam d (fun n ks => advB T X d (A n) ks (update (secs (u + 1) ks) n []))
    fun r => X.ok r.2 ∧ E r.1)

variable (hX : X.Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  {A : Fin (u + 1) → Rest M α} (hA : ∀ n, Light (A n) qL qE qV)
  {Pt : Points (R1 (C.suite N) (u + 1)) (Grp (C.suite N) (u + 1)) P.F} (hP : X.Physical)
  (hg : Pt.grp = fun p => (p.1, p.2.1)) (hp : Pt.pt = fun _ => (C.suite N).H.toX)
  (hF : ∀ n, Focused (u + 1) n.1 (A n)) (hh : ∀ n, (tsch T).Hard (newKeys (u + 1) >>= A n) E p)
  (hy : KeyHyp L T kept)
include hX hA hP hg hp hF hh hy

theorem seekerK_ideal {ε₁ εT} (hS : (C.suite N).H.Spread ε₁ εT)
    (hl : ∀ e, 0 < e → e < 2 ^ P.f → Nat.Coprime e P.l) :
    (seekerK L T kept d X A E).IdealLe (searchBound (C.suite N) ε₁ εT p (qL + qE) qE qV) := by
  classical
  refine after_ideal_bare (single_bare (d := d) (QPrf.mkK_bare hy.makes) hy.bare fun ks n L hL => ?_)
  rcases winFam_cases (d := d) (fun n ks => advB T X d (A n) ks (update (secs (u + 1) ks) n []))
    (fun r => X.ok r.2 ∧ E r.1) ks n with ⟨a, e⟩ | ⟨-, e⟩ <;> rw [e]
  · refine (ex_congr _ fun F _ => witExp_pr _ _ _ _ _ _ _).trans_le ?_
    rw [(hF n).spare a.2 (sec' := secs (u + 1) ks) fun j hj => update_of_ne (fun e => hj (congrArg _ e)) ..]
    exact wit_unif_le hg hp (sks_inj a.1 d) hS ((hA n).bounded hX _ _) (hL.clear _)
      (fun r => X.ok r.2 ∧ E r.1) hl (fewZeros _ hS)
      (fun j hj => (hF n).early hX a.2 _ (.inl fun e => hj (Fin.ext e)))
      fun F => four_le hP hX (hA n).slim (hh n) d hg a.2 _
  · exact ex_le_of_le _ fun F _ => (pr_false _ _).trans_le _root_.zero_le

theorem sum_stepsK (h : PrfHyp T Xk Y rs K cc cv) (hd : Decrypts d)
    (hl : qL + 2 ^ 9 * (qE + 1) + qE + 3 * qV ≤ l) (hx : ∀ i, ExtractsK L T d X (A i) x)
    (st : (seekerK L T kept d X A E).Steps K (l + 2 ^ 43 * (u + 1)) a (guessed p l * 2 ^ num(level))) :
    ∑ i, Pr ((typK L T).fresh.real (newKeys (u + 1) >>= A i)) E ≤
      (u + 1 : ℕ) * (rt (K * (a + (guessed p l + 1 / 2 ^ num(level)))) +
        rekeying (u + 1) l + rt (guessed p l) + x) ^ 2 := by
  classical
  obtain ⟨r, c, -, -, -, hk, -⟩ := h.key
  have sl : 2 * P.nMain + P.nChk ≤ 511 := hk.slots
  obtain ⟨z, z1, hz⟩ := hy.step
  have a1 : (u + 1) * z + winT (qL + qE) qE qV + 256 ≤ l + 2 ^ 43 * (u + 1) := by
    have := Nat.mul_le_mul_left (u + 1) z1
    rw [mul_comm (u + 1) (2 ^ 43)] at this
    rw [winT]
    generalize 2 ^ 43 * (u + 1) = y at *
    omega
  have g := search_closed (S := C.suite N) (p := p) (q := qL + qE) (qE := qE) (qV := qV) (T := l)
    (wideMax_tiny hk.p.1) hk.l (by change P.nMain ≤ _; omega) (by omega)
  let B : Advs C N (u + 1) _ _ := fun n ks => advB T X d (A n) ks (update (secs (u + 1) ks) n [])
  have eB : ∀ n ks, ks.length = u + 1 → B n ks = advB T X d (A n) ks (secs (u + 1) ks) :=
    fun n ks hl => (hF n).spare hl fun j hj => update_of_ne (fun e => hj (congrArg _ e)) ..
  have w := total_atK (F := winFam d B fun r => X.ok r.2 ∧ E r.1) h hz (fun n ks ks' hk => by
      have e₀ : update (secs (u + 1) ks) n [] = update (secs (u + 1) ks') n [] := funext fun j => by
        by_cases e : j = n
        · subst e; simp
        · simp only [update_of_ne e, hk.secs_off e]
      have e₁ : B n ks = B n ks' := by simp only [B, e₀, hk.advB T d]
      have len : ks.length = ks'.length := by simpa [shown] using congrArg List.length hk.shown
      rcases winFam_cases (d := d) B _ ks n with ⟨a, e⟩ | ⟨a, e⟩ <;>
        rcases winFam_cases (d := d) B _ ks' n with ⟨a', e'⟩ | ⟨a', e'⟩ <;> rw [e, e']
      · rw [e₁, hk.keys d]
        exact witExp_congr _ _ _ (fun j hj => by funext x; simp only [symsOf, hk.sks_off d hj]) _ _
      · exact absurd (hk.distinct ▸ len ▸ a) a'
      · exact absurd (hk.distinct ▸ len ▸ a') a)
    (winFam_hash fun n _ => (hA n).bounded hX _ _) a1 st
  rw [ENNReal.add_div, ENNReal.mul_div_cancel_right (by simp) (by simp)] at w
  have t := real_le_totalK (B := B) (E := fun r => X.ok r.2 ∧ E r.1) (b := guessed p l) hy.makes hd
    fun ks i L hD hk' h0 hL => by
      rw [eB i ks hk']
      refine (idle_light hX hP hg hp h.spread (hA i) (hF i) (hh i) hD hk' (fun j => ?_) hL).trans g
      by_cases e : j.1 = i.1
      exacts [.inr (e ▸ h0), .inl e]
  have s : rt (∑ i, Pr ((typK L T).fresh.real (newKeys (u + 1) >>= A i)) E) ≤
      rt (∑ i, Ex (phaseK L T (u + 1)) fun o => if QPrf.Distinct (u + 1) o.1 then
        Pr (realLaw (sks _ d o.1) (B i o.1) o.2) (fun r => X.ok r.2 ∧ E r.1) else 0) +
      rt (∑ _ : Fin (u + 1), x ^ 2) := by
    simp only [← tsum_fintype (L := .unconditional _)]
    refine rt_tsum_le fun i => (hx i E).trans ?_
    rw [rt_of_sq]
    refine add_le_add (le_of_eq (congrArg rt (ex_congr _ fun o ho => ?_))) le_rfl
    rw [eB i _ (QPrf.phaseK_support hy.makes o ho).1]
  rw [← rt_sq (u + 1 : ℕ), ← mul_pow]
  refine le_sq_of_rt_le (s.trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rt_mul, rt_of_sq]
  refine (add_le_add ((rt_mono t).trans ((rt_add_le ..).trans (add_le_add w (rt_mul ..).le)))
    le_rfl).trans (le_of_eq ?_)
  simp only [rekeying, mul_add, add_assoc]
end

variable (κ : T.PrfKit) {M : Reg Bytes} (ρ E Y c pub)

variable (L kept) in
/-- `run` is the search on the adversaries `D i`. -/
abbrev SeeksL (u : ℕ) (D : ℕ → (T.qmodel M).Adv Srv (Srv.Ans Shown) Bool) (run : Run C N) :
    Prop :=
  (T.thin ρ E Y c pub).Realizes (fun Λ => seekerK L T kept (standIn κ.π) (κ.X (u + 1))
    (fun i => restFromL L T Λ (D i)) (· = true)) run

variable {ρ E Y c pub} [Nonempty (Fin (C.suite N).P.m)] {K b b' cc cv : ℕ} (ho : OuterL L T b)
  (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv) (hy : KeyHyp L T kept)
  (hX : ∀ u, (κ.X u).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  (hU : (T.thin ρ E Y c pub).KeyHyp K)
include ho h hy hX hU

theorem sum_le_thinL {D : ℕ → (T.qmodel M).Adv Srv (Srv.Ans Shown) Bool}
    {qH qL u qU qE qF qV qS qN l g U : ℕ} {p x : ℝ≥0∞}
    (hB : ∀ i, SrvBound (D i) qH (u + 1) qU qE qF qV qS qN) (hL : ∀ i, Lite wLite (D i) qL)
    (hO : ∀ i, OpenedL (u + 1) i (D i)) (hH : ∀ i, (T.SL L).Hard (D i) (· = true) p)
    (hx : ∀ i, ExtractsK L T (standIn κ.π) (κ.X (u + 1)) (restL L T (D i)) x)
    (wl : qL + 1537 * qE + 4 * qF + 8 * qV + (3 * 2 ^ 10 + 93) * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ l)
    (wg : qH + 2 ^ 42 * (u + 1 + qU) + 2 ^ 10 * (qE + qS) + 2 ^ 4 * (qF + qV) + 2 ^ 9 ≤ g)
    (w : qH + 2 ^ 42 * (u + 1 + qU) + 2 ^ 11 * qE + 2 ^ 4 * (qF + qV) + (2 ^ 40 + 2 ^ 11) * qS
      + 2 ^ 8 * qN + 2 ^ 10 ≤ U) {run} (hr : SeeksL L kept κ ρ E Y c pub u D run) :
    ∑ i ∈ Finset.range (u + 1), (T.SL L).fresh.real (D i) true ≤
    (u + 1 : ℕ) * (rt (K * (hardSum P ((T.thin ρ E Y c pub).playWith run) + (guessed p l + 1 / 2 ^ num(level)))) +
      rekeying (u + 1) l + rt (guessed p l) + x) ^ 2 +
      (u + 1 : ℕ) * (Numbers.qmade ⟨K, b, b'⟩ qS g U + derived (u + 1) U + derived (u + 1) U) := by
  have := Nat.mul_le_mul_right qS ho.cores.main.2
  obtain ⟨r, c', -, -, -, hk, -⟩ := h.key
  have sl : 2 * P.nMain + P.nChk ≤ 511 := hk.slots
  obtain ⟨z, z1, hz⟩ := hy.step
  have li := fun Λ (i : Fin (u + 1)) => lightFromL ho (hB i.1) (hL i.1) Λ
  obtain ⟨a, ea⟩ : ∃ a, a = qL + 2 ^ 10 * qE + qF + 5 * qV + 3 * 2 ^ 10 * qS + 2 ^ 5 * qN := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v, v = qF + qV + P.nMain * qS := ⟨_, rfl⟩
  rw [← ea, ← ev] at li
  have hl : a + 2 ^ 9 * (qE + 1) + qE + 3 * v ≤ l := by omega
  have a1 : (u + 1) * z + winT (a + qE) qE v ≤ l + 2 ^ 43 * (u + 1) := by
    have := Nat.mul_le_mul_left (u + 1) z1
    rw [mul_comm (u + 1) (2 ^ 43)] at this
    rw [winT]
    generalize 2 ^ 43 * (u + 1) = y at *
    omega
  have c1 : winN P qE v ^ 2 ≤ (l + 2 ^ 43 * (u + 1)) ^ 3 := by
    have : winN P qE v ≤ l := by
      have := Nat.mul_le_mul_right qE (by omega : P.nMain + P.nChk ≤ 511)
      rw [winN]; omega
    exact (Nat.pow_le_pow_left (this.trans (Nat.le_add_right ..)) 2).trans
      (Nat.pow_le_pow_right (Nat.add_pos_left (by omega) _) (by norm_num))
  have gs := search_closed (S := C.suite N) (p := p) (q := a + qE) (qE := qE) (qV := v) (T := l)
    (wideMax_tiny hk.p.1) hk.l (by change P.nMain ≤ _; omega) (by omega)
  have fo := fun Λ (i : Fin (u + 1)) => (hO i).focusedFrom (L := L) Λ
  have ha : ∀ Λ (i : Fin (u + 1)), (tsch T).Hard (newKeys (u + 1) >>= restFromL L T Λ (D i)) (· = true) p :=
    fun Λ i => hard_plain (hard_restFromL (hB i).key (hH i) Λ)
  have s := sum_stepsK (Pt := κ.points _) (hX _) (li []) (κ.phys _) rfl rfl (fo []) (ha []) hy h
    (standIn_decrypts T _) hl (fun i => restFromL_nil L T (D i) ▸ hx i.1) (Thin.steps hU hr
      (fun Λ => afterK_bounded hz (winFam_hash fun n _ => (li Λ n).bounded (hX _) _ _)
        (winFam_sym fun n _ => (li Λ n).bounded (hX _) _ _))
      (fun Λ => seekerK_ideal (Pt := κ.points _) (hX _)
        (li Λ) (κ.phys _) rfl rfl (fo Λ) (ha Λ) hy h.spread h.fold) a1 c1 (gs.trans (le_add_right (by
          rw [mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]))))
  simp only [restFromL_nil] at s
  rw [Finset.sum_range]
  refine (Finset.sum_le_sum fun (i : Fin (u + 1)) _ =>
    fresh_sharpL (K := K) (b' := b') ho hB wg w i.1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact add_le_add s le_rfl

variable (hκ : CalmL κ cc cv)
include hκ

theorem omuAll_thinL (good) {A : (Qrom M).Adv Srv (Srv.Ans Shown) Forgery} {n σ u U} (a : AtServers A n)
    (hz : Heeds A n σ) (hu : n.key = u + 1) (w : n.work + 2 ^ 11 * n.session ≤ U) {run}
    (hr : SeeksL L kept κ ρ E Y c pub u
      (fun i => (T.SL L).omu (focusS (u + 1) i (upA T.β.lower askStr A))) run) :
    (((T.SL L).lower T.β.lower).play good (Qrom M)).servers (((T.SL L).lower T.β.lower).omu A) ≤
      Numbers.qfind ⟨K, b, b'⟩ (hardSum P ((T.thin ρ E Y c pub).playWith run)) ((n.check + 1) / 2 ^ num(digestBits))
        n.key n.few σ U + n.key * (Numbers.qseen ⟨K, b, b'⟩ n U + derived n.key U) +
      derived n.key U := by
  by_cases hn : U ≤ 2 ^ num(digestBits)
  swap
  · refine (PMF.coe_le_one _ _).trans (le_add_right (le_add_right ?_))
    exact one_le_mul (by simp [hu]) (one_le_pow₀ (le_add_left (extracting_big _ hn)))
  obtain ⟨qH, qK, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ := n
  obtain rfl : qK = u + 1 := hu
  obtain ⟨_, _, z₁, z₂, z₃⟩ := hz
  simp only [Count.work] at w
  have a' := qboundL (T := T) a
  have hB := fun i => omu_focusS_bound (S := (T.SL L)) (u := u + 1) (n := i) a'
  have m : qE * (T.SL L).nOut ≤ qE * 31 := Nat.mul_le_mul_left qE ho.cores.main.2
  refine (omuAdv_up (T.SL L) (askStr_lower T.β) A).trans_le ((omu_focus (T.qpointwise M) (ho.kdf M)
    a'.hash a'.key).trans ?_)
  set n : Count := ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ with en
  have x : ∀ i, ExtractsK L T (standIn κ.π) (κ.X (u + 1)) (restL L T _) (extracting σ U) := fun i E =>
    (extracts_byL (n := n) (U := U) κ hy ho hκ h (hX _) (hB i) (hushedL_lite (lite_omu _ (lite_focusS (lite_up z₁ _))))
      (hushedL_lite (lite_omu _ (lite_focusS (lite_up z₂ _)))) z₃ (by simp only [en]; omega)
      (by simp only [en, Count.proved, Count.few]; omega)
      (by clear hn hr; simp only [en, Count.proved, Count.few]; omega)
      (by clear hn hr; dsimp only [n]; omega) hn E).trans (add_le_add le_rfl (half_le_extracting ..))
  clear hn
  have s := sum_le_thinL κ (b' := b') (U := U) (l := n.few) (g := n.light 13 + 2 ^ 39 * n.start)
    (p := (qV + 1) * (1 / 2 ^ num(digestBits))) ho h hy hX hU hB (fun i => (hB i).hash.lite wLite_le)
    (fun i => ⟨_, omu_focusS, fun m s => ?_⟩) (fun i _ _ _ _ _ M' Y => (pr_true_eq _).trans_le
      ((T.SL L).ideal_omu_le Y ?_ (focusS_bound a').check)) x
    (by simp only [en, Count.few]; omega) (by simp only [en, Count.light]; omega)
    (by dsimp only [n]; omega) hr
  · rw [mul_one_div] at s
    refine (add_le_add (kdf_derived (U := U) (by clear s x hr; dsimp only [n]; omega)) s).trans (le_of_eq ?_)
    simp only [Numbers.qfind, Numbers.qseen, en]
    ring
  · refine Calls.bind (m := 0) (Calls.wrap (fun q s => (Calls.call _ q).map _)
      ((Calls.wrap (w := fun _ => 0) (cost_focusSrv ?_ (fun _ _ _ _ => le_rfl) _ _) (Calls.zero _)
      _).map _) _) fun o => ?_
    · rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) - a <;>
        first | exact Cost.ask _ | exact absurd rfl (a _)
    · unfold omuEnd; split_ifs
      · exact (cost_every (n := 0) (by
          simp only [List.mem_map]; rintro _ ⟨io, -, rfl⟩; exact (Cost.ask _).map _)).mono (by simp)
      · exact .pure ..
  · exact uniformDigest_le

theorem guessOne_thinL (hk : T.SimKeyL L b) (good) {A : (Qrom M).Adv Pw (Pw.Ans Shown) Bytes} {g p n σ u U}
    (a : Within A Pw.srvCalls Pw.cliCalls n) (hz : Heeds A n σ) (hu : n.key = u + 1)
    (ho' : u = 0 ∨ ∃ i, Calls A (Pw.wOther i) 0) (hl : Calls A (Pw.wLoose g p) 0)
    (w : n.work + 2 ^ 11 * n.session ≤ U) {run}
    (hr : SeeksL L kept κ ρ E Y c pub u
      (fun i => pwPlain (T.XL L) g (focus (u + 1) i (upA T.β.lower askStr A))) run) :
    (((T.SL L).lower T.β.lower).play good (Qrom M)).pw g p A ≤
      Numbers.qfind ⟨K, b, b'⟩ (hardSum P ((T.thin ρ E Y c pub).playWith run)) p n.key n.few σ U +
      (rt (guessed p n.few) + extracting σ U) ^ 2 +
      (n.key + 1) * (Numbers.qseen ⟨K, b, b'⟩ n U + derived n.key U) + derived n.key U +
      Numbers.qvictim ⟨K, b, b'⟩ n U := by
  by_cases hn : U ≤ 2 ^ num(digestBits)
  swap
  · refine (PMF.coe_le_one _ _).trans (le_add_right (le_add_right (le_add_right (le_add_left ?_))))
    exact one_le_pow₀ (le_add_left (extracting_big _ hn))
  have c₀ : (T.SL L).simAdv (T.XL L) false ⊤ ((T.SL L).pwEnv₁ g p
      (upA T.β.lower askStr A : (T.qmodel M).Adv ..)) ≤ Numbers.qvictim ⟨K, b, b'⟩ n U :=
    victim_leL (k := ⟨K, b, b'⟩) ho hk a (le_of_add_le_left w) _
  obtain ⟨qH, qK, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ := n
  obtain rfl : qK = u + 1 := hu
  obtain ⟨_, _, z₁, z₂, z₃⟩ := hz
  simp only [Count.work] at w
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have n4 := Nat.mul_le_mul_right mF hF
  have a' := pwBoundL (T := T) a
  have hB := fun i => pwPrf_bound hC (focus_bound (u := u + 1) (n := i) a') g p
  have hL := fun i => pwPrf_liteL ho (focus_bound (u := u + 1) (n := i) a') g p
  rw [show (fun i => pwPlain (T.XL L) g (focus (u + 1) i (upA T.β.lower askStr A : (T.qmodel M).Adv ..))) =
      fun i => pwPrf (T.XL L) g p (focus (u + 1) i (upA T.β.lower askStr A)) from
    funext fun _ => pwPlain_eq (M := T.qmodel M) _ (calls_focus rfl
      (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (.upA hl))] at hr
  have e : (T.SL L).pwAdv g p (upA T.β.lower askStr A : (T.qmodel M).Adv ..) =
      (T.SL L).pwAdv₁ g p (upA T.β.lower askStr A) := by
    rcases ho' with rfl | ⟨i, hi⟩
    exacts [pwAdv_eq_one g p a'.key, pwAdv_eq_only (.upA hi) g p]
  have hO : ∀ i, OpenedL (u + 1) i (pwPrf (T.XL L) g p (focus (u + 1) i
      (upA T.β.lower askStr A : (T.qmodel M).Adv ..))) := fun i => ⟨_, pwPrf_focus .., fun m s => by
    refine (Calls.wrap (calls_blank (T.XL L) (v := Pw.srvW Srv.wCorrupt) (fun _ => le_rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) fun _ _ _ => le_rfl) ((Calls.wrap (w := fun _ => 0)
      (cost_focusStep ?_ (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) _ _) (Calls.zero _) _).map _)
      _).map _
    rintro ((_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _) - a <;>
      first | exact le_rfl | exact absurd rfl (a _)⟩
  have hH : ∀ i, (T.SL L).Hard (pwPrf (T.XL L) g p (focus (u + 1) i
      (upA T.β.lower askStr A : (T.qmodel M).Adv ..))) (· = true) p :=
    fun i _ _ _ _ _ M' Y => (pr_true_eq _).trans_le (ideal_pwPrf_le Y ..)
  set n : Count := ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ with en
  have x : ∀ i, ExtractsK L T (standIn κ.π) (κ.X (u + 1)) (restL L T _) (extracting σ U) := fun i E =>
    (extracts_byL (n := n) (U := U) κ hy ho hκ h (hX _) (hB i) 
      (pwPrf_weighed ho.cores.ok ofClient_le (lite_focus (lite_up z₁ _)) (focus_bound a').start g p)
      (pwPrf_weighed ho.cores.ok ofQuery_le (lite_focus (lite_up z₂ _)) (focus_bound a').start g p) z₃
      (by simp only [en]; omega)
      (by simp only [en, Count.proved, Count.few]; omega)
      (by clear hn hr; simp only [en, Count.proved, Count.few]; omega)
      (by clear hn hr; dsimp only [n]; omega) hn E).trans (add_le_add le_rfl (half_le_extracting ..))
  clear hn
  have wl : qH + 2 ^ 9 * mL + mS + 2 ^ 5 * mF + 1537 * qE + 4 * qF + 8 * qV +
      (3 * 2 ^ 10 + 93) * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ n.few := by simp only [en, Count.few]; omega
  have s := sum_le_thinL κ (b' := b') (U := U) (g := n.light 13 + 2 ^ 39 * n.start) ho h hy hX hU
    hB hL hO hH x wl (by simp only [en, Count.light]; omega) (by dsimp only [n]; omega) hr
  have l := last_le_sharpL κ (b' := b') (U := U) (g := n.light 13 + 2 ^ 39 * n.start) ho h hy hX
    hB hL hO hH x wl (by simp only [en, Count.light]; omega) (by dsimp only [n]; omega)
  refine (pwAdv_up (T.SL L) (askStr_lower T.β) g p A).trans_le (e.trans_le ((pw_focus (T.XL L)
    (T.qpointwise M) (ho.kdf M) g p (pwPrf_bound hC a' g p).hash a'.key).trans ?_))
  rw [Finset.sum_range_succ]
  refine (add_le_add (add_le_add c₀ (kdf_derived (U := U) (by clear s l x hr; dsimp only [n]; omega)))
    (add_le_add s l)).trans (le_of_eq ?_)
  simp only [Numbers.qfind, Numbers.qseen, en]
  push_cast; ring

end Sylvanite.Final.QPrfL
