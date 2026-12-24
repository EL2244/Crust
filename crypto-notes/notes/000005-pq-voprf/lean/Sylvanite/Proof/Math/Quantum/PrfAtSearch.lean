import Sylvanite.Proof.Math.Quantum.SharpSteps
/-! Forging with all oracles and password guessing, from reductions of the form `Thin.playWith`. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf Sylvanite.Cost
open Quantum hiding hon
open Sylvanite.Comp hiding pure
set_option maxRecDepth 8000
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {M : Reg Bytes}
  {α : Type}

namespace Setting
theorem Opened.focusedFrom {u n} {D : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (h : Opened u n D) (L) :
    Focused u n (T.restFrom L D) := by
  obtain ⟨k, rfl, hk⟩ := h
  have e : T.hatFrom L (opening srv u n k) = opening srv u n fun m s => T.hatFrom L (k m s) := by
    refine (congrArg (Prod.fst <$> ·) (sim_opening (M := T.qmodel M)
      (M' := qrom (TR C N) (T.regI M)) (h := viaStep (Final.apart T.β)) (fun _ => rfl) u n k)).trans ?_
    simp only [opening, map_bind]
    rfl
  intro m hm
  refine ⟨_, (congrArg (T.sch.slimRest _ _ _ · m) e).trans (slim_opening _ _ _ hm _), fun s => ?_⟩
  exact (Calls.wrap (calls_slimCall _ Srv.wCorrupt (a := 0) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
    (by simp) m) (hatFrom_calls (hk _ _)) _).map _

theorem hard_restFrom {u} {D : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} (hu : Calls D Srv.wKey u) {E p}
    (h : T.sch.Hard D E p) (L) : (tsch T).Hard (newKeys u >>= T.restFrom L D) E p := by
  intro _ _ _ _ _ M' Y
  have := h M' (Simulator.pre (M := T.qmodel M) (viaProg (Final.apart T.β)) L
    (T.sch.fronting T.lst T.sim (echo T.W T.Good) u Y))
  rwa [ideal_hatFrom, ideal_fronting _ _ _ _ _ (hatFrom_calls hu)] at this

theorem lite_hatFrom {G RG} {B : (T.qmodel M).Adv G RG α} {n} (h : Lite wLite B n) (L) :
    Lite wLite (T.hatFrom L B) n := by
  refine (Cost.sim ?_ h _).map _
  rintro ((o | q | q) | g) L
  · refine Cost.liftL (((Final.apart T.β).step_cost (.inl o) L).mono_weight ?_ |>.mono ?_)
    · rintro ((_ | _) | _); exacts [le_rfl, le_rfl, wLite_le _]
    · cases o <;> exact le_rfl
  · refine Cost.liftL (((Final.apart T.β).step_cost (M := M) (.inr q) L).mono_weight ?_)
    rintro ((_ | _) | _); exacts [le_rfl, le_rfl, wLite_le _]
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).map _

theorem restFrom_lite {b} (ho : T.Outer b) {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α}
    {qH qL u qU qE qF qV qS qN : ℕ} (hB : SrvBound B qH u qU qE qF qV qS qN) (hL : Lite wLite B qL) (L m) :
    Lite wLite (T.restFrom L B m) (qL + 2 ^ 10 * qE + 3 * qV + 3 * 2 ^ 10 * qS + 2 ^ 5 * qN) := by
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have c : ∀ {w n}, Calls B w n → Calls (T.hatFrom L B) w n := fun h => hatFrom_calls h
  have n3 := Nat.mul_le_mul_right qS hF
  have n4 := Nat.mul_le_mul_right qN hF
  refine Comp.Cost.mono (slimRest_lite wLite_le hC ⟨ho.last.reply, ho.last.again, ho.last.verdict⟩
    T.lite_start ⟨hatFrom_hashes hB.hash, c hB.key, c hB.upkeep, c hB.eval, c hB.value,
      c hB.check, c hB.session, c hB.finish⟩ (lite_hatFrom hL L) m) ?_
  simp only [add_mul]; omega

namespace PrfKit
variable (κ : T.PrfKit) (ρ E Y c pub)

/-- `run` is the search on the adversaries `D i`. -/
abbrev Seeks (u : ℕ) (D : ℕ → (T.qmodel M).Adv Srv (Srv.Ans ℕ) Bool) (run : Run C N) : Prop :=
  (T.thin ρ E Y c pub).Realizes (fun L => seeker T (κ.X (u + 1)) (standIn κ.π)
    (fun i => T.restFrom L (D i)) (· = true)) run

variable {ρ E Y c pub} [Nonempty (Fin (C.suite N).P.m)] {K b b' cc cv : ℕ} (ho : T.Outer b)
  (ht : T.QTightCores b) (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv)
  (hX : ∀ u, (κ.X u).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  (hU : (T.thin ρ E Y c pub).KeyHyp K)
include ho ht h hX hU

theorem sum_le_thin {D : ℕ → (T.qmodel M).Adv Srv (Srv.Ans ℕ) Bool}
    {qH qL u qU qE qF qV qS qN l g U : ℕ} {p x : ℝ≥0∞}
    (hB : ∀ i, SrvBound (D i) qH (u + 1) qU qE qF qV qS qN) (hL : ∀ i, Lite wLite (D i) qL)
    (hO : ∀ i, Opened (u + 1) i (D i)) (hH : ∀ i, T.sch.Hard (D i) (· = true) p)
    (hx : ∀ i, Extracts T (standIn κ.π) (κ.X (u + 1)) (rest (D i)) x)
    (wl : qL + 1537 * qE + 3 * qF + 6 * qV + (3 * 2 ^ 10 + 93) * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ l)
    (wg : qH + 2 ^ 42 * (u + 1 + qU) + 2 ^ 10 * (qE + qS) + 2 ^ 4 * (qF + qV) + 2 ^ 9 ≤ g)
    (w : qH + 2 ^ 42 * (u + 1 + qU) + 2 ^ 10 * qE + 2 ^ 4 * (qF + qV) + (2 ^ 40 + 2 ^ 11) * qS
      + 2 ^ 8 * qN + 2 ^ 10 ≤ U) {run} (hr : κ.Seeks ρ E Y c pub u D run) :
    ∑ i ∈ Finset.range (u + 1), T.sch.fresh.real (D i) true ≤
    (u + 1 : ℕ) * (rt (K * (hardSum P ((T.thin ρ E Y c pub).playWith run) + (guessed p l + 1 / 2 ^ num(level)))) +
      rekeying (u + 1) l + rt (guessed p l) + x) ^ 2 +
      (u + 1 : ℕ) * (Numbers.qmade ⟨K, b, b'⟩ qS g U + derived (u + 1) U + derived (u + 1) U) := by
  have := Nat.mul_le_mul_right qS ho.cores.main.2
  obtain ⟨r, c', -, -, -, hk, -⟩ := h.key
  have h256 : P.keyTries = 256 := hk.tries
  have sl : 2 * P.nMain + P.nChk ≤ 511 := hk.slots
  have li : ∀ L (i : Fin (u + 1)), Light (T.restFrom L (D i)) _ qE (qF + qV + P.nMain * qS) := fun L i =>
    have s := ho.slimBoundFrom (hB i.1) L
    ⟨fun m => (s m).slim, restFrom_lite ho (hB i.1) (hL i.1) L, fun m => (s m).eval, fun m => (s m).value⟩
  obtain ⟨a, ea⟩ : ∃ a, a = qL + 2 ^ 10 * qE + 3 * qV + 3 * 2 ^ 10 * qS + 2 ^ 5 * qN := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v, v = qF + qV + P.nMain * qS := ⟨_, rfl⟩
  rw [← ea, ← ev] at li
  have hl : a + 2 ^ 9 * (qE + 1) + qE + 3 * v ≤ l := by omega
  have a1 : afterT T u (winT (a + qE) qE v) ≤ l + 2 ^ 43 * (u + 1) := by
    have := Nat.mul_le_mul_left u h.cpk
    rw [afterT, h256, winT]
    generalize 2 ^ 43 = y at this ⊢
    nlinarith
  have c1 : winN P qE v ^ 2 ≤ (l + 2 ^ 43 * (u + 1)) ^ 3 := by
    have : winN P qE v ≤ l := by
      have := Nat.mul_le_mul_right qE (by omega : P.nMain + P.nChk ≤ 511)
      rw [winN]; omega
    exact (Nat.pow_le_pow_left (this.trans (Nat.le_add_right ..)) 2).trans
      (Nat.pow_le_pow_right (Nat.add_pos_left (by omega) _) (by norm_num))
  have gs := search_closed (S := C.suite N) (p := p) (q := a + qE) (qE := qE) (qV := v) (T := l)
    (wideMax_tiny hk.p.1) hk.l (by change P.nMain ≤ _; omega) (by omega)
  have fo := fun L (i : Fin (u + 1)) => (hO i).focusedFrom L
  have ha : ∀ L (i : Fin (u + 1)), (tsch T).Hard (newKeys (u + 1) >>= T.restFrom L (D i)) (· = true) p :=
    fun L i => hard_restFrom (hB i).key (hH i) L
  have s := sum_steps (Pt := κ.points _) (hX _) (li []) (κ.phys _) rfl rfl (fo []) (ha []) h
    (standIn_decrypts T _) hl (fun i => hx i.1) (Thin.steps hU hr
      (fun L => seeker_bounded_light (hX _) (li L)) (fun L => seeker_ideal_light (Pt := κ.points _) (hX _)
        (li L) (κ.phys _) rfl rfl (fo L) (ha L) h.spread h.fold) a1 c1 (gs.trans (le_add_right (by
          rw [mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]))))
  rw [Finset.sum_range]
  refine (Finset.sum_le_sum fun (i : Fin (u + 1)) _ =>
    fresh_sharp (K := K) (b' := b') ho ht hB wg w i.1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact add_le_add s le_rfl

theorem omuAll_thin (hκ : κ.Calm cc cv) (good) {A : (Qrom M).Adv Srv (Srv.Ans ℕ) Forgery} {n u U} (a : AtServers A n)
    (hu : n.key = u + 1) (w : n.work + 2 ^ 11 * n.session ≤ U) {run}
    (hr : κ.Seeks ρ E Y c pub u (fun i => T.sch.omu (focusS (u + 1) i (upA T.β.lower askStr A))) run) :
    ((T.sch.lower T.β.lower).play good (Qrom M)).servers ((T.sch.lower T.β.lower).omu A) ≤
      Numbers.qfind ⟨K, b, b'⟩ (hardSum P ((T.thin ρ E Y c pub).playWith run)) ((n.check + 1) / 2 ^ num(digestBits))
        n.key n.few n.heard U + n.key * (Numbers.qseen ⟨K, b, b'⟩ n U + derived n.key U) +
      derived n.key U := by
  by_cases hn : U ≤ 2 ^ num(digestBits)
  swap
  · refine (PMF.coe_le_one _ _).trans (le_add_right (le_add_right ?_))
    exact one_le_mul (by simp [hu]) (one_le_pow₀ (le_add_left (extracting_big _ hn)))
  obtain ⟨qH, qK, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ := n
  obtain rfl : qK = u + 1 := hu
  simp only [Count.work] at w
  have a' := a.qbound (C := C) (N := N) T.β.lower
  have hB := fun i => omu_focusS_bound (S := T.sch) (u := u + 1) (n := i) a'
  have m : qE * T.sch.nOut ≤ qE * 31 := Nat.mul_le_mul_left qE ho.cores.main.2
  refine (omuAdv_up T.sch (askStr_lower T.β) A).trans_le ((omu_focus (T.qpointwise M) (ho.kdf M)
    a'.hash a'.key).trans ?_)
  set n : Count := ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ with en
  have x : ∀ i, Extracts T (standIn κ.π) (κ.X (u + 1)) (rest _) (extracting n.heard U) := fun i E =>
    (κ.extracts_heard (n := n) (U := U) ho hκ h (hX _) (hB i) (hB i).hash.hushed
      (by simp only [en, Count.loud]; omega) (by simp only [en, Count.proved, Count.few]; omega)
      (by simp only [en, Count.proved, Count.few]; omega)
      (by clear hn; simp only [en, Count.proved, Count.few]; omega)
      (by clear hn; dsimp only [n]; omega) hn E).trans (add_le_add le_rfl (half_le_extracting ..))
  clear hn
  have s := κ.sum_le_thin (b' := b') (U := U) (l := n.few) (g := n.light 13 + 2 ^ 39 * n.start)
    (p := (qV + 1) * (1 / 2 ^ num(digestBits))) ho ht h hX hU hB (fun i => (hB i).hash.lite wLite_le)
    (fun i => ⟨_, omu_focusS, fun m s => ?_⟩) (fun i _ _ _ _ _ M' Y => (pr_true_eq _).trans_le
      (T.sch.ideal_omu_le Y ?_ (focusS_bound a').check)) x
    (by simp only [en, Count.few]; omega) (by simp only [en, Count.light]; omega)
    (by dsimp only [n]; omega) hr
  · rw [mul_one_div] at s
    refine (add_le_add (kdf_derived (U := U) (by clear s x; dsimp only [n]; omega)) s).trans (le_of_eq ?_)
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

theorem guessOne_thin (hκ : κ.Calm cc cv) (hk : T.SimKey b) (good) {A : (Qrom M).Adv Pw (Pw.Ans ℕ) Bytes} {g p n u U}
    (a : Within A Pw.srvCalls Pw.cliCalls n) (hu : n.key = u + 1)
    (ho' : u = 0 ∨ ∃ i, Calls A (Pw.wOther i) 0) (hl : Calls A (Pw.wLoose g p) 0)
    (w : n.work + 2 ^ 11 * n.session ≤ U) {run}
    (hr : κ.Seeks ρ E Y c pub u (fun i => pwPlain T.sim g (focus (u + 1) i (upA T.β.lower askStr A))) run) :
    ((T.sch.lower T.β.lower).play good (Qrom M)).pw g p A ≤
      Numbers.qfind ⟨K, b, b'⟩ (hardSum P ((T.thin ρ E Y c pub).playWith run)) p n.key n.few n.heard U +
      (rt (guessed p n.few) + extracting n.heard U) ^ 2 +
      (n.key + 1) * (Numbers.qseen ⟨K, b, b'⟩ n U + derived n.key U) + derived n.key U +
      Numbers.qvictim ⟨K, b, b'⟩ n U := by
  by_cases hn : U ≤ 2 ^ num(digestBits)
  swap
  · refine (PMF.coe_le_one _ _).trans (le_add_right (le_add_right (le_add_right (le_add_left ?_))))
    exact one_le_pow₀ (le_add_left (extracting_big _ hn))
  have c := pwSim₁_sharp (k := ⟨K, b, b'⟩) ho ht hk a (le_of_add_le_left w) g p
  obtain ⟨qH, qK, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ := n
  obtain rfl : qK = u + 1 := hu
  simp only [Count.work] at w
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have n4 := Nat.mul_le_mul_right mF hF
  have a' := Setting.Outer.pwBound (T := T) a
  have hB := fun i => pwPrf_bound hC (focus_bound (u := u + 1) (n := i) a') g p
  have hL := fun i => pwPrf_lite ho (focus_bound (u := u + 1) (n := i) a') g p
  rw [funext fun i => pwPlain_eq (M := T.qmodel M) T.sim (calls_focus (u := u + 1) (n := i) rfl
    (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (.upA hl))] at hr
  have e : T.sch.pwAdv g p (upA T.β.lower askStr A : (T.qmodel M).Adv ..) =
      T.sch.pwAdv₁ g p (upA T.β.lower askStr A) := by
    rcases ho' with rfl | ⟨i, hi⟩
    exacts [pwAdv_eq_one g p a'.key, pwAdv_eq_only (.upA hi) g p]
  have hO : ∀ i, Opened (u + 1) i (pwPrf T.sim g p (focus (u + 1) i
      (upA T.β.lower askStr A : (T.qmodel M).Adv ..))) := fun i => ⟨_, pwPrf_focus .., fun m s => by
    refine (Calls.wrap (calls_blank T.sim (v := Pw.srvW Srv.wCorrupt) (fun _ => le_rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) fun _ _ _ => le_rfl) ((Calls.wrap (w := fun _ => 0)
      (cost_focusStep ?_ (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) _ _) (Calls.zero _) _).map _)
      _).map _
    rintro ((_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _) - a <;>
      first | exact le_rfl | exact absurd rfl (a _)⟩
  have hH : ∀ i, T.sch.Hard (pwPrf T.sim g p (focus (u + 1) i
      (upA T.β.lower askStr A : (T.qmodel M).Adv ..))) (· = true) p :=
    fun i _ _ _ _ _ M' Y => (pr_true_eq _).trans_le (ideal_pwPrf_le Y ..)
  set n : Count := ⟨qH, u + 1, qU, qE, qF, qV, qS, qN, mL, mS, mF⟩ with en
  have x : ∀ i, Extracts T (standIn κ.π) (κ.X (u + 1)) (rest _) (extracting n.heard U) := fun i E =>
    (κ.extracts_heard (n := n) (U := U) ho hκ h (hX _) (hB i) (pwPrf_hushed (focus_bound a') g p)
      (by simp only [en, Count.loud]; omega) (by simp only [en, Count.proved, Count.few]; omega)
      (by simp only [en, Count.proved, Count.few]; omega)
      (by clear hn; simp only [en, Count.proved, Count.few]; omega)
      (by clear hn; dsimp only [n]; omega) hn E).trans (add_le_add le_rfl (half_le_extracting ..))
  clear hn
  have wl : qH + 2 ^ 9 * mL + mS + 2 ^ 5 * mF + 1537 * qE + 3 * qF + 6 * qV +
      (3 * 2 ^ 10 + 93) * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ n.few := by simp only [en, Count.few]; omega
  have s := κ.sum_le_thin (b' := b') (U := U) (g := n.light 13 + 2 ^ 39 * n.start) ho ht h hX hU
    hB hL hO hH x wl (by simp only [en, Count.light]; omega) (by dsimp only [n]; omega) hr
  have l := κ.last_le_sharp (b' := b') (U := U) (g := n.light 13 + 2 ^ 39 * n.start) ho ht h hX
    hB hL hO hH x wl (by simp only [en, Count.light]; omega) (by dsimp only [n]; omega)
  refine (pwAdv_up T.sch (askStr_lower T.β) g p A).trans_le (e.trans_le ((pw_focus T.sim
    (T.qpointwise M) (ho.kdf M) g p (pwPrf_bound hC a' g p).hash a'.key).trans ?_))
  rw [Finset.sum_range_succ]
  refine (add_le_add (add_le_add c (kdf_derived (U := U) (by clear s l x; dsimp only [n]; omega)))
    (add_le_add s l)).trans (le_of_eq ?_)
  simp only [Numbers.qfind, Numbers.qseen, en]
  push_cast; ring

end PrfKit
end Setting
end Sylvanite.Final
