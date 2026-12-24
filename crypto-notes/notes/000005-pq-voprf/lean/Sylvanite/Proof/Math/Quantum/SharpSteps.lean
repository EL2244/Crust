import Sylvanite.Proof.Math.Quantum.SharpSearch
import Sylvanite.Proof.Math.Quantum.PrfAt
/-! The search bound with separate counts, for any bound on the step from KeyGen. -/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Model Scheme Bridge
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {d : (C.suite N).ServerKey} {X : QExtractor C N (u + 1)} {M : Reg (TQ C N)} {α : Type}
  {Xk : (C.suite N).pk.Sim} {Y : PMF Xk.Z} {rs : P.MatA → PMF (C.suite N).H.RA}
  {K cc cv qL qE qV l : ℕ} [Nonempty (Fin (C.suite N).P.m)] {p x a : ℝ≥0∞} {E : α → Prop}
  (hX : X.Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  {A : Fin (u + 1) → Rest M α} (hA : ∀ n, Light (A n) qL qE qV)
include hX hA

theorem seeker_bounded_light :
    (seeker T X d A E).Bounded (afterT T u (winT (qL + qE) qE qV)) (winN P qE qV) := after_bounded
  (winFam_hash fun n _ => (hA n).bounded hX _ _) (winFam_sym fun n _ => (hA n).bounded hX _ _)

variable {Pt : Points (R1 (C.suite N) (u + 1)) (Grp (C.suite N) (u + 1)) P.F} (hP : X.Physical)
  (hg : Pt.grp = fun p => (p.1, p.2.1)) (hp : Pt.pt = fun _ => (C.suite N).H.toX)
  (hF : ∀ n, Focused (u + 1) n.1 (A n)) (hh : ∀ n, (tsch T).Hard (newKeys (u + 1) >>= A n) E p)
include hP hg hp hF hh

theorem seeker_ideal_light {ε₁ εT} (hS : (C.suite N).H.Spread ε₁ εT)
    (hl : ∀ e, 0 < e → e < 2 ^ P.f → Nat.Coprime e P.l) :
    (seeker T X d A E).IdealLe (searchBound (C.suite N) ε₁ εT p (qL + qE) qE qV) := by
  classical
  refine after_ideal_bare fun ks n L hL => ?_
  rcases winFam_cases (d := d) (fun n ks => advB T X d (A n) ks (update (secs (u + 1) ks) n []))
    (fun r => X.ok r.2 ∧ E r.1) ks n with ⟨a, e⟩ | ⟨-, e⟩ <;> rw [e]
  · refine (ex_congr _ fun F _ => witExp_pr _ _ _ _ _ _ _).trans_le ?_
    rw [(hF n).spare a.2 (sec' := secs (u + 1) ks) fun j hj => update_of_ne (fun e => hj (congrArg _ e)) ..]
    exact wit_unif_le hg hp (sks_inj a.1 d) hS ((hA n).bounded hX _ _) (hL.clear _)
      (fun r => X.ok r.2 ∧ E r.1) hl (fewZeros _ hS)
      (fun j hj => (hF n).early hX a.2 _ (.inl fun e => hj (Fin.ext e)))
      fun F => four_le hP hX (hA n).slim (hh n) d hg a.2 _
  · exact ex_le_of_le _ fun F _ => (pr_false _ _).trans_le zero_le

theorem sum_steps (h : PrfHyp T Xk Y rs K cc cv) (hd : Decrypts d)
    (hl : qL + 2 ^ 9 * (qE + 1) + qE + 3 * qV ≤ l) (hx : ∀ i, Extracts T d X (A i) x)
    (st : (seeker T X d A E).Steps K (l + 2 ^ 43 * (u + 1)) a (guessed p l * 2 ^ num(level))) :
    ∑ i, Pr ((tsch T).fresh.real (newKeys (u + 1) >>= A i)) E ≤
      (u + 1 : ℕ) * (rt (K * (a + (guessed p l + 1 / 2 ^ num(level)))) +
        rekeying (u + 1) l + rt (guessed p l) + x) ^ 2 := by
  classical
  obtain ⟨r, c, -, -, -, hk, -⟩ := h.key
  have ht : P.keyTries = 256 := hk.tries
  have sl : 2 * P.nMain + P.nChk ≤ 511 := hk.slots
  have a1 : afterT T u (winT (qL + qE) qE qV) + 256 ≤ l + 2 ^ 43 * (u + 1) := by
    have := Nat.mul_le_mul_left u h.cpk
    rw [afterT, ht, winT]
    generalize 2 ^ 43 = y at *
    nlinarith
  have g := search_closed (S := C.suite N) (p := p) (q := qL + qE) (qE := qE) (qV := qV) (T := l)
    (wideMax_tiny hk.p.1) hk.l (by change P.nMain ≤ _; omega) (by omega)
  let B : Advs C N (u + 1) _ _ := fun n ks => advB T X d (A n) ks (update (secs (u + 1) ks) n [])
  have eB : ∀ n ks, ks.length = u + 1 → B n ks = advB T X d (A n) ks (secs (u + 1) ks) :=
    fun n ks hl => (hF n).spare hl fun j hj => update_of_ne (fun e => hj (congrArg _ e)) ..
  have w := total_at (F := winFam d B fun r => X.ok r.2 ∧ E r.1) h (fun n ks ks' hk => by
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
  have t := real_le_total (T := T) (B := B) (E := fun r => X.ok r.2 ∧ E r.1) (b := guessed p l) hd
    fun ks i L hD hk' h0 hL => by
      rw [eB i ks hk']
      refine (idle_light hX hP hg hp h.spread (hA i) (hF i) (hh i) hD hk' (fun j => ?_) hL).trans g
      by_cases e : j.1 = i.1
      exacts [.inr (e ▸ h0), .inl e]
  have s : rt (∑ i, Pr ((tsch T).fresh.real (newKeys (u + 1) >>= A i)) E) ≤
      rt (∑ i, Ex (phase T (u + 1)) fun o => if Distinct (u + 1) o.1 then
        Pr (realLaw (sks _ d o.1) (B i o.1) o.2) (fun r => X.ok r.2 ∧ E r.1) else 0) +
      rt (∑ _ : Fin (u + 1), x ^ 2) := by
    simp only [← tsum_fintype (L := .unconditional _)]
    refine rt_tsum_le fun i => (hx i E).trans ?_
    rw [rt_of_sq]
    refine add_le_add (le_of_eq (congrArg rt (ex_congr _ fun o ho => ?_))) le_rfl
    rw [eB i _ (phase_support T o ho).1]
  rw [← rt_sq (u + 1 : ℕ), ← mul_pow]
  refine le_sq_of_rt_le (s.trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, rt_mul, rt_of_sq]
  refine (add_le_add ((rt_mono t).trans ((rt_add_le ..).trans (add_le_add w (rt_mul ..).le)))
    le_rfl).trans (le_of_eq ?_)
  simp only [rekeying, mul_add, add_assoc]

end Sylvanite.Final.QPrf
