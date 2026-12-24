import Sylvanite.Proof.Math.Quantum.SharpBase
import Sylvanite.Proof.Math.Quantum.CalmKit
import Sylvanite.Proof.Math.Quantum.SharpVictim
/-! The search claims with separate counts. -/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Quantum Suite Suite.QPrf Function Model Scheme Bridge
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}

namespace QPrf

/-- `Slimmed` with the light count. -/
structure Light {M : Reg (TQ C N)} {α : Type} (A : Rest M α) (qL qE qV : ℕ) : Prop where
  slim : ∀ m, Calls (A m) Srv.wFat 0
  lite : ∀ m, Lite wLite (A m) qL
  eval : ∀ m, Calls (A m) Srv.wEval qE
  value : ∀ m, Calls (A m) Srv.wValue qV

section
variable {u : ℕ} {X : QExtractor C N u} {M : Reg (TQ C N)} {α : Type} {d : (C.suite N).ServerKey}
  {dl cm : ℕ → ℕ → ℝ≥0∞} (hX : X.Sound (C.suite N).RelCl dl cm) {A : Rest M α} {n qL qE qV : ℕ}
  {ε₁ εT p x : ℝ≥0∞} {E : α → Prop}
include hX

theorem Light.bounded (h : Light A qL qE qV) (ks sec) :
    Bounded (advB T X d A ks sec) (qL + qE) qE qV :=
  ⟨advB_lite hX (h.lite _) (h.eval _), (advB_eval T hX (h.eval _)).mono_weight (by
    rintro ((_ | _) | _ | (_ | _ | _)) <;> rfl), (advB_value T hX (h.value _)).mono_weight (by
    rintro ((_ | _) | _ | (_ | _ | _)) <;> rfl)⟩

variable {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F}
  (hP : X.Physical) (hg : Pt.grp = fun p => (p.1, p.2.1))
  (hp : Pt.pt = fun _ => (C.suite N).H.toX) (hS : (C.suite N).H.Spread ε₁ εT)
include hP hg hp hS

theorem idle_light (hA : Light A qL qE qV) (hF : Focused u n A)
    (h : (tsch T).Hard (newKeys u >>= A) E p) {ks L} (hD : Distinct u ks) (hl : ks.length = u)
    (hn : ∀ j : Fin u, j.1 ≠ n ∨ key? ks j = none) (hL : Bare L) :
    Pr (witLaw (keysOf (sks u d ks)) (symsOf (sks u d ks)) (advB T X d A ks (secs u ks)) L)
      (fun r => X.ok r.1.2 ∧ E r.1.1) ≤ searchBound (C.suite N) ε₁ εT p (qL + qE) qE qV :=
  wit_idle_le hg hp (sks_inj hD d) hS (hA.bounded hX _ _) (hL.clear _) (fun r => X.ok r.2 ∧ E r.1)
    (fewZeros _ hS) (fun j => hF.early hX hl _ (hn j)) (four_le hP hX hA.slim h d hg hl _)

theorem search_idle_light (hd : Decrypts d) (hA : Light A qL qE qV) (hx : Extracts T d X A x)
    (hF : Focused u u A) (h : (tsch T).Hard (newKeys u >>= A) E p) :
    rt (Pr ((tsch T).fresh.real (newKeys u >>= A)) E) ≤
      rt (searchBound (C.suite N) ε₁ εT p (qL + qE) qE qV) + x := by
  refine (hx E).trans (add_le_add (rt_mono (ex_le_of_le _ fun o ho => ?_)) le_rfl)
  obtain ⟨h1, h2, h3⟩ := phase_support T o ho
  split_ifs with hD
  · exact (real_le_wit _ (undec_zero hd h3 _) _ _).trans
      (idle_light hX hP hg hp hS hA hF h hD h1 (fun j => .inl j.2.ne) h2)
  · exact zero_le
end

variable {u : ℕ} {X : QExtractor C N (u + 1)} {M : Reg (TQ C N)} {α : Type}
  {d : (C.suite N).ServerKey} {dl cm : ℕ → ℕ → ℝ≥0∞} {qL qE qV : ℕ} {ε₁ εT p x : ℝ≥0∞}
  {E : α → Prop} {Pt : Points (R1 (C.suite N) (u + 1)) (Grp (C.suite N) (u + 1)) (C.suite N).P.F}
  [Nonempty (Fin (C.suite N).P.m)]

variable {Xk : (C.suite N).pk.Sim} {Y : PMF Xk.Z} {rs : P.MatA → PMF (C.suite N).H.RA} {K cc cv l : ℕ}
  (h : PrfHyp T Xk Y rs K cc cv) (hX : X.Sound (C.suite N).RelCl dl cm)
  (hP : X.Physical) (hg : Pt.grp = fun p => (p.1, p.2.1)) (hp : Pt.pt = fun _ => (C.suite N).H.toX)
  (hd : Decrypts d) (hl : qL + 2 ^ 9 * (qE + 1) + qE + 3 * qV ≤ l)
include h hX hP hg hp hd hl

theorem idle_sharp {A : Rest M α} (hA : Light A qL qE qV) (hx : Extracts T d X A x)
    (hF : Focused (u + 1) (u + 1) A) (hh : (tsch T).Hard (newKeys (u + 1) >>= A) E p) :
    Pr ((tsch T).fresh.real (newKeys (u + 1) >>= A)) E ≤ (rt (guessed p l) + x) ^ 2 := by
  obtain ⟨r, c, -, -, -, hk, -⟩ := h.key
  have := hk.slots
  exact le_sq_of_rt_le ((search_idle_light hX hP hg hp h.spread hd hA hx hF hh).trans (add_le_add
    (rt_mono (search_closed (wideMax_tiny hk.p.1) hk.l (by omega) (by omega))) le_rfl))

end QPrf

theorem kdf_derived {q u U : ℕ} (h : q + u ≤ U) :
    ((8 * u * (q + u) : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2) ≤ derived u U := by
  rw [derived]; gcongr; exact_mod_cast Nat.mul_le_mul_left _ h

theorem half_le_extracting (s n : ℕ) : QPrf.extractingHalf s n ≤ extracting s n := by
  rw [QPrf.extractingHalf, extracting]; gcongr <;> norm_num

theorem extracting_big (s) {U : ℕ} (hn : ¬ U ≤ 2 ^ num(digestBits)) : 1 ≤ extracting s U := by
  have h : 2 ^ num(digestBits / 2 - 7) ≤ U := (Nat.pow_le_pow_right two_pos (by norm_num)).trans (not_le.1 hn).le
  have r : (1 : ℝ≥0∞) ≤ rt U := by
    rw [← rt_of_sq 1]
    exact rt_mono (by rw [one_pow]; exact_mod_cast (Nat.one_le_two_pow.trans h))
  refine le_add_left ?_
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
  calc (2 : ℝ≥0∞) ^ num(digestBits / 2 - 7) = (2 ^ num(digestBits / 2 - 7) : ℕ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ U := Nat.cast_le.2 h
    _ ≤ _ := le_mul_of_one_le_right' r

namespace Setting.PrfKit
open QPrf
variable (κ : T.PrfKit) {M : Reg Bytes} [Nonempty (Fin (C.suite N).P.m)] {K b b' cc cv : ℕ}
  (ho : T.Outer b) (ht : T.QTightCores b) (h : PrfHyp T κ.Xk κ.Y κ.rs K cc cv)
  (hX : ∀ u, (κ.X u).Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  (eta : (C.suite N).η = Consts.cbdElt (C.suite N).P)

section
variable {D : ℕ → (T.qmodel M).Adv Srv (Srv.Ans ℕ) Bool} {qH qL u qU qE qF qV qS qN l g U : ℕ}
  {p x : ℝ≥0∞} (hB : ∀ i, SrvBound (D i) qH (u + 1) qU qE qF qV qS qN)
  (hL : ∀ i, Lite wLite (D i) qL) (hO : ∀ i, Opened (u + 1) i (D i))
  (hH : ∀ i, T.sch.Hard (D i) (· = true) p)
  (hx : ∀ i, Extracts T (standIn κ.π) (κ.X (u + 1)) (rest (D i)) x)
  (wl : qL + 1537 * qE + 3 * qF + 6 * qV + (3 * 2 ^ 10 + 93) * qS + 2 ^ 5 * qN + 2 ^ 9 ≤ l)
  (wg : qH + 2 ^ 42 * (u + 1 + qU) + 2 ^ 10 * (qE + qS) + 2 ^ 4 * (qF + qV) + 2 ^ 9 ≤ g)
  (w : qH + 2 ^ 42 * (u + 1 + qU) + 2 ^ 10 * qE + 2 ^ 4 * (qF + qV) + (2 ^ 40 + 2 ^ 11) * qS
      + 2 ^ 8 * qN + 2 ^ 10 ≤ U)
include ho hB

include hL in
theorem light (i) : Light (rest (D i)) (qL + 2 ^ 10 * qE + 3 * qV + 3 * 2 ^ 10 * qS + 2 ^ 5 * qN) qE
    (qF + qV + P.nMain * qS) :=
  have s := slimmed ho hB i
  ⟨s.slim, rest_lite ho (hB i) (hL i), s.eval, s.value⟩

include ht wg w in
theorem fresh_sharp (i) : T.sch.fresh.real (D i) true ≤
    Pr ((tsch T).fresh.real (newKeys (u + 1) >>= rest (D i))) (· = true) +
      (Numbers.qmade ⟨K, b, b'⟩ qS g U + derived (u + 1) U + derived (u + 1) U) := by
  have a := ((ho.kdf M) (D i) _ _ (hB i).hash (hB i).key (· = true)).2
  have c := (near_fit (k := ⟨K, b, b'⟩) ho ht (hB i) wg w (· = true)).1
  rw [real_slim_hat] at c
  refine (pr_true_eq _).ge.trans (a.trans ((add_le_add c (kdf_derived (U := U) (by omega))).trans ?_))
  exact le_of_eq (add_assoc ..)

include ht h hX hL hO hH hx wl wg w

theorem last_le_sharp : T.sch.fresh.real (D (u + 1)) true ≤ (rt (guessed p l) + x) ^ 2 +
    (Numbers.qmade ⟨K, b, b'⟩ qS g U + derived (u + 1) U + derived (u + 1) U) := by
  have := Nat.mul_le_mul_right qS ho.cores.main.2
  exact (fresh_sharp ho ht hB wg w _).trans (add_le_add (idle_sharp (d := standIn κ.π)
    (Pt := κ.points _) h (hX _) (κ.phys _) rfl rfl (standIn_decrypts T _) (by omega)
    (light ho hB hL _) (hx _) (hO _).focused (hard_rest (hB _).key (hH _))) le_rfl)

end

end Setting.PrfKit
end Sylvanite.Final
