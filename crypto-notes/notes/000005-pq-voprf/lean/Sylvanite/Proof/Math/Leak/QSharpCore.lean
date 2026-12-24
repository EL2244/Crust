import Sylvanite.Proof.Math.Leak.QPrfSearch
import Sylvanite.Proof.Math.Quantum.SharpPrf
import Sylvanite.Proof.Math.Quantum.SharpSearch
/-! The bounds with separate counts for slim adversaries when KeyGen leaks, after Proof/Math/Quantum/Sharp*. -/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Sylvanite.Comp hiding pure
open Quantum hiding hon
open Suite Suite.QPrf QPrfL Function Model Scheme Leak Seeding Points
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {kept : Kept C N}

section
variable {u : ℕ} {d : (C.suite N).ServerKey} {M : Reg (TQ C N)} {α : Type}

open Classical in
variable (L T d) in
/-- Passing to the extractor costs at most `x` in amplitude. -/
def ExtractsK (X : QExtractor C N u) (A : Rest M α) (x : ℝ≥0∞) : Prop := ∀ E : α → Prop,
  rt (Pr ((typK L T).fresh.real (newKeys u >>= A)) E) ≤
    rt (Ex (phaseK L T u) fun o => if Distinct u o.1 then
      Pr (realLaw (sks u d o.1) (advB T X d A o.1 (secs u o.1)) o.2) (fun r => X.ok r.2 ∧ E r.1)
      else 0) + x

end

section
variable {u : ℕ} {d : (C.suite N).ServerKey} {X : QExtractor C N (u + 1)} {M : Reg (TQ C N)}
  {α : Type} {Xk : (C.suite N).pk.Sim} {Y : PMF Xk.Z} {rs : P.MatA → PMF (C.suite N).H.RA}
  {K cc cv qL qE qV l : ℕ} [Nonempty (Fin (C.suite N).P.m)]
  (h : PrfHyp T Xk Y rs K cc cv) (hy : KeyHyp L T kept)
  (hX : X.Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
  {A₁ : Rest M α} (hL : ∀ m, Lite wLite (A₁ m) qL) (hE : ∀ m, Calls (A₁ m) Srv.wEval qE)
  (hV : ∀ m, Calls (A₁ m) Srv.wValue qV) (hl : qL + 2 ^ 9 * (qE + 1) + 2 * qV ≤ l)

variable (L T d X) in
open Classical in
/-- As `okVal`. -/
noncomputable def okValK (Pt : Points (R1 (C.suite N) (u + 1)) (Grp (C.suite N) (u + 1)) P.F)
    (A₁ : Rest M α) (E : α → Prop) : ℝ≥0∞ :=
  Ex (phaseK L T (u + 1)) fun o => if Distinct (u + 1) o.1 then Ex (PMF.uniformOfFintype _) fun Z =>
    val4Z T X (parK L T d Pt) A₁ o.1 (fun r => if X.ok r.2 ∧ E r.1 then 1 else 0) Z o.2 else 0

end

section
variable {u : ℕ} {X : QExtractor C N u} {M : Reg (TQ C N)} {α : Type} {d : (C.suite N).ServerKey}
  {dl cm : ℕ → ℕ → ℝ≥0∞} (hX : X.Sound (C.suite N).RelCl dl cm) {A : Rest M α} {qL qE qV : ℕ}
  {ε₁ εT p x : ℝ≥0∞} {E : α → Prop}
  {Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F}
  (hP : X.Physical) (hg : Pt.grp = fun p => (p.1, p.2.1))
  (hp : Pt.pt = fun _ => (C.suite N).H.toX) (hS : (C.suite N).H.Spread ε₁ εT)
include hX hP hg hp hS

theorem search_idle_lightK (hm : Makes L T) (hd : Decrypts d) (hA : Light A qL qE qV) (hx : ExtractsK L T d X A x)
    (hF : Focused u u A) (h : (tsch T).Hard (newKeys u >>= A) E p) :
    rt (Pr ((typK L T).fresh.real (newKeys u >>= A)) E) ≤
      rt (searchBound (C.suite N) ε₁ εT p (qL + qE) qE qV) + x := by
  refine (hx E).trans (add_le_add (rt_mono (ex_le_of_le _ fun o ho => ?_)) le_rfl)
  obtain ⟨h1, h2, h3⟩ := phaseK_support hm o ho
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
  (h : PrfHyp T Xk Y rs K cc cv) (hy : KeyHyp L T kept) (hX : X.Sound (C.suite N).RelCl dl cm)
  (hP : X.Physical) (hg : Pt.grp = fun p => (p.1, p.2.1)) (hp : Pt.pt = fun _ => (C.suite N).H.toX)
  (hd : Decrypts d) (hl : qL + 2 ^ 9 * (qE + 1) + qE + 3 * qV ≤ l)
include h hy hX hP hg hp hd hl

theorem idle_sharpK {A : Rest M α} (hA : Light A qL qE qV) (hx : ExtractsK L T d X A x)
    (hF : Focused (u + 1) (u + 1) A) (hh : (typK L T).Hard (newKeys (u + 1) >>= A) E p) :
    Pr ((typK L T).fresh.real (newKeys (u + 1) >>= A)) E ≤ (rt (guessed p l) + x) ^ 2 := by
  obtain ⟨r, c, -, -, -, hk, -⟩ := h.key
  have := hk.slots
  exact le_sq_of_rt_le ((search_idle_lightK hX hP hg hp h.spread hy.makes hd hA hx hF (hard_plain hh)).trans (add_le_add
    (rt_mono (search_closed (wideMax_tiny hk.p.1) hk.l (by omega) (by omega))) le_rfl))

end Sylvanite.Final.QPrf
