import Sylvanite.Proof.Math.Quantum.KeyStep
import Sylvanite.Proof.Math.Quantum.PrfLight
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
/-!
The chance `okVal` of an event in game R4 on the runs with distinct key ids in which the extractor succeeds, its
bound by the ideal game, and the bound `total_at` for families.
-/
open ENNReal
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Model Scheme Bridge Seeding Points Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {d : (C.suite N).ServerKey} {X : QExtractor C N (u + 1)} {M : Reg (TQ C N)} {α : Type}
  {Xk : (C.suite N).pk.Sim} {Y : PMF Xk.Z} {rs : P.MatA → PMF (C.suite N).H.RA}
  {K cc cv qH qL qE qV : ℕ} [Nonempty (Fin (C.suite N).P.m)]
  (h : PrfHyp T Xk Y rs K cc cv) (hX : X.Sound (C.suite N).RelCl (Nizk.dl192 cc cv) (Nizk.cm384 cv))
include h

theorem total_at {M : Reg (Q₂ C N)} {F : Family C N (u + 1) M} {q n : ℕ} {x g : ℝ≥0∞}
    (hb : ∀ n ks ks', Like n ks ks' → F ks n = F ks' n)
    (hq : ∀ ks i, (F ks i).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) q)
    (a1 : afterT T u q + 256 ≤ n) (hv : (F.after T d).restrict.Steps K n x g) :
    rt (Ex (phase T (u + 1)) F.total) ≤ rt (u + 1 : ℕ) * (rt (K * (x + (g + 1) / 2 ^ num(level))) +
      (1 / 2 ^ 103 + n / 2 ^ num(digestBits / 2 - 12) + n ^ 2 / 2 ^ num(fpBits / 2 - 12))) := by
  obtain ⟨r, c, -, -, -, hn, -⟩ := h.key
  have ht : P.keyTries = 256 := hn.tries
  refine (total_le hb hq Xk Y rs (PMF.pure (C.suite N).noLogs) hv).trans
    (mul_le_mul' le_rfl (le_trans ?_ (small_closed _ (by omega))))
  exact add_le_add (rt_mono (add_le_add le_rfl (by rw [h.ε, ht]; simp))) (qKeyErr_le ht a1)

include hX

omit h hX [Nonempty (Fin (C.suite N).P.m)] in
variable (T d X) in
open Classical in
/-- The chance that in game R4 the key ids differ, the extractor succeeds and `E` holds. -/
noncomputable def okVal (Pt : Points (R1 (C.suite N) (u + 1)) (Grp (C.suite N) (u + 1)) P.F)
    (A₁ : Rest M α) (E : α → Prop) : ℝ≥0∞ :=
  Ex (phase T (u + 1)) fun o => if Distinct (u + 1) o.1 then Ex (PMF.uniformOfFintype _) fun Z =>
    val4Z T X (Par.real T d Pt) A₁ o.1 (fun r => if X.ok r.2 ∧ E r.1 then 1 else 0) Z o.2 else 0

variable {Pt : Points (R1 (C.suite N) (u + 1)) (Grp (C.suite N) (u + 1)) P.F}
  (hg : Pt.grp = fun p => (p.1, p.2.1)) (hp : Pt.pt = fun _ => (C.suite N).H.toX) (hd : Decrypts d)
  {A₁ : Rest M α} (hA : ∀ m, Calls (A₁ m) Srv.wFat 0)

omit h in
include hg hA in
theorem okVal_le (hY : X.Physical) (E) : okVal T d X Pt A₁ E ≤
    Pr ((typ T).ideal (prfSim T X (Par.real T d Pt) M hY).simulator (newKeys (u + 1) >>= A₁)) E := by
  refine le_trans ?_ (ideal_ge_V hY hX (fun p => congrFun hg p) hA E)
  erw [keysV_real]
  refine ex_mono _ fun o _ => ?_
  split_ifs
  · rw [← val4_eq]
    refine ex_mono _ fun r _ => ?_
    beta_reduce
    split_ifs with a b c
    exacts [le_rfl, (c b.2).elim, zero_le, le_rfl, le_rfl]
  · exact zero_le

end Sylvanite.Final.QPrf
