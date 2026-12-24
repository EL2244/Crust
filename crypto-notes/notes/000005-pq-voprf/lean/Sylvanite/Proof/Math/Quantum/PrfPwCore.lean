import Sylvanite.Proof.Math.Quantum.PrfVeil
import Sylvanite.Proof.Math.Quantum.PrfGate
import Sylvanite.Proof.Math.Quantum.PrfPatch
import Sylvanite.Proof.Math.Quantum.PrfGuessAlgo
import Sylvanite.Proof.Math.Quantum.PrfGuessPot
import Sylvanite.Proof.Math.Quantum.PrfTest
/-! The witness game with uniform symbols, from a bound on game R4. -/
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Quantum.Points Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} [DecidableEq QR] [∀ q, Fintype (RR q)]
  [∀ q, Nonempty (RR q)] {M : Reg (Q S QR)} {α : Type} {X : Points (R1 S u) (Grp S u) S.P.F}
  {ε₁ εT p : ℝ≥0∞} {g : α → ℝ≥0∞} {L : Log (Q S QR) (R S RR)}

/-- R2 when R4 is at most `p` on every function. -/
theorem gate_le {K : Keys S u} {G : Syms S u} (hX : X.grp = fun p => (p.1, p.2.1))
    (hP : X.pt = fun _ => S.H.toX) (hK : K.kid.Injective) (hS : S.H.Spread ε₁ εT)
    {B : Adv S u RR M α} {T n : ℕ} (hT : B.Cost wHash T) (hn : B.Cost wEval n)
    (hg : ∀ a, g a ≤ 1) (hL : Clear K L)
    (h4 : ∀ H, Ex (PMF.uniformOfFintype _) (fun Z => X.idealVal (gateProg K G Z H B) g) ≤ p) :
    rt (Ex (PMF.uniformOfFintype _) fun Z => val K G Z true B g L) ≤
      rt p + openErr (3 * T) (S.P.nMain * n) ε₁ := by
  have hn1 : ∀ p, L.get (in1 K p) = none := fun p => by
    by_contra e
    obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 e
    exact hL _ (List.of_mem_dlookup e) p.1 rfl
  have h : ∀ Z, Mean (fun H => X.realVal (gateProg K G Z (L.overlay H) B) g)
      (val K G Z true B g L) := fun Z =>
    ((patch1 K hK).mean_iff.2 (mean_val K G Z true B hg L)).congr fun H => by
      rw [gate_realVal K G Z _ X hX hP B hg]
      simp only [← (patch1 K hK).overlay hn1]
      rfl
  have le1 : ∀ Z H, X.realVal (gateProg K G Z H B) g ≤ 1 := fun Z H => by
    rw [gate_realVal K G Z _ X hX hP B hg]
    exact ex_le_of_le _ fun _ _ => ex_le_of_le _ fun _ _ => hg _
  have m : Mean (fun H => Ex (PMF.uniformOfFintype _) fun Z =>
      X.realVal (gateProg K G Z (L.overlay H) B) g)
      (Ex (PMF.uniformOfFintype _) fun Z => val K G Z true B g L) := by
    simp only [Mean, Hidden.ex_comm (window _ _)]
    exact tendsto_ex _ (fun D Z => ex_le_of_le _ fun H _ => le1 Z _) h
  have c : Mean (fun _ : ∀ q, R S RR q => p) p := by simp [Mean, ex_const]
  refine m.rt_le c fun H => le_trans (rt_Ex_le_add _ fun Z _ => (X.open_close
    (fun c a => by rw [hP]; exact hS.x a) (gateProg_wT K G Z (L.overlay H) hT)
    (gateProg_wN K G Z _ hn) hg).1) ?_
  gcongr
  exact rt_mono (h4 _)

/-- The error of hiding and opening, in amplitude, when the symbols are uniform. -/
noncomputable def searchErr (S : Suite) (ε₁ εT : ℝ≥0∞) (T qE qV : ℕ) : ℝ≥0∞ :=
  2 * (T + qE + 1 : ℕ) * rt ((S.P.l : ℝ≥0∞)⁻¹ + clashErr S εT T qE qV) +
    2 * (qE + 1 : ℕ) * rt ((T + qE : ℕ) / ((qE + 1 : ℕ) : ℝ≥0∞) * (S.P.l : ℝ≥0∞)⁻¹ +
      clashErr S εT T qE qV) + openErr (3 * T) (S.P.nMain * qE) ε₁

theorem FewZeros.update {G : Syms S u} (h : FewZeros G εT) (i) (F : S.SymQ → S.P.Mu) :
    FewZeros (Function.update G i (coe' F)) εT := by
  constructor <;> intro j <;> rcases eq_or_ne j i with rfl | e
  · exact fun h => ⟨0, fun a e => absurd (by simpa using e) (S.P.ne_zero_of_pow_l (F (h, a)).2)⟩
  · simpa [Function.update_of_ne e] using h.one j
  · exact ⟨0, fun a _ => (pr_eq_zero fun _ _ ⟨h, _, e⟩ =>
      S.P.ne_zero_of_pow_l (F (h, a)).2 (by simpa using e)).trans_le zero_le⟩
  · simpa [Function.update_of_ne e] using h.tag j

/-- Counts everything but corruptions. -/
def wBusy : Op (R S RR) M ⊕ (Q S QR ⊕ PQ S u) → ℕ
  | .inr (.inr (.corrupt _)) => 0
  | _ => 1

/-- Until it corrupts key `j`, the adversary makes no call other than corruptions. -/
def Early (B : Adv S u RR M α) (j : Fin u) : Prop := (cut j B).Cost wBusy 0

omit [DecidableEq QR] [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] in
theorem stop_idle (K : Keys S u) (w) {c : Adv S u RR M α} (h : c.Cost wBusy 0) {s : St S u}
    (hs : s.hid = []) (n) :
    (stopAt w (c.sim (wire K) s) n).Ends (· = none) := by
  generalize e : 0 = m at h
  induction h generalizing s with
  | pure => exact .pure _ rfl
  | sample p k m _ ih => exact .sample _ _ fun b => ih b hs e
  | query x k m _ ih =>
    rcases x with o | q | (_ | _ | j) <;> try (simp [wBusy] at e; omega)
    have : wire (RR := RR) (M := M) K (.inr (.inr (.corrupt j))) s =
        .pure ((), { s with cor := j :: s.cor }) := by
      obtain ⟨a, b, c, d⟩ := s
      obtain rfl : d = [] := hs
      rfl
    rw [sim_query, this]
    exact ih () hs (by simpa [wBusy] using e)

theorem pr_ends (K : Keys S u) {c : EProg K RR M Bool} (h : c.Ends (· = false)) (g L) :
    Exp.pr (c.alg K) g L = 0 := by
  refine nonpos_iff_eq_zero.1 ((EProg.mean_winAt K c g L).le_const fun H => ?_)
  have : ∀ l ψ, Always (c.sim (eK K (L.overlay H) g) l) (fun o _ => o.1 = false) ψ := by
    induction h with
    | pure a ha => exact fun _ _ => ha
    | sample p k _ ih => exact fun l ψ b _ => ih b l ψ
    | query x k _ ih =>
      intro l ψ
      erw [sim_query, always_bind]
      exact Always.of_forall _ (fun o φ => ih _ _ _) _
  refine (wp_mono_always (g := fun _ _ => 0) ((this _ _).mono fun o φ e => ?_)).trans ?_
  · simp [Quantum.out, e]
  · simpa using (wp_const_mul _ 0 (fun _ _ => 0) _).le

theorem exp_early (K : Keys S u) (G) {j} {B : Adv S u RR M α} (h : Early B j) (n) [NeZero n] (g L) :
    Exp.pr ((exp1 K G j B n).alg K) g L = 0 ∧ Exp.pr ((exp2 K G j B n).alg K) g L = 0 := by
  have up : ∀ Z η w k, (upTo K Z η G j w B k).Ends (· = none) := fun Z η w k => by
    have e := stop_idle K w h (s := {}) rfl k
    refine Ends.bind (P := (·.1 = none)) ?_ fun _ a => .pure _ a
    generalize ([] : List (Sess S u × S.H.Dig)) = T
    unfold wired
    generalize stopAt w _ k = c at e
    induction e generalizing T with
    | pure a ha => exact .pure _ ha
    | query q _ _ ih => exact Ends.bind' _ fun o => ih _ _
    | sample p _ _ ih => exact .sample _ _ fun b => ih b T
  refine ⟨pr_ends K ?_ g L, pr_ends K ?_ g L⟩ <;>
    refine .sample _ _ fun Z => .sample _ _ fun η => .sample _ _ fun k => ?_
  · refine Ends.bind (P := fun o : Option (WX S u RR M) × M.W => o.1 = none)
      ((up Z η _ k).bind fun x e => .query _ _ fun _ => .pure _ e) ?_
    rintro ⟨_, w⟩ rfl; exact .pure _ rfl
  · refine Ends.bind (P := fun o : Option (WX S u RR M) × Chunks S => o.1 = none)
      ((up Z η _ k).bind fun x e => .query _ _ fun _ => .pure _ e) ?_
    rintro ⟨_, w⟩ rfl; exact .pure _ rfl

variable {K : Keys S u} {G : Syms S u} (hX : X.grp = fun p => (p.1, p.2.1))
  (hP : X.pt = fun _ => S.H.toX) (hK : K.kid.Injective) (hS : S.H.Spread ε₁ εT)
  {B : Adv S u RR M α} {T qE qV : ℕ} (hB : Bounded B T qE qV) (hL : Clear K L) (E : α → Prop)
include hX hP hK hS hB hL

open Classical in
theorem wit_le (hG : FewZeros G εT) (h4 : ∀ H, Ex (PMF.uniformOfFintype _) (fun Z => X.idealVal
      (gateProg K G Z H B) fun a => if E a then 1 else 0) ≤ p) :
    ∃ v, Pr (witLaw K G B L) (E ·.1) ≤ v + zeroErr (T + qE + 2 * qV) ε₁ εT ∧
      rt v ≤ rt ((rt p + openErr (3 * T) (S.P.nMain * qE) ε₁) ^ 2) +
      (rt ((2 * (T + qE + 1 : ℕ)) ^ 2 * ∑ i, Exp.pr ((exp1 K G i B (T + qE + 1)).alg K) (G i) L) +
        rt ((2 * (qE + 1 : ℕ)) ^ 2 * ∑ i, Exp.pr ((exp2 K G i B (qE + 1)).alg K) (G i) L)) := by
  have g1 : ∀ a, (if E a then 1 else 0 : ℝ≥0∞) ≤ 1 := fun _ => by split_ifs <;> simp
  have hZ : B.Cost (weight 1 wZ) (T + qE + 2 * qV) :=
    ((hB.hash.add hB.eval).add (hB.value.smul 2)).mono_weight (by
      rintro ((_ | _) | _ | (_ | _ | _)) <;> simp [weight, wZ, PQ.wE, PQ.wV])
  have hE : B.Cost wE qE := hB.eval.mono_weight (by
    rintro ((_ | _) | _ | (_ | _ | _)) <;> simp [weight, wE, PQ.wE])
  refine ⟨_, wit_le_val hK hS hG hZ hL E, ?_⟩
  simp only [rt_sq_mul, rt_of_sq]
  exact (veil_game hK hL (Comp.Cost.mono_weight wK_le hB.hash) hE (by omega) (by omega) g1).1.trans
    (add_le_add (gate_le hX hP hK hS hB.hash hB.eval g1 hL h4) le_rfl)

/-- The bound when R4 is won with probability at most `p`. -/
noncomputable def searchBound (S : Suite) (ε₁ εT p : ℝ≥0∞) (T qE qV : ℕ) : ℝ≥0∞ :=
  (rt p + searchErr S ε₁ εT T qE qV) ^ 2 + zeroErr (T + qE + 2 * qV) ε₁ εT

open Classical in
/-- All keys are corrupt from the start. -/
theorem wit_idle_le (hG : FewZeros G εT) (h : ∀ j, Early B j)
    (h4 : ∀ H, Ex (PMF.uniformOfFintype _) (fun Z => X.idealVal
      (gateProg K G Z H B) fun a => if E a then 1 else 0) ≤ p) :
    Pr (witLaw K G B L) (E ·.1) ≤ searchBound S ε₁ εT p T qE qV := by
  obtain ⟨v, a, b⟩ := wit_le hX hP hK hS hB hL E hG h4
  refine a.trans (add_le_add (le_sq_of_rt_le (b.trans ?_)) le_rfl)
  simp only [(exp_early K G (h _) _ _ _).1, (exp_early K G (h _) _ _ _).2, Finset.sum_const_zero,
    mul_zero, rt_of_sq, searchErr, show rt 0 = 0 by simp [rt], add_zero]
  gcongr; exact le_add_self

open Classical in
/-- **One key with uniform symbols**, the others corrupt from the start. -/
theorem wit_unif_le (hl : ∀ e, 0 < e → e < 2 ^ S.P.f → Nat.Coprime e S.P.l) (hG : FewZeros G εT)
    {i : Fin u} (h : ∀ j ≠ i, Early B j)
    (h4 : ∀ F H, Ex (PMF.uniformOfFintype _) (fun Z => X.idealVal
      (gateProg K (Function.update G i (coe' F)) Z H B) fun a => if E a then 1 else 0) ≤ p) :
    Ex (UF S) (fun F => Pr (witLaw K (Function.update G i (coe' F)) B L) (E ·.1)) ≤
      searchBound S ε₁ εT p T qE qV := by
  choose v a b using fun F => wit_le hX hP hK hS hB hL E (hG.update i F) (h4 F)
  refine (ex_le_add _ fun F _ => a F).trans (add_le_add (le_sq_of_rt_le ?_) le_rfl)
  have c := fun (F : S.SymQ → S.P.Mu) n (_ : NeZero n) => exp_congr (K := K) (i := i) (B := B)
    (B' := B) (G := Function.update G i (coe' F)) (G' := G) rfl
    (fun j hj => Function.update_of_ne hj ..) n
  have s := fun (f : Fin u → ℝ≥0∞) (hf : ∀ j ≠ i, f j = 0) =>
    Finset.sum_eq_single (s := Finset.univ) i (fun j _ => hf j) (by simp)
  refine (Two.rt_Ex_le₂ _ fun F _ => (b F).trans_eq (by
    rw [s _ fun j hj => (exp_early K _ (h j hj) _ _ _).1, s _ fun j hj => (exp_early K _ (h j hj) _ _ _).2,
      (c _ _ _).1, (c _ _ _).2, Function.update_self])).trans ?_
  simp only [ex_const_mul, rt_sq_mul, ex_const, rt_of_sq]
  rw [searchErr, add_comm (_ + _) (openErr ..), ← add_assoc (rt p)]
  gcongr
  · exact rt_mono (pr_alg_le K (fun H => exp1_le K H _ hl hS hB _ fun _ => test1_eval) L)
  · exact rt_mono (pr_alg_le K (fun H => exp2_le' K H _ _ hl hS hB _ (by omega) test2_eval) L)

end Sylvanite.Suite.QPrf
