import Frm.AbbInst
import Frm.ArrInst
import Frm.EvVer
namespace Frm.Inv
open Skel Skel.Dist Comp Lean.Grind Classical

section general
variable {Pt Ky Pk In X O Out HX HY A C : Type} {D : Cls Ky Pk Unit In X O HX HY}
/-- The verifier that calls H once and tests an equation t on the key, the message, the value of H and the signature. -/
noncomputable def eqVf (pt : In → HX) (t : Pk → In → HY → Out → Prop) : Pub Pt Pk Unit → In → Out → Prog HX HY Bool
  | .key y, m, o => .ask (pt m) fun h => .ret (decide (t y m h o))
  | _, _, _ => .ret false
theorem pass_eq (L : Plain D Out) (t : Pk → In → HY → Out → Prop) {uY : List HY} (hY : uY ≠ []) (k : Ky) (m : In) (τ) {c : Rat}
    (h : ∀ h, (L.ev k m h).Pr (fun o => decide (t (D.pk k) m h o)) = c) : (L.alg (Pt := Pt)).pass (eqVf D.pt t) uY k m τ = c := by
  simp only [Alg.pass, Pr, Plain.alg, Prog.bind, eqVf, E_ask, E_ret, E_coin]
  refine (E_congr_supp (g := fun _ => c) fun r hr => ?_).trans (by rw [E_const, Std.lazy_mass hY, Rat.one_mul])
  exact (E_congr _ fun o => E_lazy_some (Run.lazy_ext hr).1 _).trans (h r.1)
/-- **The inversion class on any MPC layer**: a forgery is one against the single-party scheme, up to δ + n ε. -/
theorem layer_cma (L : Plain D Out) {ε δ : Rat} (hε : 0 ≤ ε) (hL : L.Hides ε) (P : Pol Pt) (n : Nat) (uY : List HY)
    (Q : BoxPar Pt X O) (hc : Q.cor = P.cor) (hr : Q.Reads) (hx : Q.x0 = D.x0)
    {R : Res (BH Pt (Lab Nat In) X O) (BB (Pub Pt Pk Unit) O) A C} {σ} (h : Realizes δ R σ ((box Q).on (D.src n))) (vf T) :
    forge P true vf (scheme D.prg P uY R) T ≤ cma (L.alg (Pt := Pt)) vf uY (Ev.toCma
      (((((σ.left HX HY).right _ _).comp (simRun D.prg P Q _ _)).comp ((simA P n).comp (L.simB n))).absorb T)) + (δ + n * ε) :=
  Ev.realizes_cma P true vf _ uY (master D.prg P Q hc hr uY h (hx ▸ ideal_plain L P n uY hε hL)) T
/-- The bound of layer_cma for the verifier vf, for all MPC layers and adversaries. -/
def Plain.Secure (L : Plain D Out) (vf : ∀ Pt, Pub Pt Pk Unit → In → Out → Prog HX HY Bool) (ε : Rat) : Prop :=
  ∀ (Pt A C : Type) (P : Pol Pt) (n : Nat) (uY : List HY) (Q : BoxPar Pt X O), Q.cor = P.cor → Q.Reads → Q.x0 = D.x0 →
    ∀ (δ : Rat) (R : Res (BH Pt (Lab Nat In) X O) (BB (Pub Pt Pk Unit) O) A C) σ, Realizes δ R σ ((box Q).on (D.src n)) → ∀ T,
      forge P true (vf Pt) (scheme D.prg P uY R) T ≤ cma (L.alg (Pt := Pt)) (vf Pt) uY (Ev.toCma
        (((((σ.left HX HY).right _ _).comp (simRun D.prg P Q _ _)).comp ((simA P n).comp (L.simB n))).absorb T)) + (δ + n * ε)
theorem Plain.secure (L : Plain D Out) {ε : Rat} (hε : 0 ≤ ε) (hL : L.Hides ε) (vf) : L.Secure vf ε :=
  fun _ _ _ P n uY Q hc hr hx _ _ _ h T => layer_cma L hε hL P n uY Q hc hr hx h _ T

/-- A signer at distance ε from one whose output explains the opened values explains them up to ε. -/
theorem hides_near (L : Plain D Out) (hL : L.Hides 0) (ev : Ky → In → HY → Dist Out) {ε : Rat}
    (h : ∀ k, D.gen.Supp k → ∀ m y, Close ε (L.ev k m y) (ev k m y)) : (⟨ev, L.fake⟩ : Plain D Out).Hides ε := fun k hk m y g hg => by
  have a := hL k hk m y g hg
  have b := h k hk m y (fun o => (L.fake (D.pk k) m y o).E g) fun o => ⟨E_nonneg _ fun l => (hg l).1, E_test_le_one _ hg⟩
  simp only [E_bind] at a ⊢; grind
/-- The entries of u with the property p. -/
noncomputable def having {α : Type} (u : List α) (p : α → Prop) : List α := u.filter fun a => decide (p a)
theorem ind_of {p : Prop} (h : p) : ind (decide p) = 1 := by simp [h]
/-- Drawing again at one bad value of a list of p values changes the distribution by at most 1 / p. -/
theorem close_again {α β : Type} {u : List α} (hn : u.Nodup) (ok : α → Prop) (h : ∀ a b, ¬ ok a → ¬ ok b → a = b) (f : α → Dist β) :
    Close (u.length : Rat)⁻¹ ((unif u).bind f) ((unif (having u ok)).bind f) := fun g hg => by
  unfold having
  have t : Test fun a => (f a).E g := fun a => ⟨E_nonneg _ fun l => (hg l).1, E_test_le_one _ hg⟩
  rw [E_bind, E_bind]; generalize (fun a => (f a).E g) = G at t
  have s : ∀ l : List α, l.Nodup → lsum l G ≤ lsum (l.filter fun a => decide (ok a)) G + 1 := fun l hl => by
    induction l with
    | nil => simp
    | cons a l ih =>
      have hl := List.nodup_cons.1 hl
      by_cases c : ok a
      · have := ih hl.2; simp only [List.filter_cons, c, decide_true, if_true, lsum_cons]; grind
      · have e : (l.filter fun a => decide (ok a)) = l := List.filter_eq_self.2 fun b hb =>
          decide_eq_true (Classical.byContradiction fun d => hl.1 (h a b c d ▸ hb))
        have := (t a).2
        simp only [List.filter_cons, c, decide_false, e, lsum_cons]; grind
  have nn : (0 : Rat) ≤ (u.length : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
  have a := Rat.mul_le_mul_of_nonneg_left (s u hn) nn
  rw [lsum_eq_length_mul_unif (u.filter _)] at a
  have e0 : 0 ≤ (unif (u.filter fun a => decide (ok a))).E G := E_nonneg _ fun a => (t a).1
  have le : (u.length : Rat)⁻¹ * ((u.filter fun a => decide (ok a)).length : Rat) ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (List.length_filter_le (fun a => decide (ok a)) u)) nn
    refine Rat.le_trans this ?_
    by_cases z : (u.length : Rat) = 0
    · rw [z]; simp
    · rw [Rat.inv_mul_cancel _ z]; exact Rat.le_refl
  have := Rat.mul_le_mul_of_nonneg_right le e0
  rw [E_unif u]; grind
end general

variable {Pt K G G₂ Gt In HX HY : Type} [Field K] [Mod K G] [Mod K G₂] [Mod K Gt] (E : Pairing K G G₂ Gt)
  (u : List K) (g₂ : G₂) (pt : In → HX)

theorem pair_inv (hg : g₂ ≠ 0) {w : K} (hw : w ≠ 0) (A B : G) : E.e A (w •• g₂) = E.e B g₂ ↔ A = w⁻¹ •• B := by
  rw [E.move]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← E.inj hg h, ← Mod.mul_smul, show w⁻¹ * w = 1 by grind, Mod.one_smul]
  · rw [h, ← Mod.mul_smul, show w * w⁻¹ = 1 by grind, Mod.one_smul]
/-- With the inverse of 0 read as 0, the signer's value passes exactly if w ≠ 0 or B = 0. -/
theorem pair_own (hg : g₂ ≠ 0) (w : K) (B : G) : E.e (w⁻¹ •• B) (w •• g₂) = E.e B g₂ ↔ w ≠ 0 ∨ B = 0 := by
  by_cases c : w = 0
  · rw [c, Mod.zero_smul, E.zero_right]
    exact ⟨fun h => .inr ((E.nondeg _ _ h.symm).resolve_right hg), fun h => by rw [h.resolve_left (· rfl), E.zero_left]⟩
  · exact ⟨fun _ => .inl c, fun _ => (pair_inv E g₂ hg c _ _).2 rfl⟩
theorem pr_ne (hu : All u) {p : K → Prop} {a : K} (h : ∀ e, p e ↔ e ≠ a) :
    (unif u).E (fun e => ind (decide (p e))) = 1 - (u.length : Rat)⁻¹ := by
  have e : ∀ e, ind (decide (p e)) = 1 - if a = e then 1 else 0 := fun e => by
    by_cases c : a = e
    · simp [h, c]
    · simp [h, c, Ne.symm c]; grind
  rw [E_congr _ e, E_sub, E_one (List.ne_nil_of_mem (hu.mem 0)), E_unif, lsum_ite_eq hu.nodup (hu.mem a) fun _ => 1, Rat.mul_one]
theorem again_ne (hu : All u) {p : K → Prop} {a : K} (h : ∀ e, p e ↔ e ≠ a) : having u p ≠ [] :=
  List.ne_nil_of_mem (a := a + 1) (List.mem_filter.2 ⟨hu.mem _, decide_eq_true ((h _).2 (by
    have := Field.zero_ne_one (α := K); grind))⟩)
omit [Field K] in
theorem supp_having {p : K → Prop} {e : K} (h : (unif (having u p)).Supp e) : p e := by
  obtain ⟨w, hw, -⟩ := h
  obtain ⟨x, hx, z⟩ := List.mem_map.1 hw
  cases z; exact of_decide_eq_true (List.mem_filter.1 hx).2

section bbs
variable (B : In → HY → G) (P₀ : G)
/-- The verifier of BBS: e(A, pk + θ g₂) = e(P_m, g₂). -/
noncomputable def bbsVf (Pt : Type) : Pub Pt G₂ Unit → In → G × K → Prog HX HY Bool :=
  eqVf pt fun y m h o => E.e o.1 (y + o.2 •• g₂) = E.e (B m h) g₂
/-- The verifier of BBS+: e(A, pk + θ g₂) = e(P_m + s P₀, g₂). -/
noncomputable def bbsPlusVf (Pt : Type) : Pub Pt G₂ Unit → In → G × K × K → Prog HX HY Bool :=
  eqVf pt fun y m h o => E.e o.1 (y + o.2.1 •• g₂) = E.e (B m h + o.2.2 •• P₀) g₂

/-- BBS on the slot (ω, ω x, θ): open θ, then ω (x + θ) and ω P_m. -/
noncomputable def bbsTwoCls : Cls K G₂ Unit In (V K) (W K G) HX HY :=
  { bbsCls u g₂ pt fun m h _ => B m h with slot := fun x => (unif u).bind fun e => (unif u).map fun ρ => ((), (ρ, ρ * x, e, 0)) }
/-- BBS on the slot (θ, 0, (x + θ)⁻¹, 0): one request opens the signature. -/
noncomputable def bbsOneCls : Cls K G₂ Unit In (V K) (W K G) HX HY :=
  { bbsOne u g₂ pt B 0 with slot := fun x => (unif u).map fun e => ((), (e, 0, (x + e)⁻¹, 0)) }
/-- The signer of BBS, with θ drawn from the list l. -/
noncomputable def bbsSign (l : List K) (x : K) (M : G) : Dist (G × K) := (unif l).bind fun e => .pure ((x + e)⁻¹ •• M, e)
noncomputable def bbsTwo : Plain (bbsTwoCls u g₂ pt B) (G × K) where
  ev x m h := bbsSign u x (B m h)
  fake y m h o := (fakeInv u (y + o.2 •• g₂ = 0) (B m h) o.1).map fun v => [(o.2, 0, 0), v]
noncomputable def bbsStored : Plain (bbsOneCls u g₂ pt B) (G × K) where
  ev x m h := bbsSign u x (B m h)
  fake _ _ _ o := .pure [(o.2, 0, o.1)]
theorem bbsTwo_hides (hu : All u) (hg : g₂ ≠ 0) : (bbsTwo u g₂ pt B).Hides 0 := fun x _ m h => Close.of_eqv fun F => by
  simp only [bbsTwo, bbsTwoCls, bbsCls, bbsSign, E_map, E_bind, E_pure]
  refine E_congr _ fun e => ?_
  rw [← inv_law hu (x + e) (B m h) _ (zero_test hg x e) fun v => F [(e, 0, 0), v]]
  refine E_congr _ fun ρ => congrArg F ?_
  have : form (G := G) (0, 0, 1, 0) (0, 0, 0, 1) z4 0 (x, 0, 0, 0) (ρ, ρ * x, e, 0) = (e, 0, 0) :=
    w_ext (by unfold dot; grind) (by unfold dot; grind) (smul_zero' _)
  simp only [Cls.go, List.nil_append, this, inv_val]
theorem bbsStored_hides : (bbsStored u g₂ pt B).Hides 0 := fun x _ m h => Close.of_eqv fun F => by
  simp only [bbsStored, bbsOneCls, bbsOne, bbsSign, E_map, E_bind, E_pure]
  refine E_congr _ fun e => congrArg F ?_
  simp only [Cls.go, oneMap, smul_zero', Lss.madd_zero (K := K)]
/-- **BBS with output (A, θ) and its verifier, on any MPC layer**, at depth two and at depth one. -/
theorem bbs_secure (hu : All u) (hg : g₂ ≠ 0) :
    (bbsTwo u g₂ pt B).Secure (bbsVf E g₂ pt B) 0 ∧ (bbsStored u g₂ pt B).Secure (bbsVf E g₂ pt B) 0 :=
  ⟨Plain.secure _ Rat.le_refl (bbsTwo_hides u g₂ pt B hu hg) _, Plain.secure _ Rat.le_refl (bbsStored_hides u g₂ pt B) _⟩
/-- **The output passes except at x + θ = 0**, which has probability 1 / p. -/
theorem bbs_correct (hu : All u) (hg : g₂ ≠ 0) {uY : List HY} (hY : uY ≠ []) (x : K) (m : In) (hB : ∀ h, B m h ≠ 0) (τ) :
    ((bbsTwo u g₂ pt B).alg (Pt := Pt)).pass (bbsVf E g₂ pt B Pt) uY x m τ = 1 - (u.length : Rat)⁻¹ :=
  pass_eq (bbsTwo u g₂ pt B) _ hY x m τ fun h => by
    simp only [Pr, bbsTwo, bbsSign, bbsTwoCls, bbsCls, E_bind, E_pure]
    exact pr_ne u hu (a := -x) fun e => by rw [← Mod.add_smul, pair_own E g₂ hg]; have := hB h; grind
/-- The signer that draws θ again at x + θ = 0. -/
noncomputable def bbsAgain : Plain (bbsTwoCls u g₂ pt B) (G × K) :=
  ⟨fun x m h => bbsSign (having u fun e => x + e ≠ 0) x (B m h), (bbsTwo u g₂ pt B).fake⟩
theorem bbsAgain_hides (hu : All u) (hg : g₂ ≠ 0) : (bbsAgain u g₂ pt B).Hides (u.length : Rat)⁻¹ :=
  hides_near _ (bbsTwo_hides u g₂ pt B hu hg) _ fun x _ m h => close_again hu.nodup (fun e => x + e ≠ 0) (fun a b => by grind) _
/-- **The signer that draws again** is reached with the error 1 / p for each slot, and its output always passes. -/
theorem bbsAgain_secure (hu : All u) (hg : g₂ ≠ 0) : (bbsAgain u g₂ pt B).Secure (bbsVf E g₂ pt B) (u.length : Rat)⁻¹ :=
  Plain.secure _ (inv_nonneg' Rat.natCast_nonneg) (bbsAgain_hides u g₂ pt B hu hg) _

/-- **BBS+ with its verifier, on any MPC layer**, at depth two and at depth one. -/
theorem bbsPlus_secure (hu : All u) (hg : g₂ ≠ 0) :
    (bbs u g₂ pt fun m h s => B m h + s •• P₀).Secure (bbsPlusVf E g₂ pt B P₀) 0 ∧
      (bbsPlus u g₂ pt B P₀).Secure (bbsPlusVf E g₂ pt B P₀) 0 :=
  ⟨Plain.secure _ Rat.le_refl (bbs_hides u g₂ pt hu hg _) _, Plain.secure _ Rat.le_refl (bbsPlus_hides u g₂ pt B P₀) _⟩
/-- **The output passes with probability at least 1 − 1 / p**: it fails only at x + θ = 0. -/
theorem bbsPlus_correct (hu : All u) (hg : g₂ ≠ 0) {uY : List HY} (hY : uY ≠ []) (x : K) (m : In) (τ) :
    1 - (u.length : Rat)⁻¹ ≤ ((bbsPlus u g₂ pt B P₀).alg (Pt := Pt)).pass (bbsPlusVf E g₂ pt B P₀ Pt) uY x m τ := by
  simp only [Alg.pass, Pr, Plain.alg, Prog.bind, bbsPlusVf, eqVf, E_ask, E_ret, E_coin]
  refine Rat.le_trans (le_of_eq' (by rw [E_const, Std.lazy_mass hY, Rat.one_mul] :
    (lazy uY τ (pt m)).E (fun _ => 1 - (u.length : Rat)⁻¹) = _).symm) (E_mono_supp fun r hr => ?_)
  simp only [bbsPlus, bbsOne, E_bind, E_map, E_lazy_some (Run.lazy_ext hr).1]
  rw [← pr_ne u hu (p := fun e => x + e ≠ 0) (a := -x) fun e => by grind]
  refine E_mono _ fun e => ?_
  by_cases c : x + e = 0
  · simp only [c, ne_eq, _root_.not_true, decide_false, ind_false]; exact E_nonneg _ fun _ => ind_nonneg _
  · refine le_of_eq' (Eq.trans ?_ ((E_congr _ fun s => ?_).trans (E_one (List.ne_nil_of_mem (hu.mem 0)) 1)).symm)
    · simp [c]
    · exact ind_of (by rw [← Mod.add_smul]; exact (pair_own E g₂ hg _ _).2 (.inl c))
end bbs

section bb
variable (g : G) (sc : In → HY → K)
/-- The test of Boneh and Boyen on σ and the point Z = w g₂: e(σ, Z) = e(g, g₂), or σ = 0 and Z = 0. -/
def bbTest (σ : G) (Z : G₂) : Prop := E.e σ Z = E.e g g₂ ∨ σ = 0 ∧ Z = 0
/-- The test holds for w⁻¹ g, with the inverse of 0 read as 0, and for no other point. -/
theorem bb_unique (hg : g₂ ≠ 0) (h1 : g ≠ 0) (w : K) (σ : G) : bbTest E g₂ g σ (w •• g₂) ↔ σ = w⁻¹ •• g := by
  unfold bbTest
  by_cases c : w = 0
  · rw [c, Mod.zero_smul, E.zero_right, Field.inv_zero, Mod.zero_smul]
    exact ⟨fun h => h.elim (fun h => ((E.nondeg _ _ h.symm).elim h1 hg).elim) (·.1), fun h => .inr ⟨h, rfl⟩⟩
  · rw [pair_inv E g₂ hg c]; exact ⟨fun h => h.elim id fun h => absurd (free hg h.2) c, .inl⟩
noncomputable def bbVf (Pt : Type) : Pub Pt G₂ Unit → In → G → Prog HX HY Bool :=
  eqVf pt fun y m h σ => bbTest E g₂ g σ (y + sc m h •• g₂)
/-- **Weak signatures always pass.** -/
theorem bb_correct (hg : g₂ ≠ 0) (h1 : g ≠ 0) {uY : List HY} (hY : uY ≠ []) (x : K) (m : In) (τ) :
    ((bb u g₂ pt g sc).alg (Pt := Pt)).pass (bbVf E g₂ pt g sc Pt) uY x m τ = 1 :=
  pass_eq (bb u g₂ pt g sc) _ hY x m τ fun h => by
    simp only [Pr, bb, bbCls, E_pure]
    exact ind_of (by rw [← Mod.add_smul]; exact (bb_unique E g₂ g hg h1 _ _).2 rfl)
theorem bb_secure (hu : All u) (hg : g₂ ≠ 0) : (bb u g₂ pt g sc).Secure (bbVf E g₂ pt g sc) 0 :=
  Plain.secure _ Rat.le_refl (bb_hides u g₂ pt hu hg g sc) _

/-- The verifier of the full scheme: e(σ, X + m g₂ + θ Y) = e(g, g₂). -/
noncomputable def bbFullVf (Pt : Type) : Pub Pt (G₂ × G₂) Unit → In → G × K → Prog HX HY Bool :=
  eqVf pt fun y m h o => E.e o.1 (y.1 + sc m h •• g₂ + o.2 •• y.2) = E.e g g₂
theorem full_point (x y m t : K) : x •• g₂ + m •• g₂ + t •• y •• g₂ = (x + t * y + m) •• g₂ := by
  rw [← Mod.mul_smul, ← Mod.add_smul, ← Mod.add_smul]; congr 1; grind
/-- Keys x, y ≠ 0, and the signer that draws θ again at x + m + θ y = 0. -/
noncomputable def bbStdCls : Cls (K × K) (G₂ × G₂) Unit In (V K) (W K G) HX HY :=
  { bbFullCls u g₂ pt g sc with gen := (unif (nz u)).bind fun x => (unif (nz u)).map fun y => (x, y) }
noncomputable def bbStd : Plain (bbStdCls u g₂ pt g sc) (G × K) where
  ev k m h := (unif (having u fun t => k.1 + t * k.2 + sc m h ≠ 0)).bind fun t => .pure ((k.1 + t * k.2 + sc m h)⁻¹ •• g, t)
  fake := (bbFull u g₂ pt g sc).fake
theorem std_key {k : K × K} (h : (bbStdCls u g₂ pt g sc).gen.Supp k) : k.2 ≠ 0 := by
  obtain ⟨x, -, h⟩ := supp_bind h
  obtain ⟨y, hy, rfl⟩ := supp_map h
  exact supp_nz hy
theorem go_gen (k e m h) : ∀ j vs, (bbStdCls u g₂ pt g sc).go k e m h j vs = (bbFullCls u g₂ pt g sc).go k e m h j vs
  | 0, _ => rfl
  | j + 1, vs => by simp only [Cls.go, go_gen k e m h j]; rfl
theorem supp_all (hu : All u) (k : K × K) : (bbFullCls u g₂ pt g sc).gen.Supp k := by
  have p : (0 : Rat) < (u.length : Rat)⁻¹ := Rat.inv_pos.2 (by exact_mod_cast List.length_pos_of_mem (hu.mem 0))
  refine ⟨_, List.mem_flatMap.2 ⟨(k.1, _), List.mem_map.2 ⟨k.1, hu.mem _, rfl⟩, List.mem_map.2 ⟨(k, _), List.mem_flatMap.2
    ⟨(k.2, _), List.mem_map.2 ⟨k.2, hu.mem _, rfl⟩, List.mem_map.2 ⟨(k, 1), List.mem_singleton.2 rfl, rfl⟩⟩, rfl⟩⟩, ?_⟩
  exact Rat.mul_pos p (Rat.mul_pos p (show (0 : Rat) < 1 by decide))
theorem bbStd_hides (hu : All u) (hg : g₂ ≠ 0) : (bbStd u g₂ pt g sc).Hides (u.length : Rat)⁻¹ :=
  hides_near (D := bbStdCls u g₂ pt g sc) ⟨(bbFull u g₂ pt g sc).ev, (bbFull u g₂ pt g sc).fake⟩
    (fun k _ m h => by simp only [go_gen]; exact bbFull_hides u g₂ pt hu hg g sc k (supp_all u g₂ pt g sc hu k) m h) _
    fun k hk m h => close_again hu.nodup (fun t => k.1 + t * k.2 + sc m h ≠ 0)
      (fun a b => by have := std_key u g₂ pt g sc hk; grind) _
/-- **The full scheme with a second draw of θ** is reached with the error 1 / p for each slot. -/
theorem bbStd_secure (hu : All u) (hg : g₂ ≠ 0) : (bbStd u g₂ pt g sc).Secure (bbFullVf E g₂ pt g sc) (u.length : Rat)⁻¹ :=
  Plain.secure _ (inv_nonneg' Rat.natCast_nonneg) (bbStd_hides u g₂ pt g sc hu hg) _
theorem bbStd_correct (hu : All u) (hg : g₂ ≠ 0) {uY : List HY} (hY : uY ≠ []) (x y : K) (hy : y ≠ 0) (m : In) (τ) :
    ((bbStd u g₂ pt g sc).alg (Pt := Pt)).pass (bbFullVf E g₂ pt g sc Pt) uY (x, y) m τ = 1 :=
  pass_eq (bbStd u g₂ pt g sc) _ hY (x, y) m τ fun h => by
    simp only [Pr, bbStd, bbStdCls, bbFullCls, E_bind, E_pure]
    refine (E_congr_supp fun e he => ?_).trans
      (E_one (again_ne u hu (p := fun t => x + t * y + sc m h ≠ 0) (a := -(x + sc m h) * y⁻¹) fun e => by grind) 1)
    exact ind_of (by rw [full_point]; exact (pair_own E g₂ hg _ _).2 (.inl (supp_having u (p := fun t => x + t * y + sc m h ≠ 0) he)))
end bb

end Frm.Inv
