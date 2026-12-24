import Frm.EvVer
import Frm.InvPre
import Frm.AbbInst
import Frm.Joins
namespace Frm.Inv
open Skel Skel.Dist Comp Lean.Grind Classical
variable {Pt Sp K G In HX HY A C : Type} [Field K] [Mod K G] (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)

/-- The test of SEC 1 and FIPS 186-5 for the key y, the hash value h and the signature (r, s):
y, r and s are not 0, the point R = (h / s) g + (r / s) y is not 0, and conv R = r. -/
def EcdsaOk (y : G) (h : K) (o : K × K) : Prop :=
  y ≠ 0 ∧ o.1 ≠ 0 ∧ o.2 ≠ 0 ∧ (h * o.2⁻¹) •• g + (o.1 * o.2⁻¹) •• y ≠ 0 ∧ conv ((h * o.2⁻¹) •• g + (o.1 * o.2⁻¹) •• y) = o.1
/-- **The verifier of ECDSA.** -/
noncomputable def ecdsaVf : Pub Pt G Sp → In → K × K → Prog HX HY Bool
  | .key y, m, o => .ask (pt m) fun h => .ret (decide (EcdsaOk g conv y (hs h) o))
  | _, _, _ => .ret false

theorem recover {x k h : K} (hk : k ≠ 0) (c : sig g conv x k h ≠ 0) :
    (h * (sig g conv x k h)⁻¹) •• g + (conv (k •• g) * (sig g conv x k h)⁻¹) •• x •• g = k •• g := by
  rw [← Mod.mul_smul, ← Mod.add_smul]
  congr 1
  unfold sig at c ⊢; generalize conv (k •• g) = r at c ⊢
  have : h + r * x ≠ 0 := fun z => c (by rw [z]; grind)
  have e : h * (k⁻¹ * (h + r * x))⁻¹ + r * (k⁻¹ * (h + r * x))⁻¹ * x = (h + r * x) * (k⁻¹ * (h + r * x))⁻¹ := by grind
  rw [e]; generalize h + r * x = w at *; grind
/-- **Correctness.** The signature with a nonce k ≠ 0 passes the test exactly if x ≠ 0, r ≠ 0 and s ≠ 0. -/
theorem ecdsa_correct (hg : g ≠ 0) (x h : K) {k : K} (hk : k ≠ 0) :
    EcdsaOk g conv (x •• g) h (conv (k •• g), sig g conv x k h) ↔ x ≠ 0 ∧ conv (k •• g) ≠ 0 ∧ sig g conv x k h ≠ 0 :=
  ⟨fun c => ⟨fun z => c.1 (z ▸ Mod.zero_smul g), c.2.1, c.2.2.1⟩, fun c => ⟨fun z => c.1 (free hg z), c.2.1, c.2.2, by
    dsimp only; rw [recover g conv hk c.2.2]; exact ⟨fun z => hk (free hg z), rfl⟩⟩⟩

/-- The nonces on which neither r nor s is 0. -/
noncomputable def good (x h : K) : List K := (nz u).filter fun k => decide (conv (k •• g) ≠ 0 ∧ sig g conv x k h ≠ 0)
/-- **The signer of the standards**, which draws a new nonce on r = 0 or s = 0: its nonce is uniform on the good ones. -/
noncomputable def ecdsaStd : Plain (ecdsaLate u g conv pt hs) (K × K) where
  ev x _ h := (unif (good u g conv x (hs h))).map fun k => (conv (k •• g), sig g conv x k (hs h))
  fake := (ecdsa u g conv pt hs).fake

theorem lsum_split {α : Type} (l : List α) (p : α → Bool) (f : α → Rat) (c : Rat) :
    lsum l (fun x => if p x then f x else c) = lsum (l.filter p) f + lsum l (fun x => ind (!p x)) * c := by
  induction l with
  | nil => simp
  | cons y l ih => cases e : p y <;> simp only [lsum_cons, List.filter_cons, e, ih] <;> simp <;> grind
theorem count_split {α : Type} (l : List α) (p : α → Bool) :
    ((l.filter p).length : Rat) + lsum l (fun x => ind (!p x)) = l.length := by
  have := lsum_split l p (fun _ => 1) 1
  simp only [ite_self, lsum_const, Rat.mul_one] at this; exact this.symm
/-- Uniform on the entries that pass a test is the law of drawing again on failure. -/
theorem draw_again {α : Type} {l : List α} (hl : l ≠ []) (p : α → Bool) (f : α → Rat) :
    (unif (l.filter p)).E f = (unif l).E fun x => if p x then f x else (unif (l.filter p)).E f := by
  have n0 : (l.length : Rat) ≠ 0 := by exact_mod_cast fun z => hl (List.length_eq_zero_iff.1 z)
  rw [E_unif l, lsum_split, lsum_eq_length_mul_unif (l.filter p), ← Rat.add_mul, count_split, ← Rat.mul_assoc,
    Rat.inv_mul_cancel _ n0, Rat.one_mul]
theorem close_cond {α β : Type} (l : List α) (p : α → Bool) (f : α → β) :
    Close ((unif l).Pr fun x => !p x) ((unif l).map f) ((unif (l.filter p)).map f) := fun G hG => by
  rw [E_map, E_map]
  have nn : 0 ≤ (unif (l.filter p)).E fun x => G (f x) := E_nonneg _ fun _ => (hG _).1
  by_cases hl : l = []
  · subst hl; simp [E_unif, Pr]
  · rw [draw_again hl]; unfold Pr; rw [← E_add]
    refine E_mono _ fun x => ?_
    have := hG (f x)
    cases c : p x <;> simp [c] <;> grind

theorem count_ind {α : Type} (l : List α) (p : α → Bool) : lsum l (fun k => ind (p k)) = ((l.filter p).length : Rat) := by
  induction l with
  | nil => rfl
  | cons y l ih => cases c : p y <;> simp [List.filter_cons, c, ih, Rat.natCast_add, Rat.add_comm]
/-- Each value of conv (k g) is taken on at most t nonces. -/
abbrev Fibres (t : Nat) : Prop := ∀ c, ((nz u).filter fun k => decide (conv (k •• g) = c)).length ≤ t
/-- The error for each slot: t divided by the number of nonces. -/
noncomputable abbrev slotErr (t : Nat) : Rat := ((nz u).length : Rat)⁻¹ * t
theorem slotErr_nonneg (t : Nat) : 0 ≤ slotErr u t := Rat.mul_nonneg (inv_nonneg' Rat.natCast_nonneg) Rat.natCast_nonneg
theorem rare_bad {t : Nat} (ht : Fibres u g conv t) {x : K} (hx : x ≠ 0) (h : K) :
    (unif (nz u)).Pr (fun k => !decide (conv (k •• g) ≠ 0 ∧ sig g conv x k h ≠ 0)) ≤ 2 * slotErr u t := by
  have a := rare_zero u g conv ht hx h
  have b : (unif (nz u)).Pr (fun k => decide (conv (k •• g) = 0)) ≤ slotErr u t := by
    unfold Pr; rw [E_unif, count_ind]
    exact Rat.mul_le_mul_of_nonneg_left (by exact_mod_cast ht 0) (inv_nonneg' Rat.natCast_nonneg)
  refine Rat.le_trans (E_mono _ (g := fun k => ind (decide (conv (k •• g) = 0)) + ind (decide (sig g conv x k h = 0))) fun k => ?_) ?_
  · by_cases c : conv (k •• g) = 0 <;> by_cases d : sig g conv x k h = 0 <;> simp [c, d] <;> grind
  · rw [E_add]; unfold Pr slotErr at *; grind
theorem mem_good {x h k : K} (c : k ∈ good u g conv x h) : k ≠ 0 ∧ conv (k •• g) ≠ 0 ∧ sig g conv x k h ≠ 0 := by
  have := List.mem_filter.1 c
  exact ⟨by simpa [nz] using (List.mem_filter.1 this.1).2, of_decide_eq_true this.2⟩
theorem ecdsaStd_hides {t : Nat} (ht : Fibres u g conv t) : (ecdsaStd u g conv pt hs).Hides (2 * slotErr u t) := fun x hx m h F hF => by
  have := (close_cond (nz u) (fun k => decide (conv (k •• g) ≠ 0 ∧ sig g conv x k (hs h) ≠ 0))
    fun k => [((0 : K), (0 : K), k •• g), (sig g conv x k (hs h), 0, 0)]).mono (rare_bad u g conv ht (supp_nz hx) (hs h)) F hF
  rw [E_map, E_map] at this
  rw [late_law]
  refine Rat.le_trans this (Rat.add_le_add_right.2 (le_of_eq' ?_))
  simp only [ecdsaStd, ecdsa, ecdsaLate, E_map, E_bind, E_pure]
  refine E_congr_supp fun k hk => ?_
  have c := mem_good u g conv (supp_unif hk)
  rw [← recover g conv c.1 c.2.2, Mod.smul_add, ← Mod.mul_smul _ (hs h), ← Mod.mul_smul _ (conv _),
    show (sig g conv x k (hs h))⁻¹ * hs h = hs h * (sig g conv x k (hs h))⁻¹ by grind, recover g conv c.1 c.2.2,
    show (sig g conv x k (hs h))⁻¹ * conv (k •• g) = conv (k •• g) * (sig g conv x k (hs h))⁻¹ by grind, recover g conv c.1 c.2.2]

theorem accepts_eq (L : Plain (ecdsaLate u g conv pt hs) (K × K)) (uY x m τ) :
    Alg.pass (L.alg (Pt := Pt)) (ecdsaVf g conv pt hs) uY x m τ =
      (lazy uY τ (pt m)).E fun r => (L.ev x m r.1).Pr fun o => decide (EcdsaOk g conv (x •• g) (hs r.1) o) := by
  unfold Alg.pass Pr
  simp only [Plain.alg, ecdsaLate, Prog.bind, ecdsaVf, E_ask, E_coin]
  exact E_congr_supp fun r hr => E_congr _ fun o => by rw [E_lazy_some (lazy_keep uY hr).1, E_ret]
variable {uY : List HY}
/-- **The signer of the standards is always accepted**, if 2 t is below the number of nonces. -/
theorem ecdsaStd_accepts (hg : g ≠ 0) {t : Nat} (ht : Fibres u g conv t) (h2 : 2 * slotErr u t < 1) (hY : uY ≠ []) (hu : nz u ≠ [])
    {x : K} (hx : x ≠ 0) (m τ) : Alg.pass ((ecdsaStd u g conv pt hs).alg (Pt := Pt)) (ecdsaVf g conv pt hs) uY x m τ = 1 := by
  rw [accepts_eq, ← Std.lazy_mass hY τ (pt m)]
  refine E_congr _ fun r => ?_
  have ne : good u g conv x (hs r.1) ≠ [] := fun z => by
    have a := rare_bad u g conv ht hx (hs r.1)
    have b := count_split (nz u) fun k => decide (conv (k •• g) ≠ 0 ∧ sig g conv x k (hs r.1) ≠ 0)
    have n0 : ((nz u).length : Rat) ≠ 0 := by exact_mod_cast fun z => hu (List.length_eq_zero_iff.1 z)
    unfold good at z; rw [z] at b
    unfold Pr at a; rw [E_unif, show lsum _ _ = ((nz u).length : Rat) by simpa using b, Rat.inv_mul_cancel _ n0] at a
    grind
  unfold Pr; simp only [ecdsaStd, E_map]
  rw [← mass_unif ne]
  exact E_congr_supp fun k hk => by
    have c := mem_good u g conv (supp_unif hk)
    rw [decide_eq_true ((ecdsa_correct g conv hg x _ c.1).2 ⟨hx, c.2⟩)]; rfl

variable (P : Pol Pt) (n : Nat) (uY)
/-- **ECDSA, nonce point opened after the message, realizes the signer of the standards**, with error 2 t / (number of nonces)
for each slot. -/
theorem ecdsa_standard {t : Nat} (ht : Fibres u g conv t) :
    Realizes (n * (2 * slotErr u t)) (ideal (ecdsaLate u g conv pt hs).prg P z4 uY ((ecdsaLate u g conv pt hs).src n))
      ((simA P n).comp ((ecdsaStd u g conv pt hs).simB n)) (((ecdsaStd u g conv pt hs).alg (Pt := Pt)).res P true uY) :=
  ideal_plain _ P n uY (Rat.mul_nonneg (by decide) (slotErr_nonneg u t)) (ecdsaStd_hides u g conv pt hs ht)
/-- **Threshold ECDSA on any MPC layer** with error δ: a forgery is an EUF-CMA forgery of ECDSA, up to δ + 2 n t / (number of nonces). -/
theorem ecdsa_engine {t : Nat} (ht : Fibres u g conv t) (B : BoxPar Pt (V K) (W K G)) (hc : B.cor = P.cor) (hB : B.Reads)
    (h0 : B.x0 = z4) {δ : Rat} {R : Res (BH Pt (Lab Nat In) (V K) (W K G)) (BB (Pub Pt G Unit) (W K G)) A C} {σ}
    (h : Realizes δ R σ ((box B).on ((ecdsaLate u g conv pt hs).src n))) (T) :
    forge P true (ecdsaVf g conv pt hs) (scheme (ecdsaLate u g conv pt hs).prg P uY R) T ≤
      cma (ecdsaStd u g conv pt hs).alg (ecdsaVf g conv pt hs) uY (Ev.toCma (((((σ.left HX HY).right _ _).comp
        (simRun (ecdsaLate u g conv pt hs).prg P B _ _)).comp ((simA P n).comp ((ecdsaStd u g conv pt hs).simB n))).absorb T)) +
        (δ + n * (2 * slotErr u t)) :=
  Ev.realizes_cma P true _ _ uY (master _ P B hc hB uY h (h0 ▸ ecdsa_standard u g conv pt hs uY P n ht)) T

/-- **Threshold ECDSA with public R on any MPC layer** with error δ: a forgery is one in the game with presignatures, up to δ. -/
theorem ecdsa_pre_engine (hY : uY ≠ []) (B : BoxPar Pt (K × K) K) (hc : B.cor = P.cor) (hB : B.Reads)
    {δ : Rat} {R : Res (BH Pt (Lab Nat In) (K × K) K) (BB (Pub Pt G G) K) A C} {σ}
    (h : Realizes δ R σ ((box B).on (Pre.preSrc (ecdsaTwo u g conv pt hs) .slot n))) (T) :
    forge P true (ecdsaVf g conv pt hs) (scheme (ecdsaP conv pt hs) P uY R) T ≤
      Pre.preEuf (ecdsaTwo u g conv pt hs) (ecdsaVf g conv pt hs) uY (Pre.toPre (((((σ.left HX HY).right _ _).comp
        (simRun (ecdsaP conv pt hs) P B _ _)).comp (Pre.simPre (ecdsaP conv pt hs) P .slot n simS)).absorb T)) + δ := by
  have := Pre.engine_pre P B hc hB n hY Rat.le_refl (ecdsaP_shape conv pt hs) (ecdsaP_sim u g conv pt hs uY) h (ecdsaVf g conv pt hs) T
  rwa [Rat.mul_zero, Rat.add_zero] at this

end Frm.Inv
