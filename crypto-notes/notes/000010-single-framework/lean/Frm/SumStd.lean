import Frm.SumEx
import Frm.KeyEager
import Frm.StdMain
import Frm.CmaAbs
namespace Frm.Sum
open Skel Skel.Dist Comp Classical
variable {Pt Pb In Sl X M O Out HX HY A C : Type}

def both (D : Dist X) (μ : Dist M) : Dist (X × M) := D.bind fun x => μ.map (x, ·)
/-- The same scheme, with masks beside the key that it does not read. -/
def padAlg (F : Alg X Pb In Out HX HY) (μ : Dist M) : Alg (X × M) Pb In Out HX HY :=
  ⟨both F.gen μ, fun k => F.pub k.1, fun k => F.eval k.1⟩

def strip (s : Std.SSt Pt (X × M)) : Std.SSt Pt X := ⟨s.k.1, s.given, fun g => (s.slot g).map fun z => (z.1, z.2.1), s.handed⟩
def over (s : Std.SSt Pt (X × M)) (u : Nat → M) : Nat → M
  | 0 => s.k.2
  | g + 1 => match s.slot g with | some z => z.2.2 | none => u (g + 1)

theorem mask_kernel {σ σ' U X₀ : Type} {i : Dist σ} {h : Step σ (Pt × Nat) (Option (Pb × X₀))} {a : Step σ A C} {i' : Dist σ'}
    {h' : Step σ' (Pt × Nat) (Option (Pb × X))} {a' : Step σ' A C} (D : Dist U) (emb : U → Nat → X₀ → X) (ov : σ' → U → U) (st : σ' → σ)
    (init : ∀ G : U × σ → Rat, (D.E fun u => i.E fun s => G (u, s)) = i'.E fun t => D.E fun u => G (ov t u, st t))
    (hon : ∀ t q (G : _ × (U × σ) → Rat) F, (∀ b t, (D.E fun u => G (b, (ov t u, st t))) ≤ F (b, t)) →
      (D.E fun u => (h (st t) q).E fun r => G (r.1.map fun x => (x.1, emb (ov t u) q.2 x.2), (ov t u, r.2))) ≤ (h' t q).E F)
    (adv : ∀ t q (G : _ × (U × σ) → Rat) F, (∀ b t, (D.E fun u => G (b, (ov t u, st t))) ≤ F (b, t)) →
      (D.E fun u => (a (st t) q).E fun r => G (r.1, (ov t u, r.2))) ≤ (a' t q).E F) :
    Le 0 (withMask ⟨σ, i, h, a⟩ D emb) ⟨σ', i', h', a'⟩ := by
  refine Key.of_kernel (R := withMask ⟨σ, i, h, a⟩ D emb) (R' := ⟨σ', i', h', a'⟩) (fun t => D.map fun u => (ov t u, st t))
    (fun G => ((E_bind _ _ _).trans ((E_congr _ fun u => E_map _ _ _).trans (init G))).trans (E_congr _ fun t => (E_map _ _ _).symm))
    fun t q G F hf => ?_
  have k : ∀ b t, (D.E fun u => G (b, (ov t u, st t))) ≤ F (b, t) := fun b t => le2 (E_map _ D fun u => G (b, u)).symm rfl (hf b t)
  refine le2 (E_map _ _ _) rfl ?_
  cases q with
  | inl q =>
    exact le2 (E_congr _ fun u => (sys_inl (withMask ⟨σ, i, h, a⟩ D emb) _ _ _).trans (mask_hon ..)) (E_map _ _ _)
      (hon t q (fun r => G (.inl r.1, r.2)) (fun r => F (.inl r.1, r.2)) fun b t => k _ t)
  | inr q =>
    exact le2 (E_congr _ fun u => (sys_inr (withMask ⟨σ, i, h, a⟩ D emb) _ _ _).trans (mask_adv ..)) (E_map _ _ _)
      (adv t q (fun r => G (.inr r.1, r.2)) (fun r => F (.inr r.1, r.2)) fun b t => k _ t)

/-- **Masks drawn at the start are masks drawn with their records.** -/
theorem std_masks (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat) {μ : Dist M} (hμ : μ.mass = 1) (m0 : M) :
    Le 0 (withMask (Std.stdSrc gen pub D mk n) (each μ m0 (n + 1)) beside)
      (Std.stdSrc (both gen μ) (fun k => pub k.1) (fun k => both (D k.1) μ) mk n) := by
  unfold Std.stdSrc
  refine mask_kernel (σ := Std.SSt Pt X) (σ' := Std.SSt Pt (X × M)) _ _ over strip (fun G => ?_) ?_ ?_
  · simp only [both, E_bind, E_map]
    rw [E_comm]
    refine E_congr _ fun k => (each_resample hμ m0 (Nat.succ_pos n) _).trans (E_congr _ fun m => E_congr _ fun u => ?_)
    congr 2; funext g; cases g <;> simp [over, setAt]
  · rintro s ⟨i, _ | g⟩ G F hf <;> simp only [E_pure] <;> refine Rat.le_trans (le_of_eq' (E_congr _ fun u => ?_)) (hf _ s)
    · by_cases c : i ∈ s.given <;> simp [strip, c, beside, over]
    · by_cases c : (g, i) ∈ s.handed <;> cases e : s.slot g <;> simp [strip, c, beside, over, e]
  · rintro s (_ | i | ⟨g, W⟩ | ⟨g, i⟩) G F hf
    · simp only [E_pure]; exact hf _ s
    · simp only [E_pure]; exact hf _ { s with given := i :: s.given }
    · by_cases c : g < n ∧ s.slot g = none
      · have c' : g < n ∧ (strip s).slot g = none := ⟨c.1, by simp [strip, c.2]⟩
        simp only [if_pos c, if_pos c', E_map, both, E_bind]
        rw [E_comm]
        refine E_mono _ fun x => ?_
        rw [each_resample hμ m0 (Nat.succ_lt_succ c.1)]
        refine E_mono _ fun m => Rat.le_trans (le_of_eq' (E_congr _ fun u => ?_)) (hf _ { s with slot := put s.slot g (some (W, x, m)) })
        congr 3
        · funext k; cases k with
          | zero => rfl
          | succ k => by_cases e : k = g
                      · subst e; simp [over, put, c.2]
                      · simp [over, put, e, setAt]
        · simp only [strip]; congr 1; funext k; by_cases e : k = g <;> simp [put, e]
      · have c' : ¬ (g < n ∧ (strip s).slot g = none) := fun z => c ⟨z.1, by simpa [strip] using z.2⟩
        simp only [if_neg c, if_neg c', E_pure]; exact hf _ s
    · have c' : (∃ z, (strip s).slot g = some z ∧ i ∈ z.1) ↔ ∃ z, s.slot g = some z ∧ i ∈ z.1 := by
        cases e : s.slot g <;> simp [strip, e]
      simp only [c']
      split
      · simp only [E_pure]; exact hf _ { s with handed := (g, i) :: s.handed }
      · simp only [E_pure]; exact hf _ s

theorem padAlg_le (F : Alg X Pb In Out HX HY) {μ : Dist M} (hμ : μ.mass = 1) (P : Pol Pt) (once : Bool) (uY : List HY) :
    Le 0 ((padAlg F μ).res P once uY) (F.res P once uY) := by
  unfold Alg.res
  refine sim0 (σ := (X × M) × Table HX HY × List (Appr Pt In) × List Pt) (σ' := X × Table HX HY × List (Appr Pt In) × List Pt)
    (fun s s' => s' = (s.1.1, s.2)) (fun f f' h h0 => ?_) ?_ ?_
  · simp only [padAlg, both, E_map, E_bind]
    exact E_mono _ fun x => E_le_const _ (h0 _) fun m _ => h _ _ rfl
  · rintro s _ q rfl f f' h _
    cases q <;> simp only [padAlg, E_map, E_pure] <;> first | exact h _ _ _ rfl | exact E_mono _ fun r => h _ _ _ rfl
  · rintro s _ q rfl f f' h _
    cases q <;> simp only [padAlg, E_map, E_pure]
    · exact E_mono _ fun r => h _ _ _ rfl
    · exact h _ _ _ rfl
    · exact h _ _ _ rfl
    · exact h _ _ _ rfl
    · split
      · simp only [E_map]; exact E_mono _ fun r => h _ _ _ rfl
      · simp only [E_zero_dist]; exact Rat.le_refl

theorem ideal_le (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (x0 : X) (uY : List HY) {S S' : Src Pt Pb X A C} {δ : Rat} (h : Le δ S S') :
    Le δ (ideal Γ P x0 uY S) (ideal Γ P x0 uY S') := (h.parL (oracle uY)).proto (exec Γ P x0)

theorem all_yields {α : Type} {q : α → Prop} {p : HP HX HY α} {a : α} (h : Std.All q p) (y : Yields p a) : q a := by
  induction y with
  | ret a => exact h
  | ask y _ ih => exact ih (h y)
theorem shape_local {Γ : Prg Pt Pb In Sl X O HX HY} {idx d} (hs : Std.Shape Γ idx d) : Local Γ :=
  fun a p m vs φ y => all_yields (hs.reads a p m vs) y φ rfl

section
variable {Γ : Prg Pt Pb In Sl (X × M) O HX HY} {F : Alg X Pb In Out HX HY} {D : X → Dist X} {mk : List Pt → Pb} {idx : Sl → Option Nat}
  {d : Nat} {uY : List HY} {sim : Sl → List Pb → In → Out → Prog HX HY (List O)} {δ ε : Rat} {μ : Dist M} (hμ : μ.mass = 1) (m0 : M)
  (P : Pol Pt) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Std.Shape Γ idx d)
  (h : Std.OutSim Γ (padAlg F μ) (fun k => both (D k.1) μ) mk idx d uY sim ε)
include hμ hY hε hs h
/-- **Simulation from the output on a source with masks.** The condition is that of the standard source whose records hold their masks. -/
theorem masks_sim (x0 : X × M) :
    Realizes (n * ε) (ideal Γ P x0 uY (withMask (Std.stdSrc F.gen F.pub D mk n) (each μ m0 (n + 1)) beside))
      (Std.simStd Γ P mk idx n sim) (F.res P Γ.once uY) :=
  (Le.realizes (ideal_le Γ P x0 uY (std_masks F.gen F.pub D mk n hμ m0)) (Std.sim_realizes (F := padAlg F μ) P x0 n hY hε hs h)).mono
    (le_of_eq' (Rat.zero_add _)) |>.trans0 ((padAlg_le F hμ P Γ.once uY).simu _)
variable {kind : Nat → Kind} (h1 : Γ.once = true) (B : BoxPar Pt (X × M) O) (hc : B.cor = P.cor) (hB : Reads B)
  (Q' : GReq Pt (Lab Sl In) (X × M) O → Prop) {w : Dist O} (K : Masked Γ kind (each μ m0 (n + 1)) beside B.x0 w)
  {R : Res (GH Pt (Lab Sl In) (X × M) O) (BB Pb O) A C} {σ : Simu A C _ _}
  (hR : Realizes δ R σ ((gbox B Q').on (withMask (Std.stdSrc F.gen F.pub D mk n) (each μ m0 (n + 1)) beside)))
include h1 hc hB K hR
/-- **Conditional release with masked steps realizes the single-party scheme**, on any MPC layer for F_sum. -/
theorem masked_alg : Realizes (δ + n * ε) (schemeS Γ kind P uY R)
    ((simAll Γ kind P B Q' w σ).comp (Std.simStd Γ P mk idx n sim)) (F.res P true uY) :=
  (gated_realizes Γ kind P h1 (shape_local hs) B hc hB Q' uY w K hR).trans (h1 ▸ masks_sim hμ m0 P n hY hε hs h B.x0)
/-- A forgery against it is an EUF-CMA forgery, up to δ + n ε. -/
theorem masked_cma (vf : Pb → In → Out → Prog HX HY Bool) (T) : forge P true vf (schemeS Γ kind P uY R) T ≤
    cma F vf uY (Ev.toCma (((simAll Γ kind P B Q' w σ).comp (Std.simStd Γ P mk idx n sim)).absorb T)) + (δ + n * ε) :=
  Ev.realizes_cma P true vf F uY (masked_alg hμ m0 P n hY hε hs h h1 B hc hB Q' K hR) T
end

end Frm.Sum
