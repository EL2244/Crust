import Mathlib
import FirstHopWorld
import GadgetKeys

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace OracleFreeBadEvent
open LevelKeys Classical
/-- a (sub)probability seen through its events -/
structure Law (X : Type) where
  P : (X → Prop) → ℝ
  cov : ∀ E F G : X → Prop, (∀ x, E x → F x ∨ G x) → P E ≤ P F + P G
  emp : P (fun _ => False) = 0
theorem Law.mono {X} (μ : Law X) {E F : X → Prop} (h : ∀ x, E x → F x) : μ.P E ≤ μ.P F := by
  have := μ.cov E F (fun _ => False) fun x e => .inl (h x e); rwa [μ.emp, add_zero] at this
noncomputable def fin {X} {n} (μ : Fin n → ℝ) (h : ∀ i, 0 ≤ μ i) (f : Fin n → X) : Law X :=
  ⟨fun E => ∑ i, μ i * if E (f i) then 1 else 0, fun E F G c => by
    rw [← sum_add_distrib]; refine sum_le_sum fun i _ => ?_
    have := h i; have := c (f i); split_ifs <;> first | linarith | tauto, by simp⟩

section chain
variable {Sg St : Type} (md : ℕ → Law (Sg × St × St)) (e1 e2 : ℝ)
/-- hop condition for the events E n of (sig, state after n steps); mode n (0-based) holds the states before and after step n -/
def Hop (E : ℕ → Sg → St → Prop) : Prop := ∀ n, |(md (n+1)).P (fun o => E (n+1) o.1 o.2.1) - (md n).P (fun o => E (n+1) o.1 o.2.2)| ≤ e2
variable {md e1 e2} {A : Sg → Prop} {Sp : ℕ → Sg → St → St → Prop}
theorem slide {I bad : ℕ → Sg → St → Prop} (ext : ∀ n, (md n).P (fun o => A o.1 ∧ ¬ Sp n o.1 o.2.1 o.2.2) ≤ e1)
    (hop : Hop md e2 fun n σ s => A σ ∧ ¬ I n σ s) (N : ℕ) (i0 : ∀ σ s s', A σ → Sp 0 σ s s' → I 0 σ s)
    (keep : ∀ n ≤ N, ∀ σ s s', A σ → Sp n σ s s' → I n σ s → I (n+1) σ s' ∨ bad n σ s') :
    (md N).P (fun o => A o.1 ∧ ¬ I (N+1) o.1 o.2.2) ≤ (N + 1) * e1 + N * e2 + ∑ n ∈ range (N+1), (md n).P (fun o => A o.1 ∧ bad n o.1 o.2.2) := by
  induction N with
  | zero =>
    have := (md 0).cov (fun o => A o.1 ∧ ¬ I (0+1) o.1 o.2.2) (fun o => A o.1 ∧ ¬ Sp 0 o.1 o.2.1 o.2.2) (fun o => A o.1 ∧ bad 0 o.1 o.2.2)
      fun o h => by have := keep 0 le_rfl o.1 o.2.1 o.2.2; have := i0 o.1 o.2.1 o.2.2; tauto
    have := ext 0; simp only [sum_range_one, zero_add] at *; push_cast; linarith
  | succ N ih =>
    have := ih fun n h => keep n (by omega)
    have := (md (N+1)).cov (fun o => A o.1 ∧ ¬ I (N+1+1) o.1 o.2.2) (fun o => (A o.1 ∧ ¬ I (N+1) o.1 o.2.1) ∨ (A o.1 ∧ ¬ Sp (N+1) o.1 o.2.1 o.2.2))
      (fun o => A o.1 ∧ bad (N+1) o.1 o.2.2) fun o h => by have := keep (N+1) le_rfl o.1 o.2.1 o.2.2; tauto
    have := (md (N+1)).cov _ (fun o => A o.1 ∧ ¬ I (N+1) o.1 o.2.1) (fun o => A o.1 ∧ ¬ Sp (N+1) o.1 o.2.1 o.2.2) fun _ h => h
    have := ext (N+1); have := (abs_le.1 (hop N)).2
    rw [sum_range_succ]; push_cast; linarith
theorem slide0 {I : ℕ → Sg → St → Prop} (ext : ∀ n, (md n).P (fun o => A o.1 ∧ ¬ Sp n o.1 o.2.1 o.2.2) ≤ e1)
    (hop : Hop md e2 fun n σ s => A σ ∧ ¬ I n σ s) (N : ℕ) (i0 : ∀ σ s s', A σ → Sp 0 σ s s' → I 0 σ s)
    (keep : ∀ n ≤ N, ∀ σ s s', A σ → Sp n σ s s' → I n σ s → I (n+1) σ s') :
    (md N).P (fun o => A o.1 ∧ ¬ I (N+1) o.1 o.2.2) ≤ (N + 1) * e1 + N * e2 := by
  simpa [Law.emp] using slide (bad := fun _ _ _ => False) ext hop N i0 fun n h σ s s' a b c => .inl (keep n h σ s s' a b c)
theorem carry {I : ℕ → Sg → St → Prop} (ext : ∀ n, (md n).P (fun o => A o.1 ∧ ¬ Sp n o.1 o.2.1 o.2.2) ≤ e1)
    (hop : Hop md e2 fun n σ s => A σ ∧ I n σ s) (j d : ℕ)
    (keep : ∀ n, j < n → n ≤ j + d → ∀ σ s s', A σ → Sp n σ s s' → I n σ s → I (n+1) σ s') :
    (md j).P (fun o => A o.1 ∧ I (j+1) o.1 o.2.2) ≤ (md (j+d)).P (fun o => A o.1 ∧ I (j+d+1) o.1 o.2.2) + d * (e1 + e2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := ih fun n a b => keep n a (by omega)
    have := (md (j+d+1)).cov (fun o => A o.1 ∧ I (j+d+1) o.1 o.2.1) (fun o => A o.1 ∧ I (j+d+1+1) o.1 o.2.2)
      (fun o => A o.1 ∧ ¬ Sp (j+d+1) o.1 o.2.1 o.2.2) fun o h => by have := keep (j+d+1) (by omega) (by omega) o.1 o.2.1 o.2.2; tauto
    have := ext (j+d+1); have := (abs_le.1 (hop (j+d))).1
    rw [← add_assoc]; push_cast; linarith
end chain

variable (H A T : Type) [AddCommGroup H] [AddCommGroup A] [SeminormedAddCommGroup T] (m : ℕ) (U C X : Type)
/-- output of A, keys, carrier duals: NO anchor dual, NO Gamma. Child index true = 2; s = c*. -/
structure Pub where
  (eh : ℕ → H) (π : ℕ → Bool) (F Fs : A) (k ks : H) (R Cm : Fin m → H) (Rc : Bool → Fin m → H) (kc : Bool → H)
  (J : ℕ → Fin m → A) (s : Bool) (x : H →+ T) (w : U → H →+ T) (v0 v1 skip acc : Prop) (other : X)
structure Sig where
  (p : Pub H A T m U X) (Γ : C → ℕ → ℤ) (v : U → C → A →+ T) (vx : C → A →+ T)
structure Win where
  (σ : Sig H A T m U C X) (th : A →+ T) (z : C → A →+ T)
structure St where
  (F : A) (Fc : Bool → A) (b : Bool → Bool) (E : Bool → H) (mem : X)
variable {H A T m U C X} [Fintype C] [DecidableEq C] (g : Gad H m) (L : ℕ) (q BS BC B0 Rr : ℝ) (half : T)
  (Ram : ℕ → Pub H A T m U X → St H A X → St H A X → Prop) (Tr : ℕ → Pub H A T m U X → St H A X → Prop)
def col (p : Pub H A T m U X) (s : St H A X) : H :=
  Et g p.R (par g p.Cm (Eh g (p.Rc false) (p.kc false) (s.E false) (s.b false)) (Eh g (p.Rc true) (p.kc true) (s.E true) (s.b true)))
def Step (n : ℕ) (p : Pub H A T m U X) (s s' : St H A X) : Prop :=
  (n = 0 → s.F = 0 ∧ ∀ c, s.Fc c = 0) ∧
  (n < L → s'.F = s.F + app g (p.J n) (col g p s') ∧ ∀ c, s'.Fc c = s.Fc c + app g (p.J n) (Et g (p.Rc c) (s'.E c))) ∧
  (L ≤ n → s'.F = s.F ∧ s'.Fc = s.Fc) ∧ (n = L → s'.F = p.F) ∧ Ram n p s s'
noncomputable def πs (p : Pub H A T m U X) (j : ℕ) : Bool := rd q (p.x (p.eh j))
/-- noise bounds of the planted world (patterns, selector) and the meaning of Chk -/
structure Good (σ : Sig H A T m U C X) : Prop where
  γ : ∀ c j, |σ.Γ c j| ≤ 1
  v : ∀ a c, ∀ n < L, Pl g (σ.v a c) (σ.p.J n) (σ.Γ c n • σ.p.w a) B0
  vx : ∀ c, ∀ n < L, Pl g (σ.vx c) (σ.p.J n) (σ.Γ c n • σ.p.x) B0
  sk : σ.p.skip → Pl g σ.p.x σ.p.R (-σ.p.x) BS ∧ ‖σ.p.x σ.p.k - half‖ ≤ BS ∧ (σ.p.F = 0 ∨ σ.p.acc) ∧
    ((∀ j < L, πs q σ.p j = σ.p.π j) → σ.p.v0 ∧ σ.p.ks = σ.p.k ∧ σ.p.Fs = σ.p.F)
  nx : ¬ σ.p.skip → σ.p.acc ∧ Pl g σ.p.x σ.p.R 0 BS ∧ ‖σ.p.x σ.p.k‖ ≤ BS ∧ Pl g σ.p.x σ.p.Cm (if σ.p.s then σ.p.x else 0) BC ∧
    Pl g σ.p.x (σ.p.Rc σ.p.s) (-σ.p.x) BS ∧ ‖σ.p.x (σ.p.kc σ.p.s) - half‖ ≤ BS
  nw : ¬ σ.p.skip → ∀ a, Pl g (σ.p.w a) σ.p.R 0 BS ∧ ‖σ.p.w a σ.p.k‖ ≤ BS ∧ Pl g (σ.p.w a) σ.p.Cm (if σ.p.s then σ.p.w a else 0) BC
def GoodW (j : ℕ) (ω : Win H A T m U C X) : Prop := ∀ n < L,
  Pl g ω.th (ω.σ.p.J n) ((if n = j then 1 else 0 : ℤ) • ω.σ.p.x) B0 ∧ ∀ c, Pl g (ω.z c) (ω.σ.p.J n) (Function.update (ω.σ.Γ c) j 0 n • ω.σ.p.x) B0
def readerGapSmall (σ : Sig H A T m U C X) : Prop := σ.p.v1 ∧ ∀ c, ‖gap σ.p.x (σ.vx c) σ.p.eh σ.p.k σ.p.π (σ.Γ c) L σ.p.F‖ ≤ Rr
def Ok (σ : Sig H A T m U C X) : Prop := σ.p.v0 ∧ ∀ a c, ‖gap (σ.p.w a) (σ.v a c) σ.p.eh σ.p.ks (πs q σ.p) (σ.Γ c) L σ.p.Fs -
  gap (σ.p.w a) (σ.v a c) σ.p.eh σ.p.k σ.p.π (σ.Γ c) L σ.p.F‖ ≤ L * B1 m BS BC B0
def As (σ : Sig H A T m U C X) : Prop := Good g L q BS BC B0 half σ ∧ σ.p.skip ∧ σ.p.acc
def An (σ : Sig H A T m U C X) : Prop := Good g L q BS BC B0 half σ ∧ ¬ σ.p.skip ∧ readerGapSmall L Rr σ
def Aw (j : ℕ) (ω : Win H A T m U C X) : Prop := An g L q BS BC B0 Rr half ω.σ ∧ GoodW g L B0 j ω
def Is (n : ℕ) (σ : Sig H A T m U C X) (s : St H A X) : Prop := (∀ c, ‖σ.vx c s.F‖ ≤ (min n L : ℕ) * B1 m BS BC B0) ∧ (L < n → s.F = σ.p.F)
def In (n : ℕ) (σ : Sig H A T m U C X) (s : St H A X) : Prop := Tr n σ.p s ∧ (L < n → s.F = σ.p.F) ∧ ∀ a c,
  ‖σ.v a c (s.F - s.Fc σ.p.s) - ∑ j ∈ range (min n L), σ.Γ c j • σ.p.w a (bz (πs q σ.p j) • σ.p.kc σ.p.s)‖ ≤ (min n L : ℕ) * (B1 m BS BC B0 - BS)
def wrong (n : ℕ) (σ : Sig H A T m U C X) (s : St H A X) : Prop := n < L ∧ s.b σ.p.s ≠ πs q σ.p n
def Zr (j n : ℕ) (ω : Win H A T m U C X) (s : St H A X) : Prop := ∀ c, ‖(ω.σ.vx c - ω.z c - ω.σ.Γ c j • ω.th) s.F‖ ≤ (min n L : ℕ) * (m * (3 * B0))
def windowReadsBit (j n : ℕ) (ω : Win H A T m U C X) (s : St H A X) : Prop := Zr L B0 j n ω s ∧ (n ≤ j → ‖ω.th s.F‖ ≤ n * (m * B0)) ∧
  (j < n → ‖ω.th s.F - bz (s.b ω.σ.p.s) • half‖ ≤ n * (m * B0) + B1 m BS BC B0)
def windowReadsFlip (j n : ℕ) (ω : Win H A T m U C X) (s : St H A X) : Prop := Zr L B0 j n ω s ∧ (L < n → s.F = ω.σ.p.F) ∧
  ‖ω.th s.F - bz (!πs q ω.σ.p j) • half‖ ≤ (min n L : ℕ) * (m * B0) + B1 m BS BC B0
/-- skip test: reads Pub and Gamma only -/
def Ks (ρ : ℝ) (p : Pub H A T m U X) (Γ : C → ℕ → ℤ) : Prop := (∃ j < L, 2 * ρ < ‖p.x (p.eh j - bz (p.π j) • p.k)‖) ∧
  ∀ c, ‖∑ j ∈ range L, Γ c j • p.x (p.eh j - bz (p.π j) • p.k)‖ ≤ ρ
abbrev Rest (H A T : Type) [AddCommGroup H] [AddCommGroup A] [SeminormedAddCommGroup T] (m : ℕ) (U C X : Type) :=
  Pub H A T m U X × (A →+ T) × (C → A →+ T) × (C → ℕ → ℤ)
def rest (j : ℕ) (ω : Win H A T m U C X) : Rest H A T m U C X := (ω.σ.p, ω.th, ω.z, fun c => Function.update (ω.σ.Γ c) j 0)
/-- window test: reads Pub, th, z, Gamma without row j, and row j -/
def Kw (ρ : ℝ) (j : ℕ) (r : Rest H A T m U C X) (γ : C → ℤ) : Prop := 2 * ρ < ‖r.1.x (r.1.eh j - bz (r.1.π j) • r.1.k) - r.2.1 r.1.F‖ ∧
  ∀ c, ‖gap r.1.x (r.2.2.1 c) r.1.eh r.1.k r.1.π (r.2.2.2 c) L r.1.F + γ c • (r.1.x (r.1.eh j - bz (r.1.π j) • r.1.k) - r.2.1 r.1.F)‖ ≤ ρ
/-- a freed world: data Y, independent uniform coins -/
structure Free (Y : Type) where
  (n : ℕ) (μ : Fin n → ℝ) (μ0 : ∀ i, 0 ≤ μ i) (μ1 : ∑ i, μ i ≤ 1) (f : Fin n → Y)
noncomputable def Free.P {Y Ω : Type} [Fintype Ω] (w : Free Y) (E : Y → Ω → Prop) : ℝ := ∑ i, w.μ i * Walk.av fun ω => if E (w.f i) ω then 1 else 0
theorem Free.le {Y Ω : Type} [Fintype Ω] (w : Free Y) (E : Y → Ω → Prop) (b : ℝ) (b0 : 0 ≤ b)
    (h : ∀ y, (Walk.av fun ω => if E y ω then (1:ℝ) else 0) ≤ b) : w.P E ≤ b := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (w.μ0 i)).trans ?_
  rw [← sum_mul]; nlinarith [w.μ1]
def gm (ω : C → Fin L → Walk.Coin) (c : C) (j : ℕ) : ℤ := if h : j < L then Walk.cb (ω c ⟨j, h⟩) else 0
theorem wHalfs (ρ : ℝ) (w : Free (Pub H A T m U X)) : w.P (fun p ω => Ks L ρ p (gm (C := C) L ω)) ≤ (1/2)^Fintype.card C := by
  refine w.le _ _ (by positivity) fun p => ?_
  by_cases h : ∃ j < L, 2 * ρ < ‖p.x (p.eh j - bz (p.π j) • p.k)‖
  · obtain ⟨j, hj, h⟩ := h
    refine le_trans (Walk.av_mono fun ω => ?_) (Walk.half_all (fun i : Fin L => p.x (p.eh i - bz (p.π i) • p.k)) (fun _ : C => 0) ρ ⟨j, hj⟩ h)
    split_ifs with a b
    · exact le_rfl
    · refine absurd (fun c => ?_) b
      have := a.2 c
      rw [sum_range] at this; simpa only [gm, Fin.is_lt, dite_true, zero_add] using this
    · norm_num
    · exact le_rfl
  · simp only [Ks, h, false_and, ite_false, Walk.av_const]; positivity
theorem wHalfw (ρ : ℝ) (j : ℕ) (w : Free (Rest H A T m U C X)) :
    w.P (fun r (ω : C → Fin 1 → Walk.Coin) => Kw L ρ j r fun c => Walk.cb (ω c 0)) ≤ (1/2)^Fintype.card C := by
  refine w.le _ _ (by positivity) fun r => ?_
  by_cases h : 2 * ρ < ‖r.1.x (r.1.eh j - bz (r.1.π j) • r.1.k) - r.2.1 r.1.F‖
  · refine le_trans (Walk.av_mono fun ω => ?_) (Walk.half_all (fun _ : Fin 1 => r.1.x (r.1.eh j - bz (r.1.π j) • r.1.k) - r.2.1 r.1.F)
      (fun c : C => gap r.1.x (r.2.2.1 c) r.1.eh r.1.k r.1.π (r.2.2.2 c) L r.1.F) ρ 0 h)
    split_ifs with a b
    · exact le_rfl
    · exact absurd (fun c => by rw [Fin.sum_univ_one]; exact a.2 c) b
    · norm_num
    · exact le_rfl
  · simp only [Kw, h, false_and, ite_false, Walk.av_const]; positivity

variable {g L q BS BC B0 Rr half Ram Tr} {t : ℕ}
theorem selc (p : Pub H A T m U X) (s : St H A X) : (if p.s then Eh g (p.Rc true) (p.kc true) (s.E true) (s.b true) else
    Eh g (p.Rc false) (p.kc false) (s.E false) (s.b false)) = Eh g (p.Rc p.s) (p.kc p.s) (s.E p.s) (s.b p.s) := by cases p.s <;> rfl
theorem kZ {j n ω s s'} (a : Aw g L q BS BC B0 Rr half j (ω : Win H A T m U C X)) (st : Step g L Ram n ω.σ.p s s') (i : Zr L B0 j n ω s) :
    Zr L B0 j (n+1) ω s' := fun c => by
  have i := i c
  by_cases h : n < L
  · have := loc g (zero_msg g (ω.σ.Γ c) j n (a.1.1.γ c j) (a.1.1.vx c n h) ((a.2 n h).2 c) (a.2 n h).1) s.F 0 (col g ω.σ.p s') ((congrArg _ (sub_zero _)).trans_le i)
    rw [(st.2.1 h).1, min_eq_left (by omega : n + 1 ≤ L)]; rw [min_eq_left h.le] at this
    simp only [AddMonoidHom.zero_apply, add_zero, sub_zero] at this; push_cast; linarith
  · rw [(st.2.2.1 (by omega)).1, min_eq_right (by omega)]; rwa [min_eq_right (by omega)] at i
theorem kF {n p s s'} (st : Step g L Ram n (p : Pub H A T m U X) s s') (i : L < n → s.F = p.F) (h : L < n + 1) : s'.F = p.F := by
  by_cases e : n = L
  · exact st.2.2.2.1 e
  · rw [(st.2.2.1 (by omega)).1, i (by omega)]
theorem kT {j n ω s s'} (a : Aw g L q BS BC B0 Rr half j (ω : Win H A T m U C X)) (st : Step g L Ram n ω.σ.p s s') (h : n < L) (e : n ≠ j)
    (c : T) (b : ℝ) (i : ‖ω.th s.F - c‖ ≤ b) : ‖ω.th s'.F - c‖ ≤ b + m * B0 := by
  have := loc g (a.2 n h).1 s.F c (col g ω.σ.p s') i
  rw [(st.2.1 h).1]; simpa [e] using this

/-- window case: th and z planted together, ONE pass over steps 1..L+1. -/
theorem windowP (p : Par m L t q BS BC B0 Rr) (hh : q / 2 - 1/2 ≤ ‖half‖) (j : ℕ) (hj : j < L) (md : ℕ → Law (Win H A T m U C X × St H A X × St H A X))
    {e1 e2 : ℝ} (ext : ∀ n, (md n).P (fun o => o.1.σ.p.acc ∧ ¬ Step g L Ram n o.1.σ.p o.2.1 o.2.2) ≤ e1)
    (h1 : Hop md e2 fun n ω s => Aw g L q BS BC B0 Rr half j ω ∧ ¬ windowReadsBit L BS BC B0 half j n ω s)
    (h2 : Hop md e2 fun n ω s => Aw g L q BS BC B0 Rr half j ω ∧ windowReadsFlip L q BS BC B0 half j n ω s) :
    (md j).P (fun o => Aw g L q BS BC B0 Rr half j o.1 ∧ wrong L q j o.1.σ o.2.2) ≤
      (md L).P (fun o => Kw L (Rr + L * B1 m BS BC B0) j (rest j o.1) fun c => o.1.σ.Γ c j) + ((L + 1) * e1 + L * e2) := by
  have ex : ∀ n, (md n).P (fun o => Aw g L q BS BC B0 Rr half j o.1 ∧ ¬ (fun n (ω : Win H A T m U C X) => Step g L Ram n ω.σ.p) n o.1 o.2.1 o.2.2) ≤ e1 :=
    fun n => ((md n).mono fun o h => ⟨(h.1.1.1.nx h.1.1.2.1).1, h.2⟩).trans (ext n)
  have a := slide0 ex h1 j (fun ω s s' a st => ⟨fun c => by simp [(st.1 rfl).1], fun _ => by simp [(st.1 rfl).1], fun h => by omega⟩)
    fun n hn ω s s' a st i => ⟨kZ a st i.1, fun h => by
      have := kT a st (by omega) (by omega) 0 _ ((congrArg _ (sub_zero _)).trans_le (i.2.1 hn))
      rw [sub_zero] at this; push_cast; linarith, fun h => by
      obtain rfl : n = j := by omega
      obtain ⟨-, x1, -, x2, x3, x4⟩ := a.1.1.nx a.1.2.1
      have := loc_win g (by simpa using (a.2 n hj).1) s.F (col g ω.σ.p s') (s'.b ω.σ.p.s) (i.2.1 le_rfl)
        ((valid_step_x g p.S x1 x2 _ _ _ _ (selc _ _) x3 x4).trans (le_B1 p.m1 p.S p.C (zero_le_one.trans p.O)))
      rw [(st.2.1 hj).1]; push_cast; linarith⟩
  have b := carry ex h2 j (L - j) fun n h _ ω s s' a st i => ⟨kZ a st i.1, kF st i.2.1, by
    have i := i.2.2
    by_cases c : n < L
    · have := kT a st c (by omega) _ _ i
      rw [min_eq_left c.le] at this; rw [min_eq_left (by omega : n + 1 ≤ L)]; push_cast; linarith
    · rw [(st.2.2.1 (by omega)).1, min_eq_right (by omega)]; rwa [min_eq_right (by omega)] at i⟩
  rw [show j + (L - j) = L by omega, Nat.cast_sub hj.le] at b
  have c := (md j).cov (fun o => Aw g L q BS BC B0 Rr half j o.1 ∧ wrong L q j o.1.σ o.2.2)
    (fun o => Aw g L q BS BC B0 Rr half j o.1 ∧ ¬ windowReadsBit L BS BC B0 half j (j+1) o.1 o.2.2)
    (fun o => Aw g L q BS BC B0 Rr half j o.1 ∧ windowReadsFlip L q BS BC B0 half j (j+1) o.1 o.2.2) fun o h => by
      by_cases i : windowReadsBit L BS BC B0 half j (j+1) o.1 o.2.2
      · refine .inr ⟨h.1, i.1, fun _ => by omega, ?_⟩
        rw [min_eq_left (by omega : j + 1 ≤ L), ← Bool.eq_not.2 h.2.2]; exact i.2.2 (by omega)
      · exact .inl ⟨h.1, i⟩
  have d := (md L).mono (E := fun o => Aw g L q BS BC B0 Rr half j o.1 ∧ windowReadsFlip L q BS BC B0 half j (L+1) o.1 o.2.2)
    (F := fun o => Kw L (Rr + L * B1 m BS BC B0) j (rest j o.1) fun c => o.1.σ.Γ c j) fun o ⟨a, z, f, i⟩ => by
      unfold Zr at z
      rw [f (by omega), min_eq_right (by omega)] at z i
      have k := (a.1.1.nx a.1.2.1).2.2.1
      have w : rd q (o.1.σ.p.x (o.1.σ.p.eh j)) ≠ !πs q o.1.σ.p j := by simp [πs]
      refine ⟨(window_loc (v := 0) (v0 := 0) p hh k (fun _ => 0) j hj _ o.1.σ.p.π _ _ w i (by have := p.O; simp; positivity)).1,
        fun c => (window_loc p hh k _ j hj _ _ _ _ w i (z c)).2.2 (a.1.2.2.2 c)⟩
  linarith

theorem nChain {a b c d e f p n h w s : ℝ} (h1 : a ≤ b + p) (h2 : b ≤ c + d) (h3 : c ≤ e + s) (h4 : e ≤ f + h) (h5 : f ≤ w) (h6 : d ≤ n) :
    a ≤ p + n + h + w + s := by linarith
set_option maxHeartbeats 500000 in
/-- **Pr F\* is bounded.** Tn+1 = T steps. -/
theorem Fstar (p : Par m L t q BS BC B0 Rr) (hh : q / 2 - 1/2 ≤ ‖half‖) (Tn : ℕ) (hT : L ≤ Tn) (e1 e2 ν hp hf : ℝ)
    (base : Law (Sig H A T m U C X)) (md : ℕ → Law (Sig H A T m U C X × St H A X × St H A X))
    (mw : ℕ → ℕ → Law (Win H A T m U C X × St H A X × St H A X)) (fs : Free (Pub H A T m U X)) (fw : ℕ → Free (Rest H A T m U C X))
    -- stack and RAM: an abstract deterministic invariant
    (t0 : ∀ p s s', Ram 0 p s s' → Tr 0 p s)
    (t1 : ∀ n p s s', Step g L Ram n p s s' → Tr n p s → (n < L → s'.b p.s = πs q p n) → Tr (n+1) p s')
    (t2 : ∀ p s, p.v1 → ¬ p.skip → Tr (Tn+1) p s → p.v0 ∧ p.ks = p.kc p.s ∧ p.Fs = s.Fc p.s)
    -- noise
    (n0 : base.P (fun σ => σ.p.v1 ∧ ¬ Good g L q BS BC B0 half σ) ≤ ν) (n1 : ∀ j < L, (mw j j).P (fun o => ¬ GoodW g L B0 j o.1) ≤ ν)
    -- accepted outputs make a valid step
    (x0 : ∀ n, (md n).P (fun o => o.1.p.acc ∧ ¬ Step g L Ram n o.1.p o.2.1 o.2.2) ≤ e1)
    (x1 : ∀ j < L, ∀ n, (mw j n).P (fun o => o.1.σ.p.acc ∧ ¬ Step g L Ram n o.1.σ.p o.2.1 o.2.2) ≤ e1)
    -- hop condition, explicit events
    (hs : Hop md e2 fun n σ s => As g L q BS BC B0 half σ ∧ ¬ Is L BS BC B0 n σ s)
    (hn : Hop md e2 fun n σ s => An g L q BS BC B0 Rr half σ ∧ ¬ In L q BS BC B0 Tr n σ s)
    (h1 : ∀ j < L, Hop (mw j) e2 fun n ω s => Aw g L q BS BC B0 Rr half j ω ∧ ¬ windowReadsBit L BS BC B0 half j n ω s)
    (h2 : ∀ j < L, Hop (mw j) e2 fun n ω s => Aw g L q BS BC B0 Rr half j ω ∧ windowReadsFlip L q BS BC B0 half j n ω s)
    (bs : base.P (fun σ => As g L q BS BC B0 half σ ∧ ¬ ∀ c, ‖σ.vx c σ.p.F‖ ≤ L * B1 m BS BC B0) ≤
      (md L).P (fun o => As g L q BS BC B0 half o.1 ∧ ¬ ∀ c, ‖o.1.vx c o.1.p.F‖ ≤ L * B1 m BS BC B0) + e2)
    (bn : base.P (fun σ => An g L q BS BC B0 Rr half σ ∧ ¬ Ok L q BS BC B0 σ) ≤
      (md Tn).P (fun o => An g L q BS BC B0 Rr half o.1 ∧ ¬ Ok L q BS BC B0 o.1) + e2)
    -- LWE: plant th, z in mode j (event of (Sig,S_j)); free v, v^x, v^z (events typed without them)
    (pl : ∀ j < L, (md j).P (fun o => An g L q BS BC B0 Rr half o.1 ∧ wrong L q j o.1 o.2.2) ≤
      (mw j j).P (fun o => An g L q BS BC B0 Rr half o.1.σ ∧ wrong L q j o.1.σ o.2.2) + hp)
    (f0 : base.P (fun σ => Ks L (Rr + L * B1 m BS BC B0) σ.p σ.Γ) ≤ fs.P (fun p ω => Ks L (Rr + L * B1 m BS BC B0) p (gm (C := C) L ω)) + hf)
    (f1 : ∀ j < L, (mw j L).P (fun o => Kw L (Rr + L * B1 m BS BC B0) j (rest j o.1) fun c => o.1.σ.Γ c j) ≤
      (fw j).P (fun r (ω : C → Fin 1 → Walk.Coin) => Kw L (Rr + L * B1 m BS BC B0) j r fun c => Walk.cb (ω c 0)) + hf) :
    base.P (fun σ => readerGapSmall L Rr σ ∧ ¬ Ok L q BS BC B0 σ) ≤
      ((L + 1)^2 + (Tn + 1)) * e1 + (L^2 + L + 1 + (Tn + 1)) * e2 + L * hp + (L + 1) * (hf + ν + (1/2)^Fintype.card C) := by
  have B0' : 0 ≤ L * B1 m BS BC B0 := by have := p.S; have := p.C; have := p.O; unfold B1; positivity
  have a := slide0 (md := md) (A := As g L q BS BC B0 half) (I := Is L BS BC B0) (Sp := fun n σ => Step g L Ram n σ.p) (fun n => ((md n).mono fun o h => ⟨h.1.2.2, h.2⟩).trans (x0 n)) hs L
    (fun σ s s' a st => ⟨fun c => by simp [(st.1 rfl).1], fun h => by omega⟩) fun n _ σ s s' a st i => ⟨fun c => by
      have i := i.1 c
      by_cases h : n < L
      · rw [min_eq_left h.le] at i
        rw [(st.2.1 h).1, min_eq_left (by omega : n + 1 ≤ L)]
        exact loc_skip g p (a.1.sk a.2.1).1 (a.1.γ c n) (a.1.vx c n h) _ _ n i
      · rw [(st.2.2.1 (by omega)).1, min_eq_right (by omega)]; rwa [min_eq_right (by omega)] at i, kF st i.2⟩
  have a' := (md L).mono (E := fun o => As g L q BS BC B0 half o.1 ∧ ¬ ∀ c, ‖o.1.vx c o.1.p.F‖ ≤ L * B1 m BS BC B0)
    (F := fun o => As g L q BS BC B0 half o.1 ∧ ¬ Is L BS BC B0 (L+1) o.1 o.2.2) fun o h => ⟨h.1, fun i => h.2 fun c => by
      have := i.1 c; rwa [i.2 (by omega), min_eq_right (by omega)] at this⟩
  have b := slide (md := md) (A := An g L q BS BC B0 Rr half) (I := In L q BS BC B0 Tr) (Sp := fun n σ => Step g L Ram n σ.p) (bad := wrong L q)
    (fun n => ((md n).mono fun o h => ⟨(h.1.1.nx h.1.2.1).1, h.2⟩).trans (x0 n)) hn Tn
    (fun σ s s' a st => ⟨t0 _ _ _ st.2.2.2.2, fun h => by omega, fun _ c => by simp [(st.1 rfl).1, (st.1 rfl).2]⟩) fun n _ σ s s' a st i => by
      by_cases w : wrong L q n σ s'
      · exact .inr w
      have w' : n < L → s'.b σ.p.s = πs q σ.p n := fun h => by by_contra c; exact w ⟨h, c⟩
      refine .inl ⟨t1 _ _ _ _ st i.1 w', kF st i.2.1, fun u c => ?_⟩
      have i := i.2.2 u c
      by_cases h : n < L
      · rw [min_eq_left h.le] at i
        rw [(st.2.1 h).1, (st.2.1 h).2, min_eq_left (by omega : n + 1 ≤ L), sum_range_succ, ← w' h]
        exact loc_main g p (a.1.nw a.2.1 u).1 (a.1.nw a.2.1 u).2.2 (a.1.γ c n) (a.1.v u c n h) _ _ _ _ (selc _ _) _ _ _ n i
      · rw [(st.2.2.1 (by omega)).1, (st.2.2.1 (by omega)).2, min_eq_right (by omega)]; rwa [min_eq_right (by omega)] at i
  have b' := (md Tn).mono (E := fun o => An g L q BS BC B0 Rr half o.1 ∧ ¬ Ok L q BS BC B0 o.1)
    (F := fun o => An g L q BS BC B0 Rr half o.1 ∧ ¬ In L q BS BC B0 Tr (Tn+1) o.1 o.2.2) fun o h => ⟨h.1, fun i => h.2 (by
      obtain ⟨r1, r2, r3⟩ := t2 _ _ h.1.2.2.1 h.1.2.1 i.1
      refine ⟨r1, fun u c => ?_⟩
      have k := i.2.2 u c
      rw [i.2.1 (by omega), min_eq_right (by omega)] at k
      rw [r2, r3]; exact main_end p.S (h.1.1.nw h.1.2.1 u).2.1 _ (h.1.1.γ c) _ _ _ _ _ _ k)⟩
  have c : ∑ n ∈ range (Tn+1), (md n).P (fun o => An g L q BS BC B0 Rr half o.1 ∧ wrong L q n o.1 o.2.2) ≤
      L * (hp + ν + hf + (1/2)^Fintype.card C + ((L + 1) * e1 + L * e2)) := by
    rw [← sum_subset (f := fun n => (md n).P fun o => An g L q BS BC B0 Rr half o.1 ∧ wrong L q n o.1 o.2.2) (range_subset_range.2 (by omega : L ≤ Tn + 1)) fun n _ h => by
      simp only [wrong, mem_range.not.1 h, false_and, and_false, Law.emp]]
    refine (sum_le_card_nsmul _ _ (hp + ν + hf + (1/2)^Fintype.card C + ((L + 1) * e1 + L * e2)) fun j hj => ?_).trans (by rw [card_range, nsmul_eq_mul])
    have hj := mem_range.1 hj
    have := (mw j j).cov (fun o => An g L q BS BC B0 Rr half o.1.σ ∧ wrong L q j o.1.σ o.2.2)
      (fun o => Aw g L q BS BC B0 Rr half j o.1 ∧ wrong L q j o.1.σ o.2.2) (fun o => ¬ GoodW g L B0 j o.1) fun o h => (Classical.em (GoodW g L B0 j o.1)).imp (fun c => ⟨⟨h.1, c⟩, h.2⟩) id
    exact nChain (pl j hj) this (windowP p hh j hj (mw j) (x1 j hj) (h1 j hj) (h2 j hj)) (f1 j hj) (wHalfw L (Rr + L * B1 m BS BC B0) j (fw j)) (n1 j hj)
  have d1 := base.cov (fun σ => readerGapSmall L Rr σ ∧ ¬ Ok L q BS BC B0 σ)
    (fun σ => (σ.p.v1 ∧ ¬ Good g L q BS BC B0 half σ) ∨ (An g L q BS BC B0 Rr half σ ∧ ¬ Ok L q BS BC B0 σ))
    (fun σ => (As g L q BS BC B0 half σ ∧ ¬ ∀ c, ‖σ.vx c σ.p.F‖ ≤ L * B1 m BS BC B0) ∨ Ks L (Rr + L * B1 m BS BC B0) σ.p σ.Γ) fun σ ⟨u, no⟩ => by
      by_cases G : Good g L q BS BC B0 half σ
      swap; · exact .inl (.inl ⟨u.1, G⟩)
      by_cases k : σ.p.skip
      swap; · exact .inl (.inr ⟨⟨G, k, u⟩, no⟩)
      obtain ⟨s1, s2, s3, s4⟩ := G.sk k
      by_cases z : ∀ c, ‖σ.vx c σ.p.F‖ ≤ L * B1 m BS BC B0
      swap; · exact .inr (.inl ⟨⟨G, k, s3.resolve_left fun e => z fun c => by simpa [e] using B0'⟩, z⟩)
      refine .inr (.inr ⟨?_, fun c => (skip g p hh s1 s2 (G.γ c) (G.vx c) σ.p.eh σ.p.eh σ.p.π).2.1 _ (z c) (u.2 c)⟩)
      by_contra nb
      have e : ∀ j < L, πs q σ.p j = σ.p.π j := fun j hj => by
        by_contra c
        exact nb ⟨j, hj, ((skip g (v := (0 : A →+ T)) (γ := fun _ => 0) (J := σ.p.J) p hh s1 s2 (by simp) (fun _ _ _ => by simp; linarith [p.O]) σ.p.eh σ.p.eh σ.p.π).2.2 j c).2⟩
      obtain ⟨r1, r2, r3⟩ := s4 e
      refine no ⟨r1, fun u c => ?_⟩
      have k : gap (σ.p.w u) (σ.v u c) σ.p.eh σ.p.k (πs q σ.p) (σ.Γ c) L σ.p.F = gap (σ.p.w u) (σ.v u c) σ.p.eh σ.p.k σ.p.π (σ.Γ c) L σ.p.F :=
        congrArg (· - σ.v u c σ.p.F) (sum_congr rfl fun j hj => by rw [e j (mem_range.1 hj)])
      rw [r2, r3, k, sub_self, norm_zero]; exact B0'
  have d2 := base.cov _ (fun σ => σ.p.v1 ∧ ¬ Good g L q BS BC B0 half σ) (fun σ => An g L q BS BC B0 Rr half σ ∧ ¬ Ok L q BS BC B0 σ) fun _ h => h
  have d3 := base.cov _ (fun σ => As g L q BS BC B0 half σ ∧ ¬ ∀ c, ‖σ.vx c σ.p.F‖ ≤ L * B1 m BS BC B0)
    (fun σ => Ks L (Rr + L * B1 m BS BC B0) σ.p σ.Γ) fun _ h => h
  have := wHalfs (C := C) L (Rr + L * B1 m BS BC B0) fs
  exact (d1.trans (add_le_add (d2.trans (add_le_add n0 (bn.trans (add_le_add (b'.trans (b.trans (add_le_add le_rfl c))) le_rfl))))
    (d3.trans (add_le_add (bs.trans (add_le_add (a'.trans a) le_rfl)) (f0.trans (add_le_add this le_rfl)))))).trans (le_of_eq (by ring))

/-- link: World.F (hypothesis hFbound of Join.mainHops) IS the left side of Fstar when η_x, y, eps_i are the gaps. -/
theorem link {qq l t' : ℕ} [NeZero qq] [NeZero l] (W : Join.World qq l t') (σ : Fin W.n → Sig H A (AddCircle (qq:ℝ)) m (Fin (14 * l)) (Fin l) X)
    (v0 : ∀ ω, W.v0 ω ↔ (σ ω).p.v0) (v1 : ∀ ω, W.v1 ω ↔ (σ ω).p.v1)
    (η : ∀ ω c, Walk.emb qq (W.η ω 0 c) = gap (σ ω).p.x ((σ ω).vx c) (σ ω).p.eh (σ ω).p.k (σ ω).p.π ((σ ω).Γ c) L (σ ω).p.F)
    (y : ∀ ω a c, Walk.emb qq (W.y ω a c) = gap ((σ ω).p.w a) ((σ ω).v a c) (σ ω).p.eh (σ ω).p.k (σ ω).p.π ((σ ω).Γ c) L (σ ω).p.F)
    (e : ∀ ω a c, Walk.emb qq (W.e0 ω a c) = gap ((σ ω).p.w a) ((σ ω).v a c) (σ ω).p.eh (σ ω).p.ks (πs q (σ ω).p) ((σ ω).Γ c) L (σ ω).p.Fs) :
    W.F Rr (L * B1 m BS BC B0) = (fin W.μ W.μ0 σ).P fun σ => readerGapSmall L Rr σ ∧ ¬ Ok L q BS BC B0 σ := by
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  refine @if_congr _ _ _ _ (propDecidable _) _ _ _ _ ?_ rfl rfl
  simp only [readerGapSmall, Ok, Walk.Box, ← Walk.norm_emb, Matrix.sub_apply, map_sub, η, y, e, v0, v1, and_assoc]

/-- tally of the error terms: elo, ehi of mainHops_closed plus Fstar's bound; L ≥ 2. -/
theorem tally (L T u u' t : ℕ) (hL : 2 ≤ L) (hu : 1 ≤ u') :
    (L + 1)^2 + T ≤ 3 * L^2 + T ∧ L^2 + L + 1 + T ≤ 3 * L^2 + T ∧
    (1 + t + u' * (1 + t)) + (u' * (1 + t) + (2 * t + 1)) + (L * (1 + u') + (L + 1) * (u' * (u + t + 1))) ≤ (L + 4) * ((u' + 1) * (u + t + 2)) :=
  ⟨by nlinarith, by nlinarith, le_trans (le_of_eq (by ring)) (counts L u u' t 0 hu).1⟩

variable (g L q BS BC B0 Rr half) in
/-- the hypotheses of Fstar, bundled -/
structure Hyp (Tn : ℕ) (e1 e2 ν hp hf : ℝ) (base : Law (Sig H A T m U C X)) where
    (Ram : ℕ → Pub H A T m U X → St H A X → St H A X → Prop) (Tr : ℕ → Pub H A T m U X → St H A X → Prop)
    (md : ℕ → Law (Sig H A T m U C X × St H A X × St H A X))
    (mw : ℕ → ℕ → Law (Win H A T m U C X × St H A X × St H A X)) (fs : Free (Pub H A T m U X)) (fw : ℕ → Free (Rest H A T m U C X))
    -- stack and RAM: an abstract deterministic invariant
    (t0 : ∀ p s s', Ram 0 p s s' → Tr 0 p s)
    (t1 : ∀ n p s s', Step g L Ram n p s s' → Tr n p s → (n < L → s'.b p.s = πs q p n) → Tr (n+1) p s')
    (t2 : ∀ p s, p.v1 → ¬ p.skip → Tr (Tn+1) p s → p.v0 ∧ p.ks = p.kc p.s ∧ p.Fs = s.Fc p.s)
    -- noise
    (n0 : base.P (fun σ => σ.p.v1 ∧ ¬ Good g L q BS BC B0 half σ) ≤ ν) (n1 : ∀ j < L, (mw j j).P (fun o => ¬ GoodW g L B0 j o.1) ≤ ν)
    -- accepted outputs make a valid step
    (x0 : ∀ n, (md n).P (fun o => o.1.p.acc ∧ ¬ Step g L Ram n o.1.p o.2.1 o.2.2) ≤ e1)
    (x1 : ∀ j < L, ∀ n, (mw j n).P (fun o => o.1.σ.p.acc ∧ ¬ Step g L Ram n o.1.σ.p o.2.1 o.2.2) ≤ e1)
    -- hop condition, explicit events
    (hs : Hop md e2 fun n σ s => As g L q BS BC B0 half σ ∧ ¬ Is L BS BC B0 n σ s)
    (hn : Hop md e2 fun n σ s => An g L q BS BC B0 Rr half σ ∧ ¬ In L q BS BC B0 Tr n σ s)
    (h1 : ∀ j < L, Hop (mw j) e2 fun n ω s => Aw g L q BS BC B0 Rr half j ω ∧ ¬ windowReadsBit L BS BC B0 half j n ω s)
    (h2 : ∀ j < L, Hop (mw j) e2 fun n ω s => Aw g L q BS BC B0 Rr half j ω ∧ windowReadsFlip L q BS BC B0 half j n ω s)
    (bs : base.P (fun σ => As g L q BS BC B0 half σ ∧ ¬ ∀ c, ‖σ.vx c σ.p.F‖ ≤ L * B1 m BS BC B0) ≤
      (md L).P (fun o => As g L q BS BC B0 half o.1 ∧ ¬ ∀ c, ‖o.1.vx c o.1.p.F‖ ≤ L * B1 m BS BC B0) + e2)
    (bn : base.P (fun σ => An g L q BS BC B0 Rr half σ ∧ ¬ Ok L q BS BC B0 σ) ≤
      (md Tn).P (fun o => An g L q BS BC B0 Rr half o.1 ∧ ¬ Ok L q BS BC B0 o.1) + e2)
    -- LWE: plant th, z in mode j (event of (Sig,S_j)); free v, v^x, v^z (events typed without them)
    (pl : ∀ j < L, (md j).P (fun o => An g L q BS BC B0 Rr half o.1 ∧ wrong L q j o.1 o.2.2) ≤
      (mw j j).P (fun o => An g L q BS BC B0 Rr half o.1.σ ∧ wrong L q j o.1.σ o.2.2) + hp)
    (f0 : base.P (fun σ => Ks L (Rr + L * B1 m BS BC B0) σ.p σ.Γ) ≤ fs.P (fun p ω => Ks L (Rr + L * B1 m BS BC B0) p (gm (C := C) L ω)) + hf)
    (f1 : ∀ j < L, (mw j L).P (fun o => Kw L (Rr + L * B1 m BS BC B0) j (rest j o.1) fun c => o.1.σ.Γ c j) ≤
      (fw j).P (fun r (ω : C → Fin 1 → Walk.Coin) => Kw L (Rr + L * B1 m BS BC B0) j r fun c => Walk.cb (ω c 0)) + hf)
variable (L q) in
structure Lnk {qq l t' : ℕ} [NeZero qq] [NeZero l] (W : Join.World qq l t') (σ : Fin W.n → Sig H A (AddCircle (qq:ℝ)) m (Fin (14 * l)) (Fin l) X) : Prop where
    (v0 : ∀ ω, W.v0 ω ↔ (σ ω).p.v0) (v1 : ∀ ω, W.v1 ω ↔ (σ ω).p.v1)
    (η : ∀ ω c, Walk.emb qq (W.η ω 0 c) = gap (σ ω).p.x ((σ ω).vx c) (σ ω).p.eh (σ ω).p.k (σ ω).p.π ((σ ω).Γ c) L (σ ω).p.F)
    (y : ∀ ω a c, Walk.emb qq (W.y ω a c) = gap ((σ ω).p.w a) ((σ ω).v a c) (σ ω).p.eh (σ ω).p.k (σ ω).p.π ((σ ω).Γ c) L (σ ω).p.F)
    (e : ∀ ω a c, Walk.emb qq (W.e0 ω a c) = gap ((σ ω).p.w a) ((σ ω).v a c) (σ ω).p.eh (σ ω).p.ks (πs q (σ ω).p) ((σ ω).Γ c) L (σ ω).p.Fs)

/-- **The oracle-free recursion with F* discharged**: B = L B1, R = 4 r_1, T = Tn+1. -/
theorem mainHops_closed {qq l t' : ℕ} [NeZero qq] [NeZero l] (Wb Tn : ℕ) (hT : L ≤ Tn) (r : ℕ → ℝ)
    (hr : ∀ i, r i = (Wb + 2 - i) * (√((14 * l : ℕ) : ℝ) * (L * B1 m BS BC B0))) (par : Par m L (t' + 1) qq BS BC B0 (4 * r 1))
    (p : ℕ → ℝ) (W : ℕ → Join.World qq l t') (σ : ∀ i, Fin (W i).n → Sig H A (AddCircle (qq:ℝ)) m (Fin (14 * l)) (Fin l) X)
    (elo ehi e A' good e1 e2 ν hp hf : ℝ)
    (Hlo : ∀ i, 1 ≤ i → i ≤ Wb → (W i).lo (r i) ≤ p i + elo) (Hhi : ∀ i, 1 ≤ i → i ≤ Wb → p (i+1) ≤ (W i).hi (r (i+1)) + ehi)
    (lk : ∀ i, 1 ≤ i → i ≤ Wb → Lnk L qq (W i) (σ i))
    (hy : ∀ i, 1 ≤ i → i ≤ Wb → Hyp g L qq BS BC B0 (4 * r 1) (Walk.emb qq ((qq / 2 : ℕ) : ZMod qq)) Tn e1 e2 ν hp hf (fin (W i).μ (W i).μ0 (σ i)))
    (Top Bot : Join.World qq l t') (top : p (Wb+1) = Top.lo (r (Wb+1))) (hTop : ∀ ω, Top.v1 ω → Top.v0 ω ∧ Walk.Box qq (L * B1 m BS BC B0) (Top.e0 ω))
    (hA : A' ≤ (∑ ω, Top.μ ω * if Top.v1 ω then 1 else 0) + e)
    (bot : p 1 = Bot.lo (r 1)) (hG : (∑ ω, Bot.μ ω * if Bot.v0 ω then 1 else 0) ≤ good) :
    A' - good ≤ Wb * (elo + ehi + (((L + 1)^2 + (Tn + 1)) * e1 + (L^2 + L + 1 + (Tn + 1)) * e2 + L * hp + (L + 1) * (hf + ν + (1/2)^l)) + 2 * (1/2)^l) + e := by
  have hB : 0 < L * B1 m BS BC B0 := by
    have := par.S; have := par.C; have := par.O; have := par.m1; have := par.L1; unfold B1; positivity
  refine Join.mainHops Wb _ hB r hr par.q p W elo ehi _ e A' good Hlo Hhi (fun i a b => ?_) Top Bot top hTop hA bot hG
  have k := lk i a b
  have h := hy i a b
  have := Fstar par Join.half_norm Tn hT e1 e2 ν hp hf _ h.md h.mw h.fs h.fw h.t0 h.t1 h.t2 h.n0 h.n1 h.x0 h.x1 h.hs h.hn h.h1 h.h2 h.bs h.bn h.pl h.f0 h.f1
  rw [Fintype.card_fin] at this
  exact (link _ _ k.v0 k.v1 k.η k.y k.e).trans_le this

/-! An honest merge with noise-free planting meets the hypotheses of Fstar with every error zero. The fingerprint keeps each
column in a coordinate of its own, the selector picks child 1, whose payload bits are all 1, and the sentinels w are arbitrary. -/
namespace Honest
variable (g L) (x : H →+ T) (w : U → H →+ T) (kc : H)
def J (n : ℕ) (k : Fin m) : ℕ → H := Pi.single n (g.G k)
/-- the fingerprint dual for (y, γ) -/
def dual (y : H →+ T) (γ : ℕ → ℤ) : (ℕ → H) →+ T := ∑ n ∈ range L, γ n • y.comp (Pi.evalAddMonoidHom (fun _ => H) n)
def state (n : ℕ) : St H (ℕ → H) Unit := ⟨∑ j ∈ range (min n L), Pi.single j kc, fun _ => 0, fun _ => true, fun _ => 0, ()⟩
def pub : Pub H (ℕ → H) T m U Unit where
  eh _ := kc
  π _ := false
  F := (state L kc L).F
  Fs := 0
  k := 0
  ks := kc
  R := 0
  Cm := 0
  Rc c k := if c then 0 else - g.G k
  kc c := if c then 0 else kc
  J := J g
  s := false
  x := x
  w := w
  v0 := True
  v1 := True
  skip := False
  acc := True
  other := ()
def Γ (j : ℕ) : ℤ := if j = 0 then 1 else 0
def sig : Sig H (ℕ → H) T m U C Unit := ⟨pub g L x w kc, fun _ => Γ, fun a _ => dual L (w a) Γ, fun _ => dual L x Γ⟩
def win (j : ℕ) : Win H (ℕ → H) T m U C Unit :=
  ⟨sig g L x w kc, dual L x fun n => if n = j then 1 else 0, fun _ => dual L x (Function.update Γ j 0)⟩
noncomputable def pt {Y : Type} (y : Y) : Law Y := fin (n := 1) (fun _ => 1) (fun _ => zero_le_one) fun _ => y
theorem pt_P {Y : Type} (y : Y) (E : Y → Prop) : (pt y).P E = if E y then 1 else 0 := by simp [pt, fin]
theorem pt_zero {Y : Type} {y : Y} {E : Y → Prop} (h : ¬ E y) : (pt y).P E ≤ 0 := by rw [pt_P, if_neg h]
theorem dual_single (y : H →+ T) (γ : ℕ → ℤ) (n : ℕ) (hn : n < L) (v : H) : dual L y γ (Pi.single n v) = γ n • y v := by
  simp only [dual, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply]
  rw [sum_eq_single n (fun j _ h => by simp [Pi.single_eq_of_ne h]) (fun h => absurd (mem_range.2 hn) h), Pi.single_eq_same]
theorem planted (y : H →+ T) (γ : ℕ → ℤ) (n : ℕ) (hn : n < L) {B : ℝ} (hB : 0 ≤ B) : Pl g (dual L y γ) (J g n) (γ n • y) B :=
  fun k => by simpa [J, dual_single L y γ n hn] using hB
theorem dual_F (y : H →+ T) (γ : ℕ → ℤ) : dual L y γ (state L kc L).F = ∑ j ∈ range L, γ j • y kc := by
  simp only [state, min_self, map_sum]
  exact sum_congr rfl fun j hj => dual_single L y γ j (mem_range.1 hj) kc
theorem app_J (n : ℕ) (v : H) : app g (J g n) v = Pi.single n v := by
  ext j; by_cases h : j = n
  · subst h; simp [app, J, g.re]
  · simp [app, J, Pi.single_eq_of_ne h]
theorem app_neg (v : H) : app g (fun k => - g.G k) v = - v := by simp [app, g.re]
theorem app_zero (v : H) : app g (0 : Fin m → H) v = 0 := by simp [app]
theorem step (n : ℕ) : Step g L (fun n p s s' => p = pub g L x w kc ∧ s = state L kc n ∧ s' = state L kc (n+1)) n
    (pub g L x w kc) (state L kc n) (state L kc (n+1)) := by
  refine ⟨fun h => by simp [h, state], fun h => ⟨?_, fun c => ?_⟩, fun h => ?_, fun h => ?_, rfl, rfl, rfl⟩
  · have : col g (pub g L x w kc) (state L kc (n+1)) = kc := by
      simp [col, pub, state, Et, par, Eh, bz, app_neg, app_zero]
    rw [this]; show _ = _ + app g (J g n) kc
    simp [app_J, state, min_eq_left h.le, min_eq_left (show n + 1 ≤ L by omega), sum_range_succ]
  · show (0 : ℕ → H) = 0 + app g (J g n) _
    rw [app_J]; cases c
    · simp [pub, state, Et, app_neg]
    · simp [pub, state, Et, app]
  · simp [state, min_eq_right h, min_eq_right (show L ≤ n + 1 by omega)]
  · simp [h, pub, state]
variable {g L}
theorem good (p : Par m L t q BS BC B0 Rr) : Good g L q BS BC B0 (x kc) (sig (C := C) g L x w kc) := by
  have o : 0 ≤ B0 := zero_le_one.trans p.O
  have s := p.S
  have c := p.C
  refine ⟨fun _ j => ?_, fun a _ n h => planted g L _ _ n h o, fun _ n h => planted g L _ _ n h o, False.elim, fun _ => ?_, fun _ a => ?_⟩
  · show |Γ j| ≤ 1; unfold Γ; split <;> simp
  · simp [sig, pub, Pl, s, c]
  · simp [sig, pub, Pl, s, c]
/-- the hypotheses hold, for a world of mass 1 -/
noncomputable def hyp [Nonempty C] (p : Par m L t q BS BC B0 Rr) (Tn : ℕ) :
    Hyp g L q BS BC B0 Rr (x kc) Tn 0 0 0 0 0 (pt (sig (C := C) g L x w kc)) where
  Ram n p s s' := p = pub g L x w kc ∧ s = state L kc n ∧ s' = state L kc (n+1)
  Tr n p s := p = pub g L x w kc ∧ s = state L kc n
  md n := pt (sig g L x w kc, state L kc n, state L kc (n+1))
  mw j n := pt (win g L x w kc j, state L kc n, state L kc (n+1))
  fs := ⟨0, 0, fun _ => le_rfl, by simp, Fin.elim0⟩
  fw _ := ⟨0, 0, fun _ => le_rfl, by simp, Fin.elim0⟩
  t0 _ _ _ h := ⟨h.1, h.2.1⟩
  t1 _ _ _ _ h _ _ := ⟨h.2.2.2.2.1, h.2.2.2.2.2.2⟩
  t2 := by rintro _ _ _ _ ⟨rfl, rfl⟩; exact ⟨trivial, rfl, rfl⟩
  n0 := pt_zero fun h => h.2 (good x w kc p)
  n1 j _ := pt_zero fun h => h fun n hn =>
    ⟨planted g L _ _ n hn (zero_le_one.trans p.O), fun _ => planted g L _ _ n hn (zero_le_one.trans p.O)⟩
  x0 n := pt_zero fun h => h.2 (step g L x w kc n)
  x1 _ _ n := pt_zero fun h => h.2 (step g L x w kc n)
  hs n := by simp [pt_P]
  hn n := by simp [pt_P]
  h1 _ _ n := by simp [pt_P]
  h2 _ _ n := by simp [pt_P]
  bs := by simp [pt_P]
  bn := by simp [pt_P]
  pl _ _ := by simp [pt_P, win]
  f0 := by
    refine (pt_zero fun h => ?_).trans (by simp [Free.P])
    obtain ⟨⟨j, -, h1⟩, h2⟩ := h
    have h2 := h2 (Classical.arbitrary C)
    have L1 : 0 < L := by exact_mod_cast p.L1
    simp [sig, pub, Γ, L1] at h1 h2
    linarith [norm_nonneg (x kc)]
  f1 j hj := by
    refine (pt_zero fun h => ?_).trans (by simp [Free.P])
    have h1 := h.1
    have B0' : 0 ≤ L * B1 m BS BC B0 := by have := p.S; have := p.C; have := p.O; unfold B1; positivity
    simp [rest, win, sig, pub, dual_F, hj] at h1
    linarith [p.R]
/-- in that world the view is valid and the step is short, so the event that Fstar bounds is excluded by Ok alone -/
theorem short_step (hR : 0 ≤ Rr) : (pt (sig (C := C) g L x w kc)).P (readerGapSmall L Rr) = 1 := by
  rw [pt_P, if_pos]
  exact ⟨trivial, fun _ => by simpa [gap, sig, pub, dual_F] using hR⟩
/-- the world of mass 1 in which both views are valid and the walk stays at the origin -/
def world (qq l t' : ℕ) : Join.World qq l t' :=
  ⟨1, fun _ => 1, fun _ => zero_le_one, by simp, fun _ => True, fun _ => True, fun _ => 0, fun _ => 0, fun _ => 0⟩
section
variable {qq l t' : ℕ} [NeZero qq] [NeZero l]
theorem world_score {r : ℝ} (hr : 0 < r) : (world qq l t').lo r = 1 ∧ (world qq l t').hi r = 1 := by
  have one : Walk.gq qq l r (0 : Join.M qq (14 * l) l) = 1 := by
    rw [Walk.gq_eq]; exact Walk.short_vector_full l _ 0 hr le_rfl (by simpa using hr.le) _ (by simp)
  constructor <;> refine (Fin.sum_univ_one _).trans ?_ <;> simp [world, one, Walk.av_const]
theorem world_link (par : Par m L (t' + 1) qq BS BC B0 Rr) (x : H →+ AddCircle (qq:ℝ)) (w : Fin (14 * l) → H →+ AddCircle (qq:ℝ))
    (kc : H) (hk : x kc = Walk.emb qq ((qq / 2 : ℕ) : ZMod qq)) : Lnk L qq (world qq l t') fun _ => sig g L x w kc := by
  have rdk : rd qq (x kc) = true := by
    obtain ⟨a, b, c, -, -, -, h1, h2, h3, h4, h5, h6, h7, -, h8⟩ := par.facts
    have := Join.half_norm (q := qq); have := par.S; have := par.R
    rw [rd, decide_eq_true_eq, hk]; linarith
  refine ⟨fun _ => .rfl, fun _ => .rfl, ?_, ?_, ?_⟩
  · simp [world, gap, sig, pub, dual_F]
  · simp [world, gap, sig, pub, dual_F]
  · simp [world, gap, sig, pub, πs, rdk, bz]
/-- All hypotheses of mainHops_closed hold together, with A* of mass 1 and every error zero. -/
example (Wb Tn : ℕ) (hT : L ≤ Tn) (r : ℕ → ℝ)
    (hr : ∀ i, r i = (Wb + 2 - i) * (√((14 * l : ℕ) : ℝ) * (L * B1 m BS BC B0))) (par : Par m L (t' + 1) qq BS BC B0 (4 * r 1))
    (x : H →+ AddCircle (qq:ℝ)) (w : Fin (14 * l) → H →+ AddCircle (qq:ℝ)) (kc : H) (hk : x kc = Walk.emb qq ((qq / 2 : ℕ) : ZMod qq))
    (g : Gad H m) : (1:ℝ) - 1 ≤ Wb * (0 + 0 + (((L + 1)^2 + (Tn + 1)) * 0 + (L^2 + L + 1 + (Tn + 1)) * 0 + L * 0 +
      (L + 1) * (0 + 0 + (1/2)^l)) + 2 * (1/2)^l) + 0 := by
  have hB : 0 < L * B1 m BS BC B0 := by
    have := par.S; have := par.C; have := par.O; have := par.m1; have := par.L1; unfold B1; positivity
  have s := mul_pos (Join.su (l := l)) hB
  have pos : ∀ i ≤ Wb + 1, 0 < r i := fun i hi => by
    have i1 : (i:ℝ) ≤ Wb + 1 := by exact_mod_cast hi
    rw [hr]; nlinarith
  have mass : ∀ P : Fin 1 → Prop, P 0 → (∑ ω : Fin 1, (1:ℝ) * if P ω then 1 else 0) = 1 := fun P h => by
    rw [Fin.sum_univ_one, if_pos h, mul_one]
  exact mainHops_closed (g := g) Wb Tn hT r hr par (fun _ => 1) (fun _ => world qq l t') (fun _ _ => sig g L x w kc)
    0 0 0 1 1 0 0 0 0 0 (fun i _ h => by rw [(world_score (pos i (by omega))).1, add_zero])
    (fun i _ h => by rw [(world_score (pos (i+1) (by omega))).2, add_zero]) (fun _ _ _ => world_link par x w kc hk)
    (fun _ _ _ => hk ▸ hyp x w kc par Tn) (world qq l t') (world qq l t') (world_score (pos _ le_rfl)).1.symm
    (fun _ _ => ⟨trivial, fun _ _ => by simpa [world, Walk.nrm] using hB.le⟩)
    ((mass (fun _ => True) trivial).ge.trans (add_zero _).ge) (world_score (pos 1 (by omega))).1.symm (mass (fun _ => True) trivial).le
end
/-! The page's parameters: lam = 128, u = 1792, t' = 77570, d = 32, l_B = 2^30, Wb = 2^10, with B_0, m and L rounded up to 2^60, 2^25 and 2^58. -/
/-- B_0 of Section K is at most 2^60 for sigma up to 16 -/
theorem noise_fits {σ : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ 16) : let σ2 := 2 * σ * √(1792 * 77571); let σ3 := 4 * σ2 * 1792 * 77570
    √(128 * (77570 * σ3^2 + σ2^2 + 4 * σ^2 * 77571 * 2^10)) ≤ 2^60 := by
  intro σ2 σ3
  have a : σ^2 ≤ 256 := by nlinarith
  have b : σ2^2 = 4 * σ^2 * (1792 * 77571) := by
    simp only [σ2]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have c : σ3^2 = (4 * 1792 * 77570)^2 * σ2^2 := by simp only [σ3]; ring
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  rw [c, b]; nlinarith
/-- B_S = d (m + 1) B_0 and B_C = l_B m B_0 of Lemma 15, at B_0 = 2^60 -/
noncomputable abbrev bS : ℝ := 32 * (2^25 + 1) * 2^60
noncomputable abbrev bC : ℝ := 2^30 * 2^25 * 2^60
noncomputable def radius (i : ℕ) : ℝ :=
  ((2^10 : ℕ) + 2 - i) * (√((14 * 128 : ℕ) : ℝ) * ((2^58 : ℕ) * B1 (2^25) bS bC (2^60)))
/-- the parameter conditions hold for every modulus from 2^238 on -/
theorem par_example {qq : ℕ} (lo : 2^238 ≤ qq) : Par (2^25) (2^58) (77570 + 1) qq bS bC (2^60) (4 * radius 1) := by
  have s : √((14 * 128 : ℕ) : ℝ) ≤ 43 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s0 := Real.sqrt_nonneg ((14 * 128 : ℕ) : ℝ)
  have b : B1 (2^25) bS bC (2^60) = 3 * 2^85 * (2^55 + 2^30 + 33) := by norm_num [B1, bS, bC]
  have lo' : (2:ℝ)^238 ≤ qq := by exact_mod_cast lo
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [bS], by norm_num [bC], by norm_num, ?_, le_trans ?_ lo'⟩ <;>
    rw [radius, b] <;> push_cast at * <;> nlinarith
/-- and fail below 2^237 -/
theorem par_needs {qq : ℕ} (p : Par (2^25) (2^58) (77570 + 1) qq bS bC (2^60) (4 * radius 1)) : 2^237 ≤ qq := by
  have s : 42 ≤ √((14 * 128 : ℕ) : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have b : B1 (2^25) bS bC (2^60) = 3 * 2^85 * (2^55 + 2^30 + 33) := by norm_num [B1, bS, bC]
  have := p.q
  rw [radius, b] at this
  have : (2:ℝ)^237 ≤ qq := by push_cast at *; nlinarith
  exact_mod_cast this
theorem prime_modulus : ∃ qq : ℕ, qq.Prime ∧ 2^238 ≤ qq ∧ qq ≤ 2^256 :=
  let ⟨p, a, b, c⟩ := Nat.exists_prime_lt_and_le_two_mul (2^238) (by norm_num)
  ⟨p, a, b.le, c.trans (by norm_num)⟩
/-! The honest merge at these parameters: columns of 2^17 entries of Z_q, a gadget of 2^25 columns, and a reader of the first entry. -/
section
variable {qq : ℕ} [NeZero qq] (lo : 2^238 ≤ qq) (hi : qq ≤ 2^256)
variable (qq) in
abbrev Col := Fin (2^17) → ZMod qq
noncomputable def gadget : Gad (Col qq) (2^25) :=
  (show 2^17 * 256 = 2^25 by norm_num) ▸ (gad_exists qq (2^17) 256 hi).some
noncomputable def reader : Col qq →+ AddCircle (qq : ℝ) := (Walk.emb qq).comp (Pi.evalAddMonoidHom _ 0)
def halfKey : Col qq := fun _ => ((qq / 2 : ℕ) : ZMod qq)
variable (w : Fin (14 * 128) → Col qq →+ AddCircle (qq : ℝ)) (Tn : ℕ)
noncomputable def hypAt : Hyp (gadget hi) (2^58) qq bS bC (2^60) (4 * radius 1)
    (Walk.emb qq ((qq / 2 : ℕ) : ZMod qq)) Tn 0 0 0 0 0
    (fin (world qq 128 77570).μ (world qq 128 77570).μ0 fun _ => sig (C := Fin 128) (gadget hi) (2^58) reader w halfKey) :=
  hyp reader w halfKey (par_example lo) Tn
include lo in
theorem linkAt : Lnk (2^58) qq (world qq 128 77570) fun _ => sig (gadget hi) (2^58) reader w halfKey :=
  world_link (par_example lo) reader w halfKey rfl
include lo in
/-- The hypotheses of mainHops_closed, in its order, with p = A' = good = 1, T = L + 1 and every error zero. -/
theorem together : let W := world qq 128 77570
    Par (2^25) (2^58) (77570 + 1) qq bS bC (2^60) (4 * radius 1) ∧
    (∀ i, 1 ≤ i → i ≤ 2^10 → W.lo (radius i) ≤ 1) ∧ (∀ i, 1 ≤ i → i ≤ 2^10 → 1 ≤ W.hi (radius (i+1))) ∧
    Lnk (2^58) qq W (fun _ => sig (gadget hi) (2^58) reader w halfKey) ∧
    Nonempty (Hyp (gadget hi) (2^58) qq bS bC (2^60) (4 * radius 1)
      (Walk.emb qq ((qq / 2 : ℕ) : ZMod qq)) (2^58) 0 0 0 0 0
      (fin W.μ W.μ0 fun _ => sig (C := Fin 128) (gadget hi) (2^58) reader w halfKey)) ∧
    1 = W.lo (radius (2^10 + 1)) ∧
    (∀ ω, W.v1 ω → W.v0 ω ∧ Walk.Box qq ((2^58 : ℕ) * B1 (2^25) bS bC (2^60)) (W.e0 ω)) ∧
    1 ≤ (∑ ω, W.μ ω * if W.v1 ω then 1 else 0) ∧ 1 = W.lo (radius 1) ∧ (∑ ω, W.μ ω * if W.v0 ω then 1 else 0) ≤ 1 := by
  have hB : (0:ℝ) < (2^58 : ℕ) * B1 (2^25) bS bC (2^60) := by unfold B1; positivity
  have pos : ∀ i ≤ 2^10 + 1, 0 < radius i := fun i hi => by
    have i1 : (i:ℝ) ≤ (2^10 : ℕ) + 1 := by exact_mod_cast hi
    exact mul_pos (by linarith) (mul_pos (by positivity) hB)
  have mass : ∀ P : Fin 1 → Prop, P 0 → (∑ ω : Fin 1, (1:ℝ) * if P ω then 1 else 0) = 1 := fun P h => by
    rw [Fin.sum_univ_one, if_pos h, mul_one]
  refine ⟨par_example lo, fun i _ h => (world_score (pos i (by omega))).1.le, fun i _ h => (world_score (pos (i+1) (by omega))).2.ge,
    linkAt lo hi w, ⟨hypAt lo hi w _⟩, (world_score (pos _ le_rfl)).1.symm, fun _ _ => ⟨trivial, fun _ _ => ?_⟩,
    (mass (fun _ => True) trivial).ge, (world_score (pos 1 (by omega))).1.symm, (mass (fun _ => True) trivial).le⟩
  show Walk.nrm (0 : ZMod qq) ≤ _
  rw [Walk.nrm, ZMod.valMinAbs_zero, Int.cast_zero, abs_zero]; exact hB.le
end
/-- with every error zero, the bound of mainHops_closed at these parameters is below 2^-59 -/
theorem bound_small : (2^10 : ℝ) * ((2^58 + 1) * (1/2)^128 + 2 * (1/2)^128) ≤ 1 / 2^59 := by norm_num
end Honest
end OracleFreeBadEvent
#print axioms OracleFreeBadEvent.mainHops_closed
#print axioms OracleFreeBadEvent.Fstar
#print axioms OracleFreeBadEvent.Honest.hyp
#print axioms OracleFreeBadEvent.Honest.world_link
#print axioms OracleFreeBadEvent.Honest.noise_fits
#print axioms OracleFreeBadEvent.Honest.par_example
#print axioms OracleFreeBadEvent.Honest.par_needs
#print axioms OracleFreeBadEvent.Honest.prime_modulus
#print axioms OracleFreeBadEvent.Honest.together
#print axioms OracleFreeBadEvent.windowP
#print axioms OracleFreeBadEvent.link
#print axioms OracleFreeBadEvent.tally
