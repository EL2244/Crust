import Potluck.Tight.Defs
/-! The inspection lemma for an abstract purified process whose visits are damped at rate `p`. -/
namespace Faest.Tight.Damp
open Prog hiding pure bind
open Quantum
variable {m d : Nat} {α : Type}

def cmb (a : Rat) (u : QState d) (b : Rat) (v : QState d) : QState d := fun w => a * u w + b * v w

/-- A step with several outcomes, controlled by the oracle. -/
structure Step (m d : Nat) (ι : Type) where
  l : List ι
  w : Rat
  U : ι → Fn m → QState d → QState d
  w0 : 0 ≤ w
  lin : ∀ i H a u b v, U i H (cmb a u b v) = cmb a (U i H u) b (U i H v)
  short : ∀ H u, w * lsum l (fun i => qnorm (U i H u)) ≤ qnorm u

inductive Tr (m d : Nat) : Type 1 where
  | leaf (g : Fn m → Rat) (h : ∀ H, 0 ≤ g H ∧ g H ≤ 1)
  | step {ι : Type} (S : Step m d ι) (k : ι → Tr m d)
  | vis (j : Nat) (k : Tr m d)

/-- Only the blocks `l` are visited, each at most once. -/
def Lim : Tr m d → List Nat → Prop
  | .leaf _ _, _ => True
  | .step _ k, l => ∀ i, Lim (k i) l
  | .vis j k, l => j ∈ l ∧ Lim k (l.erase j)

noncomputable def damp (p : Rat) (S : List Query) (ψ : PState m d) : PState m d := fun H => cmb p (PiS S ψ H) (1 - p) (ψ H)

/-- `a` times the value plus `c` times the weight of the visits, at one oracle. -/
noncomputable def F (Bl : Nat → List Query) (p a c : Rat) : Tr m d → PState m d → Fn m → Rat
  | .leaf g _, ψ, H => a * (g H * qnorm (ψ H))
  | .step S k, ψ, H => S.w * lsum S.l fun i => F Bl p a c (k i) (fun H => S.U i H (ψ H)) H
  | .vis j k, ψ, H => c * dist2 (ψ H) (PiS (Bl j) ψ H) + F Bl p a c k (damp p (Bl j) ψ) H

theorem add_le {a b c e : Rat} (h : a ≤ b) (k : c ≤ e) : a + c ≤ b + e := by grind

theorem PiS_cmb (S a b) (ψ χ : PState m d) (H) :
    PiS S (fun H => cmb a (ψ H) b (χ H)) H = cmb a (PiS S ψ H) b (PiS S χ H) := by
  funext w; simp only [PiS, cmb, Es_add, Es_mul_left]

theorem damp_zero (S) (ψ : PState m d) : damp 0 S ψ = ψ := by funext H w; simp only [damp, cmb]; grind
theorem damp_one (S) (ψ : PState m d) : damp 1 S ψ = PiS S ψ := by funext H w; simp only [damp, cmb]; grind

theorem convex (Bl p) {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) (T : Tr m d) (ψ χ : PState m d) (H) :
    F Bl p 0 1 T (fun H => cmb t (ψ H) (1 - t) (χ H)) H ≤ t * F Bl p 0 1 T ψ H + (1 - t) * F Bl p 0 1 T χ H := by
  induction T generalizing ψ χ with
  | leaf g h => simp only [F, Rat.zero_mul]; grind
  | step S k ih =>
    simp only [F, S.lin]
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (lsum_mono fun i _ => ih i _ _) S.w0) ?_
    simp only [lsum_add, lsum_mul_left]; clear ih; grind
  | vis j k ih =>
    have e : damp p (Bl j) (fun H => cmb t (ψ H) (1 - t) (χ H)) = fun H => cmb t (damp p (Bl j) ψ H) (1 - t) (damp p (Bl j) χ H) := by
      funext H w; simp only [damp, PiS_cmb]; simp only [cmb]; clear ih; grind
    have h : ∀ a b c e : QState d, dist2 (cmb t a (1 - t) b) (cmb t c (1 - t) e) ≤ t * dist2 a c + (1 - t) * dist2 b e := by
      clear ih e; intro a b c e
      simp only [dist2, qnorm_eq, ← lsum_mul_left, ← lsum_add, qsub, cmb]
      refine lsum_mono fun w _ => ?_
      have := Rat.mul_nonneg (Rat.mul_nonneg h0 (show 0 ≤ 1 - t by grind)) (sq_pos (a w - c w - b w + e w)); grind
    simp only [F, e, PiS_cmb, Rat.one_mul]
    refine Rat.le_trans (add_le (h ..) (ih _ _)) ?_
    clear ih e h; grind

/-- A factor that no visit averages over can be pulled out. -/
theorem scale (Bl : Nat → List Query) (p a c) (μ : Fn m → Rat) (T : Tr m d) {l} (hl : Lim T l)
    (hμ : ∀ j ∈ l, ∀ H G, Same (Bl j) H G → μ G = μ H) (ψ : PState m d) (H) :
    F Bl p a c T (fun H w => μ H * ψ H w) H = μ H * μ H * F Bl p a c T ψ H := by
  induction T generalizing ψ l with
  | leaf g h => simp only [F, qnorm_smul]; clear hμ; grind
  | step S k ih =>
    have e : ∀ i H x (u : QState d), S.U i H (fun w => x * u w) = fun w => x * S.U i H u w := fun i H x u => by
      have := S.lin i H x u 0 u
      unfold cmb at this; simpa only [Rat.zero_mul, Rat.add_zero] using this
    simp only [F, e]
    rw [lsum_congr fun i _ => ih i (hl i) hμ _, lsum_mul_left]; clear ih e hμ; grind
  | vis j k ih =>
    have e : PiS (Bl j) (fun H w => μ H * ψ H w) = fun H w => μ H * PiS (Bl j) ψ H w := by
      funext H w; simp only [PiS, ← Es_mul_left]; exact Es_congr_on fun G s => by rw [hμ j hl.1 H G s]
    have ih := ih hl.2 (fun i hi => hμ i (List.mem_of_mem_erase hi)) (damp p (Bl j) ψ)
    clear hμ
    have e1 : damp p (Bl j) (fun H w => μ H * ψ H w) = fun H w => μ H * damp p (Bl j) ψ H w := by
      funext H w; simp only [damp, cmb, e]; clear ih e; grind
    have e2 : ∀ (x : Rat) (u v : QState d), dist2 (fun w => x * u w) (fun w => x * v w) = x * x * dist2 u v := fun x u v => by
      rw [dist2, dist2, ← qnorm_smul]; congr 1; funext w; simp only [qsub]; clear ih e e1; grind
    simp only [F, e, e1, e2, ih]; clear ih e e1 e2; grind

theorem weight_eq {L S : List Query} (hS : ∀ q ∈ S, q ∈ L) (ψ : PState m d) (H0) :
    Es L (fun H => dist2 (ψ H) (PiS S ψ H)) H0 = Es L (fun H => qnorm (ψ H)) H0 - Es L (fun H => qnorm (PiS S ψ H)) H0 := by
  suffices Es L (fun H => dist2 (ψ H) (PiS S ψ H) + qnorm (PiS S ψ H)) H0 = Es L (fun H => qnorm (ψ H)) H0 by
    rw [← this, Es_add]; grind
  rw [← Es_tower hS, ← Es_tower hS fun H => qnorm (ψ H)]
  refine Es_congr fun H => ?_
  rw [Es_congr_on (g := fun G => dist2 (ψ G) (PiS S ψ H) + qnorm (PiS S ψ H)) fun G s => by unfold PiS; simp only [Es_inv _ s]]
  simp only [dist2, qnorm_eq, ← lsum_add, Es_lsum, qsub]
  refine lsum_congr fun w _ => ?_
  rw [Es_add, Es_const, Es_sq]; simp only [PiS]; grind

theorem visit_le {L S : List Query} (hS : ∀ q ∈ S, q ∈ L) {p p' γ γ' c : Rat} (hγ : γ ≤ γ')
    (h : ∀ u v : Rat, γ * (((1 - p') * u + (p - p') * v) * ((1 - p') * u + (p - p') * v)) ≤ γ' * (u * u) + c * (v * v))
    (χ ψ : PState m d) (H0) : γ * Es L (fun H => dist2 (damp p' S χ H) (damp p S ψ H)) H0 ≤
      γ' * Es L (fun H => dist2 (χ H) (ψ H)) H0 + c * Es L (fun H => dist2 (ψ H) (PiS S ψ H)) H0 := by
  let δ : PState m d := fun H => cmb 1 (χ H) (-1) (ψ H)
  let ε : PState m d := fun H => cmb 1 (damp p' S χ H) (-1) (damp p S ψ H)
  have sub : ∀ u v : QState d, dist2 u v = qnorm (cmb 1 u (-1) v) := fun u v => by
    unfold dist2; congr 1; funext w; simp only [qsub, cmb]; clear h; grind
  have idem : ∀ p (ψ : PState m d) H, PiS S (damp p S ψ) H = PiS S ψ H := fun p ψ H => by
    funext w; simp only [PiS, damp, cmb, Es_add, Es_mul_left, Es_tower fun _ h => h]; clear h sub; grind
  have e : ∀ H, PiS S ε H = PiS S δ H := fun H => by simp only [ε, δ, PiS_cmb, idem]
  have h1 := weight_eq hS δ H0
  have h2 := weight_eq hS ε H0
  simp only [e] at h2
  have h3 : γ * Es L (fun H => dist2 (ε H) (PiS S δ H)) H0 ≤
      γ' * Es L (fun H => dist2 (δ H) (PiS S δ H)) H0 + c * Es L (fun H => dist2 (ψ H) (PiS S ψ H)) H0 := by
    simp only [← Es_mul_left, ← Es_add, δ, PiS_cmb]
    refine Es_mono fun H => ?_
    simp only [dist2, qnorm_eq, ← lsum_mul_left, ← lsum_add, qsub, ε, damp, cmb]
    refine lsum_mono fun w _ => ?_
    have := h (χ H w - ψ H w - PiS S χ H w + PiS S ψ H w) (ψ H w - PiS S ψ H w)
    clear h h1 h2 e idem sub δ ε; grind
  rw [h1, h2] at h3
  have h4 := Rat.mul_le_mul_of_nonneg_right hγ (Es_nonneg (L := L) (H := H0) fun H => qnorm_nonneg (PiS S δ H))
  have ar : ∀ {a b x z : Rat}, γ * (a - x) ≤ γ' * (b - x) + z → γ * x ≤ γ' * x → γ * a ≤ γ' * b + z := by
    clear h h1 h2 h3 h4 e idem sub δ ε; grind
  simpa only [δ, ε, ← sub] using ar h3 h4

section
variable (L : List Query) (H0 : Fn m) (Bl : Nat → List Query)

noncomputable def G (p a c : Rat) (T : Tr m d) (ψ : PState m d) : Rat := Es L (fun H => F Bl p a c T ψ H) H0

theorem G_step (p a c) {ι} (S : Step m d ι) (k ψ) :
    G L H0 Bl p a c (.step S k) ψ = S.w * lsum S.l fun i => G L H0 Bl p a c (k i) fun H => S.U i H (ψ H) := by
  simp only [G, F, Es_mul_left, Es_lsum]

theorem G_vis (p a c j) (k : Tr m d) (ψ) : G L H0 Bl p a c (.vis j k) ψ =
    c * Es L (fun H => dist2 (ψ H) (PiS (Bl j) ψ H)) H0 + G L H0 Bl p a c k (damp p (Bl j) ψ) := by
  simp only [G, F, Es_mul_left, Es_add]

variable {L Bl} (hB : ∀ j, ∀ q ∈ Bl j, q ∈ L)
include hB

theorem compare {p p' a b c : Rat} {γ : Nat → Rat} {N : Nat} (g0 : 0 ≤ γ 0)
    (hleaf : ∀ u v : Rat, a * (u * u) + b * (v * v) ≤ γ 0 * ((u - v) * (u - v))) (hγ : ∀ n < N, γ n ≤ γ (n + 1))
    (h : ∀ n < N, ∀ u v : Rat, γ n * (((1 - p') * u + (p - p') * v) * ((1 - p') * u + (p - p') * v)) ≤ γ (n + 1) * (u * u) + c * (v * v))
    (T : Tr m d) {l} (hl : Lim T l) (hN : l.length ≤ N) (χ ψ) :
    a * G L H0 Bl p' 1 0 T χ + b * G L H0 Bl p 1 0 T ψ ≤ γ l.length * Es L (fun H => dist2 (χ H) (ψ H)) H0 + c * G L H0 Bl p 0 1 T ψ := by
  have mono : ∀ n ≤ N, γ 0 ≤ γ n := fun n => by
    induction n with
    | zero => exact fun _ => Rat.le_refl
    | succ n ih => exact fun k => Rat.le_trans (ih (by omega)) (hγ n k)
  induction T generalizing l χ ψ with
  | leaf g hg =>
    simp only [G, F, ← Es_mul_left, ← Es_add]
    refine Es_mono fun H => ?_
    have h1 : a * qnorm (χ H) + b * qnorm (ψ H) ≤ γ 0 * dist2 (χ H) (ψ H) := by
      simp only [dist2, qnorm_eq, ← lsum_mul_left, ← lsum_add]; exact lsum_mono fun w _ => hleaf _ _
    have d0 : 0 ≤ dist2 (χ H) (ψ H) := qnorm_nonneg _
    have := Rat.mul_le_mul_of_nonneg_left h1 (hg H).1
    have := Rat.mul_le_mul_of_nonneg_right (hg H).2 (Rat.mul_nonneg g0 d0)
    have := Rat.mul_le_mul_of_nonneg_right (mono _ hN) d0
    clear h hγ hleaf mono hB; grind
  | step S k ih =>
    have h1 := Rat.mul_le_mul_of_nonneg_left (lsum_mono (l := S.l) fun i _ =>
      ih i (hl i) hN (fun H => S.U i H (χ H)) fun H => S.U i H (ψ H)) S.w0
    have g1 := Rat.le_trans g0 (mono _ hN)
    clear h hγ hleaf mono hB ih
    have sub : ∀ u v : QState d, qsub u v = cmb 1 u (-1) v := fun u v => by funext w; simp only [qsub, cmb]; clear h1; grind
    have h2 : S.w * lsum S.l (fun i => Es L (fun H => dist2 (S.U i H (χ H)) (S.U i H (ψ H))) H0) ≤ Es L (fun H => dist2 (χ H) (ψ H)) H0 := by
      rw [← Es_lsum, ← Es_mul_left]; simp only [dist2, sub, ← S.lin]; exact Es_mono fun H => S.short H _
    have h2 := Rat.mul_le_mul_of_nonneg_left h2 g1
    simp only [lsum_add, lsum_mul_left] at h1
    simp only [G_step]; clear sub; grind
  | vis j k ih =>
    have e : l.length = (l.erase j).length + 1 := by
      have := List.length_pos_of_mem hl.1; rw [List.length_erase_of_mem hl.1]; omega
    have h1 := ih hl.2 (by omega) (damp p' (Bl j) χ) (damp p (Bl j) ψ)
    have h2 := visit_le (hB j) (hγ (l.erase j).length (by omega)) (h _ (by omega)) χ ψ H0
    rw [← e] at h2
    simp only [G_vis]; clear h hγ hleaf mono hB ih e; grind
end

theorem cauchy {x z : Rat} (hx : 0 < x) (hz : 0 < z) (u v : Rat) :
    1 / (x + z) * ((u + v) * (u + v)) ≤ 1 / x * (u * u) + 1 / z * (v * v) := by
  have hs : 0 < x + z := by grind
  have n := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (one_div_pos hx) (one_div_pos hz)) (one_div_pos hs))) (sq_pos (u * z - v * x))
  have e1 : 1 / x * x = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hx)
  have e2 : 1 / z * z = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hz)
  have e3 : 1 / (x + z) * (x + z) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hs)
  generalize 1 / x = a, 1 / z = b, 1 / (x + z) = c at *
  have e : a * (u * u) + b * (v * v) = c * ((u + v) * (u + v)) + a * b * c * ((u * z - v * x) * (u * z - v * x)) := by
    clear n hs hx hz; grind
  rw [e]; clear e e1 e2 e3; grind

/-- `|√a - √b| ≤ √(z e)`, without roots. -/
def Close (a b z e : Rat) : Prop := 0 ≤ z ∧ ∀ x : Rat, 0 < x → 1 / (x + z) * a ≤ 1 / x * b + e ∧ 1 / (x + z) * b ≤ 1 / x * a + e

theorem Close.symm {a b z e} (h : Close a b z e) : Close b a z e := ⟨h.1, fun x hx => (h.2 x hx).symm⟩

theorem Close.trans {a b c z z' e e'} (h : Close a b z e) (k : Close b c z' e') : Close a c (z + z') (e + e') := by
  refine ⟨Rat.add_nonneg h.1 k.1, fun x hx => ?_⟩
  have h0 := h.1; have k0 := k.1
  have h1 := (h.2 (x + z') (by grind)).1; have h2 := (k.2 x hx).1
  have h3 := (k.2 (x + z) (by clear h1 h2; grind)).2; have h4 := (h.2 x hx).2
  rw [Rat.add_assoc] at h1 h3; rw [Rat.add_comm z'] at h1
  generalize 1 / (x + (z + z')) = i, 1 / (x + z) = j, 1 / (x + z') = j', 1 / x = t at *
  grind

section
variable {L : List Query} (H0 : Fn m) {Bl : Nat → List Query} (hB : ∀ j, ∀ q ∈ Bl j, q ∈ L)
  {T : Tr m d} {l : List Nat} (hl : Lim T l) (ψ : PState m d)
include hB hl

theorem close {p p' c z : Rat} (γ : Nat → Rat) (hz : 0 < z) (g0 : γ 0 = 1 / z) (hγ : ∀ n < l.length, γ n ≤ γ (n + 1))
    (h : ∀ n < l.length, ∀ u v : Rat, γ n * (((1 - p') * u + (p - p') * v) * ((1 - p') * u + (p - p') * v)) ≤ γ (n + 1) * (u * u) + c * (v * v)) :
    Close (G L H0 Bl p 1 0 T ψ) (G L H0 Bl p' 1 0 T ψ) z (c * G L H0 Bl p 0 1 T ψ) := by
  refine ⟨Rat.le_of_lt hz, fun x hx => ?_⟩
  have key := fun a b k => compare H0 hB (a := a) (b := b) (g0 ▸ Rat.le_of_lt (one_div_pos hz)) k hγ h T hl (Nat.le_refl _) ψ ψ
  simp only [dist_self, Es_const, Rat.mul_zero, g0] at key
  have cs := cauchy hx hz
  clear h hγ hB g0
  generalize 1 / x = a, 1 / z = b, 1 / (x + z) = i at *
  have h1 := key (-a) i fun u v => by have := cs u (v - u); clear key cs; grind
  have h2 := key i (-a) fun u v => by have := cs v (u - v); clear key cs h1; grind
  clear key cs; grind

theorem halve {p : Rat} (p0 : 0 < p) (p1 : p ≤ 1) :
    Close (G L H0 Bl p 1 0 T ψ) (G L H0 Bl (p / 2) 1 0 T ψ) (1 / 2 + p / 8) ((1 / 2 + p / 8) * (p * G L H0 Bl p 0 1 T ψ)) := by
  have hz : 0 < 1 / 2 + p / 8 := by grind
  rw [← Rat.mul_assoc]
  refine close H0 hB hl ψ (fun _ => 1 / (1 / 2 + p / 8)) hz rfl (fun _ _ => Rat.le_refl) fun _ _ u v => ?_
  clear hB hl
  have p0 := Rat.le_of_lt p0
  have k : ((1 - p / 2) * u + (p - p / 2) * v) * ((1 - p / 2) * u + (p - p / 2) * v) ≤ u * u + (1 / 2 + p / 8) * ((1 / 2 + p / 8) * p * (v * v)) := by
    refine Rat.le_of_mul_le_mul_left (c := 4 - p) ?_ (by grind)
    have a : 0 ≤ 16 - 4 * p - p * p := by have := Rat.mul_le_mul_of_nonneg_left p1 p0; grind
    have := Rat.mul_nonneg a (sq_pos (p * v))
    have := Rat.mul_nonneg p0 (sq_pos ((4 - p) * u - (2 - p) * v))
    grind
  have := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt (one_div_pos hz))
  rwa [Rat.mul_add _ (u * u), ← Rat.mul_assoc _ (1 / 2 + p / 8), Rat.div_mul_cancel (Rat.ne_of_gt hz), Rat.one_mul] at this

theorem last {p : Rat} (p0 : 0 < p) (hp : l.length * p ≤ 1) :
    Close (G L H0 Bl p 1 0 T ψ) (G L H0 Bl 0 1 0 T ψ) (1 + p / 4) (p * G L H0 Bl p 0 1 T ψ) := by
  have key : ∀ n < l.length, ∀ u v : Rat, 1 / (1 + p / 4 - n * p) * ((u + p * v) * (u + p * v)) ≤
      1 / (1 + p / 4 - (n + 1 : Nat) * p) * (u * u) + p * (v * v) := fun n hn u v => by
    clear hB hl
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (show n + 1 ≤ _ from hn)) (Rat.le_of_lt p0)
    have c := cauchy (x := 1 + p / 4 - (n + 1 : Nat) * p) (by grind) p0 u (p * v)
    rwa [show 1 + p / 4 - (n + 1 : Nat) * p + p = 1 + p / 4 - n * p by clear c; simp only [Rat.natCast_add]; grind,
      show p * v * (p * v) = p * (p * (v * v)) by clear c; grind, ← Rat.mul_assoc (1 / p), Rat.div_mul_cancel (Rat.ne_of_gt p0), Rat.one_mul] at c
  have z : ∀ x : Rat, x - 0 = x := by clear key; grind
  refine close H0 hB hl ψ (fun n => 1 / (1 + p / 4 - n * p)) (by clear key; grind) (by simp [z]) (fun n hn => ?_) fun n hn u v => ?_
  · simpa only [Rat.mul_zero, Rat.add_zero, Rat.mul_one] using key n hn 1 0
  · simpa only [z, Rat.one_mul] using key n hn u v

omit hB hl in
theorem rate_succ (k : Nat) : (1 / 2 ^ (k + 1) : Rat) = 1 / 2 ^ k / 2 := by
  rw [Rat.pow_succ]; simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]; exact Rat.mul_comm ..

omit hB hl in
theorem rate (k : Nat) : (0 : Rat) < 1 / 2 ^ k ∧ (1 / 2 ^ k : Rat) ≤ 1 := by
  induction k with
  | zero => decide +kernel
  | succ k ih => rw [rate_succ]; generalize (1 / 2 ^ k : Rat) = p at *; grind

theorem ladder {K : Nat} (hK : l.length ≤ 2 ^ K) : Close (G L H0 Bl 1 1 0 T ψ) (G L H0 Bl 0 1 0 T ψ) (K / 2 + 5 / 4)
    (lsum (List.range (K + 1)) fun k => cost K k * (1 / 2 ^ k * G L H0 Bl (1 / 2 ^ k) 0 1 T ψ)) := by
  have h : ∀ n ≤ K, Close (G L H0 Bl 1 1 0 T ψ) (G L H0 Bl (1 / 2 ^ n) 1 0 T ψ) (n / 2 + 1 / 4 - 1 / 2 ^ n / 4)
      (lsum (List.range n) fun k => cost K k * (1 / 2 ^ k * G L H0 Bl (1 / 2 ^ k) 0 1 T ψ)) := fun n => by
    induction n with
    | zero =>
      rw [show ((0 : Nat) / 2 + 1 / 4 - 1 / 2 ^ 0 / 4 : Rat) = 0 by decide +kernel, show (1 / 2 ^ 0 : Rat) = 1 by decide +kernel]
      simp [Close, Rat.add_zero]
    | succ n ih =>
      intro hn
      have := (ih (by omega)).trans (halve H0 hB hl ψ (rate n).1 (rate n).2)
      have e : ∀ p : Rat, ((n + 1 : Nat) / 2 + 1 / 4 - p / 2 / 4 : Rat) = n / 2 + 1 / 4 - p / 4 + (1 / 2 + p / 8) := by
        clear this ih hK; simp only [Rat.natCast_add]; grind
      rwa [rate_succ, e, List.range_succ, lsum_append, lsum_cons, lsum_nil, Rat.add_zero, cost, ite_eq_right (by omega)]
  have := (h K (Nat.le_refl _)).trans (last H0 hB hl ψ (rate K).1 (by
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hK) (Rat.le_of_lt (rate K).1)) ?_
    rw [Rat.mul_comm, Rat.natCast_pow]; erw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos (by decide)))]; exact Rat.le_refl))
  have e : ∀ p : Rat, K / 2 + 1 / 4 - p / 4 + (1 + p / 4) = K / 2 + 5 / 4 := by clear this h hK; grind
  rw [e] at this
  rwa [List.range_succ, lsum_append, lsum_cons, lsum_nil, Rat.add_zero, cost, ite_eq_left rfl, Rat.one_mul]
end

theorem Close.le {a b z e} (h : Close a b z e) (hz : 0 < z) : a ≤ 2 * b + 2 * z * e := by
  have hs : 0 < z + z := by grind
  have k := Rat.mul_le_mul_of_nonneg_left (h.2 z hz).1 (Rat.le_of_lt hs)
  have e : ∀ {x : Rat}, 0 < x → ∀ y, x * (1 / x * y) = y := fun hx y => by
    rw [← Rat.mul_assoc, Rat.mul_comm _ (1 / _), Rat.div_mul_cancel (Rat.ne_of_gt hx), Rat.one_mul]
  rw [e hs, Rat.add_mul, Rat.mul_add, e hz] at k; clear e; grind

end Faest.Tight.Damp
