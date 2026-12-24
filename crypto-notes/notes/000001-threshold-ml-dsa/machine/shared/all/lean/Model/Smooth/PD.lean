import Model.Smooth.Theta
import Model.Sign.Fp
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo tsum th G eps rho exp

/-- ∏_i exp(−(y_i − c_i)²/2t_i). -/
noncomputable def rhoV (d : Nat) (t c : Nat → ℝ) (y : Nat → Int) : ℝ := prodTo d (fun i => rho (t i) ((y i : ℝ) - c i))
/-- ∏_i √(2πt_i). -/
noncomputable def GV (d : Nat) (t : Nat → ℝ) : ℝ := prodTo d (fun i => G (t i))
/-- The Gaussian mass of the vectors of ℤ^d in S. -/
noncomputable def mass (d : Nat) (t c : Nat → ℝ) (S : (Nat → Int) → Prop) : ℝ :=
  tsum (fun y => Supp d y ∧ S y) (rhoV d t c)

variable {d M : Nat} {t t' c : Nat → ℝ} {S S' : (Nat → Int) → Prop}

theorem rhoV_pos (d : Nat) (t c : Nat → ℝ) (y : Nat → Int) : 0 < rhoV d t c y :=
  prodTo_pos (fun _ _ => rho_pos _ _)
theorem GV_pos (ht : ∀ i, i < d → 0 < t i) : 0 < GV d t := prodTo_pos (fun i hi => G_pos (ht i hi))
theorem total_hasSum (ht : ∀ i, i < d → 0 < t i) (c : Nat → ℝ) :
    HasSum (Supp d) (rhoV d t c) (prodTo d (fun i => th (t i) (c i))) :=
  (hasSum_prodTo d (S := fun _ => All) (f := fun i (k : Int) => rho (t i) ((k : ℝ) - c i))
    (fun i hi => th_hasSum (ht i hi) (c i))).congr
    (fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ _ => trivial⟩⟩) (fun _ _ => rfl)
theorem mass_hasSum (ht : ∀ i, i < d → 0 < t i) (c : Nat → ℝ) (S : (Nat → Int) → Prop) :
    HasSum (fun y => Supp d y ∧ S y) (rhoV d t c) (mass d t c S) :=
  (total_hasSum ht c).sub (fun _ h => h.1) (fun y _ => Std.le_of_lt (rhoV_pos d t c y)) (fun _ _ => Std.le_refl _)
variable {p : Nat} [NeZero p]

structure Hom (M : Nat) (φ : (Nat → Int) → Nat → ZP p) : Prop where
  supp : ∀ y, Supp M (φ y)
  sub : ∀ y z, φ (fun i => y i - z i) = fun m => φ y m - φ z m

/-- The widths t smooth the kernel of φ to within e: every coset, at every real centre, has the mass
∏ √(2πt_i) / p^M up to a factor in [1 − e, 1 + e]. -/
def Smooth (d M : Nat) (t : Nat → ℝ) (φ : (Nat → Int) → Nat → ZP p) (e : ℝ) : Prop :=
  ∀ w : Nat → ZP p, Supp M w → ∀ c : Nat → ℝ,
    GV d t * (1 - e) ≤ (p : ℝ) ^ M * mass d t c (fun y => φ y = w) ∧
    (p : ℝ) ^ M * mass d t c (fun y => φ y = w) ≤ GV d t * (1 + e)

noncomputable def kap (d M : Nat) (t : Nat → ℝ) (φ : (Nat → Int) → Nat → ZP p) : ℝ :=
  (p : ℝ) ^ M * mass d t (fun _ => 0) (fun y => φ y = fun _ => 0) / GV d t

variable {φ : (Nat → Int) → Nat → ZP p} {e e' η : ℝ}

theorem count_vec (M : Nat) : HasSum (Supp M) (fun _ : Nat → ZP p => (1 : ℝ)) ((p : ℝ) ^ M) := by
  have h1 : HasSum (All : ZP p → Prop) (fun _ => (1 : ℝ)) (p : ℝ) := by
    have h := hasSum_range p (f := fun _ => (1 : ℝ)) (fun _ _ => by grind)
    rw [sumTo_const, Semiring.mul_one] at h
    refine (hasSum_bij (S := All) (f := fun _ : ZP p => (1 : ℝ)) (T := fun i : Nat => i < p) ZP.ofNat
      (fun _ _ => trivial) (fun a b ha hb e => ?_) (fun a _ => ⟨a.val, a.val_lt, ZP.ofNat_val a⟩)).1 h
    have := congrArg ZP.val e
    rwa [ZP.val_ofNat, ZP.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  have h2 := hasSum_prodTo M (S := fun _ => (All : ZP p → Prop)) (f := fun _ _ => (1 : ℝ)) (s := fun _ => (p : ℝ))
    (fun _ _ => h1)
  rw [prodTo_const M (p : ℝ)] at h2
  exact h2.congr (fun _ => ⟨fun h => h.1, fun h => ⟨h, fun _ _ => trivial⟩⟩) (fun _ _ => prodTo_one M)

namespace PD

theorem Q_pos (M : Nat) : (0 : ℝ) < (p : ℝ) ^ M :=
  Noise.pow_pos' (Noise.cast_pos (Nat.pos_of_ne_zero (NeZero.ne p))) M

theorem pow_bounds (ht : ∀ i, i < d → 0 < t i) (hη : ∀ i, i < d → eps (t i / 4) ≤ η) (h16 : 16 * ((d : ℝ) * η) ≤ 1) :
    0 ≤ (d : ℝ) * η ∧ (1 + η) ^ d ≤ 1 + 2 * ((d : ℝ) * η) ∧ 1 - (d : ℝ) * η ≤ (1 - η) ^ d ∧ (0 < d → η ≤ 1) := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    rw [Semiring.pow_zero, Semiring.pow_zero, Noise.cast_zero]
    exact ⟨by grind, by grind, by grind, fun h => absurd h (by omega)⟩
  · have h0 : 0 ≤ η := Std.le_trans (eps_nonneg (by have := ht 0 h; grind)) (hη 0 h)
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by have := Noise.cast_le (K := ℝ) h; rwa [Noise.cast_one] at this
    have h2 := Noise.mul_le_right h0 h1
    have h3 : η ≤ 1 := by grind
    exact ⟨by grind, one_add_pow_le h0 d (by grind), one_sub_pow_ge h0 h3 d, fun _ => h3⟩

theorem prod_th {s : Nat → ℝ} {x : ℝ} (hs : ∀ i, i < d → 0 < s i) (hη : ∀ i, i < d → eps (s i) ≤ η)
    (h1 : (1 + η) ^ d ≤ 1 + 2 * x) (h2 : 1 - x ≤ (1 - η) ^ d) (h3 : 0 < d → η ≤ 1) (m : Nat → ℝ) :
    GV d s * (1 - x) ≤ prodTo d (fun i => th (s i) (m i)) ∧ prodTo d (fun i => th (s i) (m i)) ≤ GV d s * (1 + 2 * x) := by
  have g := Std.le_of_lt (GV_pos hs)
  constructor
  · refine Std.le_trans (Noise.mul_le_left g h2) ?_
    rw [← prodTo_const, GV, ← prodTo_mul]
    refine prodTo_le (fun i hi => ?_) (fun i hi => ?_)
    · exact Noise.mul_nonneg' (Std.le_of_lt (G_pos (hs i hi))) (by have := h3 (by omega); grind)
    · refine Std.le_trans (Noise.mul_le_left (Std.le_of_lt (G_pos (hs i hi))) ?_) (le_th (hs i hi) _)
      have := hη i hi; grind
  · refine Std.le_trans ?_ (Noise.mul_le_left g h1)
    rw [← prodTo_const, GV, ← prodTo_mul]
    refine prodTo_le (fun i hi => Std.le_of_lt (th_pos (hs i hi) _)) (fun i hi => ?_)
    refine Std.le_trans (th_le (hs i hi) _) (Noise.mul_le_left (Std.le_of_lt (G_pos (hs i hi))) ?_)
    have := hη i hi; grind

theorem rho_pair {t : ℝ} (ht : 0 < t) (a b z y : ℝ) :
    rho (t / 2) (z + y - a) * rho (t / 2) (y - b) = rho t (z - (a - b)) * rho (t / 4) (y - (b + (a - z - b) / 2)) := by
  have h := rho_mul (s := t / 2) (t := t / 2) (by grind) (by grind) b y (a - z)
  have e1 : t / 2 + t / 2 = t := by grind
  have e2 : t / 2 * (t / 2) / t = t / 4 := by have : t ≠ 0 := by grind
                                              grind
  have e3 : (a - z - b) * (t / 2) / t = (a - z - b) / 2 := by have : t ≠ 0 := by grind
                                                              grind
  rw [e1, e2, e3] at h
  rw [← rho_neg (t / 2) (z + y - a), ← rho_neg t (z - (a - b)), show -(z + y - a) = a - z - y by grind,
    show -(z - (a - b)) = a - z - b by grind, ← h]
  grind

theorem pair (hφ : Hom M φ) (ht : ∀ i, i < d → 0 < t i) {lo hi : ℝ}
    (hb : ∀ m : Nat → ℝ, lo ≤ prodTo d (fun i => th (t i / 4) (m i)) ∧ prodTo d (fun i => th (t i / 4) (m i)) ≤ hi)
    (hlo : 0 ≤ lo) (a b : Nat → ℝ) (w : Nat → ZP p) :
    ∃ V, HasSum (Supp M) (fun w' => mass d (fun i => t i / 2) a (fun y => φ y = w') *
        mass d (fun i => t i / 2) b (fun y => φ y = fun m => w' m - w m)) V ∧
      mass d t (fun i => a i - b i) (fun y => φ y = w) * lo ≤ V ∧
      V ≤ mass d t (fun i => a i - b i) (fun y => φ y = w) * hi := by
  have hs : ∀ i, i < d → 0 < t i / 2 := fun i hi => by have := ht i hi; grind
  have hq : ∀ i, i < d → 0 < t i / 4 := fun i hi => by have := ht i hi; grind
  let PS : (Nat → Int) × (Nat → Int) → Prop := fun y => (Supp d y.1 ∧ Supp d y.2) ∧ φ (fun i => y.1 i - y.2 i) = w
  let F : (Nat → Int) × (Nat → Int) → ℝ := fun y => rhoV d (fun i => t i / 2) a y.1 * rhoV d (fun i => t i / 2) b y.2
  have hV : HasSum PS F (tsum PS F) :=
    ((total_hasSum hs a).prod (total_hasSum hs b)).sub (fun _ h => h.1)
      (fun y _ => Std.le_of_lt (Noise.mul_pos' (rhoV_pos _ _ _ _) (rhoV_pos _ _ _ _))) (fun _ _ => Std.le_refl _)
  refine ⟨tsum PS F, ?_, ?_⟩
  · refine (hV.fibre (C := Supp M) (fun y => φ y.1) (fun y _ => hφ.supp _)).congr (fun _ => Iff.rfl) (fun w' _ => ?_)
    refine HasSum.tsum_eq (((mass_hasSum hs a (fun y => φ y = w')).prod
      (mass_hasSum hs b (fun y => φ y = fun m => w' m - w m))).congr (fun y => ?_) (fun _ _ => rfl))
    show _ ↔ ((Supp d y.1 ∧ Supp d y.2) ∧ φ (fun i => y.1 i - y.2 i) = w) ∧ φ y.1 = w'
    rw [hφ.sub]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, h3⟩, by rw [h2, h4]; funext m; grind⟩, h2⟩
    · rintro ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩
      exact ⟨⟨h1, h2⟩, h3, by rw [← h4, h2]; funext m; grind⟩
  · let g : (Nat → Int) → ℝ := fun z => rhoV d t (fun i => a i - b i) z *
      prodTo d (fun i => th (t i / 4) (b i + (a i - (z i : ℝ) - b i) / 2))
    have inner : ∀ z, (Supp d z ∧ φ z = w) → HasSum (Supp d) (fun y => F (fun i => z i + y i, y)) (g z) := fun z _ =>
      ((total_hasSum hq (fun i => b i + (a i - (z i : ℝ) - b i) / 2)).mul_left
        (Std.le_of_lt (rhoV_pos d t (fun i => a i - b i) z))).congr (fun _ => Iff.rfl) (fun y _ => by
          show rhoV _ _ _ _ * rhoV _ _ _ _ = rhoV _ _ _ _ * rhoV _ _ _ _
          unfold rhoV
          rw [← prodTo_mul, ← prodTo_mul]
          refine prodTo_congr (fun i hi => ?_)
          show _ = rho (t i / 2) (((z i + y i : Int) : ℝ) - a i) * rho (t i / 2) ((y i : ℝ) - b i)
          rw [Ring.intCast_add, rho_pair (ht i hi)])
    have hB := (hasSum_bij (S := PS) (f := F)
      (T := fun y : (Nat → Int) × (Nat → Int) => (Supp d y.1 ∧ φ y.1 = w) ∧ Supp d y.2)
      (fun y => (fun i => y.1 i + y.2 i, y.2))
      (fun y h => ⟨⟨fun i hi => by show y.1 i + y.2 i = 0; rw [h.1.1 i hi, h.2 i hi]; rfl, h.2⟩, by
        rw [← h.1.2]; congr 1; funext i; show y.1 i + y.2 i - y.2 i = y.1 i; omega⟩)
      (fun y y' _ _ e => by
        have e2 : y.2 = y'.2 := (Prod.mk.inj e).2
        have e1 : (fun i => y.1 i + y.2 i) = fun i => y'.1 i + y'.2 i := (Prod.mk.inj e).1
        refine Prod.ext (funext fun i => ?_) e2
        have := congrFun e1 i
        rw [e2] at this; omega)
      (fun y h => ⟨(fun i => y.1 i - y.2 i, y.2),
        ⟨⟨fun i hi => by show y.1 i - y.2 i = 0; rw [h.1.1 i hi, h.1.2 i hi]; rfl, h.2⟩, h.1.2⟩,
        Prod.ext (funext fun i => by show y.1 i - y.2 i + y.2 i = y.1 i; omega) rfl⟩)).2 hV
    have hg : HasSum (fun z => Supp d z ∧ φ z = w) g (tsum PS F) :=
      (hasSum_sigma (T := fun _ => Supp d) (F := fun z y => F (fun i => z i + y i, y)) inner).1 hB
    have hm := mass_hasSum ht (fun i => a i - b i) (fun y => φ y = w)
    have hhi : 0 ≤ hi := Std.le_trans hlo (Std.le_trans (hb a).1 (hb a).2)
    exact ⟨(hm.mul_right hlo).le hg.ub (fun _ h => h)
        (fun z _ => Noise.mul_le_left (Std.le_of_lt (rhoV_pos _ _ _ _)) (hb _).1),
      hg.le (hm.mul_right hhi).ub (fun _ h => h)
        (fun z _ => Noise.mul_le_left (Std.le_of_lt (rhoV_pos _ _ _ _)) (hb _).2)⟩

theorem shift {f : (Nat → ZP p) → ℝ} {s : ℝ} (h : HasSum (Supp M) f s) {w : Nat → ZP p} (hw : Supp M w) :
    HasSum (Supp M) (fun w' => f (fun m => w' m - w m)) s :=
  (hasSum_bij (S := Supp M) (f := f) (T := Supp M) (fun w' m => w' m - w m)
    (fun a ha i hi => by show a i - w i = 0; rw [ha i hi, hw i hi]; grind)
    (fun a b _ _ e => funext fun i => by have : a i - w i = b i - w i := congrFun e i
                                         grind)
    (fun a ha => ⟨fun m => a m + w m, fun i hi => by show a i + w i = 0; rw [ha i hi, hw i hi]; grind,
      funext fun i => by show a i + w i - w i = a i; grind⟩)).2 h

theorem GV_half (ht : ∀ i, i < d → 0 < t i) :
    GV d (fun i => t i / 2) * GV d (fun i => t i / 2) = GV d t * GV d (fun i => t i / 4) := by
  unfold GV
  rw [← prodTo_mul, ← prodTo_mul]
  exact prodTo_congr (fun i hi => by
    have := ht i hi
    exact G_mul (by grind) (by grind) this (by grind) (by grind))

theorem core (hφ : Hom M φ) (ht : ∀ i, i < d → 0 < t i) (hη : ∀ i, i < d → eps (t i / 4) ≤ η)
    (h16 : 16 * ((d : ℝ) * η) ≤ 1) {w : Nat → ZP p} (hw : Supp M w) (c : Nat → ℝ) :
    mass d t c (fun y => φ y = w) * (1 - (d : ℝ) * η)
      ≤ mass d t (fun _ => 0) (fun y => φ y = fun _ => 0) * (1 + 2 * ((d : ℝ) * η)) ∧
    GV d t * (2 - 4 * ((d : ℝ) * η)) ≤ ((p : ℝ) ^ M * mass d t (fun _ => 0) (fun y => φ y = fun _ => 0)
      + (p : ℝ) ^ M * mass d t c (fun y => φ y = w)) * (1 + 2 * ((d : ℝ) * η)) := by
  obtain ⟨x0, b1, b2, b3⟩ := pow_bounds ht hη h16
  have hs : ∀ i, i < d → 0 < t i / 2 := fun i hi => by have := ht i hi; grind
  have hq : ∀ i, i < d → 0 < t i / 4 := fun i hi => by have := ht i hi; grind
  have hη2 : ∀ i, i < d → eps (t i / 2) ≤ η := fun i hi =>
    Std.le_trans (eps_anti (hq i hi) (by have := ht i hi; grind)) (hη i hi)
  have gq := GV_pos hq
  have gs := GV_pos hs
  have g := GV_pos ht
  have gg := GV_half ht
  have Q := Q_pos (p := p) M
  have hb := prod_th hq hη b1 b2 b3
  have hlo : 0 ≤ GV d (fun i => t i / 4) * (1 - (d : ℝ) * η) := Noise.mul_nonneg' (by grind) (by grind)
  have z0 : ∀ w' : Nat → ZP p, (fun m => w' m - 0) = w' := fun w' => funext fun m => by grind
  obtain ⟨V, hV, l1, u1⟩ := pair hφ ht hb hlo c (fun _ => 0) w
  obtain ⟨Vu, hVu, -, u2⟩ := pair hφ ht hb hlo c c (fun _ => 0)
  obtain ⟨Vv, hVv, -, u3⟩ := pair hφ ht hb hlo (fun _ => 0) (fun _ => 0) (fun _ => 0)
  rw [show (fun i => c i - 0) = c from funext fun i => by grind] at l1 u1
  rw [show (fun i => c i - c i) = fun _ => (0 : ℝ) from funext fun i => by grind] at u2
  rw [show (fun _ : Nat => (0 : ℝ) - 0) = fun _ => (0 : ℝ) from funext fun i => by grind] at u3
  simp only [z0] at hVu hVv
  have hVv' := shift hVv hw
  have hSu := (total_hasSum hs c).fibre (C := Supp M) φ (fun y _ => hφ.supp y)
  have hSv := shift ((total_hasSum hs (fun _ => 0)).fibre (C := Supp M) φ (fun y _ => hφ.supp y)) hw
  have su := (prod_th hs hη2 b1 b2 b3 c).1
  have sv := (prod_th hs hη2 b1 b2 b3 (fun _ => 0)).1
  have qi := Field.mul_inv_cancel (a := (p : ℝ) ^ M) (by grind)
  have hμ : 0 ≤ GV d (fun i => t i / 2) * ((p : ℝ) ^ M)⁻¹ := Noise.mul_nonneg' (by grind) (Noise.inv_nonneg' (by grind))
  have k1 := (hV.mul_left (c := 2) (by grind)).le (hVu.add hVv').ub (fun _ h => h) (fun w' _ => by
    have := OrderedRing.sq_nonneg (a := mass d (fun i => t i / 2) c (fun y => φ y = w')
      - mass d (fun i => t i / 2) (fun _ => 0) (fun y => φ y = fun m => w' m - w m))
    grind)
  have k2 := ((hSu.add hSv).mul_left (c := 4 * (GV d (fun i => t i / 2) * ((p : ℝ) ^ M)⁻¹)) (by grind)).le
    (((hVu.add hVv').add (hV.mul_left (c := 2) (by grind))).add ((count_vec (p := p) M).mul_left
      (c := 4 * (GV d (fun i => t i / 2) * ((p : ℝ) ^ M)⁻¹) * (GV d (fun i => t i / 2) * ((p : ℝ) ^ M)⁻¹))
      (Noise.mul_nonneg' (by grind) hμ))).ub (fun _ h => h) (fun w' _ => by
    have := OrderedRing.sq_nonneg (a := mass d (fun i => t i / 2) c (fun y => φ y = w')
      + mass d (fun i => t i / 2) (fun _ => 0) (fun y => φ y = fun m => w' m - w m)
      - 2 * (GV d (fun i => t i / 2) * ((p : ℝ) ^ M)⁻¹))
    unfold mass at *
    grind)
  generalize mass d t c _ = m at *
  generalize mass d t (fun _ => 0) _ = m0 at *
  generalize prodTo d (fun i => th (t i / 2) (c i)) = Su at *
  generalize prodTo d (fun i => th (t i / 2) 0) = Sv at *
  generalize GV d (fun i => t i / 2) = Gs at *
  generalize GV d (fun i => t i / 4) = Gq at *
  generalize GV d t = Γ at *
  generalize ((p : ℝ) ^ M)⁻¹ = j at *
  generalize (p : ℝ) ^ M = Qv at *
  generalize (d : ℝ) * η = x at *
  clear hV hVu hVv hVv' hSu hSv hb
  constructor
  · apply Noise.le_of_mul_le gq; grind
  · have k3 := Noise.mul_le_left (c := 4 * (Gs * j)) (by grind) (show Gs * (1 - x) + Gs * (1 - x) ≤ Su + Sv by grind)
    have k4 : 4 * (Gs * j) * (Gs * (1 - x) + Gs * (1 - x)) - 4 * (Gs * j) * (Gs * j) * Qv
        ≤ (m0 + m) * (2 * (Gq * (1 + 2 * x))) := by grind
    have k5 := Noise.mul_le_left (Std.le_of_lt Q) k4
    have e1 : Qv * (4 * (Gs * j) * (Gs * (1 - x) + Gs * (1 - x)) - 4 * (Gs * j) * (Gs * j) * Qv)
        = 2 * Gq * (Γ * (2 - 4 * x)) := by grind
    rw [e1] at k5
    apply Noise.le_of_mul_le (c := 2 * Gq) (by grind); grind

theorem kap_mul (ht : ∀ i, i < d → 0 < t i) :
    kap d M t φ * GV d t = (p : ℝ) ^ M * mass d t (fun _ => 0) (fun y => φ y = fun _ => 0) := by
  have := GV_pos ht
  have : GV d t ≠ 0 := by grind
  unfold kap; grind

theorem rhoV_upd {k : Nat} (hk : k < d) (t c : Nat → ℝ) (r a : ℝ) (y : Nat → Int) :
    rhoV d (upd t k r) (upd c k a) y
      = prodTo d (upd (fun i => rho (t i) ((y i : ℝ) - c i)) k 1) * rho r ((y k : ℝ) - a) := by
  unfold rhoV
  rw [prodTo_upd hk, CommSemiring.mul_comm]
  congr 1
  · exact prodTo_congr (fun i _ => by unfold upd; split <;> simp [*])
  · simp [upd]

theorem GV_upd {k : Nat} (hk : k < d) (t : Nat → ℝ) (r : ℝ) :
    GV d (upd t k r) = prodTo d (upd (fun i => G (t i)) k 1) * G r := by
  unfold GV
  rw [prodTo_upd hk, CommSemiring.mul_comm]
  congr 1
  · exact prodTo_congr (fun i _ => by unfold upd; split <;> simp [*])
  · simp [upd]

theorem upd_self {α : Type} (t : Nat → α) (k : Nat) : upd t k (t k) = t := funext fun i => by
  unfold upd; split <;> simp [*]

theorem upd_pos (ht : ∀ i, i < d → 0 < t i) (k : Nat) {r : ℝ} (hr : 0 < r) : ∀ i, i < d → 0 < upd t k r i := fun i hi => by
  unfold upd; split
  · exact hr
  · exact ht i hi

theorem widen_one (ht : ∀ i, i < d → 0 < t i) {k : Nat} (hk : k < d) {r : ℝ} (hr : t k ≤ r) (h : Smooth d M t φ e) :
    Smooth d M (upd t k r) φ e := fun w hw c => by
  have Q := Std.le_of_lt (Q_pos (p := p) M)
  have tk := ht k hk
  have key : ∀ (r a : ℝ), 0 < r → HasSum (fun y => Supp d y ∧ φ y = w)
      (fun y => ((p : ℝ) ^ M * prodTo d (upd (fun i => rho (t i) ((y i : ℝ) - c i)) k 1)) * rho r ((y k : ℝ) - a))
      ((p : ℝ) ^ M * mass d (upd t k r) (upd c k a) (fun y => φ y = w)) := fun r a h0 =>
    ((mass_hasSum (upd_pos ht k h0) (upd c k a) _).mul_left Q).congr (fun _ => Iff.rfl)
      (fun y _ => by rw [rhoV_upd hk]; grind)
  obtain ⟨v, hv, l, u⟩ := widen (S := fun y => Supp d y ∧ φ y = w)
    (a := fun y => (p : ℝ) ^ M * prodTo d (upd (fun i => rho (t i) ((y i : ℝ) - c i)) k 1))
    (p := fun y => (y k : ℝ)) (lo := prodTo d (upd (fun i => G (t i)) k 1) * (1 - e))
    (hi := prodTo d (upd (fun i => G (t i)) k 1) * (1 + e)) tk hr
    (fun y _ => Noise.mul_nonneg' Q (prodTo_nonneg (fun i _ => by
      unfold upd; split
      · grind
      · exact Std.le_of_lt (rho_pos _ _))))
    (fun a => ⟨_, key (t k) a tk, by
      have h1 := h w hw (upd c k a)
      have h2 := GV_upd hk t (t k)
      rw [upd_self] at h2 ⊢
      rw [h2] at h1
      constructor <;> grind⟩) (c k)
  have e1 := hv.unique (key r (c k) (by grind))
  rw [upd_self] at e1
  rw [GV_upd hk, ← e1]
  constructor <;> grind

theorem smooth_congr (h : ∀ i, i < d → t i = t' i) (hs : Smooth d M t φ e) : Smooth d M t' φ e := fun w hw c => by
  have e1 : GV d t' = GV d t := prodTo_congr (fun i hi => by rw [h i hi])
  have e2 : rhoV d t' c = rhoV d t c := funext fun y => prodTo_congr (fun i hi => by rw [h i hi])
  unfold mass
  rw [e1, e2]
  exact hs w hw c

end PD

theorem kap_ge (hφ : Hom M φ) (ht : ∀ i, i < d → 0 < t i) (hη : ∀ i, i < d → eps (t i / 4) ≤ η)
    (h16 : 16 * ((d : ℝ) * η) ≤ 1) : 1 - 4 * ((d : ℝ) * η) ≤ kap d M t φ := by
  have h := (PD.core hφ ht hη h16 (w := fun _ => 0) (fun _ _ => rfl) (fun _ => 0)).2
  have x0 := (PD.pow_bounds ht hη h16).1
  rw [← PD.kap_mul ht] at h
  have g := GV_pos ht
  generalize (d : ℝ) * η = x at *
  have h2 : 1 - 2 * x ≤ kap d M t φ * (1 + 2 * x) := by apply Noise.le_of_mul_le (c := 2 * GV d t) (by grind); grind
  have := Noise.mul_nonneg' x0 x0
  apply Noise.le_of_mul_le (c := 1 + 2 * x) (by grind); grind
theorem smooth_of_kap (hφ : Hom M φ) (ht : ∀ i, i < d → 0 < t i) (hη : ∀ i, i < d → eps (t i / 4) ≤ η)
    (h16 : 16 * ((d : ℝ) * η) ≤ 1) (_he0 : 0 ≤ e) (he1 : e ≤ 1) (h : kap d M t φ ≤ 1 + e) :
    Smooth d M t φ (e + 16 * ((d : ℝ) * η)) := fun w hw c => by
  obtain ⟨h1, h2⟩ := PD.core hφ ht hη h16 hw c
  have x0 := (PD.pow_bounds ht hη h16).1
  have g := GV_pos ht
  have h3 := Noise.mul_le_left (Std.le_of_lt (PD.Q_pos (p := p) M)) h1
  have h4 := Noise.mul_le_right (Std.le_of_lt g) h
  rw [PD.kap_mul ht] at h4
  generalize (d : ℝ) * η = x at *
  generalize mass d t c _ = m at *
  generalize mass d t (fun _ => 0) _ = m0 at *
  generalize (p : ℝ) ^ M = Q at *
  generalize GV d t = Γ at *
  have h5 := Noise.mul_le_right (c := 1 + 2 * x) (by grind) h4
  have xx := Noise.mul_nonneg' x0 x0
  have x1 := Noise.mul_le_left x0 h16
  have x2 := Noise.mul_le_left x0 he1
  constructor
  · have a := Noise.mul_le_left (Std.le_of_lt g) (show (2 - 16 * x) * (1 + 2 * x) ≤ 2 - 4 * x by grind)
    apply Noise.le_of_mul_le (c := 1 + 2 * x) (by grind); grind
  · have a := Noise.mul_le_left (Std.le_of_lt g) (show (1 + e) * (1 + 2 * x) ≤ (1 + (e + 16 * x)) * (1 - x) by grind)
    apply Noise.le_of_mul_le (c := 1 - x) (by grind); grind
theorem Smooth.widen (ht : ∀ i, i < d → 0 < t i) (htt : ∀ i, i < d → t i ≤ t' i) (h : Smooth d M t φ e) :
    Smooth d M t' φ e := by
  have step : ∀ k, k ≤ d → Smooth d M (fun i => if i < k then t' i else t i) φ e := by
    intro k
    induction k with
    | zero => exact fun _ => PD.smooth_congr (fun i _ => by simp) h
    | succ k ih =>
      intro hk
      refine PD.smooth_congr (fun i _ => ?_) (PD.widen_one (fun i hi => ?_) (k := k) (by omega) (r := t' k) ?_ (ih (by omega)))
      · unfold upd
        by_cases e : i = k
        · subst e; simp
        · rw [if_neg e]
          show (if i < k then t' i else t i) = if i < k + 1 then t' i else t i
          by_cases c : i < k
          · rw [if_pos c, if_pos (by omega)]
          · rw [if_neg c, if_neg (by omega)]
      · have := ht i hi; have := htt i hi
        show 0 < if i < k then t' i else t i
        split <;> grind
      · show (if k < k then t' k else t k) ≤ t' k
        rw [if_neg (by omega)]; exact htt k (by omega)
  exact PD.smooth_congr (fun i hi => if_pos hi) (step d (Nat.le_refl d))

end Sm
