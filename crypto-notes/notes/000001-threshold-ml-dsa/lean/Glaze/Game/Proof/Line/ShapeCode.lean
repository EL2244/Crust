import Glaze.Game.Proof.Line.MassCode
/-! # Code for the shifts and the cosine -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Cheater
open Common hiding Vec
open MeasureTheory Real Classical JointTest Heavy Cost Cost.Val
open Cost.Leak (fits abs_lt_of abs_div_le held_lt below expNeg ev_pair scaled_le ex_map)
open Cost.Nilas (lib ex_bind')
open Data (code)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' : Cost.Code} {a b k m m' n : ℕ} {x : ℤ} {r : Rep α} {r' : Rep β}


abbrev Shaped := (ZMod 32 × ZMod 32) × ℤ
/-- Shifts, and a cosine of size at most 1. -/
abbrev shaped : Rep Shaped := fun y u => both shifts (int (P + 16)) y u ∧ y.2.natAbs ≤ 2 ^ P
theorem ex_bind {l : PMF α} {f : α → PMF β} (h : Ex E 0 J v (sample l) r c m) (h' : ∀ z : Cost.Held r, Ex E 0 J (.pair v z.w) (sample (f z.a)) r' c' m') :
    Ex E 0 J v (sample (l.bind f)) r' (.comp c' (.pair .id c)) (m + m' + 3) := ex_draw h h'
theorem pairs_made : Cost.Made 60 fun g => ∀ v, Plays v (Common.unif (ZMod 32 × ZMod 32)) shifts g 100 :=
  ⟨_, fun v Q R J => Ex.mono (r := both (sized _) (sized _)) inferInstance
    (fun _ _ q => ⟨sized_le (by decide +kernel) q.1, sized_le (by decide +kernel) q.2⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem edge {k : ℕ} (h : -2 ^ k ≤ x) (h' : x < -2 ^ k + 2 ^ (k + 1)) : x.natAbs ≤ 2 ^ k :=
  natAbs_le_pow (abs_le.2 ⟨h, by rw [pow_succ] at h'; linarith⟩)
theorem cosine_made : Cost.Made 400 fun g => ∀ v, Plays v (evenBy (-2 ^ P) (P + 1)) (fun z u => int (P + 16) z u ∧ z.natAbs ≤ 2 ^ P) g 2100000 :=
  ⟨_, fun v Q R J => by
    have A := Ex.from (ev_negPow (E := lib) (v := v) P) fun u q =>
      (even_made.spec _ (P + 1) (P + 5) u (by decide) le_rfl q Q R J).after (c' := .pair (.num (P + 1)) .id) (v := u) rfl
    exact A.mono (fun _ _ q => ⟨sized_le (by decide) q.1, edge q.2.1 q.2.2⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem offer_made : Cost.Made 500 fun g => ∀ v,
    Plays v ((Common.unif (ZMod 32 × ZMod 32)).bind fun j => (evenBy (-2 ^ P) (P + 1)).map (j, ·)) shaped g 2101000 :=
  ⟨_, fun v Q R J => (ex_bind (r' := shaped) (f := fun j => (evenBy (-2 ^ P) (P + 1)).map (j, ·)) (pairs_made.spec v Q R J) fun j => Ex.alike (alike_map _ _)
    (ex_map (f := (j.a, ·)) (cosine_made.spec _ Q R J) fun z => (ev_pair (Short.ev_sf j.ok) (ev_snd z.ok.1)).as fun _ q => ⟨q, z.ok.2⟩)).mono
      (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## The coin -/
theorem drop_made : Cost.Made 1500 fun g => ∀ E (z : ℤ) w, int 660 z w → Ev E w (expNeg (96 * 2 ^ 640 - z).toNat) (sized 642) g 34430000 :=
  ⟨_, fun E z w p => by
    have : Has _ z w := ⟨p⟩
    have A := (inferInstance : Ev E w (96 * 2 ^ 640 - z).toNat (sized _) _ _).comp fun u q =>
      Cost.Leak.exp_made.spec E _ u (sized_le (by decide +kernel) q)
    exact A.mono (fun _ => Cost.Leak.weight_sized) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem cut_made : Cost.Made 30 fun g => ∀ a b E (s t : ℕ) u w, sized a s u → sized b t w →
    Ev E (.pair u w) (s * t / 2 ^ 640) (sized (a + b)) g (a * b + a + b + 40) :=
  ⟨_, fun a b E s t u w p p' => ((Cost.Leak.ev_mul (Short.ev_fst p) (ev_snd p')).shr (ev_num 640 11)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem dens_le : |2 ^ 19 * exp (-96) / Qty.dens| ≤ 2 ^ 20 := by
  have a := Qty.dens_pos; have b := Qty.dens_mul
  have d : Qty.betaInt 0 127 ≤ 1 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1) (f := fun t : ℝ => t ^ 0 * (1 - t ^ 2) ^ 127) fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [pow_zero, one_mul, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (by rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [ht.1, ht.2])
    exact (le_abs_self _).trans (this.trans (by norm_num))
  have e : exp (-96 : ℝ) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  rw [abs_of_pos (by positivity), div_le_iff₀ a]
  nlinarith
/-- The number under the coin. -/
def ceiling (l : ℕ) : ℕ := massBy l * (fix 640 (2 ^ 19 * exp (-96) / Qty.dens)).toNat / 2 ^ 640
theorem ceiling_made : Cost.Made (2 ^ 20 + 800) fun g => ∀ E (l : ℕ) w, sized 644 l w → l ≤ 2 ^ 642 → Ev E w (ceiling l) (sized 1465) g (2 ^ 30 + 600000) :=
  have M : Cost.Made _ _ := massCode
  have B := const_made (fix_lt (k := 640) dens_le)
  ⟨_, fun E l w p h => by
    have A := (M.spec E l w p h).via (ev_toNat (B.spec E w)) (cut_made.spec _ _ E _ _)
    rw [ceiling]; exact A.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def toss (x : Entry) (l e : ℕ) (y : Shaped) : PMF Bool := chance (cap y.2 * expNeg (96 * 2 ^ 640 - rise x l y).toNat / 2 ^ 640) e
theorem toss_made : Cost.Made 19000 fun g => ∀ (x : Entry) (l e : ℕ) (y : Shaped) w u z, l ≤ 2 ^ 642 → both entry (sized 644) (x, l) w → sized 1465 e u → shaped y z →
    Plays (.pair (.pair w u) z) (toss x l e y) (sized 2) g 46000000 :=
  have M : Cost.Made _ _ := riseCode
  ⟨_, fun x l e y w u z h p p' q Q R J => by
    have A := (rd (E := lib) (v := .pair (.pair w u) z) (.comp .snd .snd) 3 q.1.2).comp fun s t => cap_made.spec lib _ s t q.2
    have B := ((ev_pair (Short.ev_ff (E := lib) (b := u) p) (ev_snd q.1)).comp fun s => M.spec lib x l y s h q.2).comp (drop_made.spec lib _)
    have D := A.via B (cut_made.spec _ _ lib _ _)
    rw [toss]
    exact (ex_via D (Short.ev_sf p') fun s s' t t' => chance_made.spec _ _ 1465 s s' (sized_le (by decide) t) t' Q R J).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_first : Ev E v ((0, 0) : Shaped) shaped (.pair (.pair (.num 0) (.num 0)) (.pair (.num 0) (.num 0))) 7 :=
  ⟨_, _, rfl, ⟨⟨⟨⟨rfl, by decide⟩, rfl, by decide⟩, rfl, by decide⟩, Nat.zero_le _⟩, by decide⟩
theorem shape_eq (x : Entry) (l : ℕ) : shapeBy x l = retry (3 * 2 ^ 26) ((Common.unif _).bind fun j => (evenBy (-2 ^ P) (P + 1)).map (j, ·))
    (toss x l (ceiling l)) (0, 0) := by unfold shapeBy toss ceiling; rfl
theorem _root_.Glaze.Game.Line.shapeCode : ShapeCode :=
  ⟨_, fun x l w h p Q R J => by
    have A := (rd (E := lib) (v := w) .snd 1 p.2).comp fun s t => ceiling_made.spec lib l s t h
    have last := fun u (q : sized 1465 (ceiling l) u) => ex_retry (J := J) (n := 3 * 2 ^ 26)
      (ok := toss x l (ceiling l)) (offer_made.spec (.pair w u) Q R J)
      (fun z => toss_made.spec x l _ z.a w u z.w h p q z.ok Q R J) ev_first
    rw [shape_eq]
    exact (ex_keep A last).mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line.Cheater
