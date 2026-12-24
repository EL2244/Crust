import Glaze.Game.Proof.Line.ShapeTools
import Glaze.Game.Proof.Line.FreeCodeParts
/-! # Code for the dither and for a tilted score -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Tally
open Common hiding Vec
open Real Classical JointTest Heavy Cost Cost.Val Ops
open Cost.Leak (fits abs_lt_of abs_div_le held_lt ev_pair ex_map draw_pure)
open Cost.Nilas (lib)
open Cost.Short (ev_up ev_sf ev_ff ev_fst)
open Cheater (rd ex_keep ex_draw ex_via fix_lt abs_le_pow)
open Data (code)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' : Cost.Code} {a b m m' : ℕ} {r : Rep α} {r' : Rep β}

/-! ## The dither -/
theorem inverse_lt : (fix 640 (1 / unit)).natAbs < 2 ^ 681 := fix_lt (a := 40) (by
  have := Qty.unit_mem.1
  have p : 0 < unit := by linarith
  rw [abs_of_pos (by positivity), div_le_iff₀ p]; linarith)
theorem unit_lt : (fix 700 unit).natAbs < 2 ^ 701 := fix_lt (a := 0) (by
  have := Qty.unit_mem
  rw [abs_le]; constructor <;> linarith [this.1, this.2])
/-- The factor of the square. -/
def steep : ℤ := fix 700 (unit ^ 2 / (2 * (2⁻¹ ^ 28 + unit ^ 2 / 12)))
theorem steep_lt : steep.natAbs < 2 ^ 704 := fix_lt (a := 3) (by
  have p : (0 : ℝ) < 2⁻¹ ^ 28 := by positivity
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg unit])
/-- The centre in units, at 640 places. -/
def centre (θ : ℤ) : ℤ := (θ - 2 ^ 611) * fix 640 (1 / unit) / 2 ^ 640
theorem centre_made : Cost.Made 1200 fun g => ∀ E (θ : ℤ) w, int 680 θ w → Ev E w (centre θ) (int 724) g 600000 :=
  ⟨_, fun E θ w p => by
    have : Has _ θ w := ⟨p⟩
    have A := (const_made inverse_lt).spec E w
    have b : |centre θ| ≤ 2 ^ 719 := by
      have a := abs_lt_of (a := 677) p
      have s : |θ - 2 ^ 611| ≤ 2 ^ 678 := (abs_sub _ _).trans (by rw [abs_of_pos (a := (2 : ℤ) ^ 611) (by positivity)]; linarith)
      refine abs_div_le (by positivity) ?_
      rw [abs_mul]
      exact (mul_le_mul s (abs_le_pow inverse_lt.le) (abs_nonneg _) (by positivity)).trans_eq (by norm_num)
    exact ((inferInstance : Ev E w ((θ - 2 ^ 611) * fix 640 (1 / unit) / 2 ^ 640) (sized _) _ _).tight (fits b)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem foot_made : Cost.Made 400 fun g => ∀ E (u : ℤ) w, int 724 u w → Ev E w (u / 2 ^ 640 - 2 ^ 30) (int 89) g 6000 :=
  ⟨_, fun E u w p => by
    have : Has _ u w := ⟨p⟩
    have a : |u / 2 ^ 640| ≤ 2 ^ 81 := abs_div_le (by positivity) ((abs_lt_of (a := 721) p).le.trans_eq (by norm_num))
    have b : |u / 2 ^ 640 - 2 ^ 30| ≤ 2 ^ 84 := (abs_sub _ _).trans (by rw [abs_of_pos (a := (2 : ℤ) ^ 30) (by positivity)]; linarith)
    exact ((inferInstance : Ev E w (u / 2 ^ 640 - 2 ^ 30) (sized _) _ _).tight (fits b)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem fall_made : Cost.Made 1400 fun g => ∀ E (u n : ℤ) w z, int 724 u w → int 90 n z →
    Ev E (.pair w z) ((n * 2 ^ 640 - u) ^ 2 * steep / 2 ^ 1340) (int 900) g 1700000 :=
  ⟨_, fun E u n w z p q => by
    have : Has _ u w := ⟨p⟩; have : Has _ n z := ⟨q⟩
    have A := (const_made steep_lt).spec E (.pair w z)
    exact (inferInstance : Ev E (.pair w z) ((n * 2 ^ 640 - u) ^ 2 * steep / 2 ^ 1340) (sized _) _ _).mono
      (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem dither_eq (θ : ℤ) : ditherBy θ = retry (2 ^ 13) (evenBy (centre θ / 2 ^ 640 - 2 ^ 30) 31)
    (fun n => coin ((n * 2 ^ 640 - centre θ) ^ 2 * steep / 2 ^ 1340)) 0 := by unfold ditherBy centre steep; rfl
theorem _root_.Glaze.Game.Line.ditherCode : DitherCode :=
  ⟨_, fun θ w p Q R J => by
    have last := fun u (q : int 724 (centre θ) u) => ex_retry (J := J) (n := 2 ^ 13)
      (ok := fun n => coin ((n * 2 ^ 640 - centre θ) ^ 2 * steep / 2 ^ 1340))
      ((ex_via (ev_num 31 6) (foot_made.spec lib _ u q) fun a b g g' =>
        (sized_num.1 g).1 ▸ even_made.spec _ 31 89 b (by decide) (by decide) g' Q R J).mono (r₁ := int 90) (fun _ _ h => h.1) le_rfl)
      (fun z => Ex.from (fall_made.spec lib _ z.a u z.w q z.ok) fun y g => coin_made.spec _ 900 y g Q R J) ((inferInstance : Ev lib u (0 : ℤ) (sized 3) _ _).as fun _ => sized_le (by decide))
    rw [dither_eq]
    exact (Ex.from (centre_made.spec lib θ w p) last).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

/-! ## A tilted score -/
theorem slack_lt : (fix 640 0.0012).natAbs < 2 ^ 641 := fix_lt (a := 0) (by rw [abs_le]; constructor <;> norm_num)
/-- The mean of the score. -/
def aim (ρ : Row) (s g : ℤ) : ℤ := (2 * s - 1) * fix 640 (ρ.B ^ 2 / 2) + fix 640 ρ.B * short g / 2 ^ 640
theorem aim_made {ρ : Row} (h : ρ ∈ rows) : Cost.Made 2200 fun k => ∀ E (s g : ℤ) w z, int 12 s w → int (P + 16) g z →
    Ev E (.pair w z) (aim ρ s g) (int 680) k 800000 :=
  have B := (Prem.rowFacts h).B
  have b₁ : (fix 640 ρ.B).natAbs < 2 ^ 641 := fix_lt (a := 0) (by rw [abs_le]; constructor <;> linarith)
  have b₂ : (fix 640 (ρ.B ^ 2 / 2)).natAbs < 2 ^ 641 := fix_lt (a := 0) (by rw [abs_le]; constructor <;> nlinarith)
  ⟨_, fun E s g w z p q => by
    have : Has _ s w := ⟨p⟩
    have S := (ev_snd (E := E) (v := w) q).comp fun u t => Free.short_made.spec E 16 g u t (by decide)
    have C₁ := (const_made b₁).spec E (.pair w z)
    have C₂ := (const_made b₂).spec E (.pair w z)
    exact (inferInstance : Ev E (.pair w z) ((2 * s - 1) * fix 640 (ρ.B ^ 2 / 2) + fix 640 ρ.B * short g / 2 ^ 640) (sized _) _ _).mono
      (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem undo_made : Cost.Made 2200 fun k => ∀ E (s θ n : ℤ) w u z, int 12 s w → int 680 θ u → int 90 n z →
    Ev E (.pair (.pair w u) z) (|s| * fix 640 0.0012 - s * (n * fix 700 unit / 2 ^ 60 - θ)) (int 800) k 200000 :=
  ⟨_, fun E s θ n w u z p p' q => by
    have : Has _ s w := ⟨p⟩; have : Has _ θ u := ⟨p'⟩; have : Has _ n z := ⟨q⟩
    have C₁ := (const_made slack_lt).spec E (.pair (.pair w u) z)
    have C₂ := (const_made unit_lt).spec E (.pair (.pair w u) z)
    exact (inferInstance : Ev E (.pair (.pair w u) z) (|s| * fix 640 0.0012 - s * (n * fix 700 unit / 2 ^ 60 - θ)) (sized _) _ _).mono
      (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- The dither and its coin. -/
def settle (s θ : ℤ) : PMF (Option ℤ) := ditherBy θ >>= fun n => keepBy (|s| * fix 640 0.0012 - s * (n * fix 700 unit / 2 ^ 60 - θ)) n
theorem settle_made (d : DitherCode) : Cost.Made (2 ^ 14 + 3400) fun k => ∀ (s θ : ℤ) w u, int 12 s w → int 680 θ u →
    Plays (.pair w u) (settle s θ) (maybe (int 90)) k (2 ^ 39 + 35000000) :=
  have d : Cost.Made (2 ^ 14) _ := d
  ⟨_, fun s θ w u p q Q R J => by
    rw [settle]
    exact (ex_draw (f := fun n => keepBy (|s| * fix 640 0.0012 - s * (n * fix 700 unit / 2 ^ 60 - θ)) n)
      (Ex.from (ev_snd q) fun y g => d.spec θ y g Q R J) fun n => ex_via (undo_made.spec lib s θ n.a w u n.w p q n.ok) (ev_snd n.ok)
        fun a b g g' => keep_made.spec _ (int 90) _ n.a 800 a b g g' Q R J).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem leaning_eq (ρ : Row) (s : ℤ) : leaningBy ρ s = normalBy >>= fun g => settle s (aim ρ s g) := by unfold leaningBy settle aim; rfl
theorem _root_.Glaze.Game.Line.leaningCode_of (hN : NormalCode) (d : DitherCode) : LeaningCode := fun ρ h =>
  have N : Cost.Made (2 ^ 22) _ := hN
  ⟨_, fun s w l p Q R J => by
    rw [leaning_eq]
    exact (ex_draw (f := fun g => settle s (aim ρ s g)) (N.spec w Q R J) fun g => ex_via (ev_fst p) ((aim_made h).spec lib s g.a w g.w p g.ok)
      fun a b t t' => (settle_made d).spec s _ a b t t' Q R J).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem _root_.Glaze.Game.Line.leaningCode (hN : NormalCode) : LeaningCode := leaningCode_of hN ditherCode

end Glaze.Game.Line.Tally
