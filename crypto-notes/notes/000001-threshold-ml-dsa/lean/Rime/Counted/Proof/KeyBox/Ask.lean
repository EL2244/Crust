import Rime.Counted.Proof.KeyBox.Price
import Rime.Counted.Proof.KeyBox.ReadImage
import Rime.Counted.Proof.KeyBox.ReadMat
open Cost
noncomputable section
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w a : Val} {α β : Type} {b j k lv m n n' : ℕ} {c c' : Code} {s : Box' x.T}

abbrev pass : Code := askAt 0 .fst
abbrev onPoint (c : Code) : Code := .comp c (.pair (.comp .snd (.comp .snd .fst)) (.comp .fst .snd))
variable (x lv) in
abbrev points [Level lv] : List Code := List.replicate 19 pass ++ [onPoint (pieceKey_made x lv).code, pass, pass, onPoint (coin_made x lv).code,
  onPoint (dealt_made x lv).code, .comp (.comp (.pair (.comp .id .fst) (.comp .id .snd)) .id) (onPoint (rho_made x lv).code), pass, onPoint (image_made x lv).code]
variable (x lv) in
abbrev askCode [Level lv] : Code := pick (.comp .fst .fst) [pick (.comp .fst (.comp .snd .fst)) (points x lv) 0,
  .comp (matrix_made x lv).code (.pair (.comp .snd .fst) (.comp .fst .snd)), pass, pass] 0
variable [L : Level lv] {t : Val} {z : Ora x.T}
theorem fee_pass : oraFee θ φ z + (code (back θ z)).size + 1000 ≤ oraFee θ ((rates x lv).at φ) z := by
  rcases L.out with rfl | rfl | rfl <;> simp only [oraFee, rates, Rates.at, Price.at, pick3_eq, Nat.add_mul, one_mul] <;> split_ifs <;> omega
omit L in
theorem ex_forward (h : oraCall θ φ z w) : _root_.Cost.Ex E δ (lowPort θ φ) (pair w t) (base z) exact pass (1 + (code (back θ z)).size + oraFee θ φ z + 5) :=
  ex_base (y := z) (r := fun z u => u = w) ⟨_, _, rfl, rfl, le_rfl⟩ (by rintro _ rfl; exact ⟨h, h.1.1 ▸ le_rfl⟩)
theorem at_point {p : Keygen.Low x.T α} {r : _root_.Cost.Rep α} {u : Val} (k : ℕ) (hc : (points x lv)[k]? = some c)
    (h : _root_.Cost.Ex E δ (lowPort θ φ) (pair (pair (num 0) (pair (num k) u)) t) p r c n) (l : n + 800 ≤ n') :
    _root_.Cost.Ex E δ (lowPort θ φ) (pair (pair (num 0) (pair (num k) u)) t) p r (askCode x lv) n' := by
  have k27 : k < 27 := (List.getElem?_eq_some_iff.1 hc).1
  have := Nat.size_le.2 (show k < 2 ^ 5 by omega)
  refine (Ex.pick (k := 0) (m := 3) rfl rfl (Ex.pick (k := k) (m := 5) rfl hc h)).mono (fun _ _ => id) ?_
  have : (k + 1) * (5 + 3 * k.size + 6) ≤ 27 * 26 := Nat.mul_le_mul k27 (by omega)
  simp only [sizes]; omega
omit L in
theorem fee_short (p : Price) (h : Heavy z = false) (e : p.Le { (rates x lv).call with a := (rates x lv).call.a - 900 }) :
    p.at φ + 900 ≤ oraFee θ ((rates x lv).at φ) z := by
  have := e.at φ; simp only [oraFee, h, rates, Rates.at, Price.at] at *; simp; omega
theorem fee_long (p : Price) (h : Heavy z = true) (e : p.Le { (rates x lv).big with a := (rates x lv).big.a - 900 }) :
    p.at φ + 900 ≤ oraFee θ ((rates x lv).at φ) z := by
  have := e.at φ
  have : 900 ≤ (rates x lv).big.a := by rcases L.out with rfl | rfl | rfl <;> simp [rates, pick3]
  simp only [oraFee, h, Rates.at, Price.at] at *; simp; omega
theorem asking_made (x : Caps) (lv : ℕ) [L : Level lv] : Made 20000 fun c => ∀ E φ [Lends E x φ] (θ : Ghost x) δ j (s : Box' x.T) z w t,
    oraCall θ φ z w → dataAt j s.data t.fst → _root_.Cost.Ex E δ (lowPort θ φ) (pair w t) (Keygen.ask (T := x.T) x.U x.dl lv s z) exact c (oraFee θ ((rates x lv).at φ) z) := by
  refine ⟨askCode x lv, fun E φ _ θ δ j s z w t h g => ?_, ?_⟩
  swap
  · simp only [askCode, points, List.replicate, List.cons_append, List.nil_append]
    exact Sized.out.trans (by decide +kernel)
  have := rowed E
  have P := ex_forward (E := E) (δ := δ) (t := t) h; have F := fee_pass (θ := θ) (φ := φ) (lv := lv) (z := z)
  obtain ⟨⟨rfl, -⟩, -, f⟩ := h
  rcases z with p | y | y | y
  · cases p
    case pieceKey k d C =>
      exact at_point 19 rfl ((((pieceKey_made x lv).spec E φ θ δ j s (k, d, C) _ trivial g).after (k := 9) rfl).mono (fun _ _ e => e.1) le_rfl)
        (by have := fee_short (θ := θ) (φ := φ) (lv := lv) (z := .h (.pieceKey k d C)) (shortPrice lv) rfl (by simp [Price.Le, rates, shortPrice]); omega)
    case coin d i k =>
      exact at_point 22 rfl ((((coin_made x lv).spec E φ θ δ j s (d, i, k) _ trivial g).after (k := 9) rfl).mono (fun _ _ e => e.1) le_rfl)
        (by have := fee_short (θ := θ) (φ := φ) (lv := lv) (z := .h (.coin d i k)) (shortPrice lv) rfl (by simp [Price.Le, rates, shortPrice]); omega)
    case dealDigest d i e l =>
      exact at_point 23 rfl ((((dealt_made x lv).spec E φ θ δ j s (d, i, e, l) _ f g).after (k := 9) rfl).mono (fun _ _ e => e.1) le_rfl)
        (by have := fee_short (θ := θ) (φ := φ) (lv := lv) (z := .h (.dealDigest d i e l)) (shortPrice lv) rfl (by simp [Price.Le, rates, shortPrice]); omega)
    case rho V y =>
      exact at_point 24 rfl ((((rho_made x lv).spec E φ θ δ j s (V, y) _ trivial g).after (k := 9) rfl).recode (r₁ := exact)
        fun z => (ev_id z.ok).encoded.into) (by
          have := fee_long (θ := θ) (φ := φ) (lv := lv) (z := .h (.rho V y)) { rhoPrice lv with a := (rhoPrice lv).a + 100 } rfl (by
            rcases L.out with rfl | rfl | rfl <;> simp [Price.Le, rates, rhoPrice, pick3])
          simp only [Price.at] at *; omega)
    case image V i y =>
      exact at_point 26 rfl (((image_made x lv).spec E φ θ δ j s (V, i, y) _ trivial g).after (k := 9) rfl) (by
        have := fee_long (θ := θ) (φ := φ) (lv := lv) (z := .h (.image V i y)) (imagePrice lv) rfl (by
          rcases L.out with rfl | rfl | rfl <;> simp [Price.Le, rates, imagePrice, pick3]); omega)
    all_goals exact at_point _ rfl P (by omega)
  · refine (Ex.pick (k := 1) (m := 3) rfl rfl (((matrix_made x lv).spec E φ θ δ j s y _ trivial g).after (k := 7) rfl)).mono (fun _ _ e => e.1) ?_
    have := fee_long (θ := θ) (φ := φ) (lv := lv) (z := .a y) { a := 1000, big := 1, bit := 261 } rfl (by
      rcases L.out with rfl | rfl | rfl <;> simp [Price.Le, rates, pick3])
    simp only [sizes]; omega
  · exact (Ex.pick (k := 2) (m := 3) rfl rfl P).mono (fun _ _ => id) (by simp only [sizes]; omega)
  · exact (Ex.pick (k := 3) (m := 3) rfl rfl P).mono (fun _ _ => id) (by simp only [sizes]; omega)
end Rime.Counted.KeyBox
