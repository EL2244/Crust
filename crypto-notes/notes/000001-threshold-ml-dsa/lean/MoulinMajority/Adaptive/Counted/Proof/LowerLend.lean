import MoulinMajority.Counted.Proof.Forgery.RouteOra
import MoulinMajority.Counted.Proof.Programs.LawResend
import MoulinMajority.Counted.Proof.Programs.TopLend
/-! # The routes of queries, calls passed on, and the sampler, with no setup -/
open Common Cost Moulin.Proof
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 2100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Below
open Classical Shared.Games Shared.GamesMoulin Cost.Val MoulinMajority.Counted.Programs MoulinMajority.Reduction
open Cost.Data (code)
open MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Route MoulinMajority.Counted.Programs.Resend
open MoulinMajority.Counted.Programs.Code (coded_bytes code_bytes keep_top chosen)
open Moulin.Proof.Box (Ora)
open MoulinMajority.IdealSigner (dev)
variable {E : Library}

theorem ora_routes [Flips E] {g β t f : ℕ} [T : Tolls E g] (mat : ∀ u, E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 2 ^ 18)
    (ht : far β g ≤ t) (hf : 2 ^ 29 + 2 ^ 14 + 16 * β + t ≤ f) : Routes E (oraPort β f) oraWay pieceAt pieceOf oraCode := by
  intro z v ⟨e, hs⟩
  cases e
  have few : g * 300 ≤ t := tolls_le ht
  cases z with
  | h y =>
    have l : (pair (num 1) (code y)).size ≤ big β + 2 := by change _ + (code y).size + _ ≤ _ at hs; change 2 + (code y).size + 1 ≤ _; omega
    have H := keep_top (E := E) (δ := 0) (π := t) (e := pieceAt) (d := pieceOf) (z := .h y) (v := code (Ora.h y))
      (c := .pair (.pair (.num 1) .snd) (.num 2048)) (j := 18) (s := big β + 2) (r := sized (2 ^ 18)) rfl rfl l le_rfl
      (toll_le (E := E) (e := pieceAt) (z := .h y) (m := 2048) rfl l (by decide) (tolls_le ht)) fun x hx =>
        coded_bytes (n := 256) (code_bytes (k := 256) hx).symm (by norm_num)
    exact chosen 0 rfl rfl H (by change _ ≤ f; unfold big; omega)
  | a rho =>
    have H : Cost.Ex E 0 (ownPort E pieceAt pieceOf) (code (Ora.a rho)) (call (Piece.a rho)) (sized (2 ^ 18)) (.comp (.keep 2) .snd) (2 ^ 19 + g * 300) := by
      refine ⟨.ask (u := .inr (2, code rho)) rfl fun a u ⟨ha, hu⟩ => ?_⟩
      change u ∈ (E.law 2 _).support at hu
      rw [(mat _).1] at hu
      obtain ⟨A, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
      obtain rfl : a = A := ha.trans (decode_code A)
      have := (mat (code rho)).2
      have : (code rho).size ≤ 258 := Small.out (α := Fin 32 → Fin 256) rho
      have : E.toll (.inr (2, code rho)) ≤ g * 300 := (T.mat _).trans (tolls_le le_rfl)
      refine .ret ⟨⟨rfl, (Small.out (α := Mat) a).trans (by decide +kernel)⟩, ?_⟩
      change 1 + (E.fee 2 (code rho) + 2 * (code rho).size) + 1 + (0 + E.toll (.inr (2, code rho))) ≤ _
      omega
    exact chosen 1 rfl rfl H (by change _ ≤ f; omega)
  | tie rid ω => exact chosen 2 rfl rfl (tie_ex rid ω) (by change _ ≤ f; omega)
theorem resends_ask {β φ} {f : Reduction.Ask → ℕ} (h : ∀ x, f x + 2 ^ 29 + 2 ^ 3 * β ≤ (askPort β φ).fee x) :
    Resends E (askPort β φ) { askPort β φ with fee := f } .id := resends_id fun x v u => by
  refine le_trans ?_ (h x)
  have : big β = 2 ^ 28 + 8 * β := rfl
  cases x with
  | hashCall y => have := u.2.2; rw [marked u.1 (u.2.1 ▸ bytes_ne _)]; omega
  | publish c rho =>
    obtain rfl : v = _ := u; have := tag_size 1; have := Small.out c; have := fn_size rho
    change _ + ((num 1).size + ((code c).size + (code rho).size + 1) + 1) + _ ≤ _; omega
  | use y => have := tagged u.1; have := use_size u.2; omega

variable {D : Val → PMF ℤ} {ε : NNReal} {π : ℕ} (h : Samples D ε) (law : ∀ v, E.law 4 v = (D v).map code ∧ E.fee 4 v + 2 ≤ π)
include h law
theorem ex_draw {Q : Type} {R : Q → Type} {J : Port Q R} (i : ℕ) (hi : i < 135) (u : ℤ) (hu : |u| < 2 ^ 80)
    {s : ℝ} {b n : ℕ} (e : width i = s) (hs : s ≤ 2 ^ b) (hb : 40 ≤ b ∧ b + 11 ≤ n := by omega) :
    Cost.Ex E ε J (code (i, u)) (sample (gauss s (u / Moulin.P))) (sized n) (.draw 4) π := by
  subst e
  obtain ⟨h1, h2⟩ := h ⟨i, hi⟩ u hu
  replace h2 : ∀ S, (gauss (width i) (u / Moulin.P)).toOuterMeasure S ≤ (D (code (i, u))).toOuterMeasure S + ε := h2
  refine ⟨?_⟩
  change Sim _ _ _ (.draw _ .ret) (.draw (E.law 4 _) _)
  rw [(law _).1]
  refine Sim.nearBy' 1 (by simpa using h2) code fun z hz => .ret ⟨⟨rfl, ?_⟩, (law _).2⟩
  have a : |(u : ℝ) / Moulin.P| ≤ 2 ^ b := by
    have : |(u : ℝ)| ≤ 2 ^ 80 := by exact_mod_cast hu.le
    refine le_trans ?_ (pow_le_pow_right₀ one_le_two hb.1)
    rw [abs_div, div_le_iff₀ (by norm_num)]
    exact this.trans (by norm_num)
  have p : (0 : ℝ) < 2 ^ b := by positivity
  have b' : |(z : ℝ)| < 2 ^ (b + 7) := by
    have := h1 z hz; have := abs_sub_abs_le_abs_sub (z : ℝ) (u / Moulin.P); rw [pow_add]; dsimp only at *; linarith
  have c : z.natAbs < 2 ^ (b + 7) := by
    have : |z| < 2 ^ (b + 7) := by exact_mod_cast b'
    rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  exact (size_int z).2.1.trans (by have := Nat.size_le.2 c; omega)
theorem gauss_of (cut : 1 / 2 ^ 1000 ≤ ε) : Gauss E ε π where
  slack := by simpa [ENNReal.coe_inv] using ENNReal.coe_le_coe.2 cut
  wide Q R J := by
    have := ex_draw h law (J := J) (n := 64) 0 (by omega) 0 (by norm_num) rfl (dev_le (13, 0) 39 (by decide +kernel))
    rwa [Int.cast_zero, zero_div] at this
  near Q R J c two u hu := by
    have one (i) (hi : i < 135) (d) (e : width i = Chain.width d) (l) := ex_draw h law (J := J) (n := 64) i hi u hu e (width_le d l)
    cases c <;> cases two
    exacts [one 1 (by omega) _ rfl (by decide +kernel), one 2 (by omega) _ rfl (by decide +kernel),
      one 3 (by omega) _ rfl (by decide +kernel), one 4 (by omega) _ rfl (by decide +kernel)]
  full Q R J c two := by
    have one (i) (hi : i < 135) (d) (e : width i = dev d) (l : squares d ≤ 2 ^ (2 * 55)) := by
      have := ex_draw h law (J := J) (n := 70) i hi 0 (by norm_num) e (dev_le d 55 l)
      rwa [Int.cast_zero, zero_div] at this
    cases c <;> cases two
    exacts [one 5 (by omega) _ rfl (by decide +kernel), one 6 (by omega) _ rfl (by decide +kernel),
      one 7 (by omega) _ rfl (by decide +kernel), one 8 (by omega) _ rfl (by decide +kernel)]
  excess Q R J f two h1 h2 := by
    intro d
    have l := thin_le f (by omega) h1
    have b : two.toNat ≤ 1 := two.toNat_le
    have := ex_draw h law (J := J) (n := 70) (7 + 2 * f + two.toNat) (by omega) 0 (by norm_num)
      (s := √((f + 1) * dev (narrowChain f d) ^ 2 - dev d ^ 2)) (by
        rw [width, if_neg (by omega), if_neg (by omega), if_neg (by omega), show (7 + 2 * f + two.toNat - 7) / 2 = f by omega,
          show (7 + 2 * f + two.toNat - 7) % 2 = two.toNat by omega]
        cases two <;> rfl) (excess_le f _ _ (by cases two; exacts [l.1, l.2]))
    rwa [Int.cast_zero, zero_div] at this
end MoulinMajority.Counted.Below
