import Ogive.Witness.Runs.Base
/-! # Picks and the signature on an opened sum near zero -/
noncomputable section
namespace Ogive.Witness.Runs
open Classical Common Function
open Rime.Live (fine)
open Rime.Live.Sign (ev ev_bind ev_each ev_map ev_pure)
open Finset hiding image
attribute [local irreducible] w1Encode Common.sampleInBall fine Rime.combine
variable {f : Form} {π : Plan} {Y : Type}

theorem cells_const (c : Fq) (hid v : ℕ) (hv : ((((c.val * 2 ^ 16 + q / 2) / q : ℕ) : ZMod (2 ^ 16)) + 2048).val = v) (h : v < 4096) :
    (Rime.cells 0 hid fun _ => c).w1 0 = 0 ∧ (Rime.cells 0 hid fun _ => c).o 0 = fun _ => 8 * ((v : ℤ) - 2048) := by
  have e (κ p) : ((Rime.phases 0 fun _ => c).a κ p + (Rime.phases 0 fun _ => c).b κ p + 2048).val = v := by
    simp only [Rime.Phases.a, Rime.Phases.b, Rime.phases, Rime.Witness.phase_zero, Fin.getElem_fin, Vector.getElem_ofFn, Pi.zero_apply,
      Rime.Witness.turn_zero, add_zero]
    exact hv
  have z (n o p) : Rime.flip n o 0 p = 0 := by simp [Rime.flip]
  constructor <;> funext p <;> simp only [Rime.cells, z, Fin.getElem_fin, Vector.getElem_ofFn, e, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h] <;> simp
theorem score_least {r x : ℤ} (h : 0 ≤ r ∧ r ≤ 5000) (hx : |x| ≤ 11000) (y : ℤ) :
    let s (x : ℤ) := let d := 16384 - min |(x + 32768) % 2 ^ 16 - 32768| 32767; let g := max (r - |d|) 0 / 4; if 0 ≤ d then g ^ 2 else 2 * (r / 4) ^ 2 - g ^ 2
    s x = 0 ∧ 0 ≤ s y := by
  refine ⟨?_, ?_⟩
  · have e : (x + 32768) % 2 ^ 16 - 32768 = x := by rw [abs_le] at hx; omega
    have m : min |x| 32767 = |x| := min_eq_left (by omega)
    have a : |16384 - (|x|)| = 16384 - |x| := abs_of_nonneg (by omega)
    simp only [e, m, a]
    rw [if_pos (by omega), max_eq_right (by omega)]; rfl
  · dsimp only; split
    · positivity
    · exact Rime.Witness.score_pos h.1 (abs_nonneg _)
theorem choose_small {ρ : Row} (hh : ρ.hid ≤ 30000) {C : Rime.Cells} {x : ℤ} (hx : |x| ≤ 11000) (e : C.o 0 = fun _ => x) :
    ρ.choose f 0 C (fun _ => sampleInBall fine) = some 0 := by
  have r : (0 : ℤ) ≤ (ρ.hid * 24 / 10 * 2 ^ 19 / q : ℕ) ∧ ((ρ.hid * 24 / 10 * 2 ^ 19 / q : ℕ) : ℤ) ≤ 5000 := by unfold q; omega
  have t (p : Fin (6 * 256)) : (modpm ((0 : Vec 6 Fq) p).val 8192 * 2 ^ 19 + q / 2) / q = 0 := by simp [modpm, q]
  have z (c) : scale (n := 6) c (fun _ => (0 : ℤ)) = 0 := Rime.Live.Sign.scale_zero c
  cases f with
  | three =>
    simp only [Row.choose, AllLive.Row.choose, Common.low_form, t, z]
    rw [List.filter_eq_self.2 fun _ _ => decide_eq_true AllLive.Witness.fine_filter, List.finRange_succ]
    refine Rime.Witness.least_first _ _ _ fun m _ => ?_
    simp only [e, Pi.zero_apply, add_zero]
    exact le_trans (le_of_eq (sum_eq_zero fun p _ => (score_least r hx 0).1)) (sum_nonneg fun p _ => (score_least r hx _).2)
  | pairs _ =>
    simp only [Row.choose, Rime.choose, Common.low_form, t, Rime.Live.fine_admissible, List.filter_true, List.finRange_succ (n := 7), Fin.getElem_fin, Vector.getElem_ofFn, z]
    refine Rime.Witness.least_first _ _ _ fun m _ => ?_
    simp only [e, Pi.zero_apply, add_zero]
    exact le_trans (le_of_eq (sum_eq_zero fun p _ => (score_least r hx 0).1)) (sum_nonneg fun p _ => (score_least r hx _).2)
attribute [local irreducible] Rime.cells Row.choose
/-- What the runs need of the opened sum. -/
def Plan.Fine (π : Plan) (f : Form) : Prop := (Rime.cells 0 π.ρ.hid (π.w f)).w1 0 = 0 ∧
  π.ρ.choose f 0 (Rime.cells 0 π.ρ.hid (π.w f)) (fun _ => sampleInBall fine) = some 0
theorem fine_of (c : Fq) (v : ℕ) (e : π.w f = fun _ => c) (hh : π.ρ.hid ≤ 30000) (hv : ((((c.val * 2 ^ 16 + q / 2) / q : ℕ) : ZMod (2 ^ 16)) + 2048).val = v)
    (h : 1000 < v ∧ v < 3000) : π.Fine f := by
  have := cells_const c π.ρ.hid v hv (by omega)
  unfold Plan.Fine; rw [e]
  exact ⟨this.1, choose_small hh (by rw [abs_le]; omega) this.2⟩
theorem shift_nil (w : Vec 6 Fq) : w + Mat.app 0 (modq 0) = w := by funext p; simp [Mat.app, ringMul]
variable (ok : π.Fine f)
include ok
theorem ev_steer (κ mu) : ev (low κ) (π.ρ.steer f (fips (f := f) (Γ := π.Γ)) 0 0 mu (π.w f) 0) = some pick₀ := by
  simp only [Row.steer, Row.pickOn, ev_bind, ev_each, ev_map, ev_pure, ev_fips, low, shift_nil, ok.2, Option.map_some, pick₀]
theorem ev_picks (κ d₁ coin) (l : Listed Y) (a n : ℕ) (x : ℕ → Attempt) (h : ∀ m ∈ List.range' a n, l.places[m]? = some (x m)) (hw : ∀ m, (x m).w = π.w f) :
    ev (low κ) (picks (f := f) (Γ := π.Γ) 0 0 d₁ l coin a n) = (List.range' a n).map fun m => (m, x m, pick₀) := by
  have one (m) (hm : m ∈ List.range' a n) : ev (low κ) (pick (f := f) (Γ := π.Γ) 0 0 d₁ l coin m).run = some (x m, pick₀) := by
    simp only [pick, ev_oBind, ev_need, h m hm, Option.bind_some, ev_mk, ev_H, low, hw, ev_oPure]
    erw [ev_steer ok]; rfl
  simp only [picks, ev_map, ev_mapM]
  rw [List.map_congr_left (g := fun m => some (m, x m, pick₀)) fun m hm => by rw [one m hm]; rfl,
    show (fun m => some (m, x m, pick₀)) = some ∘ fun m => (m, x m, pick₀) from rfl, ← List.map_map]
  simp [List.reduceOption, List.filterMap_map]
omit ok in
def Plan.sig (π : Plan) (f : Form) : Sig := ⟨take 48 fine, Rime.shiftOf (Rime.cells 0 π.ρ.hid (π.w f)).shift, fun _ => false⟩
theorem ev_signature (κ d₁ coin n x) (hw : x.w = π.w f) :
    ev (low κ) (signature (f := f) (Γ := π.Γ) 0 0 [] d₁ coin (n, x, pick₀) 0) = ([], π.sig f) := by
  have z (e) : join (0 : Resp × Resp) (m := 5 * 256) (by decide) e = 0 := by unfold join; split <;> rfl
  have u : ev (α := Option (Vec 5 ℤ)) (low κ) (H (f := f) (Γ := π.Γ) (.shift coin d₁ n)) = some 0 := rfl
  unfold signature
  rw [ev_bind, u, ev_pure]
  simp only [Option.getD_some, hw, shift_nil, z, Pi.zero_apply, Int.cast_zero, zero_add, pick₀, lift, found _ ok.1, Option.elim_some, Plan.sig]
omit ok in
theorem signed {G : Goal f π.Γ} {log : List (Entry f π.Γ)} (h : G log []) :
    AllLive.Witness.Can zeros (wins G (.of 0 0) log ([], π.sig f)) (· = true) := by
  refine .map (can_accepts 0 ?_ (AllLive.Witness.shift_small _) (by simp only [Plan.sig, low]) ?_ fun p hp => decide_eq_true ⟨hp, h⟩)
  · have a (c) : (Mat.app 0 (π.sig f).z - scale c fun i => (((PK.of 0 0).t1 i).val * 2 ^ 13 : Fq)) = 0 := by
      funext i; simp [Mat.app, scale, ringMul, PK.of, high_form, modpm]
    funext i; exact (congrArg (fun v : Vec 6 Fq => useHint false (v i)) (a _)).trans AllLive.Witness.hint_zero
  · simp [weight, Plan.sig]
end Ogive.Witness.Runs
