import Graupel.Keygen.Links.Proof.Parts
import MoulinUnaided.Proof.EngineWire.Tags
/-! # The proof for G at corrupt parties

A call that fixes a pad changes nothing, and the two hosts agree until two fingerprints at one context and party meet. -/
noncomputable section
namespace Graupel.Keygen.Links.Prints
open Classical Function Common Common.Channels
open MoulinUnaided.EngineWire (value value_some_r value_none_r value_early)
open scoped ENNReal
variable {X Id Rnd Fp W : Type} [Fintype Fp] [Inhabited Fp] [Fintype W] [Inhabited W]

theorem early (A : Prog (Call X Id Rnd Fp) (Call.Ans W) Prop) {p : X × Id × Rnd → Option Fp} {d : X × Id × Fp → Option W} {l : Prop}
    {z : X × Id × Fp} (h : d z = none) :
    win ideal A ⟨p, d, l⟩ = mean (unif W) fun v => win ideal A ⟨p, update d z (some v), l⟩ := by
  induction A generalizing p d l with
  | ret a => simp only [win_ret, mean_const]
  | draw q k ih => simp only [win_draw]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b h
  | ask c k ih =>
    simp only [win_ask]
    cases c with
    | G x =>
      simp only [ideal, mean_bind, mean_map]
      rw [mean_comm]
      refine mean_congr _ fun a _ => ?_
      convert value_early _ h (x.1, x.2.1, a.1) (fun b => win ideal (k (a.1, b.1))
        ⟨a.2, b.2, l ∨ p x = none ∧ ∃ r, p (x.1, x.2.1, r) = some a.1⟩) fun y T h => by convert ih _ h
    | peek x =>
      simp only [ideal, mean_map]
      convert value_early _ h x (fun b => win ideal (k ()) ⟨p, b.2, l⟩) fun y T h => by convert ih _ h
    | lost => simp only [ideal, mean_pure]; exact ih _ h
theorem win_peek (z : X × Id × Fp) (k : Unit → Prog (Call X Id Rnd Fp) (Call.Ans W) Prop) (s : Ideal X Id Rnd Fp W) :
    win ideal (.ask (.peek z) k) s = win ideal (k ()) s := by
  obtain ⟨p, d, l⟩ := s
  rw [win_ask, ideal, mean_map]
  cases h : d z with
  | some y => rw [value_some_r _ h, mean_pure]
  | none => rw [value_none_r _ h, mean_map, early _ h]; congr!
/-- No two fingerprints met, both hosts hold the same values, and each pad belongs to a fingerprint. -/
structure Rel (t : X × Id × Rnd → Option (Fp × W)) (s : Ideal X Id Rnd Fp W) : Prop where
  kept : ¬ s.lost
  prints : ∀ x, s.prints x = (t x).map (·.1)
  pads : ∀ x y, t x = some y → s.pads (x.1, x.2.1, y.1) = some y.2
  used : ∀ z, s.pads z ≠ none → ∃ r, s.prints (z.1, z.2.1, r) = some z.2.2
omit [Fintype Fp] [Inhabited Fp] [Fintype W] [Inhabited W] in
theorem Rel.fresh {t : X × Id × Rnd → Option (Fp × W)} {s : Ideal X Id Rnd Fp W} (h : Rel t s) {x : X × Id × Rnd} (hx : t x = none)
    {a : Fp} (ha : ¬ ∃ r, s.prints (x.1, x.2.1, r) = some a) (w : W) : Rel (update t x (some (a, w)))
      ⟨update s.prints x (some a), update s.pads (x.1, x.2.1, a) (some w),
        s.lost ∨ s.prints x = none ∧ ∃ r, s.prints (x.1, x.2.1, r) = some a⟩ where
  kept := fun e => e.elim h.kept fun e => ha e.2
  prints z := by
    by_cases e : z = x
    · subst e; simp
    · simp [update_of_ne e, h.prints]
  pads z y hz := by
    by_cases e : z = x
    · subst e
      obtain rfl : (a, w) = y := by simpa using hz
      simp
    · rw [update_of_ne e] at hz
      refine (update_of_ne (fun e' => ha ⟨z.2.2, ?_⟩) ..).trans (h.pads z y hz)
      simp only [Prod.mk.injEq] at e'
      rw [← e'.1, ← e'.2.1, ← e'.2.2, h.prints, hz]; rfl
  used z hz := by
    by_cases e : z = (x.1, x.2.1, a)
    · subst e; exact ⟨x.2.2, update_self ..⟩
    · obtain ⟨r, hr⟩ := h.used z (by simpa only [update_of_ne e] using hz)
      refine ⟨r, (update_of_ne (fun e' => ?_) ..).trans hr⟩
      rw [e', h.prints, hx] at hr; cases hr
theorem encard_update {Z Y : Type} (T : Z → Option Y) (x y) :
    {z | update T x (some y) z ≠ none}.encard ≤ {z | T z ≠ none}.encard + 1 :=
  (Set.encard_le_encard fun z hz => by
    by_cases e : z = x
    exacts [.inl e, .inr (by simpa [update_of_ne e] using hz)]).trans (Set.encard_insert_le {z | T z ≠ none} x)
theorem win_le (T : ℕ) (A : Prog (Call X Id Rnd Fp) (Call.Ans W) Prop) {n : ℕ} (hA : A.Calls (· matches .G _) n)
    {t : X × Id × Rnd → Option (Fp × W)} {s : Ideal X Id Rnd Fp W} (h : Rel t s) (hT : {z | t z ≠ none}.encard + n ≤ T) :
    win real A t ≤ win ideal A s + n * (T / Fintype.card Fp) := by
  induction A generalizing t s n with
  | ret a => simp only [win_ret]; exact le_self_add
  | draw p k ih => simp only [win_draw]; rw [← mean_add_const]; exact mean_mono _ fun b _ => ih b (hA b) h hT
  | ask c k ih =>
    cases c with
    | peek z => rw [win_peek, win_ask, real, mean_pure]; exact ih _ (hA.2 _) h hT
    | lost =>
      rw [win_ask, win_ask, real, ideal, mean_pure, mean_pure, eq_false h.kept]
      exact ih _ (hA.2 _) h hT
    | G x =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hA.1)
      simp only [win_ask, real, ideal, mean_bind, mean_map]
      cases hx : t x with
      | some y =>
        have e : s.prints x = some y.1 := by rw [h.prints, hx]; rfl
        rw [value_some_r _ hx, value_some_r _ e, mean_pure, mean_pure, value_some_r _ (h.pads x y hx), mean_pure]
        simp only [e, reduceCtorEq, false_and, or_false]
        exact (ih y (n := n) (hA.2 y) h (le_trans (by gcongr; exact Nat.le_succ n) hT)).trans (by gcongr; exact Nat.le_succ n)
      | none =>
        have e : s.prints x = none := by rw [h.prints, hx]; rfl
        rw [value_none_r _ hx, value_none_r _ e, mean_map, mean_map, mean_unif_prod, Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          ← mean_add_const]
        refine (mean_le_add_bad _ (B := fun a => ∃ r, s.prints (x.1, x.2.1, r) = some a)
          (fun _ => mean_le_one _ fun _ => win_le_one ..) fun a _ ha => ?_).trans (add_le_add_right ?_ _)
        · rw [value_none_r _ (not_not.1 fun b => ha (h.used (x.1, x.2.1, a) b)), mean_map, ← mean_add_const]
          refine mean_mono _ fun w _ => ih (a, w) (n := n) (hA.2 _) (by convert h.fresh hx ha w) (le_trans ?_ hT)
          push_cast; rw [add_comm (n : ℕ∞), ← add_assoc]; exact add_le_add_left (encard_update ..) _
        · refine mean_unif_set {a | ∃ r, s.prints (x.1, x.2.1, r) = some a} T (le_trans (Set.encard_le_encard ?_)
            ((Set.encard_image_le (fun z => (s.prints z).getD default) {z | t z ≠ none}).trans (le_self_add.trans hT)))
          rintro a ⟨r, hr⟩
          refine ⟨(x.1, x.2.1, r), fun b => ?_, by simp only [hr, Option.getD_some]⟩
          rw [h.prints, b] at hr; cases hr
theorem claim : Claim := fun X Id Rnd Fp W _ _ _ _ A t hA => by
  have := win_le t A hA (t := fun _ => none) (s := ⟨fun _ => none, fun _ => none, False⟩) ⟨id, fun _ => rfl, nofun, fun _ b => absurd rfl b⟩
    (by simp)
  rwa [← mul_div_assoc, ← sq] at this
end Graupel.Keygen.Links.Prints
