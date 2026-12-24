import Model.Lighter.GaEnt
import Model.Lighter.GaCount
import Model.Lighter.GaMass
/-! Open plants fresh values. -/
namespace Lighter.Layer
open Skel Sig E2E Classical
open Sig.Assemble (coef toq)
open Skel.Dist Skel.Prog
variable {K : Layer} {sb : Ball} {A : Mat} {s : Nat → Int}
namespace Pl
theorem iid_mass {γ : Type} {d : Dist γ} (h : d.mass = 1) : ∀ n, (iid d n).mass = 1
  | 0 => by simp [iid, mass]
  | n + 1 => PF.mass_bind h fun _ => by rw [PF.mass_map]; exact iid_mass h n
def vals : List Bytes → List Y → Table Bytes Y → List Y
  | x :: l, y :: ys, τ => (look τ x).getD y :: vals l ys (if look τ x = none then (x, y) :: τ else τ)
  | _, _, _ => []
theorem uY_mass : (unif (MM.univ Y)).mass = 1 := PF.unifT_mass (α := Y)
theorem hash_eq : ∀ (l : List Bytes) (n : Nat) (τ : Table Bytes Y) (G : List Y → Table Bytes Y → Rat), l.length ≤ n →
    ((hashAll l).run (lazy (MM.univ Y)) τ).E (fun r => G r.1 r.2) = (iid (unif (MM.univ Y)) n).E fun ys => G (vals l ys τ) (plant l ys τ)
  | [], n, τ, G, _ => by
    simp only [hashAll, run, E_pure, vals, plant]
    exact (PF.E_one (iid_mass uY_mass n) _).symm
  | _ :: _, 0, _, _, h => by simp at h
  | x :: l, n + 1, τ, G, h => by
    have hl : l.length ≤ n := by simpa using h
    simp only [hashAll, run, E_bind, iid, E_map, E_run_map, vals, plant]
    cases hx : look τ x with
    | some y =>
      rw [E_lazy_some hx, hash_eq l n τ (fun a b => G (y :: a) b) hl]
      simp only [Option.getD_some, reduceCtorEq, if_false]
      exact (PF.E_one uY_mass _).symm
    | none =>
      rw [E_lazy_none hx]
      simp only [Option.getD_none, if_true]
      exact E_congr _ fun y => hash_eq l n _ (fun a b => G (y :: a) b) hl
theorem vals_take : ∀ (l : List Bytes) (ys : List Y) (τ : Table Bytes Y), l.Nodup → (∀ x ∈ l, look τ x = none) → vals l ys τ = ys.take l.length
  | [], _, _, _, _ => by simp [vals]
  | _ :: _, [], _, _, _ => by simp [vals]
  | x :: l, y :: ys, τ, hn, h => by
    have hx := h x List.mem_cons_self
    have hn' := List.nodup_cons.1 hn
    simp only [vals, hx, Option.getD_none, if_true, List.length_cons, List.take_succ_cons]
    congr 1
    refine vals_take l ys _ hn'.2 fun z hz => ?_
    have : ¬ x = z := fun e => hn'.1 (e ▸ hz)
    simp only [look, this, if_false]
    exact h z (List.mem_cons_of_mem _ hz)
theorem hit_le (hK : K.Fit) (hL : K.toLevel.Ok) {F : Rat} (hF : 0 ≤ F ∧ F ≤ 2) {D : Dist (Nat → Int)} (hD : Dom F (D.map (K.abar A)) K.flat)
    (μ : Y) (wa : Vq) (τ : Table Bytes Y) :
    D.E (fun y => ind ((K.points A μ fun i => K.abar A y i + wa i).any fun x => (look τ x).isSome)) ≤ (τ.length : Rat) * (2 * (1 / 2 ^ 5500)) := by
  refine Rat.le_trans (E_le_lsum_of_cover D τ (h := fun e y => ind (decide (e.1 ∈ K.points A μ fun i => K.abar A y i + wa i))) fun y _ => ?_) ?_
  · cases g : (K.points A μ fun i => K.abar A y i + wa i).any fun x => (look τ x).isSome with
    | false => exact lsum_nonneg fun _ _ => ind_nonneg _
    | true =>
      obtain ⟨x, hx, g⟩ := List.any_eq_true.1 g
      obtain ⟨e, he, rfl⟩ := look_ne_none (τ := τ) (x := x) (fun z => by rw [z] at g; cases g)
      refine Rat.le_trans ?_ (le_lsum_of_mem (fun _ _ => ind_nonneg _) he)
      rw [decide_eq_true hx]; exact Rat.le_refl
  · refine Rat.le_trans (lsum_le (g := fun _ => 2 * (1 / 2 ^ 5500)) fun e _ => ?_) (le_of_eq' (lsum_const _ _))
    have h1 := hD (fun w => ind (decide (e.1 ∈ K.points A μ fun i => w i + wa i))) fun _ => ind_nonneg _
    rw [E_map] at h1
    exact Rat.le_trans h1 (mul_le_mul' hF.2 (entropy hK hL μ wa e.1) hF.1 (E_nonneg _ fun _ => ind_nonneg _))
theorem step_close (hK : K.Fit) (hL : K.toLevel.Ok) {F : Rat} (hF : 0 ≤ F ∧ F ≤ 2) (hA : K.FlatAt A F) {sd tt : Nat → Nat} {σ : Flat Pre}
    (hs : Inv K σ) (q : Call) : Close (((hot σ q * σ.tbl.length : Nat) : Rat) * (2 * (1 / 2 ^ 5500)))
      (K.stepL sb A s false sd tt σ q) (K.stepL sb A s true sd tt σ q) := by
  have h0 : (0 : Rat) ≤ ((hot σ q * σ.tbl.length : Nat) : Rat) * (2 * (1 / 2 ^ 5500)) := Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)
  cases q with
  | opn i a μ wa =>
    cases hg : σ.get .done i a with
    | fresh R f x xa =>
      have h1 : hot σ (.opn i a μ wa) = 1 := by simp only [hot, hg, isF, if_true]
      obtain ⟨_, _, g3⟩ := get_ne hg (by simp)
      obtain ⟨r1, r2, r3⟩ := hs _ _ _ _ _ g3
      rw [h1, Nat.one_mul]
      intro g hgt
      simp only [stepL, hg, E_bind, Bool.false_eq_true, if_false, if_true]
      refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (hit_le hK hL hF (hA R r1 f r2 r3 x xa) μ wa σ.tbl))
      rw [← E_add]
      refine E_mono _ fun y => ?_
      generalize hp : (K.points A μ fun i => K.abar A y i + wa i) = pts
      have h3 : pts.length ≤ 32 := by rw [← hp]; unfold points; rw [List.length_map]; exact (hK.2 A _).1
      cases e : pts.any fun x => (look σ.tbl x).isSome with
      | true =>
        simp only [if_true, E_zero_dist, ind_true, Rat.zero_add]
        exact E_test_le_one _ hgt
      | false =>
        simp only [Bool.false_eq_true, if_false, ind_false, Rat.add_zero, E_map]
        refine le_of_eq' ((hash_eq pts 32 σ.tbl (fun u τ => g (.w (K.abar A y), Flat.put { σ with tbl := τ, used := μ :: σ.used } i a
          (.opened R x y (if pts.Nodup then K.select sb u else none)))) h3).trans (E_congr _ fun ys => ?_))
        unfold selOf
        by_cases hn : pts.Nodup
        · rw [vals_take pts ys _ hn fun z hz => by
            have := List.any_eq_false.1 e z hz
            cases g : look σ.tbl z with
            | none => rfl
            | some _ => rw [g] at this; simp at this]
        · simp only [hn, if_false]
    | _ => simp only [stepL, hg]; exact (Close.refl _).mono h0
  | _ => exact (Close.refl _).mono h0
theorem num : ((2 ^ 66 * 2 ^ 256 : Nat) : Rat) * (2 * (1 / 2 ^ 5500)) ≤ 1 / 2 ^ 5000 := by decide +kernel
end Pl
theorem hop_plant (hK : K.Fit) (hL : K.toLevel.Ok) {F : Rat} (hF : 0 ≤ F ∧ F ≤ 2) (hA : K.FlatAt A F) (sd tt : Nat → Nat) (ζ : Int)
    {T : Prog Call Ans Sol} {q Q : Nat} (hq : q ≤ 2 ^ 255 + 2 ^ 254) (hQ : Q ≤ 2 ^ 61) (h1 : Prog.Budget Call.isHash T q) (h2 : Prog.Budget Call.isSample T Q) :
    K.winL sb A s false sd tt ζ T ≤ K.winL sb A s true sd tt ζ T + 1 / 2 ^ 5000 := by
  have hp : (0 : Rat) ≤ 2 * (1 / 2 ^ 5500) := by decide +kernel
  have h := Pl.close_inv (Pl.Inv K) Call.isHash Call.isSample
    (fun σ n m => (((Pl.fr σ + 32 * m) * (σ.tbl.length + n + 32 * (Pl.fr σ + 32 * m)) : Nat) : Rat) * (2 * (1 / 2 ^ 5500)))
    (fun _ _ _ => Rat.mul_nonneg Rat.natCast_nonneg hp) (st₁ := K.stepL sb A s false sd tt) (st₂ := K.stepL sb A s true sd tt)
    (fun σ c n m hs a1 a2 => ⟨_, Pl.step_close hK hL hF hA hs c, ?_, fun r hr => ?_⟩) T q Q h1 h2 (.init .done) (fun _ _ _ _ _ g => by cases g)
  · refine Rat.le_trans (h _ fun r => K.fin_test sb A ζ _ r.1 r.2.tbl r.2.used) (Rat.add_le_add_left.2 (Rat.le_trans ?_ Pl.num))
    refine Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.mul_le_mul ?_ ?_)) hp
    · show 0 + 32 * Q ≤ _; omega
    · show 0 + q + 32 * (0 + 32 * Q) ≤ _; omega
  · have := (Pl.hot_le σ c).1
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.mul_le_mul (by omega) (by omega))) hp
  · obtain ⟨g1, g2, g3⟩ := Pl.facts hK hs c hr
    exact ⟨g1, Pl.cast_key hp (Pl.nat_key (by omega) (by omega) (by omega))⟩
end Lighter.Layer
