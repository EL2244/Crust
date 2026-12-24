import MoulinUnaided.Proof.Box.KeyingCurve
import MoulinUnaided.Proof.Box.KeyingUntied
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {t : ℕ} {V α : Type}

theorem total_zero (view : ℕ → Fp) (c : Program Fp α) : ∀ w, c.total view w (fun _ _ => 0) = 0 := by
  induction c with
  | ret a => exact fun _ => rfl
  | fresh ι i k ih => intro w; simp only [Program.total, ih, sum_const_zero]
  | mul ι i x y k ih => exact ih _
  | tell ι i x k ih => intro w; simp only [Program.total, ih, ite_self]
  | need p k ih => intro w; simp only [Program.total, ih, ite_self]
theorem total_test (view : ℕ → Fp) (c : Program Fp α) (w : ℕ) (p : Prop) {_ : Decidable p} (F : α → ℕ → ℝ≥0∞) :
    c.total view w (fun a w' => if p then F a w' else 0) = if p then c.total view w F else 0 := by
  split_ifs
  · rfl
  · exact total_zero view c w

variable [AddCommGroup V] [Module Fp V]
def higher (G : Setup) (t : ℕ) : (Fin (t - 1) → V) →+ (Option (Party G) → V) :=
  .mk' (fun a o => ∑ e, node Fp o ^ (e.val + 1) • a e) fun a a' => funext fun o => by
    simp only [Pi.add_apply, smul_add, sum_add_distrib]
theorem higher_apply (a : Fin (t - 1) → V) (o) : higher G t a o = ∑ e, node Fp o ^ (e.val + 1) • a e := rfl
theorem higher_none (a : Fin (t - 1) → V) : higher G t a none = 0 :=
  (higher_apply a none).trans <| sum_eq_zero fun e _ => by rw [show node Fp (none : Option (Party G)) = 0 from rfl, zero_pow e.val.succ_ne_zero, zero_smul]
omit [Module Fp V] in
theorem sum_low (ht : t ≤ 128) (f : ℕ → V) : ∑ e : Fin 127 with e.val + 1 + 0 < t, f e = ∑ e : Fin (t - 1), f e := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun e => if e + 1 + 0 < t then f e else 0), Fin.sum_univ_eq_sum_range,
    ← sum_filter]
  exact sum_congr (Finset.ext fun e => by simp only [mem_filter, mem_range]; omega) fun _ _ => rfl
omit [Module Fp V] in
theorem nth_val {n : ℕ} (v : Fin n → V) (i : Fin n) : nth v i = v i := dif_pos i.2
theorem above_higher (ht : t ≤ 128) {v : Fin 127 → V} {a : Fin (t - 1) → V} (h : ∀ e < t - 1, nth v e = nth a e)
    (o : Option (Party G)) : above t 0 v (node Fp o) = higher G t a o := by
  refine Eq.trans (sum_congr rfl fun e _ => by rw [nth_val]) ((sum_low ht fun e => node Fp o ^ (e + 1) • nth v e).trans ?_)
  exact sum_congr rfl fun e _ => by rw [h e e.2, nth_val]

def coined (g : Toss) : Auth Fp →ₗ[Fp] (Fin 6 → Fp) :=
  LinearMap.pi fun l => ∑ p, g l p • LinearMap.proj p
theorem said_eq (g : Toss) (v : Place → Fp) : said g v = (fun l => v (.inr l)) + coined g fun p => v (.inl p) :=
  funext fun l => by simp [said, coined]
theorem said_add (g : Toss) (v v' : Place → Fp) : said g (fun p => v p + v' p) = said g v + said g v' :=
  funext fun l => by simp only [said, Pi.add_apply, smul_add, sum_add_distrib]; abel
theorem point_ext (g : Toss) (v v' : Place → Fp) :
    v = v' ↔ (fun p => v (.inl p)) = (fun p => v' (.inl p)) ∧ said g v = said g v' := by
  refine ⟨fun e => e ▸ ⟨rfl, rfl⟩, fun ⟨e, e'⟩ => funext fun p => ?_⟩
  rw [said_eq, said_eq, e, add_left_inj] at e'
  cases p; exacts [congrFun e _, congrFun e' _]
def coefs (t : ℕ) : (Fin (t - 1) → Auth Fp) × (Fin (t - 1) → Fin 6 → Fp) ≃ (Fin (t - 1) × Place → Fp) where
  toFun x := fun y => y.2.elim (x.1 y.1) (x.2 y.1)
  invFun co := (fun e p => co (e, .inl p), fun e l => co (e, .inr l))
  left_inv _ := rfl
  right_inv _ := funext fun y => by rcases y with ⟨e, p | p⟩ <;> rfl
theorem dealt_left (k β a b) (o : Option (Party G)) (p : Spot) :
    dealt G k β (coefs t (a, b)) o (.inl p) = (k + higher G t a o) p := by
  rw [higher_apply, Pi.add_apply, Finset.sum_apply]; rfl
theorem map_higher {W : Type} [AddCommGroup W] [Module Fp W] (L : V →ₗ[Fp] W) (a : Fin (t - 1) → V) (o : Option (Party G)) :
    L (higher G t a o) = higher G t (L ∘ a) o := by simp only [higher_apply, map_sum, map_smul, comp_apply]
theorem dealt_lefts (k β a b) (o : Option (Party G)) :
    (fun p => dealt G k β (coefs t (a, b)) o (.inl p)) = k + higher G t a o := funext (dealt_left k β a b o)
theorem dealt_rights (k β a b) (o : Option (Party G)) :
    (fun l => dealt G k β (coefs t (a, b)) o (.inr l)) = β + higher G t b o :=
  funext fun _ => by rw [higher_apply, Pi.add_apply, Finset.sum_apply]; rfl
theorem higher_split (L : Auth Fp →ₗ[Fp] (Fin 6 → Fp)) (k : Auth Fp) (β a b) (o : Option (Party G)) :
    β + higher G t b o + L (k + higher G t a o) = β + L k + higher G t (b + L ∘ a) o := by
  rw [map_add, map_add, Pi.add_apply, ← map_higher, add_add_add_comm]
theorem said_dealt (g : Toss) (k β a b) (o : Option (Party G)) : said g (dealt G k β (coefs t (a, b)) o) =
    β + coined g k + higher G t (b + coined g ∘ a) o := by
  rw [said_eq, dealt_rights, dealt_lefts, higher_split]

def Named.Kept (N : Named G) (d₀ d : Dealt G Fp) : Prop :=
  Says N.ρ N.g (fun o p => d.point o p + o.elim 0 (N.off · p)) N.y ∧
    ∀ c ∈ G.on N.ρ ∩ G.C, d.point (some c) = d₀.point (some c)
theorem total_dealing (hG : G.Ok) (N : Named G) {d₀ : Dealt G Fp} (h₀ : d₀.Sound (G.t N.ρ) N.g) (view : ℕ → Fp) (w : ℕ) :
    ∃ (M : ℝ≥0∞) (w' : ℕ), ∀ k (F : (Party G → Auth Fp) → ℕ → ℝ≥0∞),
      (dealing G (G.t N.ρ) N.g k).total view w
        (fun d w => if N.Kept d₀ d then F (fun j p => d.point (some j) (.inl p)) w else 0) =
      M * ∑' ψ : Fin 127 → Auth Fp, F (fun j => (fun p => d₀.point (some j) (.inl p)) +
        curve Fp N.ρ (k - fun p => d₀.point none (.inl p)) ψ j) w' := by
  obtain ⟨⟨k₀, β₀, co₀, e₀⟩, -⟩ := h₀
  obtain ⟨⟨a₀, b₀⟩, rfl⟩ := (coefs _).surjective co₀
  have ht := small hG N.ρ
  let ev : (Fin (G.t N.ρ - 1) → Auth Fp) →+ (Party G → Auth Fp) :=
    .mk' (fun a j => higher G (G.t N.ρ) a (some j)) fun a a' => funext fun j => by rw [map_add]; rfl
  obtain ⟨M, hM⟩ := tsum_curve (ρ := N.ρ) (wide_zmod Moulin.P (by norm_num)) hG ev
    (fun a => ⟨fun e => nth a e, fun j => above_higher ht (fun e he => by rw [nth, dif_pos (by omega)]) _⟩)
    fun v => ⟨fun e => nth v e, fun j => (above_higher ht (fun e he => by rw [eq_comm, nth, dif_pos he]) _).symm⟩
  let Ok (z : Option (Party G) → Fin 6 → Fp) : Prop := since (Fin 6) view w = z none ∧
    (∀ i ∈ G.on N.ρ \ G.C, z (some i) + said N.g (N.off i) = N.y i) ∧
    ∀ c ∈ G.on N.ρ ∩ G.C, z (some c) = said N.g (d₀.point (some c))
  let count (β : Fin 6 → Fp) (b : Fin (G.t N.ρ - 1) → Fin 6 → Fp) : ℝ≥0∞ := if Ok fun o => β + higher G (G.t N.ρ) b o then 1 else 0
  refine ⟨(∑' β, ∑' b, count β b) * M, w + 6, fun k F => ?_⟩
  have f₀ (o) : (fun p => d₀.point o (.inl p)) = k₀ + higher G (G.t N.ρ) a₀ o := by rw [e₀, dealt_lefts]
  let term (a : Fin (G.t N.ρ - 1) → Auth Fp) : ℝ≥0∞ := if ∀ c ∈ G.on N.ρ ∩ G.C, k - k₀ + ev a c = ev a₀ c then
    F (fun j => k₀ + ev a₀ j + (k - k₀ + ev a j - ev a₀ j)) (w + 6) else 0
  simp only [f₀, higher_none, add_zero]
  rw [mul_assoc, ← hM (k - k₀) a₀ fun y => F (fun j => k₀ + higher G (G.t N.ρ) a₀ (some j) + y j) (w + 6)]
  simp only [dealing, total_bind, total_fresh, total_tell, total_pure, Fintype.card_fin]
  calc _ = ∑' β, ∑' a, ∑' b, count (β + coined N.g k) (b + coined N.g ∘ a) * term a := ?_
    _ = ∑' a, (∑' β, ∑' b, count β b) * term a := ?_
    _ = _ := ENNReal.tsum_mul_left
  · refine tsum_congr fun β => ?_
    rw [← (coefs (G.t N.ρ)).tsum_eq, tsum_pair]
    refine tsum_congr fun a => tsum_congr fun b => ?_
    show (if _ = said N.g (dealt G k β (coefs (G.t N.ρ) (a, b)) none) then if N.Kept d₀ ⟨_, dealt G k β (coefs (G.t N.ρ) (a, b))⟩ then
      F (fun j p => dealt G k β (coefs (G.t N.ρ) (a, b)) (some j) (.inl p)) _ else 0 else 0) = _
    simp only [count, term, ite_mul, one_mul, zero_mul, ← ite_and, dealt_left]
    refine ite_same ?_ fun _ => congrArg (F · _) (funext fun j => by show k + ev a j = _; abel)
    simp only [Ok, Named.Kept, Says, Option.elim_some, said_add, said_dealt, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => Iff.trans (forall₂_congr fun c _ => ?_) forall₂_and
    rw [point_ext N.g, said_dealt, dealt_lefts, f₀, and_comm, sub_add_eq_add_sub, sub_eq_iff_eq_add']
    rfl
  · rw [ENNReal.tsum_comm]
    refine tsum_congr fun a => ?_
    simp only [ENNReal.tsum_mul_right]
    rw [← (Equiv.addRight (coined N.g k)).tsum_eq fun β => ∑' b, count β b]
    exact congrArg (· * _) (tsum_congr fun β => (Equiv.addRight (coined N.g ∘ a)).tsum_eq (count _))
end MoulinUnaided.Box
