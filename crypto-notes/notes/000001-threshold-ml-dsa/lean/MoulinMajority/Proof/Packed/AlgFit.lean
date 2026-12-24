import MoulinMajority.Proof.AlgFit
open Moulin
noncomputable section
namespace MoulinMajority
open Classical Finset Polynomial
open Common (q Fq)
variable {ι V : Type} [AddCommGroup V] [Module Twin V] {x : ι → ℕ} {s : Finset ι}

theorem natCast_ne255 {p : ℕ} (hp : 255 < p) {a b : ℕ} (hab : a ≠ b) (ha : a ≤ 255) (hb : b ≤ 255) :
    (a : ZMod p) ≠ b := fun e => hab (by
  have h := (ZMod.natCast_eq_natCast_iff' a b p).1 e
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h)
theorem cast_injOn255 {p : ℕ} (hp : 255 < p) (hx : Set.InjOn x s) (h255 : ∀ a ∈ s, x a ≤ 255) :
    Set.InjOn (fun j => (x j : ZMod p)) s := fun a ha b hb e =>
  not_not.1 fun h => natCast_ne255 hp (fun e' => h (hx ha hb e')) (h255 a ha) (h255 b hb) e
theorem injOn_P255 (hx : Set.InjOn x s) (h255 : ∀ a ∈ s, x a ≤ 255) : Set.InjOn (fun j => (x j : Fp)) s :=
  cast_injOn255 (p := P) (by norm_num [P]) hx h255
theorem injOn_q255 (hx : Set.InjOn x s) (h255 : ∀ a ∈ s, x a ≤ 255) : Set.InjOn (fun j => (x j : Fq)) s :=
  cast_injOn255 (p := q) (by norm_num [q]) hx h255
theorem natCast_ne_P255 {a b : ℕ} (hab : a ≠ b) (ha : a ≤ 255) (hb : b ≤ 255) : (a : Fp) ≠ b :=
  natCast_ne255 (p := P) (by norm_num [P]) hab ha hb
theorem natCast_ne_q255 {a b : ℕ} (hab : a ≠ b) (ha : a ≤ 255) (hb : b ≤ 255) : (a : Fq) ≠ b :=
  natCast_ne255 (p := q) (by norm_num [q]) hab ha hb

theorem weight_self255 (hx : Set.InjOn x s) (h255 : ∀ a ∈ s, x a ≤ 255) {a : ι} (ha : a ∈ s) : weight x s a (x a) = 1 := by
  ext
  · rw [weight_fst]; exact Lagrange.eval_basis_self (injOn_P255 hx h255) ha
  · rw [weight_snd]; exact Lagrange.eval_basis_self (injOn_q255 hx h255) ha

theorem through_at255 (hx : Set.InjOn x s) (h255 : ∀ a ∈ s, x a ≤ 255) (v : ι → V) {a : ι} (ha : a ∈ s) :
    through x s v (x a) = v a := by
  rw [through, sum_eq_single a (fun b _ h => by rw [weight_other h ha, zero_smul]) (fun h => absurd ha h),
    weight_self255 hx h255 ha, one_smul]

theorem Deg.of_eq {F : ℕ} {g g' : ℕ → V} (hg : Deg F g) (h : ∀ e, g e = g' e) : Deg F g' := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨c, fun e => (h e).symm.trans (hc e)⟩
theorem Deg.prod {κ : Type} (u : Finset κ) {g : κ → ℕ → Twin} (hg : ∀ b ∈ u, Deg 1 (g b)) :
    Deg #u fun e => ∏ b ∈ u, g b e := by
  induction u using Finset.induction_on with
  | empty => simpa using Deg.const 0 (1 : Twin)
  | insert k u hk ih =>
    simp only [prod_insert hk, card_insert_of_notMem hk]
    exact ((hg k (mem_insert_self k u)).mul (ih fun b hb => hg b (mem_insert_of_mem hb))).mono (by omega)
theorem deg_weight {a : ι} (ha : a ∈ s) : Deg (#s - 1) fun e => weight x s a e := by
  have h := Deg.prod (s.erase a) (g := fun b e => ((e : Twin) - x b) * ((x a : Twin) - x b)⁻¹) fun b _ =>
    ⟨fun m => if m = 0 then -(x b : Twin) * ((x a : Twin) - x b)⁻¹ else ((x a : Twin) - x b)⁻¹, fun e => by
      simp [curve, Finset.sum_range_succ]; ring⟩
  rw [card_erase_of_mem ha] at h
  exact h
theorem deg_through (v : ι → V) : Deg (#s - 1) (through x s v) :=
  (Deg.sum s (g := fun a e => weight x s a e • v a) fun a ha =>
    (deg_weight ha).map (LinearMap.toSpanSingleton Twin V (v a))).of_eq fun e => by
      simp [through, Finset.sum_apply]
end MoulinMajority
