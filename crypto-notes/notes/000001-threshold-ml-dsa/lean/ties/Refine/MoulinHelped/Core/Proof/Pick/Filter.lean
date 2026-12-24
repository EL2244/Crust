import Refine.MoulinCore.Proof.Fips.Math
import Refine.MoulinCore.Proof.Pick.Ball
import Refine.MoulinHelped.Core.Proof.Pick.Base
open Common Refine.Moulin Refine.Moulin.Steer Shared.Gauss Moulin.Proof
/-! # The filter on challenges -/
namespace Refine.Helped.Steer
open Rust moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP Shared.Games Finset moulin_core
open Shared.Gauss (conj)

def co {N : Usize} (a : Array I64 N) (i : ℕ) : ℤ := (a.val[i]!).val
theorem co_zero {N : Usize} {k : ℕ} (h : k < N.val) : co (Array.repeat N 0#i64) k = 0 := by
  simp [co, h]
theorem term_le {c : ℕ → ℤ} (h : ∀ i < 256, |c i| ≤ 1) {k j : ℕ} (hk : k < 256) (hj : j < 256) : |term c k j| ≤ 1 := by
  have a (i : ℕ) (hi : i < 256) : |c j * c i| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (h j hj) (abs_nonneg _) (h i hi)
  unfold term; split
  · exact a _ ‹_›
  · rw [abs_neg]; exact a _ (by omega)
def marked (c : ℕ → ℤ) (n : ℕ) : List ℕ := (List.range n).filter (c · ≠ 0)
theorem marked_succ (c : ℕ → ℤ) (n : ℕ) : marked c (n + 1) = marked c n ++ if c n ≠ 0 then [n] else [] := by
  rw [marked, List.range_succ, List.filter_append, marked]; split <;> simp [*]
theorem marked_sum (c : ℕ → ℤ) (k : ℕ) : ∀ n, ((marked c n).map (term c k)).sum = auto c k n
  | 0 => rfl
  | n + 1 => by
    rw [marked_succ, List.map_append, List.sum_append, marked_sum c k n, auto, auto, sum_range_succ]
    split <;> rename_i z
    · simp
    · simp [term_zero (not_not.1 z)]
theorem marked_length (c : ℕ → ℤ) (n : ℕ) : (marked c n).length ≤ n := (List.length_filter_le ..).trans (by simp)
theorem marked_lt {c : ℕ → ℤ} {n x : ℕ} (h : x ∈ marked c n) : x < n := List.mem_range.1 (List.mem_filter.1 h).1
variable {c : Array I64 256#usize}

theorem add_products_spec (hc : ∀ i < 256, |co c i| ≤ 1) (j : Usize) (hj : j.val < 256) (e : Array I64 256#usize)
    (he : ∀ k < 256, |co e k| ≤ 256) :
    pick.add_products c j e ⦃ r => ∀ k < 256, co r k = co e k + term (co c) k j.val ⦄ := by
  unfold pick.add_products pick.add_products_loop
  have hN := N_val
  refine update_loop (N := 256#usize) _ pick.N hN (fun k (x : I64) => x.val = co e k)
    (fun k (x : I64) => x.val = co e k + term (co c) k j.val) e (fun _ _ => rfl) ?_ ?_
  · intro k it it' s hk e' h
    have hk' : k.val < 256 := hk
    have b1 := abs_le.1 (he _ hk')
    have b2 := abs_le.1 (term_le hc hk' hj)
    unfold pick.add_products_loop.body
    dsimp only; rw [e']; simp only [bind_tc_ok]
    step as ⟨i, hi⟩
    split <;> rename_i lt <;> simp only [UScalar.lt_equiv, hi, hN] at lt
    · rw [term, if_pos lt] at b2 ⊢
      refine spec_bind (array_get c j hj) fun x hx => ?_
      step as ⟨i2, h2⟩
      refine spec_bind (array_get c i2 (by scalar_tac)) fun y hy => ?_
      have ep : x.val * y.val = co c j.val * co c (j.val + k.val) := by rw [hx, hy, h2]; rfl
      step as ⟨p, hp⟩
      refine spec_bind (array_get s k hk) fun z hz => ?_
      rw [← hz] at h
      step as ⟨y', hy'⟩
      exact spec_bind (Array.update_spec s k y' (by simpa using hk)) fun o ho => (spec_ok _).2 ⟨y', by rw [ho], by omega⟩
    · rw [term, if_neg lt] at b2 ⊢
      refine spec_bind (array_get c j hj) fun x hx => ?_
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      refine spec_bind (array_get c i3 (by scalar_tac)) fun y hy => ?_
      have ep : x.val * y.val = co c j.val * co c (j.val + k.val - 256) := by rw [hx, hy, h3, h2, hN]; rfl
      step as ⟨p, hp⟩
      refine spec_bind (array_get s k hk) fun z hz => ?_
      rw [← hz] at h
      step as ⟨y', hy'⟩
      exact spec_bind (Array.update_spec s k y' (by simpa using hk)) fun o ho => (spec_ok _).2 ⟨y', by rw [ho], by omega⟩
  · intro it s e'
    unfold pick.add_products_loop.body
    dsimp only; rw [e']; simp only [bind_tc_ok]; rfl
theorem nonzero_spec (c : Array I64 256#usize) : pick.nonzero c ⦃ r => nats r.val = marked (co c) 256 ⦄ := by
  unfold pick.nonzero pick.nonzero_loop
  refine span_all _ 256 (fun j (s : alloc.vec.Vec Usize) => nats s.val = marked (co c) j) _ _ _ N_val (by simp) rfl ?_ ?_
  · intro j it it' s hj e h
    have l := marked_length (co c) j.val
    rw [← h, nats_length] at l
    unfold pick.nonzero_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (array_get c j hj) fun x hx => ?_
    have ex : co c j.val = x.val := by rw [co, hx]
    rw [marked_succ, ex]
    split <;> rename_i z
    · step as ⟨s', hs⟩
      exact ⟨_, rfl, by rw [if_pos (by scalar_tac), hs, nats_append, h]; rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by scalar_tac), h, List.append_nil]⟩
  · intro it s e h
    unfold pick.nonzero_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- c times its conjugate over the integers. -/
theorem self_product_spec {ch : Chal} (hc : IntsAre c.val ch) (hb : ∀ i, |ch i| ≤ 1) :
    pick.self_product c ⦃ r => IntsAre r.val (times ch (conj ch)) ⦄ := by
  obtain rfl : (fun i : Fin 256 => co c i) = ch := funext ((map_ofFn _ _ _).1 hc).2
  have hb' (i : ℕ) (hi : i < 256) : |co c i| ≤ 1 := hb ⟨i, hi⟩
  unfold pick.self_product pick.self_product_loop
  refine spec_bind (nonzero_spec c) fun p hp => ?_
  have l := marked_length (co c) 256
  have lp : p.val.length = (marked (co c) 256).length := by rw [← hp, nats_length]
  refine span_all _ p.val.length (fun i (s : Array I64 256#usize) => ∀ k < 256,
    co s k = (((marked (co c) 256).take i).map (term (co c) k)).sum ∧ |co s k| ≤ i) _ _ _ rfl (by simp)
    (fun k hk => by rw [co_zero (N := 256#usize) hk]; exact ⟨rfl, by simp⟩) ?_ ?_
  · intro i it it' s hi e h
    unfold pick.self_product_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (vec_get p i hi) fun j hj => ?_
    have ej : (marked (co c) 256)[i.val]'(lp ▸ hi) = j.val := by
      simp only [← hp, nats, List.getElem_map, hj, getElem!_pos p.val i.val hi]
    have lt : j.val < 256 := marked_lt (ej ▸ List.getElem_mem _)
    refine spec_bind (add_products_spec hb' j lt s fun k hk => (h k hk).2.trans (by omega)) fun s' h' =>
      (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
    have := abs_le.1 (h k hk).2
    have := abs_le.1 (term_le hb' hk lt)
    refine ⟨?_, abs_le.2 (by rw [h' k hk]; push_cast; omega)⟩
    rw [h' k hk, (h k hk).1, ← List.take_append_getElem (lp ▸ hi), ej, List.map_append, List.sum_append]
    simp
  · intro it s e h
    unfold pick.self_product_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, (map_ofFn _ _ _).2 ⟨by simp, fun k => ?_⟩⟩
    rw [← auto_eq, ← marked_sum, ← List.take_length (l := marked _ 256), ← lp]
    exact (h k k.isLt).1

theorem times_le (o : Out) (k : Fin 256) : |times (sampleInBall o) (conj (sampleInBall o)) k| ≤ 49 := by
  have e : (fun i : Fin 256 => Fips.wide (sampleInBall o) i) = sampleInBall o := funext (Fips.wide_val _)
  rw [← e, ← auto_eq]
  exact auto_abs (ball_of e) k.isLt le_rfl
theorem energy_sides (e : ℕ → ℤ) : energy e 128 = sides fun k => e k ^ 2 := by
  unfold energy sides
  refine (sum_bij (fun k _ => k.val) ?_ (fun _ _ _ _ e => Fin.ext e) ?_ fun _ _ => rfl).symm
  · intro k hk; have := (mem_filter.1 hk).2; exact mem_Ico.2 (by omega)
  · intro k hk; have := mem_Ico.1 hk
    exact ⟨⟨k, by omega⟩, mem_filter.2 ⟨mem_univ _, by simp only; omega⟩, rfl⟩
/-- passes is the filter. -/
theorem passes_spec {ch : Chal} {e : Array I64 256#usize} (hc : IntsAre e.val (times ch (conj ch)))
    (hb : ∀ k, |times ch (conj ch) k| ≤ 49) : pick.passes e ⦃ r => r = true ↔ Moulin.Proof.Filter ch ⦄ := by
  have ee : (fun i : Fin 256 => co e i) = times ch (conj ch) := funext ((map_ofFn _ _ _).1 hc).2
  have he (k : ℕ) (hk : k < 128) : |co e k| ≤ 49 := ee ▸ hb <| ⟨k, by omega⟩
  unfold pick.passes pick.passes_loop
  have hN := N_val
  step as ⟨n, hn⟩
  refine spec_bind (span_all _ 128 (fun k (x : I64) => 1 ≤ k ∧ x.val = energy (co e) k) (fun x => x.val = energy (co e) 128) _ _
    (by simp [hn]) (by simp) ⟨le_rfl, (energy_one _).symm⟩ ?_ ?_) fun x hx => ?_
  · rintro k it it' x hk e' ⟨h1, h⟩
    have b0 := energy_bounds (e := co e) (n := k.val) fun j hj => he j (by omega)
    have b1 := energy_bounds (e := co e) (n := k.val + 1) fun j hj => he j (by omega)
    have es := energy_succ (co e) h1
    push_cast at b1
    have hk' : k.val < 256 := by omega
    unfold pick.passes_loop.body
    dsimp only; rw [e']; simp only [bind_tc_ok]
    refine spec_bind (array_get e k hk') fun a ha => spec_bind (array_get e k hk') fun a' ha' => ?_
    have ea : a.val * a'.val = co e k.val ^ 2 := by rw [ha, ha', sq]; rfl
    have p := sq_nonneg (co e k.val)
    step as ⟨u, hu⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by omega, by omega⟩
  · rintro it x e' ⟨-, h⟩
    unfold pick.passes_loop.body
    dsimp only; rw [e']; simp only [bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, h⟩
  · refine (spec_ok _).2 ?_
    rw [decide_eq_true_iff, IScalar.le_equiv, hx, energy_sides, Moulin.Proof.Filter, ← ee, show pick.FILTER.val = 1250 by unfold pick.FILTER; rfl]
end Refine.Helped.Steer
