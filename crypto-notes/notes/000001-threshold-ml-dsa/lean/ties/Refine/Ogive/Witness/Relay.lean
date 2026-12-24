import Refine.Ogive.Witness.Toss
/-! # The relay makes a pool -/
noncomputable section
namespace Refine.Ogive.Witness
open Classical Rust
open Common hiding fixed
open Fips204 (part)
set_option maxRecDepth 100000
attribute [local irreducible] Row.program levelsTo

variable {τ : Terms} {S : ℕ}
theorem lens_small : ∀ x ∈ PoolRelay.lengths row₁ 16, x.1 + x.2.1 + x.2.2 ≤ 2 ^ 25 := by
  have := program_small.1
  have := levels_small (n := 16 / 16 * row₁.program.slots) (by have := program_small.2; omega)
  simp only [PoolRelay.lengths, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
  refine ⟨⟨by simp, fun n _ => ?_⟩, by omega, by simp⟩
  have := width_le row₁.program n
  simp; omega
theorem lens_start (ρ : Row) (k : ℕ) : 2 ≤ (PoolRelay.lengths ρ k).length ∧ (PoolRelay.lengths ρ k)[0]! = (0, 0, 128) := by
  simp [PoolRelay.lengths]
theorem relay_on (k : ℕ) : ∀ y : PoolRelay, y.order = order three 7 → y.places = [1, 2, 3] → (∀ x ∈ y.lens, x.1 + x.2.1 + x.2.2 ≤ 2 ^ 25) →
    y.digests = ones 384 → 1 ≤ y.round → y.round + k = y.lens.length → (2 ≤ y.round → y.pid = ones 64) → 2 ≤ y.lens.length →
    ∃ vs, Passes y vs ⟨ones 64, ones 64, 7, [1, 2, 3], 16, 16⟩ ∧ ∀ v ∈ vs, v.length = 3 ∧ ∀ b ∈ v, Brief b := by
  induction k with
  | zero =>
    intro y o pl _ _ _ n pid l
    refine ⟨[], ?_, by simp⟩
    show y.seen = _
    rw [PoolRelay.seen, need_pos (show y.Finished from show y.round = _ by omega), ok_bind, pure_ok, o, pl, pid (by omega)]; rfl
  | succ k ih =>
    intro y o pl le d r n pid l
    obtain ⟨⟨a, b, c⟩, hx⟩ : ∃ x, y.lens[y.round]! = x := ⟨_, rfl⟩
    have small : a + b + c ≤ 2 ^ 25 := le (a, b, c) (by
      rw [← hx, getElem!_pos y.lens y.round (by omega)]; exact List.getElem_mem _)
    have u (t) (ht : t < 2) (all) : y.order.Opens toy y.places t y.digests all := fun a ha => by
      simp only [Order.digest, H_toy _ "toss", d]; exact (part_ones (by omega)).symm
    have e : ∃ q, y.step toy (List.replicate 3 (ones (a + b + c))) = .ok ({ y with
        round := y.round + 1, pid := if y.round = 1 then ones 64 else y.pid }, q) := by
      unfold PoolRelay.step
      simp only [hx]
      rw [need_pos ⟨show ¬ y.round = _ by omega, by simp [pl]⟩, ok_bind, need_pos fun i hi => by
        rw [pl] at hi; rw [getElem!_pos _ i (by simpa using hi), List.getElem_replicate, ones_length], ok_bind, PoolRelay.note, if_neg (by rw [o]; decide),
        if_neg (by omega), need_pos (.inr (u _ (by split <;> decide) _))]
      simp only [ok_bind, pure_ok, Order.pid, H_toy _ "pool"]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨q, e⟩ := e
    obtain ⟨vs, w, s⟩ := ih { y with round := y.round + 1, pid := if y.round = 1 then ones 64 else y.pid } o pl le d (by simp)
      (by show y.round + 1 + k = y.lens.length; omega) (fun _ => by show ite _ _ _ = _; split; exacts [rfl, pid (by omega)]) l
    exact ⟨_ :: vs, ⟨_, q, e, rfl, w⟩, List.forall_mem_cons.2 ⟨⟨by simp, by simp [Brief]; omega⟩, s⟩⟩
def record (τ : Terms) (S : ℕ) : Seen := ⟨ones 64, ones 64, S, List.range' 1 τ.width, 16, if τ.form = .three then 16 else 0⟩
theorem relay_first (L : List (ℕ × ℕ × ℕ)) (l : 2 ≤ L.length) (z : L[0]! = (0, 0, 128)) (le : ∀ x ∈ L, x.1 + x.2.1 + x.2.2 ≤ 2 ^ 25) :
    ∃ y₁ vs, PoolRelay.step toy ⟨three, order three 7, [1, 2, 3], L, 0, [], zeros 64⟩ (List.replicate 3 (ones 128)) =
      .ok (y₁, List.replicate 3 (ones 384)) ∧ y₁.τ = three ∧ Passes y₁ vs (record three 7) ∧ ∀ v ∈ vs, v.length = 3 ∧ ∀ b ∈ v, Brief b := by
  obtain ⟨vs, w, s⟩ := relay_on (L.length - 1) ⟨three, order three 7, [1, 2, 3], L, 1, ones 384, zeros 64⟩ rfl rfl le rfl le_rfl
    (by show 1 + _ = L.length; omega) (fun c => absurd (show 2 ≤ 1 from c) (by decide)) l
  refine ⟨_, vs, ?_, rfl, w, s⟩
  unfold PoolRelay.step
  simp only [z, show (List.replicate 3 (ones 128)).flatMap (·.drop (0 + 0)) = ones 384 by decide +kernel]
  rw [need_pos ⟨show ¬ 0 = L.length by omega, rfl⟩, ok_bind,
    need_pos (by decide), ok_bind, PoolRelay.note, if_neg (fun e => e rfl), if_pos rfl, ok_bind, pure_ok]
  exact congrArg (fun q => Except.ok (_, q)) (by decide +kernel)
theorem relay_toy (h : Whole τ S) : ∃ y₀ y₁ vs, PoolRelay.begin (grp τ) S 16 (order τ S).kits = .ok (y₀, (order τ S).bytes) ∧
    y₀.step toy (List.replicate τ.width (tossed τ)) = .ok (y₁, List.replicate τ.width (joined τ)) ∧ y₁.τ = τ ∧
    Passes y₁ vs (record τ S) ∧ ∀ v ∈ vs, v.length = 3 ∧ ∀ b ∈ v, Brief b := by
  have b : PoolRelay.begin (grp τ) S 16 (order τ S).kits = .ok (⟨τ, order τ S, List.range' 1 τ.width,
      if τ.form = .three then PoolRelay.lengths τ.row (order τ S).kits else [(0, 0, 48)], 0, [], zeros 64⟩, (order τ S).bytes) := by
    unfold PoolRelay.begin
    dsimp only
    rw [need_pos ⟨h.fits, fun f => by simp [order, show τ.form ≠ .three from f]⟩, ok_bind, pure_ok, ← h.places]; rfl
  suffices ∃ y₁ vs, PoolRelay.step toy ⟨τ, order τ S, List.range' 1 τ.width,
      if τ.form = .three then PoolRelay.lengths τ.row (order τ S).kits else [(0, 0, 48)], 0, [], zeros 64⟩ (List.replicate τ.width (tossed τ)) = .ok (y₁, List.replicate τ.width (joined τ)) ∧ y₁.τ = τ ∧
      Passes y₁ vs (record τ S) ∧ ∀ v ∈ vs, v.length = 3 ∧ ∀ b ∈ v, Brief b from let ⟨y₁, vs, k⟩ := this; ⟨_, y₁, vs, b, k⟩
  by_cases f : τ.form = .three
  · obtain ⟨e, rfl⟩ := h.first f
    have r : τ.row = row₁ := by rw [e]; rfl
    have k : (order τ 7).kits = 16 := if_pos f
    rw [if_pos f, r, k]
    obtain ⟨l, z⟩ := lens_start row₁ 16
    have le := lens_small
    generalize PoolRelay.lengths row₁ 16 = L at l z le ⊢
    clear b
    subst e
    exact relay_first L l z le
  · have w : τ.width = 4 := by rcases τ.width_cases with e | e <;> [exact absurd e.1 f; exact e.2]
    refine ⟨⟨τ, order τ S, [1, 2, 3, 4], [(0, 0, 48)], 1, [], ones 64⟩, [], ?_, rfl, ?_, by simp⟩
    · simp only [w, f, if_false, tossed, joined]
      unfold PoolRelay.step
      simp only [show [(0, 0, 48)][0]! = (0, 0, 48) from rfl]
      rw [need_pos ⟨by simp [PoolRelay.Finished], rfl⟩, ok_bind, need_pos (by decide), ok_bind, PoolRelay.note,
        if_pos (show (order τ S).form ≠ .three from f), ok_bind, pure_ok, Order.pid, H_toy _ "pool"]
      exact congrArg (fun q => Except.ok (_, q)) (by decide +kernel)
    · show PoolRelay.seen _ = _
      rw [PoolRelay.seen, need_pos (by rfl), ok_bind, pure_ok, record, w]; rfl
end Refine.Ogive.Witness
