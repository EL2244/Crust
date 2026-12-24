import Refine.RimeEarned.Proof.Groups.Run.State
/-! # The tests of round 3 -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn.Cm
variable {x : groups.run.KeyGen} {u : Run}
theorem cm_residual {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem coins_open_call {y : groups.describe.Description} {d : Description} (h : IsDesc y d) (listed coins : Slice U8)
    (hl : listed.val.length = 64 * d.ρ.N) (hc : coins.val.length = 64 * d.ρ.N) : groups.public.coins_open y listed coins
      ⦃ b => b = true ↔ ∀ l < d.ρ.N, d.coin l (part (bytes coins.val) (64 * l) 64) = part (bytes listed.val) (64 * l) 64 ⦄ := by
  have := @usize_big
  have hN : d.ρ.N ≤ 25 := by have := h.cls.three.nums.1; omega
  unfold groups.public.coins_open groups.public.coins_open_loop
  refine spec_bind (class_n h.cls) fun n hn => spec_mono (all_loop _
    (fun l => d.coin l (part (bytes coins.val) (64 * l) 64) = part (bytes listed.val) (64 * l) 64) _ _ _ (by simp) ?_ ?_)
    fun r hr => by simpa [hn] using hr
  · intro j it it' f _ hj e
    rw [hn] at hj
    unfold groups.public.coins_open_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, whole_index, slice_eq]
    step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    refine spec_bind (slice_range coins i i2 64 (by omega) (by omega)) fun s hs => spec_bind (coin_call h j (by omega) s) fun a ha => ?_
    step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
    refine spec_bind (slice_range listed i3 i5 64 (by omega) (by omega)) fun s2 hs2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_iff, ← bytes_inj, Array.val_to_slice, ha, hs, hs2, bytes_part, bytes_part, hi, h3]
  · intro it it' y e
    unfold groups.public.coins_open_loop.body
    simp [e]
theorem all_same_call (h : After2 x u) (sames : Slice U8) (hl : sames.val.length = 32 * (u.d.ρ.N - 1)) : groups.run.KeyGen.all_same x sames
    ⦃ b => b = true ↔ ∀ a < u.d.ρ.N - 1, part (bytes sames.val) (32 * a) 32 =
      u.same (other u.k.i a) u.k.i (other u.k.i a) (u.sent (other u.k.i a)) ⦄ := by
  have := @usize_big
  unfold groups.run.KeyGen.all_same groups.run.KeyGen.all_same_loop
  refine spec_bind (n_call h.desc) fun n ⟨hn, lo, hi⟩ => ?_
  step as ⟨m, hm⟩
  refine spec_mono (all_loop _ (fun a => part (bytes sames.val) (32 * a) 32 =
    u.same (other u.k.i a) u.k.i (other u.k.i a) (u.sent (other u.k.i a))) _ _ _ (by simp) ?_ ?_) fun r hr => by simpa [hm, hn] using hr
  · intro a it it' f _ ha e
    have ha : a.val < u.d.ρ.N - 1 := by omega
    obtain ⟨l, el, hl'⟩ := h.sent.2 _ ha
    have ls := h.sent.1
    have p := h.party
    have o := (other_lt (i := u.k.i) ha).1
    unfold groups.run.KeyGen.all_same_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, whole_index]
    refine spec_bind (other_call x a (by omega)) fun j hj => ?_
    rw [p.1] at hj
    step as ⟨l', el'⟩
    obtain rfl : l' = l := by rw [el']; exact (List.getElem?_eq_some_iff.1 el).2
    refine spec_bind (same_of_call h.desc h.sid j x.i a (by omega) (by omega) (by rw [h.roots.1]; exact ha) (h.roots.2 _ ha) l') fun w hw => ?_
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩
    refine spec_bind (slice_range sames i1 i3 32 (by omega) (by omega)) fun s hs => spec_bind (same_spec _ _) fun b hb =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hj, p.1] at hw
    rw [Bool.and_eq_true, hb, ← hl', ← hw, ← h1, ← bytes_part, ← hs]
    simp [bytes_inj, eq_comm]
  · intro it it' y e
    unfold groups.run.KeyGen.all_same_loop.body
    simp [e]
omit [rime_earned.Ext] in
theorem width_two {d : Description} (i a : ℕ) : ∑ l ∈ range (other i a), d.width 2 l i = 32 * a ∧ d.width 2 (other i a) i = 32 := by
  have w (a : ℕ) : d.width 2 (other i a) i = 32 := by
    have : other i a ≠ i := by unfold other; split_ifs <;> omega
    simp [Description.width, this]
  have z : d.width 2 i i = 0 := by simp [Description.width]
  refine ⟨?_, w a⟩
  induction a with
  | zero => exact other_zero (d.width 2 · i) z
  | succ a ih => rw [other_sum (d.width 2 · i) z, ih, w]; ring
omit [rime_earned.Ext] in
theorem all_others (hi : u.k.i < u.d.ρ.N) {P : ℕ → Prop} : (∀ j ∈ u.others, P j) ↔ ∀ a < u.d.ρ.N - 1, P (other u.k.i a) := by
  rw [Run.others, others_eq hi]; simp
omit [rime_earned.Ext] in
/-- The tests of round 3, by place among the other parties. -/
theorem tests_eq (hi : u.k.i < u.d.ρ.N) (hr : u.round = 2) (b : Bytes) : u.tests b = (do
    need (b.length = 64 * u.d.ρ.N + 32 * (u.d.ρ.N - 1)) .malformed
    need ((∀ l < u.d.ρ.N, u.d.coin l (part (b.take (64 * u.d.ρ.N)) (64 * l) 64) = part u.listed (64 * l) 64) ∧ ∀ a < u.d.ρ.N - 1,
      part (b.drop (64 * u.d.ρ.N)) (32 * a) 32 = u.same (other u.k.i a) u.k.i (other u.k.i a) (u.sent (other u.k.i a))) .nobody) := by
  have := (width_two (d := u.d) u.k.i (u.d.ρ.N - 1)).1
  rw [other_last hi] at this
  unfold Run.tests Run.sized Run.piece
  rw [hr, this, all_others hi]
  congr 2
  funext _
  congr 1
  refine propext (and_congr (forall₂_congr fun l hl => ?_) (forall₂_congr fun a _ => ?_))
  · rw [show part (b.take (64 * u.d.ρ.N)) (64 * l) 64 = part b (64 * l) 64 by
      simp only [part, List.drop_take, List.take_take]; rw [Nat.min_eq_left (by omega)]]
  · rw [(width_two u.k.i a).1, (width_two u.k.i a).2, part, part, List.drop_drop]
end Rn.Cm
end Refine.RimeEarned.Groups
