import Refine.Frazil.Proof.Small.Words
import Refine.SeedEngine.Proof.Hash
/-! # BelowM -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.small (Modulus)
open Rust.Scalar ControlFlow
open Refine.Mldsa (squeeze_spec)
variable {r : Modulus} {m : ℕ}

theorem belowM_now {t i} (h : number (read t i (widthM m)) < roomM m) :
    belowM m t i = some (number (read t i (widthM m)) % m, i + widthM m) := by
  have e : ∃ k, number (read t (i + widthM m * k) (widthM m)) < roomM m := ⟨0, h⟩
  rw [belowM, dif_pos e, (Nat.find_eq_zero e).2 h]; rfl
theorem belowM_later {t i} (h : ¬ number (read t i (widthM m)) < roomM m) : belowM m t i = belowM m t (i + widthM m) := by
  have a : ∀ k, i + widthM m * (k + 1) = i + widthM m + widthM m * k := fun k => by ring
  by_cases e : ∃ k, number (read t (i + widthM m + widthM m * k) (widthM m)) < roomM m
  · have e' : ∃ k, number (read t (i + widthM m * k) (widthM m)) < roomM m := let ⟨k, hk⟩ := e; ⟨k + 1, a k ▸ hk⟩
    have f : Nat.find e' = Nat.find e + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨a _ ▸ Nat.find_spec e, fun k hk => ?_⟩
      cases k with
      | zero => exact h
      | succ k => rw [a]; exact Nat.find_min e (by omega)
    rw [belowM, belowM, dif_pos e, dif_pos e', f, a]
  · rw [belowM, belowM, dif_neg e, dif_neg]
    rintro ⟨k, hk⟩
    cases k with
    | zero => exact h hk
    | succ k => exact e ⟨k, a k ▸ hk⟩
theorem belowM_facts {t i x j} (hm : 0 < m) (e : belowM m t i = some (x, j)) : x < m ∧ i + widthM m ≤ j := by
  unfold belowM at e
  dsimp only at e
  split at e
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨Nat.mod_lt _ hm, by omega⟩
  · cases e
theorem manyBelowM_all {t n i l j} (hm : 0 < m) (e : manyBelowM m t n i = some (l, j)) :
    l.length = n ∧ (∀ x ∈ l, x < m) ∧ i + widthM m * n ≤ j := by
  induction n generalizing i l with
  | zero => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); simp
  | succ n ih =>
    rw [manyBelowM, Option.bind_eq_some_iff] at e
    obtain ⟨⟨x, k⟩, e1, e2⟩ := e
    obtain ⟨⟨l', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
    obtain ⟨a, b⟩ := belowM_facts hm e1
    obtain ⟨c, d, f⟩ := ih e3
    exact ⟨by simp [c], by simpa using ⟨a, d⟩, by dsimp only at f; rw [Nat.mul_succ]; omega⟩
theorem manyBelowM_facts {t n i l j} (hm : 0 < m) (e : manyBelowM m t n i = some (l, j)) : l.length = n ∧ ∀ x ∈ l, x < m :=
  ⟨(manyBelowM_all hm e).1, (manyBelowM_all hm e).2.1⟩

theorem draw_loop_spec (h : IsSmallModulus r m) {t i l j} (st : mldsa.keccak.Stream) (out : Slice U64) (size : Usize) (room : U64)
    (hw : size.val = widthM m) (hr : room.val = roomM m) (h32 : roomM m ≤ 2 ^ 32) (hs : Gives st t i)
    (e : manyBelowM m t out.val.length i = some (l, j)) :
    Modulus.draw_loop r.m r.over st out size room (Array.repeat 4#usize 0#u8) 0#usize ⦃ st' x _ => nats x.val = l ∧ Gives st' t j ⦄ := by
  have w : widthM m = 2 ∨ widthM m = 4 := by unfold widthM; split <;> simp
  have m0 : 0 < m := by have := h.1; omega
  unfold Modulus.draw_loop
  refine ghost_loop _ (fun g (x : mldsa.keccak.Stream × Slice U64 × Array U8 4#usize × Usize) => ∃ p l', g = j - p ∧ Gives x.1 t p ∧
    x.2.1.val.length = out.val.length ∧ x.2.2.2.val ≤ out.val.length ∧ l = nats (x.2.1.val.take x.2.2.2.val) ++ l' ∧
    manyBelowM m t (out.val.length - x.2.2.2.val) p = some (l', j) ∧
    x.2.2.1.val.drop (widthM m) = List.replicate (4 - widthM m) 0#u8) _ ?_ _ _
    ⟨i, l, rfl, hs, rfl, by simp, by simp [nats], by simpa using e, by rcases w with w | w <;> rw [w] <;> rfl⟩
  rintro g ⟨s, o, b, a⟩ ⟨p, l', rfl, h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢
  unfold Modulus.draw_loop.body
  dsimp only
  split
  · rename_i ha
    have ha : a.val < out.val.length := by scalar_tac
    have w4 : size.val ≤ 4 := by omega
    step as ⟨s1, back, hs1, hs2, hs3⟩
    step with squeeze_spec s s1 h1 as ⟨s2, s3, g1, g2, g3⟩
    have l1 : s1.val.length = widthM m := by rw [← hw, ← hs2]
    rw [l1] at g1 g2 g3
    have lb : b.val.length = 4 := b.property
    have eb : (back s3).val = s3.val ++ List.replicate (4 - widthM m) 0#u8 := by
      rw [hs3, ← h6, List.setSlice!]; simp [g1, lb]; rcases w with w | w <;> simp [w, g1]
    step as ⟨i3, h3'⟩
    step as ⟨x, hx⟩
    have ex : x.val = number (read t p (widthM m)) := by
      rw [hx, U32.cast_U64_val_eq, show i3.val = _ from (congrArg BitVec.toNat h3').trans (fromLE_toNat _), eb, bytes_append, g2]
      simpa [bytes, byte] using number_zeros (read t p (widthM m)) (4 - widthM m)
    have x32 : x.val < 2 ^ 32 := by rw [hx, U32.cast_U64_val_eq]; exact i3.hBounds
    step with reduceM_spec (r := ⟨r.m, r.over⟩) h x as ⟨v, hv⟩
    step as ⟨o1, ho1⟩
    step as ⟨i5, h5'⟩
    step as ⟨i6, h6'⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    have e6 : i6.val = if x.val < room.val then 1 else 0 := by
      rw [h6', h5']; exact top_of_sub (ty := .U64) (k := 63) rfl (by omega) (by omega)
    have e8 : i8.val = if x.val < room.val then 1 else 0 := by
      rw [h8, h7, UScalar.cast_val_eq, e6]
      split
      · exact Nat.mod_eq_of_lt one_lt_pow
      · simp
    have small : i8.val ≤ 1 := by rw [e8]; split <;> omega
    step as ⟨a1, ha1⟩
    obtain ⟨n, hn⟩ : ∃ n, out.val.length - a.val = n + 1 := ⟨out.val.length - a.val - 1, by omega⟩
    have far := (manyBelowM_all m0 h5).2.2
    rw [hn, Nat.mul_succ] at far
    have zb : (back s3).val.drop (widthM m) = List.replicate (4 - widthM m) 0#u8 := by rw [eb, ← g1, List.drop_left]
    have lo : o1.val.length = out.val.length := by rw [ho1]; simpa using h2
    rw [hn, manyBelowM] at h5
    rw [ex, hr] at e8
    by_cases c : number (read t p (widthM m)) < roomM m
    · rw [if_pos c] at e8
      rw [belowM_now c, Option.bind_some] at h5
      obtain ⟨⟨l'', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 h5
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
      refine .inl ⟨_, _, rfl, ?_, p + widthM m, l'', rfl, g3, lo, by dsimp only; omega, ?_, ?_, zb⟩
      · omega
      · dsimp only
        rw [h4, ha1, e8, ho1, Slice.set_val_eq, List.take_add_one, List.getElem?_set_self (by omega), List.take_set_of_le le_rfl, ← ex, ← hv]
        simp [nats]
      · dsimp only
        rwa [ha1, e8, show out.val.length - (a.val + 1) = n by omega]
    · rw [if_neg c] at e8
      rw [belowM_later c] at h5
      refine .inl ⟨_, _, rfl, ?_, p + widthM m, l', rfl, g3, lo, by dsimp only; omega, ?_, ?_, zb⟩
      · omega
      · dsimp only
        rw [h4, ha1, e8, ho1, Slice.set_val_eq, Nat.add_zero, List.take_set_of_le le_rfl]
      · dsimp only
        rwa [ha1, e8, Nat.add_zero, hn, manyBelowM]
  · rename_i ha
    have ha : a.val = out.val.length := by scalar_tac
    rw [ha, Nat.sub_self] at h5
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h5)
    refine (spec_ok _).2 (.inr ⟨_, rfl, ?_, h1⟩)
    rw [h4, ha, ← h2]; simp

theorem drawM_spec (h : IsSmallModulus r m) {t i l j} (st : mldsa.keccak.Stream) (out : Slice U64) (hs : Gives st t i)
    (e : manyBelowM m t out.val.length i = some (l, j)) : Modulus.draw r st out ⦃ st' x => nats x.val = l ∧ Gives st' t j ⦄ := by
  have ⟨h2, h31, hm, _⟩ := h
  unfold Modulus.draw
  apply spec_bind (Pₘ := fun c : Usize => c.val = widthM m)
  · unfold widthM
    split <;> rename_i c
    · rw [spec_ok, if_pos (by scalar_tac)]; rfl
    · rw [spec_ok, if_neg (by scalar_tac)]; rfl
  intro c hc
  have w : widthM m = 2 ∨ widthM m = 4 := by unfold widthM; split <;> simp
  have c4 : c.val ≤ 4 := by omega
  step as ⟨i0, h0⟩
  step as ⟨i1, h1⟩
  have e1 : i1.val = 2 ^ (8 * widthM m) ∧ i1.val ≤ 2 ^ 32 := by
    rw [h1, h0, hc]; rcases w with w | w <;> rw [w] <;> simp [U64.size, U64.numBits]
  step as ⟨i2, h2'⟩
  have le : i2.val * r.m.val ≤ i1.val := h2' ▸ Nat.div_mul_le_self ..
  have le' : i2.val * r.m.val ≤ U64.max := by have := e1.2; simp only [U64.max_eq]; omega
  step as ⟨room, hr⟩
  have er : room.val = roomM m := by rw [hr, h2', e1.1, hm, roomM]
  step with draw_loop_spec h st out c room hc er (by omega) hs e as ⟨s, o, b, g1, g2⟩
  obtain ⟨z, hz⟩ := Refine.Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) b
  simp only [hz, bind_tc_ok]
  exact (spec_ok _).2 ⟨g1, g2⟩

end Refine.Frazil.Proof
