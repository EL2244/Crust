import Refine.SeedEngine.Proof.Large.Bytes
import Refine.SeedEngine.Proof.PadsPrimes
/-! # Pads modulo the large prime -/
noncomputable section
namespace Refine.SeedEngine.Large
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine ControlFlow
open Refine.SeedEngine.Proof.Pads (shift next_word)

theorem add_large_spec (W : Words64) {p n t next l j} (i : Usize) (x : alloc.vec.Vec U64) (plus : Bool) (h : Holds p n t next) (hi : i.val < n)
    (hj : j ≤ 2 ^ 56) (hx : RedP x.val) (e : manyBelowP (t i.val) x.val.length (next i.val) = some (l, j)) :
    pads.Pads.add p i (.Large x) plus ⦃ p' r =>
      ∃ y, r = .Large y ∧ nats y.val = moved P plus (nats x.val) l ∧ Holds p' n t (Function.update next i.val j) ⦄ := by
  simp only [pads.Pads.add]
  apply spec_bind (Pₘ := fun z : pads.Pads × alloc.vec.Vec U64 =>
    nats z.2.val = moved P plus (nats x.val) l ∧ Holds z.1 n t (Function.update next i.val j))
  swap
  · rintro ⟨p', y⟩ ⟨h1, h2⟩
    exact (spec_ok _).2 ⟨y, rfl, h1, h2⟩
  unfold pads.Pads.add_loop4
  refine Proof.ghost_loop _ (fun g (z : pads.Pads × alloc.vec.Vec U64 × Usize) => ∃ a l1 l', g = j - a ∧
    Holds z.1 n t (Function.update next i.val a) ∧ l = l1 ++ l' ∧ l1.length = z.2.2.val ∧ z.2.1.val.length = x.val.length ∧
    z.2.2.val ≤ x.val.length ∧
    (∀ u < x.val.length, (z.2.1.val[u]!).val = if u < z.2.2.val then shift P plus (x.val[u]!).val l[u]! else (x.val[u]!).val) ∧
    manyBelowP (t i.val) (x.val.length - z.2.2.val) a = some (l', j)) _ ?_ _ _
    ⟨next i.val, [], l, rfl, by simpa using h, rfl, rfl, rfl, by simp, by simp, by simpa using e⟩
  rintro g ⟨s, y, k⟩ ⟨a, l1, l', rfl, h1, h2, h3, h4, hk', h5, h6⟩
  dsimp only at h1 h3 h4 hk' h5 h6 ⊢
  unfold pads.Pads.add_loop4.body
  dsimp only
  split
  · have hk : k.val < x.val.length := by scalar_tac
    have h7 := h6
    rw [show x.val.length - k.val = x.val.length - (k.val + 1) + 1 by omega] at h6
    obtain ⟨v, c, l'', rfl, g1, g2⟩ := manyWide_cons h6
    obtain ⟨vl, far⟩ := belowP_far g1
    have far' := (manyWide_far g2).2
    refine next_word W i h1 hi (by omega) fun s1 w u1 u2 => ?_
    have u2 : w.val = eight (t i.val) a := u2
    step with room_spec as ⟨m, hm⟩
    step as ⟨b, hb⟩
    have hb : b = true ↔ eight (t i.val) a < room P := by rw [hb, ← hm, decide_eq_true_iff, ← u2]; rfl
    split <;> rename_i good
    · rw [belowP_now (hb.1 good)] at g1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj g1)
      step as ⟨w2, u5⟩
      have u5 : w2.val = w.val := by rw [u5, U64.cast_U128_val_eq]
      have : w.val < 2 ^ 64 := w.hBounds
      step with reduceP_spec w2 (by omega) as ⟨r, hr⟩
      rw [u5, u2] at hr
      have ky : k.val < y.val.length := by omega
      have ey : ∀ z : U64, z = y.val[k.val] → z.val = (x.val[k.val]!).val := fun z hz => by
        have := h5 _ hk
        rwa [if_neg (lt_irrefl _), getElem!_pos y.val _ ky, ← hz] at this
      have xl := redP_get hx k.val
      apply spec_bind (Pₘ := fun z : U64 => z.val = shift P plus (x.val[k.val]!).val (eight (t i.val) a % P))
      · cases plus
        · simp only [Bool.false_eq_true, if_false]
          step as ⟨z, hz⟩
          exact spec_mono (prime_sub z r (ey z hz ▸ xl) (hr ▸ vl)) fun o ho => by rw [ho, ey z hz, hr]; rfl
        · simp only [if_true]
          step as ⟨z, hz⟩
          exact spec_mono (prime_add z r (ey z hz ▸ xl) (hr ▸ vl)) fun o ho => by rw [ho, ey z hz, hr]; rfl
      intro z hz
      step as ⟨o, back, _, hb'⟩
      step as ⟨k1, ek⟩
      refine .inl ⟨_, _, rfl, by omega, a + 8, l1 ++ [eight (t i.val) a % P], l'', rfl, u1, by simp [h2], by simp [h3, ek], by simp [hb', h4], by dsimp only; omega,
        fun u hu => ?_, ek ▸ g2⟩
      dsimp only
      rw [hb', alloc.vec.Vec.set_val_eq, ek]
      by_cases q : u = k.val
      · subst q
        have : l[k.val]! = eight (t i.val) a % P := by rw [h2, ← h3]; simp
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, if_pos (Nat.lt_succ_self _), hz, this]
      · have : (y.val.set k.val z)[u]! = y.val[u]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
        rw [this, h5 u hu]
        exact if_congr (by omega) rfl rfl
    · refine (spec_ok _).2 (.inl ⟨_, _, rfl, by omega, a + 8, l1, _, rfl, u1, h2, h3, h4, hk', h5, ?_⟩)
      dsimp only
      rw [← h7, show x.val.length - k.val = x.val.length - (k.val + 1) + 1 by omega, manyBelowP, manyBelowP, belowP_later (mt hb.2 good)]
  · have hk : k.val = x.val.length := by scalar_tac
    rw [hk, Nat.sub_self] at h6
    have ll := (manyWide_far e).1
    refine (spec_ok _).2 (.inr ⟨_, rfl, List.ext_getElem (by simp [moved, h4, ll]) fun u u1 u2 => ?_,
      (Prod.mk.inj (Option.some.inj h6)).2 ▸ h1⟩)
    have hu : u < x.val.length := by simpa [h4] using u1
    have := h5 u hu
    rw [if_pos (by omega), getElem!_pos y.val u (by omega), getElem!_pos x.val u hu, getElem!_pos l u (by omega)] at this
    simpa [nats, moved, shift] using this
theorem addsPads_holds : AddsPads := fun W _ _ _ _ i plus h hi x _ _ => add_large_spec W i x plus h hi

end Refine.SeedEngine.Large
