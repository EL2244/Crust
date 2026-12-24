import Gyre.Async.Proof.Keys.MapInjAlg
import Gyre.Async.Proof.Keys.MapOne
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω₂ : Ω I} {σ σ₂ : State ℕ (V L)}
variable {ms : List (Sd L × ℕ × ℕ)} {s : Sd L} {D : Stmts ℕ (V L)} {pub : Pub ℕ (V L)}

structure Both (E : Env L) (ω ω₂ : Ω I) (σ σ₂ : State ℕ (V L)) (ms : List (Sd L × ℕ × ℕ)) : Prop where
  coms : comsOf σ = comsOf σ₂
  fix : fixOf σ = fixOf σ₂
  keygen : keygenOf σ = keygenOf σ₂
  raw : ∀ κ, (keygenOf σ κ).isSome → table I.K ω.2.2.1 κ = table I.K ω₂.2.2.1 κ
  blank : ∀ κ, ∀ y < 3840, E.blank ω σ κ y = E.blank ω₂ σ₂ κ y
  old : ∀ z i pub, ms.idxOf? z = some i → comsOf σ z.1 = some pub → ω.ρ i = ω₂.ρ i ∧
    (E.chunk ω z.1 pub z.2.2 z.2.1).2 = (E.chunk ω₂ z.1 pub z.2.2 z.2.1).2
namespace Both
variable (h : Both E ω ω₂ σ σ₂ ms)
include h
theorem beta {κ} (hκ : (keygenOf σ κ).isSome) : ω.β κ = ω₂.β κ := by rw [Ω.β, Ω.β, h.raw κ hκ]
theorem dval : E.dval ω σ = E.dval ω₂ σ₂ := by
  funext κ k
  simp only [Env.dval, ← h.keygen]
  split_ifs with hk
  · exact congrArg vec (funext fun i => by rw [h.beta hk.1, h.blank κ _ (by omega)])
  · rfl
theorem zeros : E.outZeros σ = E.outZeros σ₂ := by funext s; simp only [Env.outZeros, h.fix]
theorem out : E.out ω σ ms = E.out ω₂ σ₂ ms := by
  funext s j k
  simp only [Env.out, h.dval, h.zeros, ← h.coms]
  split_ifs
  · refine congrArg (Prod.mk _) ?_
    split
    · rename_i i pub h1 h2
      have := h.old (s, j, k) i pub h1 h2
      simp only [this.1, this.2]
    · rfl
  · rfl
theorem coefs : E.coefs ω σ = E.coefs ω₂ σ₂ := by funext s k; simp only [Env.coefs, h.dval, h.zeros]
theorem sign : E.sign ω σ ms = E.sign ω₂ σ₂ ms := by
  funext s w
  simp only [Env.sign, ← h.coms]
  refine if_congr (exists_congr fun pub => exists₄_congr fun j k i y => and_congr_right fun h1 =>
    and_congr_right fun h2 => ?_) rfl rfl
  have := h.old (s, j, k) i pub h2 h1
  rw [this.1, this.2]
theorem root {i} (hκ : (keygenOf σ (Game.origin s)).isSome) (hv : E.val ω s pub.deal (2 * i) = E.val ω₂ s pub.deal (2 * i)) :
    E.root ω s pub i = E.root ω₂ s pub i := by
  have : ω.trit (Game.origin s) = ω₂.trit (Game.origin s) := by funext m; simp only [Ω.trit, h.raw _ hκ]
  simp only [Env.root, hv, this]
end Both

theorem root_off {i} {place} (hp : passing 5632 (fun x : Fin 5640 =>
    (E.p.scalars (valsAt pub.vals (.pre 1))).getD x 0 ≠ 0) = some place) (hi : ¬ ∃ m < 5632, place m = i) :
    E.root ω s pub i = 1 :=
  dif_neg fun ⟨z, h1, ⟨_, h2, h3⟩, _⟩ => hi ⟨z.2, h1, Option.some.inj (hp.symm.trans h2) ▸ h3⟩
theorem sign_ne (w : ℕ) : E.sign ω σ ms s w ≠ 0 := by
  unfold Env.sign
  split_ifs
  exacts [by decide +kernel, one_ne_zero]
theorem slot_eq (hE : E.Fit) (h : Both E ω ω₂ σ σ₂ ms) (h1 : Inside E ω σ) (n1 : (E.c ω).NoLuck σ) (h2 : Inside E ω₂ σ₂)
    (n2 : (E.c ω₂).NoLuck σ₂) (hk : s.hd.kind = .keygen) (u1 : σ.Had (.used s .coms 1 pub)) (u2 : σ₂.Had (.used s .coms 1 pub))
    (hs : ∀ u < 11292, E.val ω s pub.deal u + E.slot ω σ s u = E.val ω₂ s pub.deal u + E.slot ω₂ σ₂ s u) :
    ∀ u < 11292, E.slot ω σ s u = E.slot ω₂ σ₂ s u := by
  obtain ⟨g1, c1, place, p1, a1, b1, w1⟩ := blank_trits hE h1 n1 hk u1
  obtain ⟨-, c2, place', p2, a2, b2, w2⟩ := blank_trits hE h2 n2 hk u2
  obtain rfl : place = place' := Option.some.inj (p1.symm.trans p2)
  have hκ : (keygenOf σ (Game.origin s)).isSome := by rw [g1]; rfl
  have even (i : ℕ) (hi : i < 5640) : E.val ω s pub.deal (2 * i) = E.val ω₂ s pub.deal (2 * i) := by
    have e := hs (2 * i) (by omega)
    simp only [Env.slot, c1, c2, Option.elim_some, show 2 * i < 11280 by omega, if_true, Nat.mul_mod_right,
      Nat.mul_div_cancel_left i two_pos] at e
    have e' : E.root ω s pub i * E.val ω s pub.deal (2 * i) = E.root ω₂ s pub i * E.val ω₂ s pub.deal (2 * i) := by
      linear_combination e
    by_cases hm : ∃ m < 5632, place m = i
    · obtain ⟨m, hm, rfl⟩ := hm
      obtain ⟨k, e1⟩ := root_cube (E := E) (ω := ω) s pub (place m)
      obtain ⟨k', e2⟩ := root_cube (E := E) (ω := ω₂) s pub (place m)
      rw [e1, e2] at e'
      have t := trits_inj (a1 (2 * (m / 2)) (by omega)) (a1 (2 * (m / 2) + 1) (by omega)) (a2 (2 * (m / 2)) (by omega))
        (a2 (2 * (m / 2) + 1) (by omega)) (by
          rw [← b1 _ (by omega), ← b2 _ (by omega)]; exact h.blank _ _ (by omega))
      refine slot_inj (a1 m hm) e' ?_
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h0
      · rw [show 2 * (m / 2) = m by omega] at t; exact t.1
      · rw [show 2 * (m / 2) + 1 = m by omega] at t; exact t.2
    · simpa only [root_off p1 hm, root_off p2 hm, one_mul] using e'
  intro u hu
  simp only [Env.slot, c1, c2, Option.elim_some]
  split_ifs with h3 h4
  · obtain ⟨i, rfl⟩ : ∃ i, u = 2 * i := ⟨u / 2, by omega⟩
    rw [Nat.mul_div_cancel_left i two_pos, h.root hκ (even i (by omega)), even i (by omega)]
  · obtain ⟨i, rfl⟩ : ∃ i, u = 2 * i + 1 := ⟨u / 2, by omega⟩
    rw [show (2 * i + 1) / 2 = i by omega, Nat.add_sub_cancel, h.root hκ (even i (by omega)), even i (by omega)]
  · obtain ⟨g, rfl⟩ : ∃ g, u = 11280 + g := ⟨u - 11280, by omega⟩
    rw [h.beta hκ, ← w1 g (by omega), ← w2 g (by omega), h.blank _ _ (by omega)]
theorem ownChange_eq (h : Both E ω ω₂ σ σ₂ ms) {u : ℕ}
    (hs : E.val ω s D u + (E.one ω σ ms).own s D u = E.val ω₂ s D u + (E.one ω₂ σ₂ ms).own s D u)
    (sg : s.hd.kind = .sign → E.val ω s D u = E.val ω₂ s D u)
    (sl : u < E.p.counts.h0 s → E.slot ω σ s u = E.slot ω₂ σ₂ s u) :
    (E.one ω σ ms).own s D u = (E.one ω₂ σ₂ ms).own s D u := by
  by_cases hk : s.hd.kind = .sign
  · rw [sg hk] at hs; exact add_left_cancel hs
  simp only [Env.one, if_neg hk, ← h.coefs, ← h.sign] at hs ⊢
  split_ifs at hs ⊢ with h1 h2
  · exact sl h1
  · rfl
  · have := mul_left_cancel₀ (sign_ne (E := E) (ω := ω) (σ := σ) (ms := ms) (s := s) (u - E.p.counts.start1 s 0 false .bits))
      (show _ * E.val ω s D u = _ * E.val ω₂ s D u by linear_combination hs)
    rw [this]
end Gyre.Async.Coupling
