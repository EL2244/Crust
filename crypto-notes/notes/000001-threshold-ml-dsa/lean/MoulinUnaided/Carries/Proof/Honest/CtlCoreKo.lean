import MoulinUnaided.Carries.Proof.Honest.Carry
import MoulinUnaided.Carries.Proof.Honest.Plan
import MoulinUnaided.Proof.EngineWitness.CtlCoreKo
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup}

structure LastC (D : Scene G) (j : Party G) (τ : Tape G) (c : Coin3) (Δ : Moulin.Engine.Field G → O) : Prop where
  setup : G.Ok
  task : D.t.Ok
  lay : D.L.Fits D.t
  rings : D.s.Rings
  two : D.T = 2
  mem : j ∈ D.t.old
  least : ∀ i ∈ D.t.old, j ≤ i
  ranged : τ.Ranged j
  goes : τ.GoesC D j (challenge c)
  V : ∀ f, D.V f = τ.sentC D j (challenge c) f + Δ f
  ct : ∀ i, Δ (.ct i) = 0
  kb : ∀ r, Δ (.kb r) = 0
  x : ∀ p, Δ (.x p) = 0
  ka : ∀ r, len1 (Δ (.ka r)) ≤ 2 ^ 27
variable {D : Scene G} {j : Party G} {τ : Tape G} {c : Coin3} {Δ : Moulin.Engine.Field G → O} (hO : OwnRC) (h : LastC D j τ c Δ)
include hO h

theorem LastC.own : let m := τ.sentC D j (challenge c); let k : Keys := ⟨τ.w .sk, τ.w .uk, fun e => τ.w (.rk j e)⟩
    Shaped j m ∧ Item1 D j m k ∧ Item2 D m k ∧ True ∧ Item4 D m k ∧
      (∀ i ∈ D.cts, read D j m k (.ph i) = D.phase τ.x i) ∧ True ∧
      (τ.E4 (challenge c) → D.Binds {j} 1 (challenge c) m (τ.z (challenge c)) → Lines D j m (challenge c) (τ.pr D)) ∧
      ∀ r, lk D m k r = τ.w (.lk r) :=
  hO G D j τ c h.setup h.task h.rings h.mem h.ranged
theorem LastC.shaped : Shaped j (τ.sentC D j (challenge c)) := (h.own hO).1
theorem LastC.lines : Lines D j (τ.sentC D j (challenge c)) (challenge c) (τ.pr D) :=
  (h.own hO).2.2.2.2.2.2.2.1 h.goes.2.2.1 h.goes.2.2.2
theorem LastC.hV : D.V = τ.sentC D j (challenge c) + Δ := funext h.V
theorem LastC.ko_own (r : Fin 1) : size (τ.os r + τ.w (.lk r)) ≤ 54 * 2 ^ 37 ∧ ∃ B, size B ≤ 54 * 2 ^ 37 ∧
    Cong QK (τ.sentC D j (challenge c) (.line (.ko r))) (Γ • (τ.os r + τ.w (.lk r)) + B) := by
  obtain ⟨-, ⟨hk, h1⟩, h2, -, -, -, -, -, hlk⟩ := h.own hO
  set m := τ.sentC D j (challenge c)
  set k : Keys := ⟨τ.w .sk, τ.w .uk, fun e => τ.w (.rk j e)⟩
  refine ⟨?_, ?_⟩
  · rw [show τ.os r + τ.w (.lk r) = τ.ga 0 r from add_sub_cancel _ _]
    exact (h.ranged.ga 0 r).trans (by rw [reach_lk]; norm_num)
  have ka : Cong QK (D.V (.ka r)) (D.s.ka r * k.sk + (read D j m k (.e0 r) + Δ (.ka r))) := by
    have := Sum.ka_sum D (fun _ => m) (fun _ => k) {j} r
    simp only [sum_singleton] at this
    rw [h.V, ← add_assoc]; exact this.add (Cong.refl _ _)
  have kb : Cong QK (D.V (.kb r)) (Γ • k.sk - D.s.ka r * k.uk + read D j m k (.e1 r)) := by
    have := Sum.kb_sum D (fun _ => m) (fun _ => k) {j} r
    simp only [sum_singleton] at this
    rw [h.V, h.kb, add_zero]; exact this
  have ko := Sum.ko_sum D (fun _ => m) (fun _ => k) {j} r
  simp only [sum_singleton] at ko
  refine ⟨read D j m k (.e1 r) * k.sk + (read D j m k (.e0 r) + Δ (.ka r)) * k.uk + (gap D m k r - Γ • lk D m k r), ?_, ?_⟩
  · have e0 : size (read D j m k (.e0 r)) ≤ 48 := h1 1 (.e0 r) rfl
    have e1 : size (read D j m k (.e1 r)) ≤ 48 := h1 1 (.e1 r) rfl
    have sk : size k.sk ≤ 48 := hk .sk
    have uk : size k.uk ≤ 48 := hk .uk
    have a1 := Sum.size_mul_small e1 sk
    have a2 := Sum.size_mul_small e0 uk
    have a3 : size (Δ (.ka r) * k.uk) ≤ 2 ^ 27 * 48 := (size_mul_le _ _).trans (Nat.mul_le_mul (h.ka r) uk)
    have a4 := size_add_le (read D j m k (.e0 r) * k.uk) (Δ (.ka r) * k.uk)
    have a5 := size_add_le (read D j m k (.e1 r) * k.sk) ((read D j m k (.e0 r) + Δ (.ka r)) * k.uk)
    have a6 := size_add_le (read D j m k (.e1 r) * k.sk + (read D j m k (.e0 r) + Δ (.ka r)) * k.uk)
      (gap D m k r - Γ • lk D m k r)
    have a7 := (h2 r).2
    rw [← add_mul] at a4
    omega
  · refine ko.trans (((Sum.ko_split D.s r ka kb).add (Cong.refl _ _)).trans (Sound.cong_of_eq ?_))
    rw [hlk, smul_add]
    show Γ • τ.os r + _ + _ = _
    abel
theorem LastC.t14 (h0 : ∀ r, Δ (.line (.ko r)) = 0) : D.E1 ∧ ∀ r, D.Ω r = τ.os r + τ.w (.lk r) := by
  choose hA B hB hc using h.ko_own hO
  refine Sum.t14_of D (by rw [h.two]; norm_num) (B := B) (fun r => ?_) (fun r => ?_) fun r => ?_
  · rw [h.V, h0, add_zero]; exact hc r
  · rw [h.two]; exact (hA r).trans (by norm_num)
  · rw [h.two]; exact (hB r).trans (by norm_num)
theorem LastC.phase {i : Fin 176} (hi : i ∈ D.cts) :
    size (D.phase τ.x i) ≤ 9 * 2 ^ 48 ∧ Cong Q (D.ct i - D.s.a i * τ.w .sk) (D.phase τ.x i) := by
  obtain ⟨-, ⟨-, h1⟩, -, -, -, hp, -⟩ := h.own hO
  rw [← hp i hi]
  refine ⟨h1 0 (.ph i) ⟨rfl, hi⟩, ?_⟩
  rw [Scene.ct, h.V, h.ct, add_zero, sub_eq_add_neg]
  exact (cong_cen _ _).symm
theorem LastC.J_sum {ω : Fin 1 → O} (hΩ : ∀ r, D.Ω r = τ.os r + τ.w (.lk r) + ω r) (μ : Fin 1 → O) {p : Fin 192}
    (hp : p ∈ D.pairs) : Cong Q (D.J0 p + D.J (τ.w .sk) ((fun r => τ.w (.lk r)) + μ) p)
      (τ.ow D p + D.quad p (ω - μ)) := by
  have a := J0_add_J D p (τ.w .sk) (ph := D.phase τ.x) fun i hi => by
    rcases hi with rfl | rfl
    exacts [(h.phase hO (Sound.pair_cts h.lay hp).1).2.symm, (h.phase hO (Sound.pair_cts h.lay hp).2).2.symm]
  have e : (fun r => D.Ω r - τ.w .sk * (τ.w .sk)) = (fun r => τ.w (.lk r)) + μ + (ω - μ) := by
    funext r
    rw [hΩ]
    show τ.os r + _ + _ - τ.os r = τ.w (.lk r) + μ r + (ω r - μ r)
    abel
  have e' := J_add D p (τ.w .sk) 0 ((fun r => τ.w (.lk r)) + μ) (ω - μ)
  rw [add_zero, J_zero] at e'
  rw [e, e'] at a
  refine (Sound.cong_of_eq ?_).trans (a.add (Cong.refl _ (D.quad p (ω - μ))))
  abel
theorem LastC.size_ow {p : Fin 192} (hp : p ∈ D.pairs) : size (τ.ow D p) ≤ 16384 * (9 * 2 ^ 48) * (9 * 2 ^ 48) :=
  (size_mul_le _ _).trans (Nat.mul_le_mul ((len1_le _).trans (Nat.mul_le_mul_left _
    (h.phase hO (Sound.pair_cts h.lay hp).1).1)) (h.phase hO (Sound.pair_cts h.lay hp).2).1)
theorem LastC.cells {ω : Fin 1 → O} {κ : Fin 192 → O} (hΩ : ∀ r, D.Ω r = τ.os r + τ.w (.lk r) + ω r)
    (hκ : ∀ p ∈ D.pairs, Cong Q (D.quad p ω) (κ p) ∧ size (κ p) ≤ 2 ^ 90) {p : Fin 192} (hp : p ∈ D.pairs) (x : Cell) :
    τ.slots D j p x = D.L.exact (fun y => cell (D.phase τ.x y.1) y.2) (.inr (p, x)) + cell (κ p) x := by
  have a := h.J_sum hO hΩ 0 hp
  rw [add_zero, sub_zero] at a
  have e : τ.term D j p = κ p + τ.pm p := term_small h.least h.two
    (Mine.cong_by (a.trans ((Cong.refl _ _).add (hκ p hp).1)) (by ring)) (by
      have := size_add_le (κ p) (τ.pm p); have := (hκ p hp).2; have := h.ranged.pm p
      rw [reach_pm] at this; omega)
  rw [Tape.slots, if_pos hp, e, add_sub_cancel_right, cell_add, cell_ow, add_comm]
end MoulinUnaided.Engine.Witness.Ctl
