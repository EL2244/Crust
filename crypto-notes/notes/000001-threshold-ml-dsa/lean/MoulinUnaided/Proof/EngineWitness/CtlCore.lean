import MoulinUnaided.Proof.EngineWitness.CtlCoreKo
import MoulinUnaided.Proof.EngineWitness.SumAns
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup}

theorem answer_part (D : Scene G) (γ : O) (y : Moulin.Engine.Part G → O) {b : ℕ} (hrk : ∀ i e, y (.rk i e) = D.V (.z (.rk i e)))
    (hck : y .ck = D.V (.z .ck)) (hsk : size (y .sk) ≤ b) (huk : size (y .uk) ≤ b)
    (hub : ∀ g, size (D.err γ D.V y (.ub g)) ≤ b) (hcb : ∀ g, size (y (.cn g)) ≤ b ∧ size (D.err γ D.V y (.cb g)) ≤ b)
    (hΘ : 2 * (b : ℤ) < Θ ∧ 2 * (Θ * b + b) < (Q0 : ℤ)) {p : Moulin.Engine.Part G} (hp : ∀ r, p ≠ .lk r) : D.answer γ p = y p := by
  let D' : Scene G := { D with V := fun
    | .tau (.ko r) => D.V (.kb r) * y .sk + D.V (.ka r) * y .uk | .line (.ko _) => 0 | f => D.V f }
  let y' : Moulin.Engine.Part G → O | .lk _ => 0 | p => y p
  have e : D'.answer γ = y' := Sum.answer_eq D' γ y' (bk := 0) hrk hck hsk huk hub hcb (fun r => ⟨Sound.size_zero.le, by
    have : D'.err γ D'.V y' (.ko r) = 0 := by
      simp only [Scene.err, Scene.b, Scene.map, Scene.plain, D', y', mul_zero, smul_zero, add_zero, sub_self]
      exact Sound.cen_eq_zero (Cong.refl _ _)
    rw [this, Sound.size_zero]⟩) hΘ (by norm_num)
  refine Eq.trans ?_ ((congrFun e p).trans (by cases p <;> first | rfl | exact absurd rfl (hp _)))
  cases p
  case lk r => exact absurd rfl (hp r)
  all_goals simp only [Scene.answer, Scene.err, Scene.b, Scene.map, Scene.plain, D']
variable {D : Scene G} {j : Party G} {τ : Tape G} {c : Coin3} {Δ : Moulin.Engine.Field G → O} (hO : OwnR) (h : Last D j τ c Δ)
include hO h

theorem Last.t16 : E2 D.T (τ.pr D + 0) := by
  intro i
  rw [add_zero, h.two]
  refine (h.goes.1 i).trans ?_
  have : (0 : ℤ) ≤ ![17 * 2 ^ 127, 5 * 2 ^ 39, 3 * 2 ^ 42] i := by fin_cases i <;> norm_num
  exact mul_le_mul_of_nonneg_right (by norm_num) this
theorem Last.t19 {dpr : Fin 3 → Fin 256 → ℤ} (hcl : ∀ e : Fin 36, e.val < 12 → co (Δ (.line (.cl e))) 0 ≡
    ∑ r : Fin 256, D.η e r * nth dpr (e / 4) r [ZMOD (Relation.cl (G := G) e).mod]) : D.E6 (τ.pr D + dpr) := by
  intro e he
  have h19 := (h.lines hO).2.2.2 e he
  rw [h.V, co_add]
  have := hcl e he
  simp only [nth_add, Pi.add_apply, mul_add, sum_add_distrib, Scene.η] at h19 this ⊢
  exact h19.add this
theorem Last.solo : let m := τ.sent D j (challenge c); let z := soloZ D m (challenge c)
    (∀ i e, z (.rk i e) = m (.z (.rk i e))) ∧ z .ck = m (.z .ck) ∧ D.Binds {j} 1 (challenge c) m z ∧
    (∀ e, D.err (challenge c) m z (.cl e) = 0) ∧
    ∀ r, size (z (.lk r)) ≤ 27 * 2 ^ 45 ∧ size (D.err (challenge c) m z (.ko r)) ≤ 27 * 2 ^ 45 := by
  obtain ⟨hb, hc, hk, -⟩ := h.lines hO
  exact ⟨fun _ _ => rfl, rfl, hb, hc, hk⟩
theorem Last.err_eq (dz : Moulin.Engine.Part G → O) (l : Relation G) : let m := τ.sent D j (challenge c); let z := soloZ D m (challenge c)
    Cong l.mod (D.err (challenge c) D.V (z + dz) l) (D.err (challenge c) m z l + slip D (challenge c) Δ dz l) := by
  intro m z
  rw [Sum.err_eq, Sum.err_eq, h.hV hO]
  have e : Sum.raw D (challenge c) (m + Δ) (z + dz) l = Sum.raw D (challenge c) m z l + slip D (challenge c) Δ dz l := by
    simp only [Sum.raw, slip, Sum.b_add, lineMap_add, Pi.add_apply]; ring
  rw [e]
  exact (cong_cen _ _).trans ((cong_cen _ _).symm.add (Cong.refl _ _))
structure Calmly (D : Scene G) (γ : O) (Δ : Moulin.Engine.Field G → O) (dz : Moulin.Engine.Part G → O) : Prop where
  rk : ∀ i e, dz (.rk i e) = 0 ∧ Δ (.z (.rk i e)) = 0
  ck : dz .ck = Δ (.z .ck)
  keys : dz .sk = 0 ∧ dz .uk = 0 ∧ ∀ g, dz (.cn g) = 0
  ub : ∀ g, slip D γ Δ dz (.ub g) = 0
  cb : ∀ g, slip D γ Δ dz (.cb g) = 0
theorem Last.err_le {dz : Moulin.Engine.Part G → O} {l : Relation G} (hs : slip D (challenge c) Δ dz l = 0) :
    let m := τ.sent D j (challenge c); let z := soloZ D m (challenge c)
    size (D.err (challenge c) D.V (z + dz) l) ≤ size (D.err (challenge c) m z l) := by
  intro m z
  have e := h.err_eq hO dz l
  dsimp only at e
  rw [hs, add_zero] at e
  rw [Sum.err_eq] at e ⊢
  exact size_cen_le ((cong_cen _ _).symm.trans e)
theorem Last.short {dz : Moulin.Engine.Part G → O} (hc : Calmly D (challenge c) Δ dz) :
    let y := soloZ D (τ.sent D j (challenge c)) (challenge c) + dz
    (∀ i e, y (.rk i e) = D.V (.z (.rk i e))) ∧ y .ck = D.V (.z .ck) ∧ size (y .sk) ≤ 4600 ∧ size (y .uk) ≤ 4600 ∧
      (∀ g, size (D.err (challenge c) D.V y (.ub g)) ≤ 4600) ∧
      ∀ g, size (y (.cn g)) ≤ 4600 ∧ size (D.err (challenge c) D.V y (.cb g)) ≤ 4600 := by
  obtain ⟨hrk, hck, ⟨-, b1, b2, -, -, b5, b6⟩, -⟩ := h.solo hO
  refine ⟨fun i e => ?_, ?_, ?_, ?_, fun g => (h.err_le hO (hc.ub g)).trans (b5 g), fun g =>
    ⟨?_, (h.err_le hO (hc.cb g)).trans (b6 g).2⟩⟩
  · rw [Pi.add_apply, hrk, (hc.rk i e).1, h.V, (hc.rk i e).2]
  · rw [Pi.add_apply, hck, hc.ck, h.V]
  · rw [Pi.add_apply, hc.keys.1, add_zero]; exact b1
  · rw [Pi.add_apply, hc.keys.2.1, add_zero]; exact b2
  · rw [Pi.add_apply, hc.keys.2.2, add_zero]; exact (b6 g).1
theorem Last.answer {dz : Moulin.Engine.Part G → O} (hc : Calmly D (challenge c) Δ dz) (hk : ∀ r, size (dz (.lk r)) ≤ 27 * 2 ^ 45 ∧
    ∃ e, size e ≤ 27 * 2 ^ 45 ∧ Cong QK (slip D (challenge c) Δ dz (.ko r)) e) :
    D.answer (challenge c) = soloZ D (τ.sent D j (challenge c)) (challenge c) + dz ∧ ∀ r,
      size (D.answer (challenge c) (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧
      size (D.err (challenge c) D.V (D.answer (challenge c)) (.ko r)) ≤ 27 * 2 ^ 45 * D.T := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.short hO hc
  obtain ⟨-, -, -, -, hko⟩ := h.solo hO
  set z := soloZ D (τ.sent D j (challenge c)) (challenge c)
  have ko (r : Fin 1) : size ((z + dz) (.lk r)) ≤ 27 * 2 ^ 45 * 2 ∧
      size (D.err (challenge c) D.V (z + dz) (.ko r)) ≤ 27 * 2 ^ 45 * 2 := by
    obtain ⟨k1, e, k2, k3⟩ := hk r
    have a := size_add_le (z (.lk r)) (dz (.lk r))
    have b := size_add_le (D.err (challenge c) (τ.sent D j (challenge c)) z (.ko r)) e
    have f := (h.err_eq hO dz (.ko r)).trans ((Cong.refl _ _).add k3)
    rw [Sum.err_eq] at f
    have g := size_cen_le ((cong_cen _ _).symm.trans f)
    have := hko r
    rw [Pi.add_apply, Sum.err_eq]
    exact ⟨by omega, g.trans (b.trans (by omega))⟩
  have ha := Sum.answer_eq D (challenge c) (z + dz) s1 s2 s3 s4 s5 s6 ko (by norm_num) (by norm_num)
  rw [ha, h.two]
  exact ⟨rfl, ko⟩
theorem Last.answer_rest {dz : Moulin.Engine.Part G → O} (hc : Calmly D (challenge c) Δ dz) {p : Moulin.Engine.Part G} (hp : ∀ r, p ≠ .lk r) :
    D.answer (challenge c) p = (soloZ D (τ.sent D j (challenge c)) (challenge c) + dz) p := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.short hO hc
  exact answer_part D _ _ s1 s2 s3 s4 s5 s6 (by norm_num) hp
theorem Last.binds {dz : Moulin.Engine.Part G → O} (hc : Calmly D (challenge c) Δ dz)
    (ha : D.answer (challenge c) = soloZ D (τ.sent D j (challenge c)) (challenge c) + dz) (hck : dz .ck = 0)
    (hua : ∀ i e, slip D (challenge c) Δ dz (.ua i e) = 0) (hca : slip D (challenge c) Δ dz .ca = 0) :
    D.Binds D.t.old D.T (challenge c) D.V (D.answer (challenge c)) := by
  obtain ⟨-, -, s3, s4, s5, s6⟩ := h.short hO hc
  obtain ⟨hrk, -, ⟨b0, -, -, b3, b4, -⟩, -⟩ := h.solo hO
  have sh := h.shaped hO
  rw [ha, h.two]
  refine ⟨fun i _ e => ?_, by omega, by omega, ?_, (h.err_le hO hca).trans (by omega), fun g => (s5 g).trans (by omega),
    fun g => ⟨(s6 g).1.trans (by omega), (s6 g).2.trans (by omega)⟩⟩
  · rw [Pi.add_apply, (hc.rk i e).1, add_zero]
    refine ⟨?_, (h.err_le hO (hua i e)).trans ?_⟩
    all_goals by_cases hi : i = j
    · rw [hi]; exact (b0 j (mem_singleton_self j) e).1
    · rw [hrk, (sh (.z (.rk i e))).2 i hi rfl, Sound.size_zero]; omega
    · rw [hi]; exact (b0 j (mem_singleton_self j) e).2
    · have z (e' : Fin 6) : soloZ D (τ.sent D j (challenge c)) (challenge c) (.rk i e') = 0 := by
        rw [hrk, (sh (.z (.rk i e'))).2 i hi rfl]
      simp only [Scene.err, Scene.b, Scene.map, Scene.plain, (sh (.tau (.ua i e))).2 i hi rfl,
        (sh (.line (.ua i e))).2 i hi rfl, z, mul_zero, sum_const_zero, add_zero, sub_zero]
      rw [Sound.cen_eq_zero (Cong.refl _ _), Sound.size_zero]; omega
  · rw [Pi.add_apply, hck, add_zero]; omega
theorem Last.claims {dz : Moulin.Engine.Part G → O} (ha : D.answer (challenge c) = soloZ D (τ.sent D j (challenge c)) (challenge c) + dz)
    (hcl : ∀ e, Cong (Relation.cl (G := G) e).mod (slip D (challenge c) Δ dz (.cl e)) 0) (e : Fin 36) :
    D.err (challenge c) D.V (D.answer (challenge c)) (.cl e) = 0 := by
  rw [ha]
  have e1 := h.err_eq hO dz (.cl e)
  dsimp only at e1
  rw [(h.solo hO).2.2.2.1 e, zero_add] at e1
  have e2 := e1.trans (hcl e)
  rw [Sum.err_eq] at e2 ⊢
  exact cen_eq_zero_iff.2 ((cong_cen _ _).symm.trans e2)
end MoulinUnaided.Engine.Witness.Ctl
