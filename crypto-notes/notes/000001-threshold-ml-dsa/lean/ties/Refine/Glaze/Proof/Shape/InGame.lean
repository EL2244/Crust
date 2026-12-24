import Refine.Glaze.Proof.Shape.Loaded
import Refine.Glaze.Proof.Game.Parts
import Refine.Glaze.Proof.Listed.Load
import Refine.Glaze.Proof.Pins
/-! # The code's check and the game's -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Pair)
open Fips204 (R)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number selfAdjoint
local notation "adj" => Glaze.Game.selfAdjoint
open Nonce (restOf)

/-- The numbers of the code's check at a row of the game. -/
def checkRow (ρ : Row) (half : ℤ) : KeyCheck.Row :=
  ⟨5, 6, 49, 4476, ρ.b, half, (ρ.dev₁ ^ 2 - 16 ^ 2 * ρ.T, ρ.T), (12 * ρ.dev₂ ^ 2 - ρ.T * 8184 ^ 2 - 16 ^ 2 * (12 * ρ.T), 12 * ρ.T)⟩

theorem squares (ρ : Row) (h : ρ ∈ rows) (half) :
    ((checkRow ρ half).v₁.1 : ℝ) / (checkRow ρ half).v₁.2 = ρ.dev.1 ^ 2 - 16 ^ 2 ∧ ((checkRow ρ half).v₂.1 : ℝ) / (checkRow ρ half).v₂.2 = ρ.dev.2 ^ 2 - 16 ^ 2 ∧
    0 ≤ ρ.dev.1 ^ 2 - 16 ^ 2 ∧ 0 ≤ ρ.dev.2 ^ 2 - 16 ^ 2 ∧ 256 * ρ.T ≤ ρ.dev₁ ^ 2 ∧ ρ.T * 8184 ^ 2 + 256 * (12 * ρ.T) ≤ 12 * ρ.dev₂ ^ 2 := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩ <;> simp only [checkRow, Row.dev] <;> rw [Real.sq_sqrt (by norm_num)] <;> norm_num

theorem checked_ext {A B : Glaze.Checked 11} (h1 : A.poly = B.poly) (h2 : A.kappa = B.kappa) (h3 : A.dev = B.dev)
    (h4 : A.round = B.round) (h5 : A.reserve = B.reserve) (h6 : A.len = B.len) : A = B := by
  cases A; cases B; simp_all

theorem same_model (ρ : Row) (h : ρ ∈ rows) (half) (y : List R) (x : Pair) (hx : Flat y x) (κ : Fin 128 → ℤ) (ω : ℝ)
    (hω : ω = max (1200 ^ 2 / (((checkRow ρ half).v₂.1 : ℝ) / (checkRow ρ half).v₂.2)) (32 * 1183 ^ 2 / (((checkRow ρ half).v₁.1 : ℝ) / (checkRow ρ half).v₁.2))) :
    KeyCheck.model (checkRow ρ half) y ρ.D (.ofFn (adj κ)) ρ.scale ω = ρ.checked x κ := by
  obtain ⟨d1, d2, p1, p2, -⟩ := squares ρ h half
  refine checked_ext (A := KeyCheck.model (checkRow ρ half) y ρ.D (.ofFn (adj κ)) ρ.scale ω) ?_ ?_ ?_ rfl ?_ rfl
  · funext p k
    have hp : p.val < 11 := p.isLt
    have hk := k.isLt
    simp only [KeyCheck.model, Row.checked, Nonce.real]
    by_cases c : p.val < 5
    · erw [dif_pos c, hx.1]
      simp only [finProdFinEquiv, Equiv.coe_fn_mk]
      rw [show (k.val + 256 * p.val) / 256 = p.val by omega, show (k.val + 256 * p.val) % 256 = k.val by omega, getElem!_pos _ k.val hk]
      simp
    · erw [dif_neg c, hx.2]
      simp only [finProdFinEquiv, Equiv.coe_fn_mk]
      rw [show 5 + (k.val + 256 * (p.val - 5)) / 256 = p.val by omega, show (k.val + 256 * (p.val - 5)) % 256 = k.val by omega,
        getElem!_pos _ k.val hk]
      simp
  · funext t
    simp [KeyCheck.model, Row.checked, Nonce.real]
  · funext p
    show (if p.val < 5 then _ else _) = (if p.val < 5 then _ else _)
    rw [d1, d2]
  · show ω = max _ _
    rw [hω, d1, d2, Real.sq_sqrt p1, Real.sq_sqrt p2]

theorem short_of {h : Fin 128 → ℤ} (k : KeyCheck.K1 (.ofFn (adj h))) : Short h := by
  intro t
  have e : (Vector.ofFn (adj h) : R)[(⟨t, by omega⟩ : Fin 256)] = h t := by simp [Glaze.Game.selfAdjoint]
  split_ifs with c
  · subst c; exact e ▸ k.1
  · exact e ▸ k.2 _ fun z => c (Fin.ext (by simpa using congrArg Fin.val z))

theorem inGame (hP : Printed) : InGame := by
  refine ⟨fun a ea r hr d D => ?_, fun ρ hρ row d rest x h D S hx hs => ?_⟩
  · obtain ⟨d', e', ρ, hρ, e1, e2, e3, e4, e5, -⟩ := spec_imp_exists (sameRows a ea r hr)
    obtain ⟨d'', e'', D', -⟩ := spec_imp_exists (rowsHold.1 r (.inl ⟨a, ea, hr⟩))
    obtain rfl : d' = d'' := by rw [e'] at e''; simpa using e''
    have f : ∀ r ∈ a.val, r.format = .MlDsa65 ∧ r.cell_bits.val = 10 := by
      intro r hr
      have t := tabled.1
      rw [ea, spec_ok] at t
      obtain ⟨y, -, ey⟩ := List.mem_map.1 (t ▸ List.mem_map_of_mem (f := printed) hr)
      exact ⟨(congrArg (·.1) ey).symm, (congrArg (·.2.2.1) ey).symm⟩
    exact ⟨ρ, hρ, (f r hr).1, (f r hr).2, (rows_plain (.inl ⟨a, ea, hr⟩)).2.2.2, (congrArg (·.1) e1).symm, e2, e3,
      D.scale.1.trans (D'.scale.1.symm.trans e4), D.scale.2.2.1.trans (D'.scale.2.2.1.symm.trans e5)⟩
  intro κ
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := S
  have fm : d.format = .MlDsa65 := D.format.1.trans s1
  have cell : d.cell.val = 8184 := by rw [D.format.2.2, s2]; rfl
  have v := D.variances
  have w := D.wide
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true, s3, if_true, s4, s5, s6, cell] at v w
  have er : KeyCheck.rowOf d = checkRow ρ d.half_b2.val := by
    simp only [KeyCheck.rowOf, checkRow, fm, v, s8]; rfl
  have es : realScale d = ρ.scale := by rw [realScale, Row.scale, s7]; push_cast; ring
  refine ⟨fun g hr ok => ?_, fun rec root κ' T eκ keeps => ?_⟩
  · obtain ⟨rin, n1, n2, -⟩ := Listed.atRows row d hr D
    rw [Listed.verdict] at ok
    split_ifs at ok with sz
    obtain ⟨k1, -, -, pass⟩ := Listed.passes _ _ _ _ g (realScale d) rin (by simpa using sz.1) (by have := sz.2.1; omega) ok n1 n2
    have el : Listed.rowOf d = ⟨checkRow ρ d.half_b2.val, (checkRow ρ d.half_b2.val).v₂, d.scale.val, 1183⟩ := by
      simp only [Listed.rowOf, er, fm, w]; rfl
    refine ⟨short_of k1, ?_⟩
    rw [← same_model ρ hρ d.half_b2.val _ x hx h _ rfl, ← hs, ← es]
    revert pass; generalize Listed.rowOf d = z at el; subst el
    intro ⟨p1, p2, p3, p4, p5⟩
    have em : Listed.model ⟨checkRow ρ d.half_b2.val, (checkRow ρ d.half_b2.val).v₂, d.scale.val, 1183⟩ (rest.x.val.map ip) rest.scale.val κ (realScale d) =
        KeyCheck.model (checkRow ρ d.half_b2.val) (rest.x.val.map ip) rest.scale.val κ (realScale d)
          (max (1200 ^ 2 / (((checkRow ρ d.half_b2.val).v₂.1 : ℝ) / (checkRow ρ d.half_b2.val).v₂.2))
            (32 * 1183 ^ 2 / (((checkRow ρ d.half_b2.val).v₁.1 : ℝ) / (checkRow ρ d.half_b2.val).v₁.2))) := by
      refine checked_ext (A := Listed.model ⟨checkRow ρ d.half_b2.val, (checkRow ρ d.half_b2.val).v₂, d.scale.val, 1183⟩ _ _ _ _) rfl rfl (funext fun j => ?_) rfl ?_ rfl
      · simp only [Listed.model, KeyCheck.model, ite_self]
      · simp only [Listed.model, KeyCheck.model]; rw [max_comm]; norm_num
    rw [em] at p1 p2 p3 p4 p5
    have c : (((checkRow ρ d.half_b2.val).tau : ℤ) : ℝ) = 49 ∧ (((checkRow ρ d.half_b2.val).spread : ℤ) : ℝ) / 100 = 44.76 := by norm_num [checkRow]
    rw [c.1, c.2] at p4 p5
    exact ⟨p1, p2, p3, p4, p5.trans (sub_le_sub_left (by norm_num) _)⟩
  · obtain ⟨-, -, -, -, q1, q2⟩ := squares ρ hρ 0
    have r1 : ((ρ.dev₁ : ℤ) ^ 2 - 16 ^ 2 * ρ.T).toNat = ρ.dev₁ ^ 2 - 256 * ρ.T := by
      rw [← Int.natCast_inj, Int.toNat_of_nonneg (by rw [sub_nonneg]; exact_mod_cast q1), Nat.cast_sub q1]; push_cast; ring
    have r2 : (12 * (ρ.dev₂ : ℤ) ^ 2 - ρ.T * 8184 ^ 2 - 16 ^ 2 * (12 * ρ.T)).toNat = 12 * ρ.dev₂ ^ 2 - ρ.T * 8184 ^ 2 - 256 * (12 * ρ.T) := by
      rw [Nat.sub_sub, sub_sub, ← Int.natCast_inj, Int.toNat_of_nonneg (by rw [sub_nonneg]; exact_mod_cast q2), Nat.cast_sub q2]; push_cast; ring
    have r3 : (12 * (ρ.T : ℤ)).toNat = 12 * ρ.T := by rw [← Int.natCast_inj, Int.toNat_of_nonneg (by positivity)]; push_cast; rfl
    have vs := keeps.variances
    obtain ⟨p, p', ap⟩ := List.length_eq_two.1 (show T.variances.val.length = 2 by simp)
    simp only [ap, pairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true, v, w] at vs
    refine (hP rec root ρ).1 row d rest κ' T x h fm keeps ⟨?_, ?_, ?_, ?_, ?_⟩ eκ ?_
    · simp only [restOf, keeps.copied.1]; exact hx
    · simp only [restOf, keeps.copied.1]; exact hs
    · simp only [restOf, Nonce.fraction, ap, Spec.variance, List.getElem!_cons_zero, vs, r1, Int.toNat_natCast]
    · simp only [restOf, Nonce.fraction, ap, Spec.variance, List.getElem!_cons_succ, List.getElem!_cons_zero, vs, r2, r3]
    · simp only [restOf, Nonce.fraction, ap, List.getElem!_cons_succ, List.getElem!_cons_zero, vs]
    · rw [D.scale.2.2.2, ← D.scale.1, s7]; rfl

end Refine.Glaze.Play
