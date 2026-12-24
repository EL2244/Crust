import Refine.Glaze.Statement.CarriedMore
import Refine.Glaze.Proof.Game.Serves
import Refine.Glaze.Proof.Game.Fair
import Glaze.Proof.Spectrum
/-! # The signer of the game beside the code -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Pair)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number

theorem read_h (X : Fips204.Xof) (b : Bytes) (n : ℕ) : Mldsa.read (X.H b) 0 n = X.h b n := by simp only [Mldsa.read, Fips204.Xof.h, Nat.zero_add]

theorem sameAsOwn : SameAsOwn := by
  intro _ g A K Z a m ea hr per fit
  have same := sameRows a ea _ hr
  rw [m.derived, spec_ok] at same
  obtain ⟨ρ, hρ, sizes, d1, d2, m0, b, half, level, window, -⟩ := same
  obtain ⟨D, z⟩ := m.sized
  obtain ⟨a', e', tab⟩ := spec_imp_exists tabled.1
  obtain rfl : a' = a := by simpa using e'.symm.trans ea
  have : Glaze.printed g.row ∈ a'.val.map Glaze.printed := List.mem_map_of_mem hr
  rw [tab] at this
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, -, pr⟩ := List.mem_map.1 this
  simp only [Glaze.printed, Prod.mk.injEq] at pr sizes
  obtain ⟨f65, -, bits, pr'⟩ := pr
  have cell : g.derived.cell.val = 8184 := by rw [D.format.2.2, ← bits]; decide
  have pos : ∀ ρ ∈ rows, 256 * ρ.T ≤ ρ.dev₁ ^ 2 ∧ ρ.T * 8184 ^ 2 + 256 * (12 * ρ.T) ≤ 12 * ρ.dev₂ ^ 2 := by simp [rows]
  have vars : (setting g).variances =
      [(((Spec.variance ρ false).1 : ℤ), ((Spec.variance ρ false).2 : ℤ)), (((Spec.variance ρ true).1 : ℤ), ((Spec.variance ρ true).2 : ℤ))] := by
    obtain ⟨p1, p2⟩ := pos ρ hρ
    simp only [setting, D.variances, cell, d1, d2, ← sizes.1, List.map_cons, List.map_nil, Spec.variance]
    rw [Nat.sub_sub, Nat.cast_sub p1, Nat.cast_sub p2]
    push_cast
    congr 2 <;> ring_nf
  obtain ⟨u, v, euv⟩ : ∃ x y, K.tested.variances.val = [x, y] := List.length_eq_two.1 (by simp)
  have var := fit.2.1
  rw [vars] at var
  simp only [keyOf, euv, pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at var
  have v1 : (Nonce.restOf K.tested).v₁ = Spec.variance ρ false := by
    show Nonce.fraction K.tested.variances.val[0]! = _
    rw [euv, List.getElem!_cons_zero, Nonce.fraction, var.1.1, var.1.2, Int.toNat_natCast, Int.toNat_natCast]
  have v2 : (Nonce.restOf K.tested).v₂ = Spec.variance ρ true := by
    show Nonce.fraction K.tested.variances.val[1]! = _
    rw [euv, List.getElem!_cons_succ, List.getElem!_cons_zero, Nonce.fraction, var.2.1, var.2.2, Int.toNat_natCast, Int.toNat_natCast]
  have scale : g.derived.inverse_scale.val = inverseScale ρ := by rw [D.scale.2.2.2, ← D.scale.1, m0, inverseScale]
  have salt : g.proof.salt_bytes.val = 24 := m.proof.2.salt
  have tr := m.key.1.tr
  obtain ⟨-, -, n0, d0⟩ := rows_plain m.row
  have wide : (setting g).wide = (((Spec.variance ρ true).1 : ℤ), ((Spec.variance ρ true).2 : ℤ)) := by
    have := congrArg (·[1]!) vars
    simpa only [setting, z.wide.2.2.2.2.2.2 d0, pairs, List.map_cons, List.getElem!_cons_succ, List.getElem!_cons_zero] using this
  have v0 : (Nonce.restOf K.tested).v₀ = (Nonce.restOf K.tested).v₂ := by
    have := fit.2.2.2.2.2.2.2.2.2.2.2.2.2.trans wide
    simp only [keyOf, Prod.mk.injEq] at this
    rw [v2]
    show Nonce.fraction K.tested.wide = _
    rw [Nonce.fraction, this.1, this.2, Int.toNat_natCast, Int.toNat_natCast]
  have tag := m.plain
  have tt : g.row.t.val = ρ.T := by
    simp only [List.cons.injEq] at pr'
    have := pr'.1; have := pr'.2.2.1; have := sizes.1; omega
  have dd : (setting g).scale = ρ.D := by
    show (((Finset.Icc 1 (g.row.n.val - g.row.t.val + 1)).lcm id : ℕ) : ℤ) = ((Finset.Icc 1 (ρ.N - ρ.T + 1)).lcm id : ℕ)
    rw [tt, sizes.2.1]
  clear var tab pr' D z euv
  obtain ⟨row, d, pub, st, sm, pp, pb', centre, nm⟩ := g
  obtain ⟨fmt, t, n, sg, wd, e₁, e₂, bb, lv, ch, cb, pb, nb, e₀, bar⟩ := row
  obtain rfl : .MlDsa65 = fmt := f65
  refine ⟨ρ, hρ, A, .rfl, fun mu x T => by simp only [own]; rw [cell, ← d2], ?_⟩
  intro Δ rules heavy shape L C nn Qr Y X s i S f hH hS pk O P κ x tt
  dsimp only at scale b cell per m0 half level window salt bits sizes n0 d0 tag
  have num : setting ⟨⟨.MlDsa65, t, n, sg, wd, e₁, e₂, bb, lv, ch, cb, pb, nb, e₀, bar⟩, d, pub, st, sm, pp, pb', centre, nm⟩ = Y.numbers X s.1 := by
    unfold Setup.numbers
    dsimp only
    rw [← vars, ← wide, ← pk, hS, read_h, ← tr, show ((Y.ρ.D : ℕ) : ℤ) = _ from dd.symm]
    simp only [setting, Y, n0, d0, tag, sizes.1, sizes.2.1, sizes.2.2.1, sizes.2.2.2, per, ← m0, ← b, ← half, ← level, ← window, salt, ← bits]
    rfl
  refine ⟨num, fun l y c => ?_, hS, rfl, fun seed hs => ?_, ?_, ?_, ?_, rfl, fun e => ?_, fun fl sc sh mat w => ?_⟩
  · funext k
    show (if _ then _ else X.H l y k) = cshake l y k
    rw [hH]
    split
    · rename_i h; rw [c.resolve_left (not_not.2 h.1)]
    · rfl
  · funext p k
    show Rotation.expand X.H seed p k = if _ then _ else _
    rw [if_pos hs, hH]
  · show (fun r => some (Rotation.matrix X.H r)) = _
    rw [hH]; rfl
  · simp only [P, O, programsFor, own]
  · simp only [P, O, programsFor, own, scale, b, Y]
  · simp only [Prod.mk.injEq] at e
    obtain ⟨g1, g2, g3, g4, g5, -, -, g8, -, -, -, g9, -, g10⟩ := fit
    rw [num] at g1 g2 g3 g4 g5 g9 g10
    have : keyOf K = ⟨(keyOf K).id, (keyOf K).share, (keyOf K).scale, (keyOf K).kappa, (keyOf K).pairs, (keyOf K).set, (keyOf K).group,
      (keyOf K).variances, (keyOf K).bound, (keyOf K).l, (keyOf K).polys, (keyOf K).restScale, (keyOf K).row, (keyOf K).wide,
      (keyOf K).list, (keyOf K).apart⟩ := rfl
    rw [this, ← g8, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2, g1, g2, g3, g4, g5, g9, g10]
    simp only [κ, keyFor, own, hH]
    rfl
  · simp only [P, O, programsFor, own]
    rw [show d.cell.val.toNat = 8184 by rw [cell]; decide]
    exact build_eq (k := s.1) (holding ρ x _ _) ⟨fl, sc, v1, v2, v0⟩ (fun r c y => same_ntt s.1.1.2 r c y) mat (by show (shape x (Δ.shape x)).1 = _; rw [sh])
      (by show (shape x (Δ.shape x)).2 = _; rw [sh]) w

end Refine.Glaze.Play
