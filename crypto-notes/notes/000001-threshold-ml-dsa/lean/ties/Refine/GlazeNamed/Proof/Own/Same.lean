import Refine.GlazeNamed.Proof.Own.Rows
import Refine.GlazeNamed.Proof.Game.Fair
/-! # The signer of the game beside the code -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Pair)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

theorem read_h (X : Fips204.Xof) (b : Bytes) (n : ℕ) : Mldsa.read (X.H b) 0 n = X.h b n := by simp only [Mldsa.read, Fips204.Xof.h, Nat.zero_add]

theorem sameAsOwn : SameAsOwn := by
  intro _ g A file K Z Y B hw m O σ per fit hσ pr num ten tag X s i S f hH hS pk P κ x t
  obtain ⟨d, ed, D, -⟩ := spec_imp_exists (Wide.rowsHold.1 _ m.row)
  obtain rfl : d = g.derived := by simpa using ed.symm.trans m.derived
  obtain ⟨f65, fn, ft, fN, fs, fc, -, -, f0, -, -, fh, fk, -⟩ := pr.fields
  obtain ⟨m0, b, half, level, window, cell, scale, vars⟩ := pr.derived hσ D
  have bits := (rows_near σ hσ).2.2.2.2.2.2.2.1.2
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, and_true] at vars
  have two : (setting g).variances = [varOf σ 0, varOf σ 2] := by simp only [setting, pairs, List.map_cons, List.map_nil, vars.1, vars.2.2]
  have wide : (setting g).wide = varOf σ 1 := vars.2.1
  obtain ⟨u, v, euv⟩ : ∃ x y, K.tested.variances.val = [x, y] := List.length_eq_two.1 (by simp)
  have var := fit.2.1
  rw [two] at var
  simp only [keyOf, euv, pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at var
  have v1 : t.v₁ = Spec.variance σ 0 := by
    show Nonce.fraction K.tested.variances.val[0]! = _
    rw [euv, List.getElem!_cons_zero, Nonce.fraction, var.1.1, var.1.2, Int.toNat_natCast, Int.toNat_natCast]
  have v2 : t.v₂ = Spec.variance σ 2 := by
    show Nonce.fraction K.tested.variances.val[1]! = _
    rw [euv, List.getElem!_cons_succ, List.getElem!_cons_zero, Nonce.fraction, var.2.1, var.2.2, Int.toNat_natCast, Int.toNat_natCast]
  have v0 : t.v₀ = Spec.variance σ 1 := by
    have := fit.2.2.2.2.2.2.2.2.2.2.2.2.2.trans wide
    simp only [keyOf, Prod.mk.injEq] at this
    show Nonce.fraction K.tested.wide = _
    rw [Nonce.fraction, this.1, this.2, Int.toNat_natCast, Int.toNat_natCast]
  have salt : g.proof.salt_bytes.val = 24 := m.proof.2.salt
  have tr := m.key.1.tr
  have dd : (setting g).scale = Y.ρ.D := by
    show (((Finset.Icc 1 (g.row.n.val - g.row.t.val + 1)).lcm id : ℕ) : ℤ) = ((Finset.Icc 1 (σ.N - σ.T + 1)).lcm id : ℕ)
    rw [show g.row.t.val = σ.T by exact_mod_cast ft, show g.row.n.val = σ.N by exact_mod_cast fN]
  have nums : setting g = Y.numbers X s.1 B := by
    have ext {a b : Setting} (h1 : a.signers = b.signers) (h2 : a.n = b.n) (h3 : a.k = b.k) (h4 : a.l = b.l) (h5 : a.bits = b.bits) (h6 : a.chain = b.chain)
        (h7 : a.perBlock = b.perBlock) (h8 : a.level = b.level) (h9 : a.window = b.window) (k1 : a.b = b.b) (k2 : a.m0 = b.m0) (k3 : a.halfB2 = b.halfB2)
        (k4 : a.variances = b.variances) (k5 : a.pk = b.pk) (k6 : a.tr = b.tr) (k7 : a.low = b.low) (k8 : a.high = b.high) (k9 : a.salt = b.salt)
        (l1 : a.number = b.number) (l2 : a.centred = b.centred) (l3 : a.wide = b.wide) (l4 : a.tag = b.tag) (l5 : a.hash = b.hash)
        (l6 : a.scale = b.scale) : a = b := by cases a; cases b; simp_all only
    refine ext fs fN (by simp only [setting, f65]; rfl) (by simp only [setting, f65]; rfl) (fc.trans (ten ▸ bits).symm) fh
      ((congrArg (·.val) per).trans fk) level window b m0 half two pk ?_ rfl rfl salt (fn.trans num.symm) ?_ wide tag
      (by simp only [setting, f65]; rfl) dd
    · show _ = Mldsa.read (X.shake s.1.pk.encode) 0 64
      rw [← pk, hS, read_h]; exact tr
    · show decide (g.row.dev0.val ≠ 0) = decide (σ.dev₀ ≠ 0)
      rw [f0]; simp
  refine ⟨nums, fun l y c => ?_, by simp only [P, O, programsFor, ownWith, own, hS], by simp only [P, O, programsFor, ownWith, own], fun seed hs => ?_, ?_, ?_, ?_, by simp only [P, O, programsFor, ownWith, own], fun e => ?_, fun fl sc sh A' eA mat w => ?_⟩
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
  · simp only [P, O, programsFor, ownWith, own]
  · simp only [P, O, programsFor, ownWith, own, scale, b, σ]
  · simp only [Prod.mk.injEq] at e
    obtain ⟨g1, g2, g3, g4, g5, -, -, g8, -, -, -, g9, -, g10⟩ := fit
    rw [nums] at g1 g2 g3 g4 g5 g9 g10
    have : keyOf K = ⟨(keyOf K).id, (keyOf K).share, (keyOf K).scale, (keyOf K).kappa, (keyOf K).pairs, (keyOf K).set, (keyOf K).group,
      (keyOf K).variances, (keyOf K).bound, (keyOf K).l, (keyOf K).polys, (keyOf K).restScale, (keyOf K).row, (keyOf K).wide,
      (keyOf K).list, (keyOf K).apart⟩ := rfl
    rw [this, ← g8, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2, g1, g2, g3, g4, g5, g9, g10]
    simp only [κ, keyFor, O, ownWith, own, hH]
    rfl
  · have c : g.derived.cell.val.toNat = cellOf B.rules.ten := by rw [cell, ten]; rfl
    obtain ⟨⟨fmt, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, d, pub, st, sm, pp, pb', centre, nm⟩ := g
    obtain rfl : fmt = .MlDsa65 := f65
    obtain rfl := eq_of_heq eA
    obtain rfl : A = matrixOf s.1.1.2 := Vector.ext fun r hr => Vector.ext fun c hc => by
      have : Fips204.intt A[r][c] = Fips204.intt (matrixOf s.1.1.2)[r][c] :=
        Vector.ext fun y hy => (mat ⟨r, hr⟩ ⟨c, hc⟩ ⟨y, hy⟩).trans (same_ntt s.1.1.2 ⟨r, hr⟩ ⟨c, hc⟩ ⟨y, hy⟩).symm
      exact Function.LeftInverse.injective Fips204.ntt_intt this
    simp only [P, O, programsFor, ownWith, own]
    rw [c]
    funext f i
    have one := build_eq (k := s.1) (split_rows σ hσ) (holding σ x (Y.shape B.row x (Y.Δ.shape B.row x))) ⟨fl, sc, v1, v2, v0⟩ mat mat
      (by show (Y.shape B.row x (Y.Δ.shape B.row x)).1 = _; rw [sh]) (by show (Y.shape B.row x (Y.Δ.shape B.row x)).2 = _; rw [sh])
      (cellOf B.rules.ten) (cellOf B.rules.ten) w f i
    exact one.trans (build_eq (k := s.1) (split_rows σ hσ) ⟨fl, sc, v1, v2, v0⟩ ⟨fl, sc, v1, v2, v0⟩ mat mat rfl rfl _ _ w f i).symm
theorem ownSteers : OwnSteers := by
  intro _ g A file K Z σ hσ m pr A' eA F mu x T
  obtain ⟨d, ed, D, -⟩ := spec_imp_exists (Wide.rowsHold.1 _ m.row)
  obtain rfl : d = g.derived := by simpa using ed.symm.trans m.derived
  obtain ⟨f65, -, -, -, -, -, -, f2, -⟩ := pr.fields
  obtain ⟨-, -, -, -, -, cell, -⟩ := pr.derived hσ D
  obtain ⟨⟨fmt, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, d, pub, st, sm, pp, pb', centre, nm⟩ := g
  obtain rfl : fmt = .MlDsa65 := f65
  obtain rfl := eq_of_heq eA
  simp only [ownWith] at *
  rw [f2, cell]

end Refine.Glaze.Play
