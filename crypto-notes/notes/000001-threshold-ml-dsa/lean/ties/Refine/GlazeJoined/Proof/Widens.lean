import Refine.GlazeJoined.Statement.Widens
import Refine.GlazeJoined.Proof.Model
import Refine.Glaze.Proof.Start.Sharp
/-! # Score and values of a key: the proofs -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Aeneas Aeneas.Std Rust glaze_joined Classical Finset
open _root_.Glaze.Game (selfAdjoint)
open _root_.Glaze.Game.Joined (Line lines ms)
open _root_.Glaze.Game.Spec (variance nearest)
open _root_.JointTest (polyMul conjugate)
open Fips204 (R)
open Refine.Mldsa (intProduct)
open Refine.Glaze (ip rounded roundedUp)
open Refine.Glaze.Nonce (wideOf restOf)

theorem started : Started := fun a n j =>
  ⟨(Glaze.Start.sharp a).1 (fun j => ⟨(n j).1, (n j).2.1⟩) j, (Glaze.Start.sharp a).2 (fun j => ⟨le_trans (by norm_num) (n j).1, (n j).2.1⟩) j⟩

theorem scores : Scores := by
  intro L hL g A Φ K κ ch x e f i hn hk hb
  obtain ⟨fo, -, hf⟩ := WP.spec_imp_exists (rowsHold.2.1 g.row hn.1).1
  obtain ⟨-, nb, -, -, hl, -⟩ := (rows' L hL).2 g.row fo hn hf
  obtain ⟨d1, d2, -, -⟩ := hf.widened
  simp only [Prod.mk.injEq] at hl
  have eb : (setting g A Φ).row.b = L.follow.b := congrArg (·.b) nb
  have em : (followOf g.row).m0 = L.follow.m₀ := congrArg (·.m0) nb
  have ei : (setting g A Φ).inverse = Glaze.Game.Joined.ln126 * L.follow.m₀ / (6 * 2 ^ 21) := by rw [← em]; rfl
  have el : (setting g A Φ).lift = L.follow.lift := d2.symm.trans hl.2.2
  have eh : (setting g A Φ).halfT = L.follow.halfT := d1.symm.trans hl.1
  have kc (t : Fin 256) : (intProduct K.kappa ch)[t] = polyMul (selfAdjoint κ) (fun t => ch[t]) t := by rw [product_eq]; simp only [hk]
  have rt (z : ℤ) : ((z.toNat * 2 ^ 160).sqrt : ℤ) = (z * 2 ^ 160).sqrt := by
    rw [Int.sqrt]; congr 2
    rcases le_total 0 z with h | h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h; rw [Int.toNat_natCast]; exact_mod_cast (Int.toNat_natCast (n * 2 ^ 160)).symm
    · rw [Int.toNat_eq_zero.2 h, Int.toNat_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg h (by positivity)), zero_mul]
  have th : Glaze.Score.padded (setting g A Φ).inverse (setting g A Φ).row.b (intProduct K.kappa ch) x + (setting g A Φ).lift -
      rounded (rounded (x.rho * 2 ^ 16 * x.rho) 64 * (setting g A Φ).halfT) 96 = L.wider κ (x.rho, fun t => x.g[t.val]!) (fun t => ch[t]) := by
    rw [eb, ei, el, eh]
    simp only [Glaze.Score.padded, Line.wider, Line.padded, sq_eq, kc, rt]; rfl
  unfold Pool.sentScore
  simp only [th]
  simp only [need, eb, if_pos hb]
  cases Glaze.Score.dithered (L.wider κ (x.rho, fun t => x.g[t.val]!) (fun t => ch[t])) f i <;> rfl

theorem spread : ∀ L ∈ lines, let T : ℤ := L.T'
    ((((L.dev₁ : ℤ) ^ 2 - 16 ^ 2 * T).toNat, T.toNat) = variance L.toRow 0 ∧ ((12 * (L.dev₂ : ℤ) ^ 2 - T * 4092 ^ 2 - 16 ^ 2 * (12 * T)).toNat, (12 * T).toNat) = variance L.toRow 2 ∧
      ((12 * (L.dev₀ : ℤ) ^ 2 - T * 4092 ^ 2 - 16 ^ 2 * (12 * T)).toNat, (12 * T).toNat) = variance L.toRow 1) ∧ variance L.toRow 1 ≠ variance L.toRow 2 := by decide +kernel
theorem weigh (L : Line) (t : Glaze.Nonce.Rest) (x : Common.Pair) (h1 : ∀ i, x.1 i = (t.x[i.val / 256]!)[i.val % 256]!) (h2 : ∀ i, x.2 i = (t.x[5 + i.val / 256]!)[i.val % 256]!)
    (v1 : t.v₁ = variance L.toRow 0) (v2 : t.v₂ = variance L.toRow 2) (v0 : t.v₀ = variance L.toRow 1) (ne : variance L.toRow 1 ≠ variance L.toRow 2) (d0 : L.dev₀ ≠ 0) (i : Fin 256) :
    (Glaze.Nonce.weighed 5 6 t t.x)[i] = Glaze.Game.Spec.weighed L.toRow x (Glaze.Game.Spec.flat x) t.scale i := by
  have pe (j : Fin 11) (k : Fin 256) : Glaze.Game.Spec.poly (Glaze.Game.Spec.flat x) j k = (t.x[j.val]!)[k] := by
    have a (n : ℕ) : (k.val + 256 * n) / 256 = n := by omega
    have b (n : ℕ) : (k.val + 256 * n) % 256 = k := by omega
    unfold Glaze.Game.Spec.poly Glaze.Game.Spec.flat
    split_ifs with h
    · rw [h1]; simp [finProdFinEquiv, a, b]
    · have h : 5 ≤ j.val := by simp [finProdFinEquiv] at h; omega
      have e : k.val + 256 * j.val - 1280 = k.val + 256 * (j.val - 5) := by omega
      rw [h2]; simp [finProdFinEquiv, e, a, b, show 5 + (j.val - 5) = j by omega]
  have one (j : Fin 11) : polyMul (conjugate (Glaze.Game.Spec.poly (Glaze.Game.Spec.flat x) j)) (Glaze.Game.Spec.poly (Glaze.Game.Spec.flat x) j) i = (intProduct (Glaze.Nonce.adjoint t.x[j.val]!) t.x[j.val]!)[i] := by
    rw [product_eq]
    refine congrFun (congrArg₂ polyMul (funext fun e => ?_) (funext fun e => pe j e)) i
    simp only [conjugate, Glaze.Nonce.adjoint, pe, Fin.getElem_fin, Vector.getElem_ofFn]; rfl
  have cls (p : Fin 3) (a b : ℕ) (hb : b ≤ 11) (h : ∀ j : Fin 11, Glaze.Game.Spec.part L.toRow j = p ↔ a ≤ j.val ∧ j.val < b) (f : ℕ → ℤ) :
      ∑ j : Fin 11 with Glaze.Game.Spec.part L.toRow j = p, f j = ∑ j ∈ Ico a b, f j :=
    sum_bij (fun j _ => j.val) (fun j hj => mem_Ico.2 ((h j).1 (mem_filter.1 hj).2)) (fun _ _ _ _ e => Fin.ext e)
      (fun j hj => ⟨⟨j, by have := mem_Ico.1 hj; omega⟩, mem_filter.2 ⟨mem_univ _, (h _).2 (mem_Ico.1 hj)⟩, rfl⟩) fun _ _ => rfl
  have pt (j : Fin 11) : Glaze.Game.Spec.part L.toRow j = Glaze.Game.Row.sort j := by simp [Glaze.Game.Spec.part, Glaze.Game.Row.sort, d0]
  rw [Glaze.Game.Spec.weighed, Fin.sum_univ_three]
  simp only [one]
  rw [cls 0 0 5 (by omega) (by simp only [pt]; decide) fun j => (intProduct (Glaze.Nonce.adjoint t.x[j]!) t.x[j]!)[i],
    cls 1 5 6 (by omega) (by simp only [pt]; decide) fun j => (intProduct (Glaze.Nonce.adjoint t.x[j]!) t.x[j]!)[i],
    cls 2 6 11 (by omega) (by simp only [pt]; decide) fun j => (intProduct (Glaze.Nonce.adjoint t.x[j]!) t.x[j]!)[i],
    Glaze.Nonce.weighed, Fin.getElem_fin, Vector.getElem_ofFn, if_neg (by rw [v0, v2]; exact ne), v1, v0, v2, add_assoc]
  rfl
theorem adjoined {r d rest k} (h : passed r d rest = .ok k) : ∃ l : List ℤ, l.length = 128 ∧ k = Glaze.KeyCheck.selfAdjoint l := by
  unfold passed at h
  cases e : Glaze.Listed.verdict d rest with
  | error _ => rw [e] at h; cases h
  | ok y =>
    rw [e] at h
    have : k = y.1 := by
      change (if _ then _ else _ : Except _ _) = _ at h
      split_ifs at h; cases h; rfl
    subst this
    unfold Glaze.Listed.verdict Glaze.Listed.check at e
    dsimp only at e
    split_ifs at e
    exact ⟨_, by rw [List.length_map, List.length_range], (congrArg Prod.fst (Except.ok.inj e)).symm⟩
theorem shaped : Shaped := by
  intro L hL r f rest x T a b hn hf hs len h1 h2 pass ⟨T₀, S, eT, eI⟩
  have ck := checks' L hL r f rest x hn hf hs len h1 h2
  obtain ⟨l, ll, el⟩ := adjoined pass
  rw [pass] at ck
  obtain ⟨κ, hκ, ek⟩ := Option.map_eq_some_iff.1 ck.symm
  have lk : l = List.ofFn κ := by
    rw [ek, el]
    refine List.ext_getElem (by simp only [List.length_take, Vector.length_toList, ll]; omega) fun i hi _ => ?_
    have lt : i < 128 := ll ▸ hi
    simp only [List.getElem_take, Vector.getElem_toList, Glaze.KeyCheck.selfAdjoint, Vector.getElem_ofFn, if_pos lt, getElem!_pos l i hi]
  have hk (t : Fin 256) : (ip T.kappa)[t] = selfAdjoint κ t := by rw [el, lk, adjoint_eq]
  refine ⟨κ, (Option.mem_filter_iff.1 hκ).1, fun t => ⟨hk t, ?_⟩⟩
  clear ck el ek lk hκ pass
  obtain ⟨-, -, -, -, hl, sc⟩ := (rows' L hL).2 r f hn hf
  obtain ⟨hr, hnum, -, -⟩ := hn
  obtain ⟨-, c, -, d0, -⟩ := facts L hL _ hr.1 (by simp [columns, hnum])
  obtain ⟨u, v, w⟩ : ∃ u v, ints r.core.widths.val = [u, v] := List.length_eq_two.1 (by simp)
  simp only [columns, w, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true, Nat.cast_inj] at c
  obtain ⟨-, fm, -, -, -, -, cS, -, c1, c2, c0⟩ := c
  have fm : r.core.format = .MlDsa65 := by revert fm; cases r.core.format <;> simp [Glaze.Centred.formatOf]
  obtain ⟨⟨s1, -, -, -, -, -, -, -, s9, -⟩, -⟩ := hf.check
  obtain ⟨⟨w1, w2, w0⟩, ne⟩ := spread L hL
  obtain ⟨p, q, pq⟩ : ∃ p q, T₀.variances.val = [p, q] := List.length_eq_two.1 (by simp)
  have var := S.variances
  rw [s9, pq] at var
  simp only [Glaze.pairs, variances, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true, cS, c1, c2, c0] at var sc hl
  have get (i : ℕ) : (rest.x.val.map ip)[i]! = ip rest.x.val[i]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map]
    cases rest.x.val[i]? with
    | some _ => rfl
    | none => decide +kernel
  have st := S.steps
  have ex : (restOf T₀).x = rest.x.val.map ip := by rw [restOf, S.copied.1]
  have es : (restOf T₀).scale = L.D := by rw [restOf, S.copied.1]; exact hs
  have wg := weigh L { restOf T₀ with scale := (restOf T₀).scale ^ 2 } x (fun i => by rw [h1, ← get, ← ex]) (fun i => by rw [h2, ← get, ← ex])
    (by rw [← w1, ← var.1.1, ← var.1.2]; simp [restOf, pq, Glaze.Nonce.fraction]) (by rw [← w2, ← var.2.1.1, ← var.2.1.2]; simp [restOf, pq, Glaze.Nonce.fraction])
    (by rw [← w0, ← var.2.2.1, ← var.2.2.2]; rfl) ne d0
  have sh : ((fun e : Fin 256 => (wideOf T₀.inverse)[e]), fun e : Fin 256 => (wideOf T₀.phi)[e]) = L.shape a b x κ := by
    refine st.trans ?_
    rw [s1, fm]
    refine congr (congr (congrArg (newton a b) (funext fun e => ?_)) (funext fun e => ?_)) ?_
    · exact (wg e).trans (by rw [es])
    · rw [hk, sc.2.1]
    · rw [es, Int.toNat_natCast]
  refine ⟨?_, ?_⟩
  · rw [eI, Fin.getElem_fin, Vector.getElem_map, hl.2.1]
    exact congrArg (fun y => rounded (y * L.follow.root96) 96) (congrFun (congrArg Prod.fst sh) t)
  · rw [eT]; exact congrFun (congrArg Prod.snd sh) t
theorem widens : Widens := ⟨scores, shaped, started⟩

end Refine.GlazeJoined.Model
