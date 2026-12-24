import Refine.Glaze.Statement.GameLoaded
import Refine.Glaze.Game
import Refine.Glaze.Witness.Loaded
/-! # Loaded keys beside the game -/
set_option maxRecDepth 8000
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open _root_.Glaze.Game (rows Row)

/-- What a load that gave a key shows of its entry. -/
theorem of_loaded [glaze.Ext] {g} {l : list.List} {e : list.Entry} {K} (hw : Words64) (h : list.load g l e = .ok (.Ok K)) :
    ∃ r d y, IsListed r ∧ r.number = e.row ∧ Listed.Names l r e ∧ params.derive r = .ok d ∧
      Listed.stamp (bytes g.val) e = bytes e.digest.val ∧ Listed.ShareFits r e ∧
      Listed.verdict d ⟨e.rest, e.scale⟩ = .ok (KeyCheck.selfAdjoint (ints e.kappa.val), y) := by
  have L := Listed.claim.2.2.2.2.2
  obtain ⟨r, hr, n, nm⟩ : ∃ r, IsListed r ∧ r.number = e.row ∧ Listed.Names l r e := by
    by_contra c
    rw [(L g l e hw).1 c] at h; simp only [Result.ok.injEq] at h; cases h
  obtain ⟨d, ed, -⟩ := spec_imp_exists (Wide.rowsHold.1 r hr)
  have a := (L g l e hw).2 r d hr n nm ed
  split at a
  swap
  · rw [a] at h; simp only [Result.ok.injEq] at h; cases h
  rename_i c
  obtain ⟨st, sh, ⟨κ, y⟩, v, half⟩ := c
  have eκ : κ = KeyCheck.selfAdjoint (ints e.kappa.val) := by
    have v := v
    simp only [Listed.verdict, Listed.check] at v
    split_ifs at v
    obtain rfl := (Prod.mk.inj (Except.ok.inj v)).1
    rw [Listed.kappa, half_back _ (by simp)] at half
    rw [← half, Listed.kappa]
  subst eκ
  exact ⟨r, d, y, hr, n, nm, ed, st, sh, v⟩

theorem at_most : ∀ r, IsListed r → ∀ ρ d, Same ρ r d →
    r.number.val ∈ [101, 102, 103, 104, 105, 106, 107, 109, 112, 113, 114, 115] := by
  rintro r ⟨a, ea, hr⟩ ρ d ⟨s1, s2, -⟩
  have t := Wide.tabled
  rw [Wide.Tabled, ea, spec_ok] at t
  have m := t ▸ List.mem_map_of_mem (f := Wide.shown) hr
  have all : ∀ y ∈ (Wide.centred.flatMap fun (c, rows) => rows.map fun (i, t, n, s, d₁, d₂, d₀, b, l, h, k, bar) =>
      (c, [i, t, n, s, 11, d₁, d₂, d₀, b, l, h, k, bar])) ++
    Wide.plain.flatMap fun (c, rows) => rows.map fun (i, t, n, s, bits, d₁, d₂, b, l, h, k) =>
      (c, [i, t, n, s, bits, d₁, d₂, 0, b, l, h, k, 0]), y.2[4]! = (10 : ℤ) → y.2[0]! ∈ ([101, 102, 103, 104, 105, 106, 107, 109, 112, 113, 114, 115] : List ℤ) := by
    decide
  have := all _ m (by simp [Wide.shown, s2])
  simp only [Wide.shown, List.getElem!_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
  omega
theorem at_least : ∀ r d, IsListed r → Derives r d → r.cell_bits.val = 10 →
    ∃ ρ ∈ rows, Same ρ r d ∧ ((Finset.Icc 1 (r.n.val - r.t.val + 1)).lcm id : ℕ) = ρ.D := by
  rintro r d ⟨a, ea, hr⟩ D s2
  have t := Wide.tabled
  rw [Wide.Tabled, ea, spec_ok] at t
  have m := t ▸ List.mem_map_of_mem (f := Wide.shown) hr
  obtain ⟨b, eb, tb⟩ := spec_imp_exists tabled.1
  have all : ∀ y ∈ (Wide.centred.flatMap fun (c, rows) => rows.map fun (i, t, n, s, d₁, d₂, d₀, b, l, h, k, bar) =>
      (c, [i, t, n, s, 11, d₁, d₂, d₀, b, l, h, k, bar])) ++
    Wide.plain.flatMap fun (c, rows) => rows.map fun (i, t, n, s, bits, d₁, d₂, b, l, h, k) =>
      (c, [i, t, n, s, bits, d₁, d₂, 0, b, l, h, k, 0]), y.2[4]! = (10 : ℤ) → (match y.1.1 with | .MlDsa65 => true | _ => false) = true ∧ y.2[7]! = (0 : ℤ) ∧ (y.2[1]! : ℤ) = y.2[3]! ∧
      ([y.2[2]!, y.2[3]!, y.2[5]!, y.2[6]!, y.2[8]!] : List ℤ) ∈ table1.map fun (t, n, d₁, d₂, b, _, _, _) => [n, t, d₁, d₂, 10 * b] := by
    decide
  obtain ⟨f, z, e1, hm⟩ := all _ m (by simp [Wide.shown, s2])
  obtain ⟨⟨t', n', d₁, d₂, b', l', c', k'⟩, hy, ey⟩ := List.mem_map.1 hm
  have : (params.Format.MlDsa65, ([7200, 1475] : List ℤ), (10 : ℕ), [t', n', t', d₁, d₂, 10 * b', 10 * l', c', k']) ∈ b.val.map printed := by
    rw [tb]; exact List.mem_map.2 ⟨_, hy, rfl⟩
  obtain ⟨r', hr', er'⟩ := List.mem_map.1 this
  obtain ⟨d', e', ρ, hρ, q1, q2, q3, q4, q5, -⟩ := spec_imp_exists (sameRows b eb r' hr')
  obtain ⟨d'', e'', D', -⟩ := spec_imp_exists (rowsHold.1 r' (.inl ⟨b, eb, hr'⟩))
  obtain rfl : d' = d'' := by rw [e'] at e''; simpa using e''
  simp only [Wide.shown, printed, List.getElem!_cons_zero, List.getElem!_cons_succ, List.cons.injEq, Prod.mk.injEq, and_true] at ey er' f z e1 q1
  obtain ⟨-, -, -, w1, w2, w3, w4, w5, w6, -⟩ := er'
  obtain ⟨y1, y2, y3, y4, y5⟩ := ey
  obtain ⟨u1, u2, -⟩ := q1
  have bb : r.b.val = r'.b.val := by omega
  refine ⟨ρ, hρ, ⟨by revert f; cases r.format <;> simp, s2, z, by omega, by omega, by omega, ?_, ?_⟩, ?_⟩
  · rw [D.scale.1, bb, ← D'.scale.1, q4]
  · rw [D.scale.2.2.1, bb, ← D'.scale.2.2.1, q5]
  · rw [Row.D, Row.m, show r.n.val - r.t.val = ρ.N - ρ.T by omega]
theorem twelve : Twelve := ⟨at_most, at_least⟩

theorem loadedKeys : LoadedKeys := by
  intro _ g l e K r d hw h hr n ed
  obtain ⟨r', d', y, hr', n', nm, ed', a, b, v⟩ := of_loaded hw h
  obtain ⟨o, -, ho⟩ := spec_imp_exists (Wide.finds.1 e.row)
  obtain rfl : r = r' := Option.some.inj (((ho r).2 ⟨hr, n⟩).symm.trans ((ho r').2 ⟨hr', n'⟩))
  obtain rfl : d = d' := by rw [ed] at ed'; simpa using ed'
  have D := Wide.rowsHold.1 r hr
  rw [ed, spec_ok] at D
  obtain ⟨K', h1, -, h3, h4, -, -, -, fits⟩ := shaped.2.2.1 g l e r d y hw hr n nm ed a b v
  obtain rfl : K = K' := by rw [h] at h1; simp only [Result.ok.injEq] at h1; cases h1; rfl
  refine ⟨?_, fun G O gr gd e0 tag => ⟨fits G O gr gd e0 tag, fun ap => ⟨?_, ap⟩⟩, fun ρ hρ S sc => ?_⟩
  · have vs := h4.variances
    obtain ⟨p, p', ap⟩ := List.length_eq_two.1 (show K.tested.variances.val.length = 2 by simp)
    simp only [ap, pairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at vs
    simp only [Nonce.restOf, Nonce.fraction, ap, List.getElem!_cons_zero, List.getElem!_cons_succ, List.map_cons, List.map_nil, vs]
  · rw [(fits G O gr gd e0 tag).2.2.2.2.2.2.2.1]
    simp only [keyOf, setting, h4.copied.1, gr]
    exact nm.2.2.2.2.2.1
  let hh : Fin 128 → ℤ := fun t => (ints e.kappa.val)[t.val]!
  have ek : KeyCheck.selfAdjoint (ints e.kappa.val) = Vector.ofFn (Glaze.Game.selfAdjoint hh) := by
    unfold KeyCheck.selfAdjoint
    congr 1
  obtain ⟨p, q⟩ := Refine.Glaze.inGame.2 ρ hρ r d ⟨e.rest, e.scale⟩ (pairOf (e.rest.val.map ip)) hh D.1 S ⟨fun _ => rfl, fun _ => rfl⟩ sc
  have pass := p y (.inr hr) (ek ▸ v)
  have sh := q _ _ K.tested.kappa K.tested (by rw [← ek, ← h3]; rfl) h4
  refine ⟨_, hh, ?_, h3.trans ek, pass, fun j => ?_⟩
  · have : (Nonce.restOf K.tested).x = e.rest.val.map ip := by simp only [Nonce.restOf, h4.copied.1]
    rw [this]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  have := ((shaped.2.2.2 _ _ ρ).2 hρ startsServe).1 _ hh pass j
  simpa only [series, sh] using this

end Refine.Glaze.Play
