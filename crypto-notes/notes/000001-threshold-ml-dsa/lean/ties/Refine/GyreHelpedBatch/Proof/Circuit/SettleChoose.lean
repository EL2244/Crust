import Refine.GyreHelpedBatch.Proof.Circuit.SettleRoots
/-! # The picks of each lane -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {κ : ℕ}
omit [Wide] in
theorem choose0_spec (hR : Roots) (k n : Usize) (hk : k.val = κ) (h0 : 0 < κ) (v : alloc.vec.Vec U32) (o : ℕ → Fq)
    (hv : Cells v.val n.val o) (vd ps : alloc.vec.Vec Bool) (hd : vd.val.length = κ) (hp : ps.val.length = n.val) :
    circuit.Attempts.choose_loop0 ⟨0#usize, n⟩ k v vd ps ⦃ vd' ps' => Flags κ vd.val vd'.val n.val (fun i => o i = 0) ∧
      ps'.val.length = n.val ∧ ∀ i < n.val, (ps'.val[i]! = true ↔ ¬ IsSquare (o i)) ⦄ := by
  refine index_loop _ (fun i (x : alloc.vec.Vec Bool × alloc.vec.Vec Bool) => Flags κ vd.val x.1.val i (fun i => o i = 0) ∧
    x.2.val.length = n.val ∧ ∀ j < i, (x.2.val[j]! = true ↔ ¬ IsSquare (o j))) _ _ _ _ (by simp) ⟨⟨hd, by simp⟩, hp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨h1, h2, h3⟩
    simp only [circuit.Attempts.choose_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_get v i (by rw [hv.1]; exact hi) as ⟨a, ha⟩
    have ia : Is a (o i.val) := ha ▸ hv.2 _ hi
    refine spec_bind (Pₘ := fun z : alloc.vec.Vec Bool => Flags κ vd.val z.val (i.val + 1) fun i => o i = 0) ?_ fun z hz => ?_
    · split_ifs with c
      · step with umod i k (by omega) as ⟨m, hm⟩
        step with vmut x m (by rw [h1.1, hm, hk]; exact Nat.mod_lt _ h0) as ⟨_, back, hb⟩
        simp only [hb, hm, hk]; exact h1.set h0 ((Is.eq_zero ia).1 c)
      · exact (spec_ok _).2 (h1.keep fun q => c ((Is.eq_zero ia).2 q))
    step with vec_get v i (by rw [hv.1]; exact hi) as ⟨a', ha'⟩
    step with (hR.2 a' _ (ha' ▸ hv.2 _ hi)).2.1 as ⟨b, hb⟩
    step with vmut y i (by rw [h2]; exact hi) as ⟨_, back, e1⟩
    refine ⟨_, rfl, hz, by simp [e1, h2], fun j hj => ?_⟩
    rw [e1, get_set (by rw [h2]; exact hi)]
    split_ifs with c
    · exact c ▸ hb
    · exact h3 j (by omega)
  · rintro it it' ⟨x, y⟩ e h
    simp only [circuit.Attempts.choose_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The table `p` equals `p₀` outside lane `s`. -/
def Beside (κ s : ℕ) (p₀ p : List Usize) : Prop := p.length = p₀.length ∧ ∀ i u, u < κ → u ≠ s → p[i * κ + u]! = p₀[i * κ + u]!
omit [Wide] in
theorem Beside.set {s p₀ p i y} (h : Beside κ s p₀ p) (hs : s < κ) (hi : i * κ + s < p.length) : Beside κ s p₀ (p.set (i * κ + s) y) :=
  ⟨by simp [h.1], fun j u hu hn => by rw [get_set hi, if_neg fun e => hn (idx_inj hu hs e).2, h.2 j u hu hn]⟩
theorem pick_spec (ps : Slice Bool) (k s a c n : Usize) (p : Slice Usize) (hk : k.val = κ) (h2 : κ ≤ 128) (hs : s.val < κ)
    (hb : a.val + c.val ≤ 2 ^ 17) (hn : n.val ≤ 2 ^ 17) (hl : (a.val + c.val) * κ ≤ ps.val.length) (hp : p.val.length = n.val * κ) :
    circuit.pick_lane ps k s a c n p ⦃ whole p' =>
      let L := (List.range' a.val c.val).filter fun j => ps.val[j * κ + s.val]!
      (whole = true ↔ n.val ≤ L.length) ∧ Beside κ s.val p.val p'.val ∧
        ∀ i < n.val, i < L.length → p'.val[i * κ + s.val]!.val = L[i]! ⦄ := by
  have small := idx_small hn h2
  have small' := idx_small hb h2
  unfold circuit.pick_lane
  step with uadd a c (by omega) as ⟨z, hz⟩
  let L (j : ℕ) := (List.range' a.val (j - a.val)).filter fun j => ps.val[j * κ + s.val]!
  refine spec_bind (index_loop _ (fun j (x : Slice Usize × Usize) => a.val ≤ j ∧ x.2.val = min n.val (L j).length ∧
    Beside κ s.val p.val x.1.val ∧ ∀ i < x.2.val, x.1.val[i * κ + s.val]!.val = (L j)[i]!)
    (fun x : Slice Usize × Usize => x.2.val = min n.val (L z.val).length ∧ Beside κ s.val p.val x.1.val ∧
      ∀ i < x.2.val, x.1.val[i * κ + s.val]!.val = (L z.val)[i]!) _ _ _ (by omega)
    ⟨le_rfl, by simp [L], ⟨rfl, fun _ _ _ _ => rfl⟩, by simp⟩ ?_ ?_) ?_
  · rintro j it it' ⟨x, f⟩ hj e ⟨h0, h1, h3, h4⟩
    dsimp only at h1 h3 h4
    have eL : L (j.val + 1) = L j.val ++ if ps.val[j.val * κ + s.val]! then [j.val] else [] := by
      simp only [L]
      rw [show j.val + 1 - a.val = j.val - a.val + 1 by omega, List.range'_concat, List.filter_append,
        show a.val + 1 * (j.val - a.val) = j.val by omega, List.filter_singleton]
      cases ps.val[j.val * κ + s.val]! <;> rfl
    have old (i) (hi : i < f.val) : (L (j.val + 1))[i]! = (L j.val)[i]! := by
      have : i < (L j.val).length := by omega
      rw [eL, getElem!_pos _ i (by simp; omega), List.getElem_append_left this, getElem!_pos _ i this]
    have b := idx_lt (hz ▸ hj : j.val < a.val + c.val) hs
    simp only [circuit.pick_lane_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs with c1
    · have c1 : f.val < n.val := c1
      step with umul j k (by rw [hk]; omega) as ⟨u, hu⟩
      rw [hk] at hu
      step with uadd u s (by omega) as ⟨w, hw⟩
      step with slice_get ps w (by omega) as ⟨bb, hbb⟩
      rw [hw, hu] at hbb
      split_ifs with c2
      · have b' := idx_lt c1 hs
        step with umul f k (by rw [hk]; omega) as ⟨u', hu'⟩
        rw [hk] at hu'
        step with uadd u' s (by omega) as ⟨w', hw'⟩
        step with sset x w' j (by rw [h3.1, hp]; omega) as ⟨x', hx'⟩
        step with uadd f 1#usize (by simp; omega) as ⟨f', hf'⟩
        have hf' : f'.val = f.val + 1 := by simpa using hf'
        have hx : f.val * κ + s.val < x.val.length := by rw [h3.1, hp]; exact b'
        rw [hw', hu'] at hx'
        rw [← hbb, if_pos c2] at eL
        refine ⟨_, rfl, by omega, by simp only [eL, List.length_append, List.length_singleton]; omega, hx' ▸ h3.set hs hx,
          fun i hi => ?_⟩
        dsimp only at hi ⊢
        rw [hx', get_set hx]
        split_ifs with q
        · rw [(idx_inj hs hs q).1, eL, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]; simp
        · have : i < f.val := by have : i ≠ f.val := fun r => q (r ▸ rfl); omega
          rw [old i this, h4 i this]
      · rw [← hbb, if_neg c2, List.append_nil] at eL
        exact (spec_ok _).2 ⟨_, rfl, by omega, eL ▸ h1, h3, eL ▸ h4⟩
    · have c1 : ¬ f.val < n.val := c1
      have : (L j.val).length ≤ (L (j.val + 1)).length := by rw [eL]; simp
      exact (spec_ok _).2 ⟨_, rfl, by omega, by dsimp only; omega, h3, fun i hi => by rw [old i hi]; exact h4 i hi⟩
  · rintro it it' ⟨x, f⟩ e h
    simp only [circuit.pick_lane_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩
  rintro ⟨x, f⟩ ⟨h1, h3, h4⟩
  dsimp only at h1 h3 h4
  have eL : L z.val = (List.range' a.val c.val).filter fun j => ps.val[j * κ + s.val]! := by simp only [L, hz, Nat.add_sub_cancel_left]
  rw [eL] at h1 h4
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun y : Slice Usize => Beside κ s.val p.val y.val ∧ ∀ i < f.val, y.val[i * κ + s.val]! = x.val[i * κ + s.val]!)
    ?_ fun y hy => (spec_ok _).2 ⟨by rw [decide_eq_true_iff]; scalar_tac, hy.1, fun i hi hi' => by rw [hy.2 i (by omega), h4 i (by omega)]⟩
  refine loop.spec_decr_nat (fun w : Slice Usize × Usize × Usize => n.val - w.2.1.val) (fun w => f.val ≤ w.2.1.val ∧
    w.2.2.val ≤ a.val + w.2.1.val ∧ Beside κ s.val p.val w.1.val ∧ ∀ i < f.val, w.1.val[i * κ + s.val]! = x.val[i * κ + s.val]!)
    _ _ _ ?_ ⟨le_rfl, by simp, h3, fun _ _ => rfl⟩
  rintro ⟨y, g, m⟩ ⟨g1, g2, g3, g4⟩
  dsimp only at g1 g2 g3 g4
  simp only [circuit.pick_lane_loop1.body]
  split_ifs with c1
  · have c1 : g.val < n.val := c1
    have b' := idx_lt c1 hs
    step with umul g k (by rw [hk]; omega) as ⟨u', hu'⟩
    rw [hk] at hu'
    step with uadd u' s (by omega) as ⟨w', hw'⟩
    step with sset y w' m (by rw [g3.1, hp]; omega) as ⟨y', hy'⟩
    step with uadd m 1#usize (by simp; omega) as ⟨m', hm'⟩
    step with uadd g 1#usize (by simp; omega) as ⟨g', hg'⟩
    have hm' : m'.val = m.val + 1 := by simpa using hm'
    have hg' : g'.val = g.val + 1 := by simpa using hg'
    have hx : g.val * κ + s.val < y.val.length := by rw [g3.1, hp]; exact b'
    rw [hw', hu'] at hy'
    refine ⟨by omega, by omega, hy' ▸ g3.set hs hx, fun i hi => ?_, by omega⟩
    rw [hy', get_set hx, if_neg fun q => by have := (idx_inj hs hs q).1; omega, g4 i hi]
  · exact (spec_ok _).2 ⟨g3, g4⟩
/-- Lane `s` of the table holds the picks `own`, counted from `a`, if there are any. -/
def Owns (κ s a : ℕ) {c n : ℕ} (p : List Usize) (own : Option (Fin n → Fin c)) : Prop :=
  ∀ f, own = some f → ∀ i : Fin n, p[i * κ + s]!.val = a + f i
theorem pick_first (ps : Slice Bool) (k s a c n : Usize) (p : Slice Usize) (hk : k.val = κ) (h2 : κ ≤ 128) (hs : s.val < κ)
    {c' n' : ℕ} (hc : c.val = c') (hn' : n.val = n')
    (hb : a.val + c' ≤ 2 ^ 17) (hn : n' ≤ 2 ^ 17) (hl : (a.val + c') * κ ≤ ps.val.length) (hp : p.val.length = n' * κ)
    (pass : Fin c' → Bool) (h : ∀ j, pass j = ps.val[(a.val + j) * κ + s.val]!) :
    circuit.pick_lane ps k s a c n p ⦃ whole p' => whole = (pickFirst c' n' pass).isSome ∧ Beside κ s.val p.val p'.val ∧
      Owns κ s.val a.val p'.val (pickFirst c' n' pass) ⦄ := by
  subst hc hn'
  refine spec_mono (pick_spec ps k s a c n p hk h2 hs hb hn hl hp) ?_
  rintro ⟨whole, p'⟩ ⟨h1, h3, h4⟩
  have eL : (List.range' a.val c.val).filter (fun j => ps.val[j * κ + s.val]!) =
      ((List.finRange c.val).filter pass).map fun j => a.val + j.val := by
    rw [← map_fin c.val a.val (fun j => a.val + j.val) fun _ => rfl, List.filter_map]
    congr 2; exact funext fun j => (h j).symm
  simp only [eL, List.length_map] at h1 h4
  refine ⟨?_, h3, fun f hf i => ?_⟩
  · rw [Bool.eq_iff_iff, h1, pickFirst]; split_ifs with q <;> simp [q]
  · rw [pickFirst] at hf
    split_ifs at hf with q
    obtain rfl := Option.some.inj hf
    have := i.2
    rw [h4 i i.2 (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_map]
omit [Wide] in
theorem Owns.beside {s u a c n} {p p' : List Usize} {own : Option (Fin n → Fin c)} (h : Owns κ u a p own) (hb : Beside κ s p p')
    (hu : u < κ) (hn : u ≠ s) : Owns κ u a p' own := fun f hf i => by rw [hb.2 i u hu hn]; exact h f hf i
omit [Wide] in
theorem deref_mut_spec {T : Type} (v : alloc.vec.Vec T) :
    lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ y, (back y).val = y.val ⦄ := by
  simp [lift, alloc.vec.Vec.deref_mut]; rfl
theorem choose1_spec (k : Usize) (hk : k.val = κ) (h2 : κ ≤ 128) (px pr : alloc.vec.Vec Usize) (vd ps : alloc.vec.Vec Bool)
    (hx : px.val.length = 5 * 256 * κ) (hr : pr.val.length = 6 * 256 * κ) (hd : vd.val.length = κ) (hp : ps.val.length = 2842 * κ)
    (passX : Fin κ → Fin 1292 → Bool) (passR : Fin κ → Fin 1550 → Bool)
    (eX : ∀ s j, passX s j = ps.val[j * κ + s]!) (eR : ∀ s j, passR s j = ps.val[(1292 + j) * κ + s]!) :
    circuit.Attempts.choose_loop1 ⟨0#usize, k⟩ k px pr vd ps ⦃ px' pr' vd' =>
      px'.val.length = 5 * 256 * κ ∧ pr'.val.length = 6 * 256 * κ ∧ vd'.val.length = κ ∧ ∀ s : Fin κ,
        Owns κ s 0 px'.val (pickFirst 1292 (5 * 256) (passX s)) ∧ Owns κ s 1292 pr'.val (pickFirst 1550 (6 * 256) (passR s)) ∧
        (vd'.val[s.val]! = true ↔ vd.val[s.val]! = true ∨ (pickFirst 1292 (5 * 256) (passX s)).isSome = false ∨
          (pickFirst 1550 (6 * 256) (passR s)).isSome = false) ⦄ := by
  refine index_loop _ (fun i (x : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec Bool) =>
    x.1.val.length = 5 * 256 * κ ∧ x.2.1.val.length = 6 * 256 * κ ∧ x.2.2.val.length = κ ∧ ∀ s : Fin κ,
      (s.val < i → Owns κ s 0 x.1.val (pickFirst 1292 (5 * 256) (passX s)) ∧ Owns κ s 1292 x.2.1.val (pickFirst 1550 (6 * 256) (passR s))) ∧
      (x.2.2.val[s.val]! = true ↔ vd.val[s.val]! = true ∨ s.val < i ∧ ((pickFirst 1292 (5 * 256) (passX s)).isSome = false ∨
        (pickFirst 1550 (6 * 256) (passR s)).isSome = false))) _ _ _ _ (by simp) ⟨hx, hr, hd, by simp⟩ ?_ ?_
  rotate_left
  · rintro it it' ⟨x, y, z⟩ e ⟨h1, h3, h4, h5⟩
    simp only [circuit.Attempts.choose_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, h3, h4, fun s => ?_⟩
    have hs : s.val < k.val := hk ▸ s.2
    exact ⟨((h5 s).1 hs).1, ((h5 s).1 hs).2, by simpa [hs] using (h5 s).2⟩
  rintro i it it' ⟨x, y, z⟩ hi e ⟨h1, h3, h4, h5⟩
  dsimp only at h1 h3 h4 h5
  rw [hk] at hi
  simp only [circuit.Attempts.choose_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, xi_cands_eq, r_cands_eq]
  step with deref_mut_spec x as ⟨sx, bx, e1, e2⟩
  step with pick_first ps.deref k i 0#usize 1292#usize key.N1 sx hk h2 hi (c' := 1292) (n' := 5 * 256) (by simp) (by simp) (by simp)
    (by norm_num) (by rw [deref_val, hp]; exact Nat.mul_le_mul_right _ (by simp)) (e1 ▸ h1) (passX ⟨_, hi⟩)
    (fun j => by rw [eX, deref_val]; simp) as ⟨wx, sx', a1, a2, a3⟩
  step with deref_mut_spec y as ⟨sy, by', f1, f2⟩
  step with pick_first ps.deref k i 1292#usize 1550#usize key.N2 sy hk h2 hi (c' := 1550) (n' := 6 * 256) (by simp) (by simp) (by simp)
    (by norm_num) (by rw [deref_val, hp]; exact Nat.mul_le_mul_right _ (by simp)) (f1 ▸ h3) (passR ⟨_, hi⟩)
    (fun j => by rw [eR, deref_val]; simp) as ⟨wy, sy', b1, b2, b3⟩
  rw [e1] at a2; rw [f1] at b2
  have fin (z' : alloc.vec.Vec Bool) (hz : z'.val = if wx && wy then z.val else z.val.set i.val true) :
      (bx sx').val.length = 5 * 256 * κ ∧ (by' sy').val.length = 6 * 256 * κ ∧ z'.val.length = κ ∧ ∀ s : Fin κ,
      (s.val < i.val + 1 → Owns κ s 0 (bx sx').val (pickFirst 1292 (5 * 256) (passX s)) ∧
        Owns κ s 1292 (by' sy').val (pickFirst 1550 (6 * 256) (passR s))) ∧
      (z'.val[s.val]! = true ↔ vd.val[s.val]! = true ∨ s.val < i.val + 1 ∧ ((pickFirst 1292 (5 * 256) (passX s)).isSome = false ∨
        (pickFirst 1550 (6 * 256) (passR s)).isSome = false)) := by
    rw [e2, f2]
    refine ⟨a2.1.trans h1, b2.1.trans h3, by rw [hz]; split_ifs <;> simp [h4], fun s => ?_⟩
    by_cases q : s.val = i.val
    · obtain rfl : s = ⟨_, hi⟩ := Fin.ext q
      refine ⟨fun _ => ⟨a3, b3⟩, ?_⟩
      have := (h5 ⟨_, hi⟩).2
      rw [← a1, ← b1, hz]
      dsimp only at this ⊢
      split_ifs with c
      · rw [this]; simp at c; simp [c]
      · rw [get_set (by omega), if_pos rfl]; cases wx <;> cases wy <;> simp at c ⊢
    · refine ⟨fun hs => ⟨(((h5 s).1 (by omega)).1).beside a2 s.2 q, (((h5 s).1 (by omega)).2).beside b2 s.2 q⟩, ?_⟩
      have : z'.val[s.val]! = z.val[s.val]! := by
        rw [hz]; split_ifs
        · rfl
        · rw [get_set (by omega), if_neg q]
      rw [this, (h5 s).2, show s.val < i.val + 1 ↔ s.val < i.val by omega]
  split_ifs with c1 c2
  · exact (spec_ok _).2 ⟨_, rfl, fin z (by simp [c1, c2])⟩
  · step with vmut z i (by omega) as ⟨_, back, hb⟩
    exact ⟨_, rfl, fin _ (by simp [c2, hb])⟩
  · step with vmut z i (by omega) as ⟨_, back, hb⟩
    exact ⟨_, rfl, fin _ (by simp [c1, hb])⟩
end Refine.GyreHelpedBatch.Attempt
