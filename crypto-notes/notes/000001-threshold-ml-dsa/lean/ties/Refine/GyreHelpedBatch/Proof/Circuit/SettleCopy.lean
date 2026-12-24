import Refine.GyreHelpedBatch.Proof.Circuit.SettleChoose
/-! # The picks of void lanes -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {κ : ℕ}
/-- `l` is the first lane that is not void, or `κ` if the lanes below `i` are all void. -/
def First (κ : ℕ) (v : List Bool) (i l : ℕ) : Prop :=
  (l = κ ∧ ∀ u < i, v[u]! = true) ∨ (l < i ∧ v[l]! = false ∧ ∀ u < l, v[u]! = true)
omit [Wide] in
theorem choose2_spec (k : Usize) (hk : k.val = κ) (v : alloc.vec.Vec Bool) (hv : v.val.length = κ) :
    circuit.Attempts.choose_loop2 ⟨0#usize, k⟩ k v k ⦃ l => First κ v.val κ l.val ⦄ := by
  refine index_loop _ (fun i (l : Usize) => First κ v.val i l.val) _ _ _ _ (by simp) (.inl ⟨hk, by simp⟩) ?_ ?_
  · intro i it it' l hi e h
    simp only [circuit.Attempts.choose_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs with c
    · have h := h.resolve_right fun q => by subst c; omega
      refine spec_bind (vget v i (by omega)) fun b hb => ?_
      split_ifs with d
      · refine (spec_ok _).2 ⟨_, rfl, .inl ⟨h.1, fun u hu => ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with q | rfl
        exacts [h.2 u q, hb ▸ d]
      · exact (spec_ok _).2 ⟨_, rfl, .inr ⟨by omega, by simpa [hb] using d, h.2⟩⟩
    · have h := h.resolve_left fun q => c (UScalar.eq_of_val_eq (q.1.trans hk.symm))
      exact (spec_ok _).2 ⟨_, rfl, .inr ⟨by omega, h.2⟩⟩
  · intro it it' l e h
    simp only [circuit.Attempts.choose_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩
theorem copy_picks_spec (p : Slice Usize) (k s l a n : Usize) (hk : k.val = κ) (h2 : κ ≤ 128) (hs : s.val < κ) (hl : l.val ≠ s.val)
    (ha : a.val ≤ 2 ^ 17) (hn : n.val ≤ 2 ^ 17) (hp : p.val.length = n.val * κ) : circuit.copy_picks p k s l a n ⦃ p' =>
      Beside κ s.val p.val p'.val ∧ ∀ c < n.val, p'.val[c * κ + s.val]!.val =
        if l.val < κ then p.val[c * κ + l.val]!.val else a.val + c ⦄ := by
  have small := idx_small hn h2
  refine index_loop _ (fun i (x : Slice Usize) => Beside κ s.val p.val x.val ∧ ∀ c < i, x.val[c * κ + s.val]!.val =
    if l.val < κ then p.val[c * κ + l.val]!.val else a.val + c) _ _ _ _ (by simp) ⟨⟨rfl, fun _ _ _ _ => rfl⟩, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h3⟩
    have b := idx_lt hi hs
    have hx : i.val * κ + s.val < x.val.length := by rw [h1.1, hp]; exact b
    simp only [circuit.copy_picks_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun y : Usize => y.val = if l.val < κ then p.val[i.val * κ + l.val]!.val else a.val + i.val) ?_ fun y hy => ?_
    · by_cases c : l.val < κ
      · have b' := idx_lt hi c
        rw [if_pos c, if_pos (show l < k by scalar_tac)]
        step with umul i k (by rw [hk]; omega) as ⟨u, hu⟩
        rw [hk] at hu
        step with uadd u l (by omega) as ⟨w, hw⟩
        exact spec_mono (slice_get x w (by rw [h1.1, hp]; omega)) fun y hy => by rw [hy, hw, hu, h1.2 _ _ c hl]
      · rw [if_neg c, if_neg (show ¬ l < k by scalar_tac)]
        exact uadd a i (by omega)
    step with umul i k (by rw [hk]; omega) as ⟨u, hu⟩
    rw [hk] at hu
    step with uadd u s (by omega) as ⟨w, hw⟩
    step with sset x w y (by omega) as ⟨x', hx'⟩
    rw [hw, hu] at hx'
    refine ⟨_, rfl, hx' ▸ h1.set hs hx, fun c hc => ?_⟩
    rw [hx', get_set hx]
    split_ifs with q q' q'
    · rw [hy, if_pos q', (idx_inj hs hs q).1]
    · rw [hy, if_neg q', (idx_inj hs hs q).1]
    all_goals
      have : c < i.val := by have : c ≠ i.val := fun r => q (r ▸ rfl); omega
      rw [h3 c this]; simp [q']
  · intro it it' x e h
    simp only [circuit.copy_picks_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- The void lanes below `i` have taken the picks of lane `l`, or those in order. -/
def Copied (κ : ℕ) (v : List Bool) (l a n : ℕ) (p p' : List Usize) (i : ℕ) : Prop := p'.length = p.length ∧
  ∀ s < κ, ∀ c < n, p'[c * κ + s]!.val = if s < i ∧ v[s]! = true then (if l < κ then p[c * κ + l]!.val else a + c) else p[c * κ + s]!.val
omit [Wide] in
theorem Copied.skip {v l a n p p' i} (h : Copied κ v l a n p p' i) (hv : ¬ v[i]! = true) : Copied κ v l a n p p' (i + 1) :=
  ⟨h.1, fun s hs c hc => by
    rw [h.2 s hs c hc]
    refine if_congr ⟨fun q => ⟨by omega, q.2⟩, fun q => ⟨?_, q.2⟩⟩ rfl rfl
    by_contra z; exact hv ((by omega : s = i) ▸ q.2)⟩
omit [Wide] in
theorem Copied.copy {v l a n p p' i} {p'' : List Usize} (h : Copied κ v l a n p p' i) (hv : v[i]! = true) (hl : l < κ → v[l]! = false)
    (hb : Beside κ i p' p'') (he : ∀ c < n, p''[c * κ + i]!.val = if l < κ then p'[c * κ + l]!.val else a + c) :
    Copied κ v l a n p p'' (i + 1) :=
  ⟨hb.1.trans h.1, fun s hs c hc => by
    by_cases q : s = i
    · subst q
      rw [he c hc, if_pos (show s < s + 1 ∧ v[s]! = true from ⟨by omega, hv⟩)]
      split_ifs with z
      · rw [h.2 l z c hc, if_neg (by simp [hl z])]
      · rfl
    · rw [hb.2 c s hs q, h.2 s hs c hc]
      exact if_congr ⟨fun q => ⟨by omega, q.2⟩, fun z => ⟨by omega, z.2⟩⟩ rfl rfl⟩
theorem choose3_spec (k l : Usize) (hk : k.val = κ) (h2 : κ ≤ 128) (px pr : alloc.vec.Vec Usize) (v : alloc.vec.Vec Bool)
    (hx : px.val.length = 5 * 256 * κ) (hr : pr.val.length = 6 * 256 * κ) (hv : v.val.length = κ) (hl : l.val < κ → v.val[l.val]! = false) :
    circuit.Attempts.choose_loop3 ⟨0#usize, k⟩ k px pr v l ⦃ px' pr' =>
      Copied κ v.val l.val 0 (5 * 256) px.val px'.val κ ∧ Copied κ v.val l.val 1292 (6 * 256) pr.val pr'.val κ ⦄ := by
  refine index_loop _ (fun i (x : alloc.vec.Vec Usize × alloc.vec.Vec Usize) =>
    Copied κ v.val l.val 0 (5 * 256) px.val x.1.val i ∧ Copied κ v.val l.val 1292 (6 * 256) pr.val x.2.val i) _ _ _ _ (by simp)
    ⟨⟨rfl, by simp⟩, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨h1, h3⟩
    rw [hk] at hi
    simp only [circuit.Attempts.choose_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair, xi_cands_eq]
    refine spec_bind (vget v i (by omega)) fun b hb => ?_
    split_ifs with c
    · have c : v.val[i.val]! = true := hb ▸ c
      have ne : l.val ≠ i.val := fun q => by have := hl (by omega); rw [q, c] at this; cases this
      step with deref_mut_spec x as ⟨sx, bx, e1, e2⟩
      refine spec_bind (copy_picks_spec sx k i l 0#usize key.N1 hk h2 hi ne (by simp) (by simp)
        (by rw [e1, h1.1, hx, n1_val])) fun sx' a => ?_
      step with deref_mut_spec y as ⟨sy, by', f1, f2⟩
      refine spec_bind (copy_picks_spec sy k i l 1292#usize key.N2 hk h2 hi ne (by simp) (by simp)
        (by rw [f1, h3.1, hr, n2_val])) fun sy' b => ?_
      rw [e1, n1_val] at a; rw [f1, n2_val] at b
      exact (spec_ok _).2 ⟨_, rfl, e2 sx' ▸ h1.copy c hl a.1 a.2, f2 sy' ▸ h3.copy c hl b.1 b.2⟩
    · exact (spec_ok _).2 ⟨_, rfl, h1.skip (hb ▸ c), h3.skip (hb ▸ c)⟩
  · rintro it it' ⟨x, y⟩ e h
    simp only [circuit.Attempts.choose_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩
omit [Wide] in
theorem picks_eq {v l a c n} {p p' : List Usize} {lv : Fin κ → Bool} {own : Fin κ → Option (Fin n → Fin c)} {dflt : Fin n → Fin c}
    (ho : ∀ s : Fin κ, Owns κ s a p (own s)) (hc : Copied κ v l a n p p' κ) (hf : First κ v κ l)
    (hv : ∀ s : Fin κ, v[s.val]! = true ↔ lv s = false) (hs : ∀ s, lv s = true → (own s).isSome = true)
    (hd : ∀ i, (dflt i).val = i.val) (s : Fin κ) (i : Fin n) : p'[i * κ + s]!.val = a + lanePicks lv own dflt s i := by
  have mine (u : Fin κ) (h : lv u = true) : p[i * κ + u]!.val = a + (own u).getD dflt i := by
    obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 (hs u h)
    rw [ho u f e i, e]; rfl
  rw [hc.2 s s.2 i i.2, lanePicks]
  by_cases h : lv s = true
  · rw [if_neg (fun q => by simp [(hv s).1 q.2] at h), if_pos h, mine s h]
  · rw [if_pos ⟨s.2, (hv s).2 (by simpa using h)⟩, if_neg h]
    rcases hf with ⟨e, f⟩ | ⟨e, f, g⟩
    · rw [if_neg (by omega), List.find?_eq_none.2 fun u _ => by simp [(hv u).1 (f u u.2)]]
      exact congrArg (a + ·) (hd i).symm
    · have hl : lv ⟨l, e⟩ = true := by
        by_contra z; have := (hv ⟨l, e⟩).2 (by simpa using z); rw [f] at this; cases this
      have : (List.finRange κ).find? lv = some ⟨l, e⟩ := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨hl, l, by simpa using e, by simp, fun j hj => ?_⟩
        have := (hv ⟨j, by omega⟩).1 (g j hj)
        simpa using this
      rw [if_pos e, this]; exact mine _ hl
theorem all_same_spec (p : Slice Usize) (k n : Usize) (hk : k.val = κ) (h1 : 1 ≤ κ) (h2 : κ ≤ 128) (hn : n.val ≤ 2 ^ 17)
    (hp : p.val.length = n.val * κ) : circuit.all_same p k n ⦃ o => o.val.length = n.val ∧
      ∀ c < n.val, o.val[c]! = true → ∀ s < κ, p.val[c * κ + s]! = p.val[c * κ]! ⦄ := by
  have small := idx_small hn h2
  have := Wide.max
  unfold circuit.all_same circuit.all_same_loop0
  refine push_loop _ (fun c b => b = true → ∀ s < κ, p.val[c * κ + s]! = p.val[c * κ]!) n _ rfl ?_ ?_
  · intro c it it' x hc e hx
    simp only [circuit.all_same_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (all_loop _ (fun s => p.val[c.val * κ + s]! = p.val[c.val * κ]!) 1#usize k true (by simp; omega) ?_ ?_) fun b hb => ?_
    · intro s it it' z _ hs e
      rw [hk] at hs
      have b := idx_lt hc hs
      simp only [circuit.all_same_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with umul c k (by rw [hk]; omega) as ⟨u, hu⟩
      rw [hk] at hu
      step with uadd u s (by omega) as ⟨w, hw⟩
      step with slice_get p w (by omega) as ⟨y, hy⟩
      step with umul c k (by rw [hk]; omega) as ⟨u', hu'⟩
      rw [hk] at hu'
      step with slice_get p u' (by omega) as ⟨y', hy'⟩
      rw [hw, hu] at hy; rw [hu'] at hy'
      rw [← hy, ← hy']
      split_ifs with q
      · exact (spec_ok _).2 ⟨_, rfl, ⟨fun z => absurd z (by simp), fun z => absurd z.2 (bne_iff_ne.1 q)⟩⟩
      · exact (spec_ok _).2 ⟨_, rfl, ⟨fun z => ⟨z, by simpa only [bne_iff_ne, ne_eq, not_not] using q⟩, fun z => z.1⟩⟩
    · intro it it' z e
      simp only [circuit.all_same_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 rfl
    step with alloc.vec.Vec.push_spec x b (by omega) as ⟨x', hx'⟩
    refine ⟨b, x', fun q s hs => ?_, hx', rfl⟩
    rcases Nat.eq_zero_or_pos s with rfl | z
    · rfl
    · exact (hb.1 q).2 s z (hk ▸ hs)
  · intro it it' x e
    simp only [circuit.all_same_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 rfl
end Refine.GyreHelpedBatch.Attempt
