import Refine.GyreHelpedBatch.Proof.Circuit.SettleRoots
/-! # The characters of the tests -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable [Wide] {κ : ℕ} {t : Fq}
theorem chars0_spec (hR : Roots) (k g j b : Usize) (hk : k.val = κ) (h2 : κ ≤ 128) (hg : g.val < 3) (hj : j.val < 1536)
    (hb : b.val < 85334) (op dl rt : alloc.vec.Vec U32) (vd : alloc.vec.Vec Bool) (o β δ : Fin κ → Fq)
    (l1 : op.val.length = 1536 * κ) (l2 : dl.val.length = 85334 * κ) (l3 : rt.val.length = 4608 * κ) (l4 : vd.val.length = κ)
    (ho : ∀ s : Fin κ, Is op.val[j.val * κ + s]! (o s)) (hβ : ∀ s : Fin κ, Is rt.val[(3 * j.val + g.val) * κ + s]! (β s))
    (hδ : ∀ s : Fin κ, Is dl.val[b.val * κ + s]! (δ s)) :
    circuit.Attempts.characters_loop0_loop0 ⟨0#usize, k⟩ k op dl rt vd g j b ⦃ dl' vd' => dl'.val.length = 85334 * κ ∧
      vd'.val.length = κ ∧ (∀ i u, u < κ → i ≠ b.val → dl'.val[i * κ + u]! = dl.val[i * κ + u]!) ∧ ∀ s : Fin κ,
        Is dl'.val[b.val * κ + s]! (charStep (o s) (β s) (δ s)) ∧ (vd'.val[s.val]! = true ↔ vd.val[s.val]! = true ∨ o s = 0) ⦄ := by
  refine index_loop _ (fun i (x : alloc.vec.Vec U32 × alloc.vec.Vec Bool) => x.1.val.length = 85334 * κ ∧ x.2.val.length = κ ∧
    (∀ i u, u < κ → i ≠ b.val → x.1.val[i * κ + u]! = dl.val[i * κ + u]!) ∧ ∀ s : Fin κ,
      Is x.1.val[b.val * κ + s]! (if s.val < i then charStep (o s) (β s) (δ s) else δ s) ∧
      (x.2.val[s.val]! = true ↔ vd.val[s.val]! = true ∨ s.val < i ∧ o s = 0)) _ _ _ _ (by simp)
    ⟨l2, l4, fun _ _ _ _ => rfl, fun s => ⟨by simpa using hδ s, by simp⟩⟩ ?_ ?_
  · rintro s it it' ⟨x, y⟩ hs e ⟨h1, h3, h4, h5⟩
    dsimp only at h1 h3 h4 h5
    rw [hk] at hs
    have b1 := idx_lt hj hs
    have b2 := idx_lt (show 3 * j.val + g.val < 4608 by omega) hs
    have b3 := idx_lt hb hs
    simp only [circuit.Attempts.characters_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with umul j k (by rw [hk]; omega) as ⟨u, hu⟩
    rw [hk] at hu
    step with uadd u s (by omega) as ⟨w, hw⟩
    step with vec_get op w (by omega) as ⟨a, ha⟩
    have ia : Is a (o ⟨_, hs⟩) := by rw [ha, hw, hu]; exact ho ⟨_, hs⟩
    refine spec_bind (Pₘ := fun z : alloc.vec.Vec Bool => z.val.length = κ ∧ ∀ u : Fin κ,
      (z.val[u.val]! = true ↔ vd.val[u.val]! = true ∨ u.val < s.val + 1 ∧ o u = 0)) ?_ fun z hz => ?_
    · split_ifs with c
      · step with vmut y s (by omega) as ⟨_, back, hb⟩
        refine ⟨by simp [hb, h3], fun u => ?_⟩
        rw [hb, get_set (by omega)]
        split_ifs with q
        · obtain rfl : u = ⟨_, hs⟩ := Fin.ext q
          simp [(Is.eq_zero ia).1 c]
        · rw [(h5 u).2, show u.val < s.val + 1 ↔ u.val < s.val by omega]
      · refine (spec_ok _).2 ⟨h3, fun u => ?_⟩
        rw [(h5 u).2]
        refine or_congr_right ⟨fun q => ⟨by omega, q.2⟩, fun q => ⟨?_, q.2⟩⟩
        by_contra z
        obtain rfl : u = ⟨_, hs⟩ := Fin.ext (show u.val = s.val by omega)
        exact c ((Is.eq_zero ia).2 q.2)
    step with (hR.2 a _ ia).1 as ⟨c1, hc1⟩
    step with umul 3#usize j (by simp; omega) as ⟨j3, hj3⟩
    have hj3 : j3.val = 3 * j.val := by simpa using hj3
    step with uadd j3 g (by omega) as ⟨j4, hj4⟩
    step with umul j4 k (by rw [hk, hj4, hj3]; omega) as ⟨j5, hj5⟩
    rw [hk, hj4, hj3] at hj5
    step with uadd j5 s (by omega) as ⟨j6, hj6⟩
    step with vec_get rt j6 (by omega) as ⟨r, hr⟩
    have ir : Is r (β ⟨_, hs⟩) := by rw [hr, hj6, hj5]; exact hβ ⟨_, hs⟩
    step with (hR.2 r _ ir).1 as ⟨c2, hc2⟩
    step with mul_is (show Is c1 _ from hc1) (show Is c2 _ from hc2) as ⟨sg, hsg⟩
    step with umul b k (by rw [hk]; omega) as ⟨m, hm⟩
    rw [hk] at hm
    step with uadd m s (by omega) as ⟨m', hm'⟩
    step with vec_get x m' (by omega) as ⟨d, hd⟩
    have id' : Is d (δ ⟨_, hs⟩) := by rw [hd, hm', hm]; simpa using (h5 ⟨_, hs⟩).1
    step with mul_is hsg id' as ⟨p, hp⟩
    step with neg_is hp as ⟨n, hn⟩
    step with umul b k (by rw [hk]; omega) as ⟨m2, hm2⟩
    rw [hk] at hm2
    step with uadd m2 s (by omega) as ⟨m3, hm3⟩
    step with vmut x m3 (by omega) as ⟨_, back, hb'⟩
    have ex : (back n).val = x.val.set (b.val * κ + s.val) n := by rw [hb', hm3, hm2]
    refine ⟨_, rfl, by simp [ex, h1], hz.1, fun i u hu hi => ?_, fun u => ⟨?_, hz.2 u⟩⟩
    · rw [ex, get_set (by omega), if_neg fun q => hi (idx_inj hu hs q).1, h4 i u hu hi]
    · dsimp only
      rw [ex, get_set (by omega)]
      by_cases q : u.val = s.val
      · obtain rfl : u = ⟨_, hs⟩ := Fin.ext q
        rw [if_pos rfl, if_pos (by simp), charStep, neg_mul]; exact hn
      · rw [if_neg (by omega), if_congr (show u.val < s.val + 1 ↔ u.val < s.val by omega) rfl rfl]; exact (h5 u).1
  · rintro it it' ⟨x, y⟩ e ⟨h1, h3, h4, h5⟩
    simp only [circuit.Attempts.characters_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, h3, h4, fun s => ?_⟩
    have : s.val < k.val := hk ▸ s.2
    simpa [this] using h5 s
/-- The weights after the tests `g` of the coefficients below `i`. -/
def upTo (g : Fin 3) (δ : BitPlace → Fin κ → Fq) (δ' : NK → Fin κ → Fq) (i : ℕ) : BitPlace → Fin κ → Fq
  | .test k j => if j = g ∧ k.val < i then δ' k else δ (.test k j)
  | p => δ p
omit [Wide] in
theorem upTo_succ (g : Fin 3) (δ : BitPlace → Fin κ → Fq) (δ' : NK → Fin κ → Fq) (k : NK) (p : BitPlace) :
    upTo g δ δ' (k.val + 1) p = if p = .test k g then δ' k else upTo g δ δ' k.val p := by
  cases p <;> simp only [upTo, reduceCtorEq, if_false, BitPlace.test.injEq]
  rename_i k' j
  by_cases a : k' = k <;> by_cases b : j = g
  · simp [a, b]
  · simp [b]
  · have : k'.val ≠ k.val := fun q => a (Fin.ext q)
    simp [a, b, show k'.val < k.val + 1 ↔ k'.val < k.val by omega]
  · simp [b]
theorem chars_spec (hR : Roots) (w : shows.View) (hw : IsView κ w t) (k g : Usize) (hk : k.val = κ) (h2 : κ ≤ 128) (G : Fin 3)
    (hg : g.val = G) (op dl dp rt : alloc.vec.Vec U32) (vd : alloc.vec.Vec Bool) (o β : NK → Fin κ → Fq) (δ : BitPlace → Fin κ → Fq)
    (l1 : op.val.length = 1536 * κ) (l2 : dl.val.length = 85334 * κ) (l3 : rt.val.length = 4608 * κ) (l4 : vd.val.length = κ)
    (l5 : dp.val.length = 85334) (ho : ∀ (j : NK) (s : Fin κ), Is op.val[j * κ + s]! (o j s))
    (hβ : ∀ (j : NK) (s : Fin κ), Is rt.val[(3 * j.val + G.val) * κ + s.val]! (β j s))
    (hδ : ∀ p (s : Fin κ), Is dl.val[bi p * κ + s]! (δ p s)) (hp : ∀ p, Is dp.val[bi p]! (At κ t (δ p))) :
    circuit.Attempts.characters_loop0 ⟨0#usize, key.N2⟩ w k op dl dp rt vd g ⦃ dl' dp' vd' =>
      let δ₁ := upTo G δ (fun j s => charStep (o j s) (β j s) (δ (.test j G) s)) 1536
      dl'.val.length = 85334 * κ ∧ dp'.val.length = 85334 ∧ vd'.val.length = κ ∧
      (∀ p (s : Fin κ), Is dl'.val[bi p * κ + s]! (δ₁ p s)) ∧ (∀ p, Is dp'.val[bi p]! (At κ t (δ₁ p))) ∧
      ∀ s : Fin κ, (vd'.val[s.val]! = true ↔ vd.val[s.val]! = true ∨ ∃ j, o j s = 0) ⦄ := by
  generalize eδ : (fun j s => charStep (o j s) (β j s) (δ (.test j G) s)) = δ'
  have z (p) : upTo G δ δ' 0 p = δ p := by cases p <;> simp [upTo]
  refine index_loop _ (fun i (x : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec Bool) => x.1.val.length = 85334 * κ ∧
    x.2.1.val.length = 85334 ∧ x.2.2.val.length = κ ∧ (∀ p (s : Fin κ), Is x.1.val[bi p * κ + s]! (upTo G δ δ' i p s)) ∧
    (∀ p, Is x.2.1.val[bi p]! (At κ t (upTo G δ δ' i p))) ∧
    ∀ s : Fin κ, (x.2.2.val[s.val]! = true ↔ vd.val[s.val]! = true ∨ ∃ j : NK, j.val < i ∧ o j s = 0)) _ _ _ _ (by simp)
    ⟨l2, l5, l4, by simpa [z] using hδ, by simpa [z] using hp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨x, y, v⟩ hj e ⟨h1, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h3 h4 h5 h6 h7
    rw [n2_val] at hj
    have hG := G.2
    let J : NK := ⟨j.val, hj⟩
    simp only [circuit.Attempts.characters_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, test_bits_eq]
    step with umul 3#usize j (by simp; omega) as ⟨j3, hj3⟩
    have hj3 : j3.val = 3 * j.val := by simpa using hj3
    step with uadd 80726#usize j3 (by simp; omega) as ⟨j4, hj4⟩
    have hj4 : j4.val = 80726 + 3 * j.val := by simpa [hj3] using hj4
    step with uadd j4 g (by omega) as ⟨b, hb⟩
    have eb : b.val = bi (.test J G) := by rw [hb, hj4, hg]; rfl
    have lb : b.val < 85334 := eb ▸ bi_lt _
    have old : upTo G δ δ' j.val (.test J G) = δ (.test J G) := by simp [upTo, J]
    step with chars0_spec hR k g j b hk h2 (by omega) hj lb op x rt v (o J) (β J) (δ (.test J G)) l1 h1 l3 h4 (ho J)
      (fun s => hg ▸ hβ J s) (fun s => by rw [eb, ← old]; exact h5 _ s) as ⟨x', v', a1, a2, a3, a4⟩
    have b1 : (b.val + 1) * κ ≤ 85334 * κ := Nat.mul_le_mul_right _ lb
    have b2 : b.val * κ ≤ (b.val + 1) * κ := Nat.mul_le_mul_right _ (by omega)
    step with umul b k (by rw [hk]; omega) as ⟨m, hm⟩
    step with uadd b 1#usize (by simp; omega) as ⟨b', hb'⟩
    have hb' : b'.val = b.val + 1 := by simpa using hb'
    step with umul b' k (by rw [hk, hb']; omega) as ⟨m', hm'⟩
    rw [hk] at hm hm'; rw [hb'] at hm'
    step with vrange x' m m' (by omega) (by omega) as ⟨sl, hsl⟩
    step with view_at hw sl (δ' J) (by rw [hsl, hm, hm', ← eδ]; exact holds_row (by omega) fun s => (a4 s).1) as ⟨u, hu⟩
    step with vmut y b (by omega) as ⟨_, back, hbk⟩
    refine ⟨_, rfl, a1, by simp [hbk, h3], a2, fun p s => ?_, fun p => ?_, fun s => ?_⟩
    · rw [upTo_succ G δ δ' J]
      split_ifs with q
      · rw [q, ← eb, ← eδ]; exact (a4 s).1
      · rw [a3 _ _ s.2 fun r => q (bi_inj (r.trans eb))]; exact h5 p s
    · dsimp only
      rw [upTo_succ G δ δ' J, hbk, get_set (by omega)]
      by_cases q : p = .test J G
      · rw [if_pos q, if_pos (by rw [q, eb])]; exact hu
      · rw [if_neg q, if_neg fun r => q (bi_inj (r.trans eb))]; exact h6 p
    · rw [(a4 s).2, h7, or_assoc]
      refine or_congr_right ⟨?_, fun ⟨i, c, d⟩ => ?_⟩
      · rintro (⟨i, c, d⟩ | d)
        exacts [⟨i, by omega, d⟩, ⟨J, Nat.lt_succ_self _, d⟩]
      · by_cases q : i.val < j.val
        exacts [.inl ⟨i, q, d⟩, .inr (by obtain rfl : i = ⟨j.val, hj⟩ := Fin.ext (show i.val = j.val by omega); exact d)]
  · rintro it it' ⟨x, y, v⟩ e ⟨h1, h3, h4, h5, h6, h7⟩
    simp only [circuit.Attempts.characters_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [n2_val] at h5 h6 h7
    exact (spec_ok _).2 ⟨_, rfl, h1, h3, h4, h5, h6, fun s => (h7 s).trans
      (or_congr_right ⟨fun ⟨j, _, d⟩ => ⟨j, d⟩, fun ⟨j, d⟩ => ⟨j, j.2, d⟩⟩)⟩
end Refine.GyreHelpedBatch.Attempt
