import Refine.GlazeLevers.Proof.Lanes.Calls
/-! # The lanes of a call -/
noncomputable section
namespace Refine.GlazeLevers.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_levers Classical
open Glaze (F Four Runs Flow Words64 cshake stream draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (TermsAre Terms nonzero Check.ClaimsAre Check.ClaimIs)
open GlazeLasting.Coin (Has word_zero word_one)
open GlazeLasting.Lanes (placeOf vec_at slice_at vec_get terms_push minus_one while_draws firstKept_lt draw_p_runs nonzero_eq unit claims_push mapM_eq)
open _root_.Glaze.Lasting (root)
open Finset

variable {l : layout.Layout} {L : Layout}
/-- The differences of lane a. -/
def gaps (L : Layout) (k g a : ℕ) (v : Lane) : List Terms := (List.range L.squares).map fun s => (L.spare g a v.place[s]!, -1) :: v.forms[s]!.map fun x => (L.source k x.1, x.2)
theorem gaps_spec (w : Words64) (h : LayoutIs l L) (k g a n : Usize) (hk : k.val < L.coins) (hg : g.val < L.groups) (ha : a.val < 5) (hn : n.val = L.squares) {u v}
    (r : Reads L u v) {d : alloc.vec.Vec (alloc.vec.Vec (Usize × U64))} {D} (hd : List.Forall₂ (TermsAre ·.val ·) d.val D) (hD : D.length ≤ 2 ^ 16) :
    claims.Lanes.new_loop0_loop0 ⟨0#usize, n⟩ l k g d a u ⦃ p => p.2 = u ∧ List.Forall₂ (TermsAre ·.val ·) p.1.val (D ++ gaps L k.val g.val a.val v) ⦄ := by
  have := h.good.squares_le; have big := usize_big
  unfold claims.Lanes.new_loop0_loop0 gaps
  generalize hG : (fun s : ℕ => ((L.spare g.val a.val v.place[s]!, -1) :: v.forms[s]!.map fun x => (L.source k.val x.1, x.2) : Terms)) = G
  refine index_loop _ (fun j (x : alloc.vec.Vec (alloc.vec.Vec (Usize × U64))) => List.Forall₂ (TermsAre ·.val ·) x.val (D ++ (List.range j).map G)) _ _ _ _ (by simp)
    (by simpa using hd) ?_ ?_
  · intro s it it' x hs e hx
    have hs : s.val < L.squares := by omega
    have lx := hx.length_eq
    simp only [List.length_append, List.length_map, List.length_range] at lx
    have p := (r.place.2 s hs).2; have fs := r.forms.1
    obtain ⟨f1, f2⟩ := r.small s hs
    simp only [claims.Lanes.new_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step with place_at r s hs as ⟨i, hi⟩
    step with (Lay.spare_spec w h g a hg ha).1 i (by omega) as ⟨i1, hi1⟩
    step with minus_one as ⟨f, hf⟩
    have at1 : u.forms.index_usize s ⦃ z => z = u.forms.val[s.val]! ⦄ := vec_get _ s (by omega)
    have T := r.forms.2 s hs
    dsimp only at T
    generalize u.forms.val[s.val]! = z at at1 T
    step with at1 as ⟨z', hz⟩
    subst hz
    have eG : G s.val = (L.spare g.val a.val v.place[s.val]!, -1) :: v.forms[s.val]!.map fun x => (L.source k.val x.1, x.2) := by rw [← hG]
    generalize v.forms[s.val]! = fm at T f1 f2 eG
    have lz := T.length_eq
    refine spec_bind (Pₘ := fun t => TermsAre t.val (G s.val)) ?_ fun t ht => ?_
    · unfold claims.Lanes.new_loop0_loop0_loop0
      rw [eG]
      refine index_loop _ (fun j (t : alloc.vec.Vec (Usize × U64)) => TermsAre t.val ((L.spare g.val a.val v.place[s.val]!, -1) :: (fm.take j).map fun x => (L.source k.val x.1, x.2)))
        _ _ _ _ (by simp) (.cons ⟨by rw [← hi]; exact hi1, hf⟩ .nil) ?_ ?_
      · intro j it it' t hj e ht
        have hj : j.val < fm.length := by simpa [lz] using hj
        have q := T.get (by omega : j.val < _) hj
        have := f2 _ (List.getElem_mem hj); have lt := ht.length_eq
        simp only [List.get_eq_getElem] at q
        simp only [List.length_cons, List.length_map, List.length_take] at lt
        simp only [claims.Lanes.new_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        step with at1 as ⟨z1, hz1⟩; subst hz1; step as ⟨p, p', hp⟩
        have e1 : p.val = fm[j.val].1 := by rw [← q.1, ← hp]
        step with Lay.source_spec w h k p (Layout.value_lt hk (by omega)) as ⟨i2, hi2⟩
        step with at1 as ⟨z2, hz2⟩; subst hz2; step as ⟨b', b, hb⟩
        have wb : Word b fm[j.val].2 := by have := q.2; rwa [← hb] at this
        step as ⟨t1, ht1⟩
        refine ⟨_, rfl, ?_⟩
        rw [ht1, List.take_add_one, List.getElem?_eq_getElem (l := fm) (by omega), List.map_append, ← List.cons_append]
        exact terms_push ht (e1 ▸ hi2) wb
      · intro it it' t e ht
        simp only [claims.Lanes.new_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lz])] at ht⟩
    step as ⟨x1, hx1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hx1, List.range_succ, List.map_append, ← List.append_assoc]
    exact List.rel_append hx (.cons ht .nil)
  · intro it it' x e hx
    simp only [claims.Lanes.new_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hn ▸ hx⟩
theorem count_spec (w : Words64) (h : LayoutIs l L) : claims.Lanes.count l ⦃ r => r.val = 5 * L.squares ⦄ := by
  have := h.good.squares_le; have := lanes_val
  unfold claims.Lanes.count
  step with Lay.squares_spec w h as ⟨i, hi⟩; step as ⟨r, hr⟩
  rw [hr, hi, lanes_val]

theorem lanes_runs (w : Words64) (h : LayoutIs l L) (hc : program.crosses l ⦃ r => threes r.val = L.crosses ⦄) (k group : Usize) (view : Std.Array U8 64#usize)
    (hk : k.val < L.coins) (hg : group.val < L.groups) {f : List (ℕ → F)} {forms : alloc.vec.Vec U64} {squares opened : Slice U64} {q t nq nt}
    (hf : Has forms.val ((L.masks + 1) * L.atoms) fun x => f[x / L.atoms]! (x % L.atoms)) (hq : Has squares.val nq q) (hn : L.sources ≤ nq) (ht : Has opened.val nt t)
    (hn' : L.masks + 1 ≤ nt) {a b} (ha : a.val = []) (hb : b.val = []) :
    Runs (claims.Lanes.new_loop0 ⟨0#usize, claims.LANES⟩ l k group view forms a b squares opened)
      ((List.range 5).mapM fun i => (words cshake L (bytes view.val) i).map fun x => Lane.of L f (x.1[·]!) (x.2[·]!) q t) fun p z =>
        LanesIs ⟨k, group, p.2, p.1⟩ L ⟨k.val, group.val, z⟩ := by
  have := h.good.squares_le; have big := usize_big
  rw [mapM_eq]
  unfold claims.Lanes.new_loop0
  rw [show List.range' 0 5 = List.range' (0#usize).val (claims.LANES.val - (0#usize).val) by simp [lanes_val]]
  refine Glaze.Runs.index_loop _ _ (fun j (p : alloc.vec.Vec claims.Lane × alloc.vec.Vec (alloc.vec.Vec (Usize × U64))) (z : List Lane) => z.length = j ∧
    List.Forall₂ LaneIs p.1.val z ∧ (∀ x ∈ z, Sized L x) ∧ List.Forall₂ (TermsAre ·.val ·) p.2.val ((List.range j).flatMap fun i => gaps L k.val group.val i z[i]!))
    _ _ _ _ _ (by simp) ⟨rfl, ha ▸ .nil, nofun, hb ▸ .nil⟩ ?_ ?_
  · rintro j it it' ⟨v, d⟩ z - hj e ⟨h1, h2, h3, h4⟩
    have hj : j.val < 5 := by simpa [lanes_val] using hj
    have lv := h2.length_eq
    dsimp only at h2 h4 lv
    simp only [claims.Lanes.new_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Option.map_map]
    refine Glaze.Runs.map (words_runs w h view j hj) ?_
    rintro ⟨psi, omega⟩ x - ⟨w1, w2⟩
    dsimp only at w1 w2
    simp only [Std.uncurry_apply_pair]
    step with lane_spec (forms := forms.deref) (psi := psi.deref) (omega := omega.deref) w h hc (by rw [deref_val]; exact hf) hq hn ht hn'
      (by rw [deref_val]; exact w1) (by rw [deref_val]; exact w2) as ⟨u, hu⟩
    have sz := sized (ψ := (x.1[·]!)) (ω := (x.2[·]!)) (q := q) (t := t) h.good f
    step with Lay.squares_spec w h as ⟨n, en⟩
    refine spec_bind (gaps_spec w h k group j n hk hg hj en (reads hu sz) h4 ?_) ?_
    · have := Nat.mul_le_mul hj.le this
      simp [List.length_flatMap, gaps]; omega
    rintro ⟨d1, u'⟩ ⟨eu, hd⟩
    obtain rfl : u = u' := eu.symm
    simp only [Std.uncurry_apply_pair]
    step as ⟨v1, hv1⟩
    dsimp only [Function.comp]
    refine ⟨_, rfl, by simp [h1], hv1 ▸ List.rel_append h2 (.cons hu .nil), fun y hy => ?_, ?_⟩
    · rcases List.mem_append.1 hy with c | c
      · exact h3 y c
      · exact List.mem_singleton.1 c ▸ sz
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.getElem!_append_right _ _ _ (by omega), h1, Nat.sub_self, List.getElem!_cons_zero,
        List.flatMap_congr (g := fun i => gaps L k.val group.val i z[i]!) fun i hi => by rw [List.getElem!_append_left _ _ _ (by have := List.mem_range.1 hi; omega)]]
      exact hd
  · rintro it it' ⟨v, d⟩ z e ⟨h1, h2, h3, h4⟩
    simp only [claims.Lanes.new_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [lanes_val] at h1 h4
    exact (spec_ok _).2 ⟨_, rfl, ⟨rfl, rfl⟩, h4, h2, hk, hg, h1, h3⟩
end Refine.GlazeLevers.Lanes
