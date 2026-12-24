import Refine.Frazil.Proof.Draw.Ring
import Refine.Frazil.Proof.Draw.OverM
/-! # The weights of sets -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof (mulQ_spec subQ_spec)
open Refine.SeedEngine.Proof.Residue (isQ_of_val isQ_one inverseQ_spec')

theorem lane_factor_spec (p : Profile) (L s j : Usize) (hL : L.val = lanes p) (h9 : L.val ≤ 11) (hs : s.val < L.val) (hj : j.val < 32) :
    draw.lane_factor L s j ⦃ r => IsQ r (laneWeight p s.val j.val) ⦄ := by
  unfold draw.lane_factor
  refine spec_bind (Pₘ := fun (x : U32 × U32) => IsQ x.1 (∏ o ∈ (Finset.range L.val).erase s.val, (pointQ j.val + (o + 1 : ℕ))) ∧
    IsQ x.2 (∏ o ∈ (Finset.range L.val).erase s.val, ((o : Fq) - s.val))) ?_ fun ⟨a, b⟩ ⟨ha, hb⟩ => ?_
  · unfold draw.lane_factor_loop
    refine index_loop _ (fun k (x : U32 × U32) => IsQ x.1 (∏ o ∈ (Finset.range k).erase s.val, (pointQ j.val + (o + 1 : ℕ))) ∧
      IsQ x.2 (∏ o ∈ (Finset.range k).erase s.val, ((o : Fq) - s.val))) _ _ _ _ (by simp) ⟨by simpa using isQ_one, by simpa using isQ_one⟩ ?_ ?_
    · rintro t it it' ⟨a, b⟩ ht nx ⟨ha, hb⟩
      simp only [draw.lane_factor_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      split
      · have ne : t.val ≠ s.val := by scalar_tac
        have e : (Finset.range (t.val + 1)).erase s.val = insert t.val ((Finset.range t.val).erase s.val) := by
          rw [Finset.range_add_one, Finset.erase_insert_of_ne ne]
        step as ⟨i, ei⟩
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        have e2 : i2.val = j.val + t.val + 2 := by rw [e2]; scalar_tac
        refine spec_bind (mulQ_spec a i2 ha (isQ_of_val e2 (by show _ < 8380417; omega))) fun a' ha' => ?_
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        have e3 : i3.val = t.val := by rw [e3]; scalar_tac
        have e4 : i4.val = s.val := by rw [e4]; scalar_tac
        refine spec_bind (subQ_spec i3 i4 (isQ_of_val e3 (by show _ < 8380417; omega)) (isQ_of_val e4 (by show _ < 8380417; omega))) fun d hd => ?_
        refine spec_bind (mulQ_spec b d hb hd) fun b' hb' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
        · rw [e, Finset.prod_insert (by simp), mul_comm]
          convert ha' using 2
          simp only [pointQ]; push_cast; ring
        · rwa [e, Finset.prod_insert (by simp), mul_comm]
      · have eq : t.val = s.val := by scalar_tac
        have e : (Finset.range (t.val + 1)).erase s.val = (Finset.range t.val).erase s.val := by
          rw [Finset.range_add_one, ← eq, Finset.erase_insert (by simp), Finset.erase_eq_of_notMem (by simp)]
        exact (spec_ok _).2 ⟨_, rfl, e ▸ ha, e ▸ hb⟩
    · rintro it it' ⟨a, b⟩ nx h
      simp only [draw.lane_factor_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind (inverseQ_spec' b hb) fun i hi => spec_mono (mulQ_spec a i ha hi) fun r hr => ?_
  rwa [laneWeight, ← hL, Finset.prod_mul_distrib, Finset.prod_congr rfl fun o _ => Ring.inverse_eq_inv _, Finset.prod_inv_distrib]

theorem q_spec {k : seed_engine.keys.Keys} {p : Profile} {o : draw.Over} (h : IsOver k p o) (U : U32) (hU : U.val < 2 ^ k.terms.n.val)
    (count : Usize) (hc : count.val ≤ lanes p + 1) (h16 : count.val ≤ 16) : draw.Over.impl.q o U count ⦃ r =>
      ∀ s < count.val, IsQ r.val[s]! (factor p s k.me.val * phi pointQ (-(s : Fq)) U.val k.me.val) ⦄ := by
  unfold draw.Over.impl.q draw.Over.impl.q_loop
  refine spec_mono (fill_loop _ (fun s v => IsQ v (factor p s k.me.val * phi pointQ (-(s : Fq)) U.val k.me.val)) _ _ _ (by simp) h16 ?_ ?_)
    fun r hr s hs => hr.1 s (by simp) hs
  · intro s it it' x _ hs nx _ _
    have l := h.q.1
    have l' := h.factors.1
    simp only [draw.Over.impl.q_loop.body, nx, bind_tc_ok]
    step as ⟨w, ew⟩
    refine spec_bind (ew ▸ h.q.2 s.val (by omega) U hU) fun a ha => spec_bind (cell_spec o.factors s (by omega)) fun b eb => ?_
    refine spec_bind (mulQ_spec a b ha (eb ▸ h.factors.2 s.val (by omega))) fun c hc => ?_
    step as ⟨y, ey⟩
    exact ⟨c, mul_comm (factor p s.val k.me.val) _ ▸ hc, by rw [ey]⟩
  · intro it it' x nx
    simp [draw.Over.impl.q_loop.body, nx]

variable [X : Ext]

theorem over_new {σ : Source} {p : Profile} (G : Good σ p) : draw.Over.new σ.keys p ⦃ IsOver σ.keys p ⦄ := by
  obtain ⟨l2, l9, n25, -, -, -, -, -, -, hme, -⟩ := G.sizes
  have hme : σ.keys.me.val < 32 := by have : σ.keys.me.val < p.n.val := hme; omega
  have big := usize_big
  unfold draw.Over.new
  refine spec_bind (overQ_new G.words _ G.fit 0#usize (by simp)) fun w hw => ?_
  step as ⟨q0, eq⟩
  step as ⟨f0, ef⟩
  refine spec_bind (Proof.lanes_on G.listed) fun L eL => ?_
  refine spec_bind (Pₘ := fun (x : seed_engine.keys.Keys × alloc.vec.Vec sources.OverQ × alloc.vec.Vec U32) => x.1 = σ.keys ∧
    (x.2.1.val.length = lanes p + 1 ∧ ∀ s (h : s < x.2.1.val.length), WeighsQ σ.keys s x.2.1.val[s]) ∧
    x.2.2.val.length = lanes p + 1 ∧ ∀ s ≤ lanes p, IsQ x.2.2.val[s]! (factor p s σ.keys.me.val)) ?_ fun ⟨k, q, f⟩ ⟨ek, hq, hf⟩ => ?_
  · unfold draw.Over.new_loop
    refine index_loop _ (fun t (x : alloc.vec.Vec sources.OverQ × alloc.vec.Vec U32) =>
      (x.1.val.length = t + 1 ∧ ∀ s (h : s < x.1.val.length), WeighsQ σ.keys s x.1.val[s]) ∧
      x.2.val.length = t + 1 ∧ ∀ s ≤ t, IsQ x.2.val[s]! (factor p s σ.keys.me.val)) _ _ _ _ (by simp) ⟨⟨by simp [eq], fun s h => ?_⟩, by simp [ef], fun s h => ?_⟩ ?_ ?_
    · obtain rfl : s = 0 := by simpa [eq] using h
      simpa [eq] using hw
    · obtain rfl : s = 0 := by simpa using h
      simpa [ef, factor] using isQ_one
    · rintro s it it' ⟨q, f⟩ hs nx ⟨⟨lq, pq⟩, lf, pf⟩
      dsimp only at lq pq lf pf
      simp only [draw.Over.new_loop.body, nx, bind_tc_ok]
      step as ⟨i, ei⟩
      refine spec_bind (overQ_new G.words _ G.fit i (by omega)) fun w hw => ?_
      step as ⟨q', eq'⟩
      refine spec_bind (Proof.lanes_on G.listed) fun L' eL' => ?_
      refine spec_bind (lane_factor_spec p L' s σ.keys.me eL' (by omega) (by omega) hme) fun a ha => ?_
      refine spec_bind (alloc.vec.Vec.push_spec f a (by omega)) fun f' ef' =>
        (spec_ok _).2 ⟨_, rfl, by simp [eq', lq], fun t ht => ?_, by simp [ef', lf], fun t ht => ?_⟩
      · dsimp only at ht ⊢
        by_cases c : t < q.val.length
        · simpa [eq', List.getElem_append_left c] using pq t c
        · obtain rfl : t = q.val.length := by simp [eq'] at ht; omega
          simpa [eq', lq, ← ei] using hw
      · dsimp only
        by_cases c : t ≤ s.val
        · rw [ef', List.getElem!_append_left _ _ _ (by omega)]; exact pf t c
        · obtain rfl : t = f.val.length := by omega
          rw [ef', List.getElem!_append_right _ _ _ le_rfl, Nat.sub_self, lf]
          simpa [factor] using ha
    · rintro it it' ⟨q, f⟩ nx h
      simp only [draw.Over.new_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, eL ▸ h⟩
  dsimp only at ek hq hf ⊢
  subst ek
  refine spec_bind (Proof.two_spec p) fun b hb => ?_
  refine spec_bind (Pₘ := fun (m : Option draw.OverM) => if Three p then m = none else ∃ x, m = some x ∧ WeighsM σ.keys (M₀ p) x) ?_ fun m hm => ?_
  · split
    · have two := hb.1 ‹_›
      exact spec_bind (overM_new G two) fun x hx => (spec_ok _).2 (by rw [if_neg two]; exact ⟨x, rfl, hx⟩)
    · exact (spec_ok _).2 (by rw [if_pos (not_not.1 (mt hb.2 ‹_›))])
  exact spec_bind (overP_new G.words _ G.fit) fun x hx => (spec_ok _).2 ⟨hq, hf, hx, hm⟩

omit X in
theorem m_spec {k : seed_engine.keys.Keys} {p : Profile} {o : draw.Over} (h : IsOver k p o) (U : U32) (hU : U.val < 2 ^ k.terms.n.val)
    (x : U64) (hx : IsP x (phi pointP 0 U.val k.me.val)) :
    draw.Over.impl.m o U x ⦃ r => r.val < m₀ p ∧ (r.val : ZMod (m₀ p)) = phi (pointM (m₀ p)) 0 U.val k.me.val ⦄ := by
  have := h.small
  unfold draw.Over.impl.m
  by_cases e : Three p
  · rw [if_pos e] at this
    rw [this, show m₀ p = P from if_pos e]
    exact (spec_ok _).2 hx
  · rw [if_neg e] at this
    obtain ⟨y, ey, hy⟩ := this
    rw [ey, show m₀ p = M₀ p from if_neg e]
    exact hy U hU

theorem weights_spec {σ : Source} {p : Profile} (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) (ring : draw.OverRing) (slot a : ℕ)
    (hr : WeighsG σ.keys slot ring) (ha : a < σ.keys.sets.val.length) (U : U32) (hU : U.val = σ.set a) (V : U32) (hV : V.val = σ.signed a)
    (count : Usize) (hc : count.val ≤ lanes p + 1) : draw.Task.weights t ring (U, V) count ⦃ IsWeights σ p slot a count.val ⦄ := by
  obtain ⟨l2, l9, -, -, -, -, -, -, -, -, -, -, hn, -, -, -, hs, -⟩ := G.sizes
  have en : σ.keys.terms.n.val = p.n.val := congrArg _ G.serves.1
  have lt : U.val < 2 ^ σ.keys.terms.n.val := by rw [hU, en]; exact (hs a ha).1
  have lv : V.val < 2 ^ σ.keys.terms.n.val := hV ▸ Sources.signed_lt G.fit ha
  obtain ⟨ep, -, -, eh, -⟩ := ht.fixed
  have h25 : t.half.val ≤ 25 := by rw [eh, halfBits]; split <;> omega
  have eP := Proof.P_eq
  unfold draw.Task.weights
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (ht.weights.large U lt) fun x hx => spec_bind (SeedEngine.Proof.Gr.mask_spec _ (by omega)) fun mask em => ?_
  refine spec_bind (Pₘ := fun y : U64 => IsP y (phi pointP 0 V.val σ.keys.me.val)) ?_ fun x' hx' => ?_
  · split
    · exact (spec_ok _).2 (‹V = U› ▸ hx)
    · exact ht.weights.large V lv
  refine spec_bind (m_spec ht.weights V lv x' hx') fun m hm => spec_bind (Proof.ring_spec t.p 0#usize (by simp)) fun n en' => ?_
  rw [ep] at en'
  have en' : n.val = ringBits p 0 := en'
  refine spec_bind Proof.largeP_spec fun y ey => ?_
  have : n.val < 64 := by omega
  step as ⟨z, ez⟩
  rw [Nat.shiftRight_eq_div_pow, ey, en'] at ez
  have zl : z.val ≤ P := ez ▸ Nat.div_le_self _ _
  have b : m.val * z.val < 2 ^ 110 := by
    have := Nat.mul_lt_mul'' (show m.val < 2 ^ 49 by have := hm.1; have := (Proof.m₀_le p).2; omega) (show z.val < 2 ^ 49 by omega); omega
  refine spec_bind (inP.2.2.2.1 m z b) fun whole hw => ?_
  have ew : whole.val = m.val * (P / 2 ^ ringBits p 0) % P := by
    have := hw.2
    rw [Large.resP, Large.resP, Large.resP, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hw.1, ez] at this
    exact this
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  refine spec_bind (hr U lt) fun w hw' => spec_bind (q_spec ht.weights V lv count hc (by omega)) fun q hq => (spec_ok _).2 ?_
  refine ⟨⟨hw'.1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [weightOf, ← hU]; exact hw'.2 32 le_rfl
  · intro s hs; simp only [weightOf, ← hV]; exact hq s hs
  · simp only [weightOf, ← hU]; exact hx
  · simp only [weightOf, ← hV]; exact hm
  · show [i3.val, i4.val, i5.val, i6.val] = _
    rw [e3, e5, Scalar.and_low em, Scalar.and_low em, e4, e6, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ew, eh]

end Refine.Frazil.Draw
