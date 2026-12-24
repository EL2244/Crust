import Refine.NunatakCores.Proof.Batch.Ring.Base
/-! # Weights of shared bits, and cells -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open Fips204 (Rq ntt)
open Refine.Mldsa (IsMatrix AllRed vq rq)

/-- On zeros, with at most two runs of bits. -/
@[step] theorem weigh_spec (t bits : Slice U32) (c : U32) (d : ℕ) (ht : ∀ x ∈ t.val, x.val = 0) (hl : t.val.length < 2 ^ 32)
    (hb : bits.val.length = d * t.val.length) (hd : d ≤ 2) (hr : Red bits.val) (hc : c.val < 2 ^ 16) :
    batch.weigh t bits c ⦃ r => HoldsQ r.val (weighedQ c.val t.val.length (bits.val.map res)) ⦄ := by
  unfold batch.weigh batch.weigh_loop
  refine index_loop _ (fun k (x : Slice U32) => x.val.length = t.val.length ∧ Red x.val ∧ ∀ l < t.val.length, res x.val[l]! =
    ∑ e ∈ Finset.range d, if e * t.val.length + l < k then ((c.val * 2 ^ e : ℕ) : Fq) * (bits.val.map res)[e * t.val.length + l]! else 0)
    _ _ _ _ (by simp) ⟨rfl, fun x hx => by rw [ht x hx]; norm_num, fun l h => ?_⟩ ?_ ?_
  · rw [getElem!_pos t.val _ h, res, ht _ (List.getElem_mem h)]; simp
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    have hi : i.val < d * t.val.length := by simpa [hb] using hi
    have hn : 0 < t.val.length := Nat.pos_of_ne_zero fun z => by simp [z] at hi
    have hdiv : i.val / t.val.length < d := (Nat.div_lt_iff_lt_mul hn).2 hi
    have hmod : i.val % t.val.length < t.val.length := Nat.mod_lt _ hn
    have hsum : i.val / t.val.length * t.val.length + i.val % t.val.length = i.val := Nat.div_add_mod' ..
    simp only [batch.weigh_loop.body, e, bind_tc_ok]
    step as ⟨l, el⟩
    step as ⟨g, eg⟩
    have el : l.val = i.val % t.val.length := by simpa [h1] using el
    have eg : g.val = i.val / t.val.length := by simpa [h1] using eg
    have hs : g.val * t.val.length + l.val = i.val := by rw [eg, el, hsum]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨w, ew⟩
    have ew : w.val = c.val * 2 ^ g.val := by
      have : 2 ^ g.val ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [ew, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      rw [show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]; nlinarith
    have hw : w.val < q := by
      have : 2 ^ g.val ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [ew]; show _ < 8380417; nlinarith
    refine spec_bind (Mldsa.mul_spec b w (hr b (eb ▸ List.getElem_mem _)) hw) ?_
    rintro m ⟨m1, m2⟩
    refine spec_bind (Mldsa.add_spec a m (h2 a (ea ▸ List.getElem_mem _)) m1) ?_
    rintro s ⟨s1, s2⟩
    step as ⟨y, ey⟩
    refine ⟨_, rfl, by simp [ey, h1], fun z hz => ?_, fun j hj => ?_⟩
    · rw [ey, Slice.set_val_eq] at hz
      rcases List.mem_or_eq_of_mem_set hz with c | c
      exacts [h2 z c, c ▸ s1]
    · have key (e : ℕ) (he : e * t.val.length + j = i.val) : e = g.val ∧ j = l.val := by
        rw [eg, el, ← he, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj,
          Nat.mod_eq_of_lt hj]; simp
      rw [ey, Slice.set_val_eq]
      by_cases c : j = l.val
      · subst c
        have e1 : (x.val.set l.val s)[l.val]! = s := by simp [h1, hj]
        have e2 : res a = res x.val[l.val]! := by rw [ea, getElem!_pos]
        have e3 : (bits.val.map res)[g.val * t.val.length + l.val]! = res b := by
          rw [hs, eb, getElem!_pos _ _ (by simpa [hb] using hi), List.getElem_map]
        have e4 : res s = res a + res b * (w.val : Fq) := by
          have : (s.val : Fq) = a.val + m.val := s2
          rw [res, this, show (m.val : Fq) = b.val * w.val from m2]; rfl
        rw [e1, e4, e2, h3 _ hj, ← Finset.sum_erase_add _ _ (Finset.mem_range.2 (eg ▸ hdiv : g.val < d)),
          ← Finset.sum_erase_add (Finset.range d) _ (Finset.mem_range.2 (eg ▸ hdiv : g.val < d)), if_neg (by omega), if_pos (by omega), e3, ew,
          add_zero, mul_comm (res b)]
        congr 1
        refine Finset.sum_congr rfl fun e he => if_congr ⟨by omega, fun h => ?_⟩ rfl rfl
        have : e * t.val.length + l.val ≠ i.val := fun h' => (Finset.mem_erase.1 he).1 (key e h').1
        omega
      · have e1 : (x.val.set l.val s)[j]! = x.val[j]! := by simp [List.getElem?_set_ne (Ne.symm c)]
        rw [e1, h3 _ hj]
        refine Finset.sum_congr rfl fun e _ => if_congr ⟨by omega, fun h => ?_⟩ rfl rfl
        have : e * t.val.length + j ≠ i.val := fun h' => c (key e h').2
        omega
  · rintro it it' x e ⟨h1, h2, h3⟩
    simp only [batch.weigh_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨x, rfl, h2, List.ext_getElem (by simp [weighedQ, h1]) fun l g1 g2 => ?_⟩
    have hl : l < t.val.length := by simpa [h1] using g1
    have := h3 l hl
    rw [getElem!_pos _ _ (by omega)] at this
    simp only [weighedQ, List.getElem_map, List.getElem_range, List.length_map, hb, Nat.mul_div_cancel _ (show 0 < t.val.length by omega)]
    rw [this]
    refine Finset.sum_congr rfl fun e he => if_pos ?_
    have : (e + 1) * t.val.length ≤ d * t.val.length := Nat.mul_le_mul_right _ (Finset.mem_range.1 he)
    simp only [Slice.len_val, Slice.length, hb]
    nlinarith
/-- The first n words take f of the differences, where f is the first part of grid. -/
theorem nearest_loop_spec (f : ℕ → ℕ) (m n : Usize) (difference : Slice U32) (s : alloc.vec.Vec U32)
    (hf : ∀ d, values.grid d m ⦃ r => r.1.val = f d.val ⦄) (hl : difference.val.length = s.val.length) (hn : n.val ≤ s.val.length) :
    batch.nearest_loop ⟨0#usize, n⟩ m difference s ⦃ r => r.val.length = s.val.length ∧ ∀ l < s.val.length,
      (r.val[l]!).val = if l < n.val then f (difference.val[l]!).val else (s.val[l]!).val ⦄ := by
  unfold batch.nearest_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length = s.val.length ∧ ∀ l < s.val.length,
    (r.val[l]!).val = if l < k then f (difference.val[l]!).val else (s.val[l]!).val) _ _ _ _ (by simp) ⟨rfl, fun l _ => by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    simp only [batch.nearest_loop.body, e, bind_tc_ok]
    step as ⟨d, ed⟩
    refine spec_bind (hf d) ?_
    rintro ⟨j, z⟩ ej
    step as ⟨old, back, eo, eb⟩
    refine ⟨_, rfl, by simp [eb, h1], fun l hl' => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    by_cases c : l = i.val
    · subst c
      rw [if_pos (by omega), getElem!_pos difference.val _ (by omega), ← ed, ← ej]
      simp [h1, hl']
    · rw [show (r.val.set i.val j)[l]! = r.val[l]! by simp [List.getElem?_set_ne (Ne.symm c)], h2 l hl']
      exact if_congr (by omega) rfl rfl
  · intro it it' r e h
    simp only [batch.nearest_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, h⟩
theorem nearest_of (f : ℕ → ℕ) (p : Profile) (reply difference : Slice U32) (hf : ∀ d, values.grid d p.middle ⦃ r => r.1.val = f d.val ⦄)
    (hl : difference.val.length = reply.val.length) :
    batch.nearest p reply difference ⦃ r => nats r.val = if p.form = .Exact then (nats difference.val).map f else nats reply.val ⦄ := by
  have all (n : Usize) := nearest_loop_spec f p.middle n difference ⟨reply⟩ hf hl
  unfold batch.nearest
  obtain ⟨⟨s⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 reply fun _ _ => rfl)
  rw [e, bind_tc_ok]
  refine spec_bind (formEq_spec _ _) fun b hb => ?_
  simp only [vec_mk_val] at all
  by_cases c : p.form = .Exact
  · simp only [hb.2 c, if_true, bind_tc_ok, if_pos c]
    refine spec_mono (all _ (by simp)) fun r ⟨h1, h2⟩ => List.ext_getElem (by simp [h1, hl]) fun l g1 g2 => ?_
    have g : l < reply.val.length := by simpa [h1] using g1
    have := h2 l g
    rw [if_pos (by simpa using g), getElem!_pos r.val _ (by omega), getElem!_pos difference.val _ (by omega)] at this
    simpa [nats] using this
  · have : b = false := by simpa [c] using hb
    simp only [this, Bool.false_eq_true, if_false, bind_tc_ok, if_neg c]
    refine spec_mono (all _ (by simp)) fun r ⟨h1, h2⟩ => List.ext_getElem (by simp [h1]) fun l g1 g2 => ?_
    have g : l < reply.val.length := by simpa [h1] using g1
    have := h2 l g
    rw [if_neg (by simp), getElem!_pos r.val _ (by omega), getElem!_pos reply.val _ g] at this
    simpa [nats] using this
@[step] theorem nearest_spec (p : Profile) (reply difference : Slice U32) (hp : Row p) (hl : difference.val.length = reply.val.length) :
    batch.nearest p reply difference ⦃ r => nats r.val =
      if p.form = .Exact then (nats difference.val).map (nearest · p.middle.val) else nats reply.val ⦄ := by
  refine nearest_of _ p reply difference (fun d => ?_) hl
  obtain ⟨⟨j, z⟩, e, h⟩ := spec_imp_exists (grid_spec d p.middle hp.digits.2.2.2.2.2.1)
  obtain ⟨h, -⟩ : j.val = nearest d.val p.middle.val ∧ z.val = remainder d.val p.middle.val := h
  rw [e]
  exact (spec_ok _).2 h

end Refine.NunatakCores.Prep
