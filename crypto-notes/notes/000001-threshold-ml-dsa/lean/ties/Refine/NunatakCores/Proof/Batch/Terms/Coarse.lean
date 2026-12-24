import Refine.NunatakCores.Proof.Batch.Terms.Own
/-! # The terms of the coarse form -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin Layout Slot Fresh Piece)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open Terms
namespace Terms
theorem roundings_spec (g : alloc.vec.Vec U8) (sh : key.Share) (t centres : alloc.vec.Vec U32) (m : Usize) {n : ℕ} {f : ℕ → Fq} (hs : FitShare sh)
    (hg : g.val.length = n * 1280) (hc : At centres.val 1280 fun _ => ((-G : ℤ) : Fq)) (ht : At t.val (n * 1536) f) (hm : m.val ≤ n) (hn : n ≤ 64) :
    batch.Batch.coarse_terms_loop0 ⟨0#usize, m⟩ g sh t centres ⦃ r => r.1 = sh ∧ At r.2.val (n * 1536) fun i =>
      if i / 1536 < m.val then f i + (rounding (matrix sh.group) (nats g.val) fun _ => -G)[i]! else f i ⦄ := by
  have := core_val
  have := nonce_val
  have := @usize_big
  unfold batch.Batch.coarse_terms_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U32) => At x.val (n * 1536) fun i =>
    if i / 1536 < k then f i + (rounding (matrix sh.group) (nats g.val) fun _ => -G)[i]! else f i) _ _ _ _ (by simp) (ht.congr (by simp)) ?_ ?_
  · intro k it it' x hk e hx
    unfold batch.Batch.coarse_terms_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨s, es, ls⟩
    step as ⟨i1, e1⟩
    rw [nonce_val] at hi
    rw [core_val] at e1
    refine spec_bind (tail_at x i1 hx (by omega)) ?_
    rintro ⟨s2, back⟩ ⟨t1, t2⟩
    refine spec_bind (add_rounding_at _ s _ s2 (fun _ => -G) hs.group.matrix.2 (by rw [es]; simp; omega) (by simp [hc.1]) (by simpa using hc.red)
      (fun l hl => by simpa using (hc.2 l hl).2) (by omega) t1) fun s3 t3 => (spec_ok _).2 ⟨_, rfl, At.step (by omega) (fun j hj => ?_) (t2 s3 _ t3)⟩
    rw [rounding_get _ _ _ (by rw [nats_length, hg]; omega), hj]
    refine congrArg (fun w => place (mulA _ w) _) (byPlace_congr fun l hl => ?_)
    rw [es, nats_get, getElem!_pos _ l (by simp; omega), List.getElem_drop, getElem!_pos g.val _ (by omega)]
    simp only [hi]
  · intro it it' x e hx
    unfold batch.Batch.coarse_terms_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hx⟩
theorem leans_spec (sh : key.Share) (t : alloc.vec.Vec U32) (m : Usize) {n : ℕ} {f : ℕ → Fq} (hp : Row sh.group.profile) (ht : At t.val n f)
    (hm : m.val ≤ n) : batch.Batch.coarse_terms_loop1 ⟨0#usize, m⟩ sh t ⦃ r => At r.val n fun i =>
      if i < m.val then f i + (lean sh.group.profile : ℤ) else f i ⦄ := by
  unfold batch.Batch.coarse_terms_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U32) => At x.val n fun i => if i < k then f i + (lean sh.group.profile : ℤ) else f i)
    _ _ _ _ (by simp) (ht.congr (by simp)) ?_ ?_
  · intro l it it' x hl e hx
    have hx1 := hx.1
    unfold batch.Batch.coarse_terms_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨u, hu⟩
    obtain ⟨u1, u2⟩ := hx.get (i := l.val) (hi := by omega)
    refine spec_bind (centre_spec hp) fun c hc => spec_bind (Mldsa.add_spec u c (hu ▸ u1) hc.1) fun t ⟨t1, t2⟩ => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq]
    refine (hx.set t1 t2).congr fun k _ => ?_
    by_cases c' : k = l.val
    · rw [if_pos c', if_pos (by omega), hu, u2, if_neg (by omega), c', ← hc.2]; rfl
    · rw [if_neg c']; split_ifs <;> first | rfl | omega
  · intro it it' x e hx
    unfold batch.Batch.coarse_terms_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : seed_engine.run.Run} {x x' : Party}
/-- share_part on a state whose joint and shared parts are new. -/
theorem shares_spec (hs : FitShare sh) (h : Prepares sh b y) (hl : y.shared.length = y.core.length) :
    batch.Batch.share_part b sh ⦃ b' => Prepares sh b' (sharePart (matrix sh.group) y) ∧
      (sharePart (matrix sh.group) y).shared.length = y.core.length ⦄ := by
  have hf := h.layout.2.from_length
  refine spec_mono (share_part_spec b sh _ hs hf.2.2.1 h.nonce.1 h.core.1 h.joint.1 h.joint.2.1 h.nonce.2 h.core.2 h.joint.2.2 hl) ?_
  rintro b' ⟨e, g⟩
  rw [e]
  refine ⟨⟨h.run, h.layout, h.rank, h.nonce, h.core, h.carried, h.g, h.own, h.masks, ⟨h.joint.1, g, h.joint.2.2⟩, h.difference⟩, ?_⟩
  have := h.nonce.2
  have := h.core.2
  simp only [sharePart, plus_length, minus_length, scaled_length, times_length, hl, min_self]
  split
  · rw [scaled_length]; omega
  · rename_i c
    rw [minus_length, scaled_length, h.joint.2.2.resolve_left c]; omega
/-- Handing in the term. -/
theorem hands_spec (W : Words64) (h : Prepares sh b { y with low := [] }) (t : alloc.vec.Vec U32) {v : List Fq} (ht : HoldsQ t.val v)
    (e : handTerms y v = .ok y') : seed_engine.run.Run.hand_residues b.run b.layout.difference.1 t ⦃ r =>
      Prepares sh { b with run := r } y' ∧ Keeps y y' ⦄ := by
  simp only [handTerms, bind_ok, pure_ok] at e
  obtain ⟨x', ex, rfl⟩ := e
  rw [h.layout.1]
  exact spec_mono (hand_q_spec (h.live W) y.layout.difference.1 t ex ht ht.length) fun r hr =>
    ⟨h.layout.1 ▸ h.with hr (hand_still ex), rfl, rfl, hand_still ex⟩
end Terms

variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : seed_engine.run.Run} {x x' : Party}
theorem coarse_terms_spec (W : Words64) (hs : FitShare sh) (h : Prepares sh b y) (e : coarseTerms sh sh.group.profile (matrix sh.group) y = .ok y') :
    batch.Batch.coarse_terms b sh ⦃ b' => Prepares sh b' y' ∧ Keeps y y' ⦄ := by
  have hr := h.rank.1
  unfold batch.Batch.coarse_terms
  split
  · rename_i c
    rw [c] at hr
    simp only [coarseTerms, ← hr, Option.map_none, pure_ok] at e
    exact (spec_ok _).2 (e ▸ ⟨h, .refl _⟩)
  · rename_i j c
    rw [c] at hr
    have hj : y.rank = some j.val := hr.symm
    simp only [coarseTerms, hj, bind_ok, need_ok] at e
    obtain ⟨_, -, v, ev, e⟩ := e
    rw [← hj] at ev e
    have hf := h.layout.2.from_length
    have lc := h.core.2
    have := core_val
    have := nonce_val
    have hq : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
    simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl _) fun z hz => ?_
    rw [vec_len_val, h.core.1.length] at hz
    simp only [zeroize.Zeroizing.new, bind_tc_ok]
    have h1 : Prepares sh { b with shared := ⟨z⟩ } { y with shared := List.replicate y.core.length 0 } :=
      ⟨h.run, h.layout, h.rank, h.nonce, h.core, h.carried, h.g, h.own, h.masks, ⟨h.joint.1, hz ▸ holdsQ_zeros _, h.joint.2.2⟩, h.difference⟩
    refine spec_bind (shares_spec hs h1 (by simp)) fun b1 ⟨h2, l2⟩ => spec_bind (terms_spec W hs h2 j hj l2 ev) ?_
    rintro ⟨t, b2⟩ ⟨t1, t2, h3⟩
    have t2 : v.length = attempts y.order * 1536 := t2.trans lc
    have cg : (IScalar.hcast .U32 profile.G).val = 523776 := by unfold profile.G; rfl
    simp only [lift, bind_tc_ok]
    step as ⟨c, hc⟩
    refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl _) fun centres hcs => spec_bind (wipe _) fun z1 hz1 => ?_
    have c1 : c.val = 7856641 := by omega
    have hc' : At centres.val 1280 fun _ => ((-G : ℤ) : Fq) := by
      rw [hcs, nonce_val]
      refine ⟨List.length_replicate, fun i hi => ?_⟩
      rw [getElem!_pos _ i (List.length_replicate ▸ hi), List.getElem_replicate, res, c1]
      exact ⟨by decide, show ((7856641 : ℕ) : Fq) = ((-G : ℤ) : Fq) by decide +kernel⟩
    refine spec_bind (Pₘ := fun m : Usize => m.val = if j.val = 0 then attempts y.order else 0) ?_ fun m hm => ?_
    · split
      · rename_i d
        step as ⟨m, hm⟩
        rw [if_pos (by rw [d]; rfl), hm, core_val, vec_len_val, t1.length, t2]; omega
      · rename_i d
        rw [if_neg (show ¬ j.val = 0 from fun e => d (UScalar.eq_of_val_eq e))]; simp
    have lg : b2.g.val.length = attempts y.order * 1280 := by rw [← nats_length, h3.g.1]; exact h.g.2.1
    refine spec_bind (roundings_spec b2.g sh t centres m hs lg hc' (t2 ▸ t1.at) (by split at hm <;> omega) hf.2.2.1) ?_
    rintro ⟨sh', t3⟩ ⟨e', a3⟩
    obtain rfl : sh = sh' := e'.symm
    refine spec_bind (Pₘ := fun m : Usize => m.val = if j.val = 0 then attempts y.order * 1536 else 0) ?_ fun m' hm' => ?_
    · split
      · rename_i d
        rw [if_pos (by rw [d]; rfl)]; simpa using a3.1
      · rename_i d
        rw [if_neg (show ¬ j.val = 0 from fun e => d (UScalar.eq_of_val_eq e))]; simp
    refine spec_bind (leans_spec sh t3 m' h.layout.2.row a3 (by split at hm' <;> omega)) fun t4 a4 => ?_
    have h4 : Prepares sh { b2 with shared := z1 } { { sharePart (matrix sh.group) { y with shared := List.replicate y.core.length 0 } with
        shared := [] } with low := [] } :=
      ⟨h3.run, h3.layout, h3.rank, h3.nonce, h3.core, h3.carried, h3.g, h3.own, h3.masks,
        ⟨h3.joint.1, ⟨by rw [hz1]; nofun, by rw [hz1]; rfl⟩, h3.joint.2.2⟩, h3.difference⟩
    have eg : nats b2.g.val = y.g := h3.g.1
    have lr : (rounding (matrix sh.group) y.g fun _ => -G).length = attempts y.order * 1536 := by rw [rounding_length, h.g.2.1]; simp
    refine spec_bind (hands_spec W h4 t4 ?_ e) fun r ⟨g1, g2⟩ => (spec_ok _).2 ⟨g1, g2⟩
    rw [eg] at a4
    by_cases d : j.val = 0
    · rw [if_pos d] at hm hm' ⊢
      refine a4.holds (by simp [t2, sharePart, lr]) fun i hi => ?_
      rw [if_pos (by omega), if_pos (by omega), getElem!_pos _ i (by simp [t2, sharePart, lr, hi]), List.getElem_map,
        ← getElem!_pos _ i (by simp [t2, sharePart, lr, hi]), plus_get _ _ (by omega) (by simp only [sharePart]; omega)]
      rfl
    · rw [if_neg d] at hm hm' ⊢
      exact a4.holds t2 fun i hi => by rw [if_neg (by omega), if_neg (by omega)]

end Refine.NunatakCores.Prep
