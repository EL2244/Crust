import Refine.GlazeSamples.Proof.Weigh.Maps
/-! # Draws of weights, masks and moved values -/
noncomputable section
namespace Refine.GlazeSamples.Score.Weighing
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F)
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_from_i64 fp_reduce fp_value fp_zero fp_one)
open _root_.Refine.GlazeSamples.Tags (All all_replicate sec_new sec_deref sec_mut room)
set_option maxRecDepth 4000
set_option exponentiation.threshold 400
open Glaze (Runs draws)
open Glaze.Argument (sample)
open MoulinUnaided.Wire (Holding)

/-- After x residues, element i holds those with numbers 5 i to 5 i + 4, and zero for those to come. -/
def Filled (l : List field.K) (n : ℕ) (v : ℕ → F) (x : ℕ) : Prop := All l n fun i a => IsK a fun d => if 5 * i + d.val < x then v (5 * i + d.val) else 0
theorem Filled.next {l n v x} (h : Filled l n v x) {u : ℕ → F} (e : ∀ j < x, u j = v j) (i c : Usize) (hi : i.val = x / 5) (hc : c.val = x % 5) (hl : i.val < l.length) {f}
    (hf : Word f (u x)) : Filled (l.set i.val (Std.Array.set l[i.val] c f)) n u (x + 1) := by
  unfold Filled at h ⊢
  refine All.set h (isK_congr (isK_set (h.2 _ hl) c (by omega) hf) fun d => ?_) fun j _ ne y hy => isK_congr hy fun d => ?_
  · by_cases q : d = ⟨c.val, by omega⟩
    · subst q; rw [Function.update_self, if_pos (by simp; omega)]; congr 1; simp; omega
    · have : d.val ≠ c.val := fun x => q (Fin.ext x)
      rw [Function.update_of_ne q]; split_ifs <;> first | rfl | omega | exact e _ ‹_›
  · have := d.2; split_ifs <;> first | rfl | omega | exact e _ ‹_›
theorem Filled.done {l n} {v : List F} (h : Filled l n (v[·]!) (5 * n)) : AreE l n ((Kq.group v n)[·]!) := ⟨h.1, fun i hi => by
  have lt : i < n := h.1 ▸ hi
  beta_reduce; rw [IsE, Kq.group, getElem!_pos _ i (by simpa using lt), List.getElem_map, List.getElem_range, Kq.coords_of]
  exact isK_congr (h.2 i hi) fun d => by have := d.2; rw [if_pos (by omega)]⟩
variable [Quintic.Laws]
theorem filled_zero (n v) : Filled (List.replicate n field.K.ZERO) n v 0 := by
  unfold Filled; exact all_replicate fun _ _ => isK_congr Quintic.Laws.zero fun d => by simp

theorem draw_runs [Ext] [S : GlazeLasting.Streams.Laws] {f i} (s) (n : Usize) (g : Mldsa.Gives s f i) (h1 : 472 ≤ n.val) (h2 : n.val ≤ 557) :
    Runs (relation.weigh.draw s n) (draws (sample f) (5 * (n.val - 385)) i) fun r y => List.Forall₂ IsE r.1.val (Kq.group y.1 (n.val - 385)) ∧ Mldsa.Gives r.2 f y.2 := by
  have := room
  unfold relation.weigh.draw
  simp only [relation.values.at.LIMBS, relation.weigh.rule.END, relation.weigh.rule.TEST, relation.values.ROWS]
  refine Runs.step ?_; step as ⟨a, ea⟩
  refine Runs.step ?_; step as ⟨b, eb⟩
  refine Runs.step ?_; step as ⟨c, ec⟩
  have vc : c.val = n.val - 385 := by scalar_tac
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ => ?_)
  refine Runs.step ?_; step as ⟨e, ee⟩
  have ve : e.val = 5 * (n.val - 385) := by rw [ee]; simp [hv, vc]
  rw [← ve]; unfold relation.weigh.draw_loop
  refine Runs.draws_loop _ (sample f) (fun xs j (x : mldsa.keccak.Stream × alloc.vec.Vec field.K) => Mldsa.Gives x.1 f j ∧ Filled x.2.val (n.val - 385) (xs[·]!) xs.length)
    _ e _ i ⟨g, by rw [hv, vc]; exact filled_zero _ _⟩ ?_ ?_
  · rintro k it it' ⟨s, o⟩ xs j hk en hx ⟨g, h⟩
    have lo := h.1
    simp only [relation.weigh.draw_loop.body, en, bind_tc_ok]
    rw [← Option.map_id' (x := sample f j)]
    refine Runs.map (S.draw_p s g) ?_
    rintro ⟨w, s1⟩ ⟨y, j1⟩ - ⟨hw, g1⟩
    dsimp only at lo hw g1 ⊢
    step as ⟨q, eq⟩; step as ⟨x, back, ex, eb⟩; step as ⟨r, er⟩; step as ⟨z, ez⟩
    refine ⟨_, rfl, g1, ?_⟩
    simp only [eb, ez, ex, alloc.vec.Vec.set_val_eq, List.length_append, List.length_singleton]
    exact h.next (fun j hj => by simp [List.getElem?_append_left hj]) q r (by scalar_tac) (by scalar_tac) _ (by simpa using hw)
  · rintro it it' ⟨s, o⟩ xs j en hx ⟨g, h⟩
    simp only [relation.weigh.draw_loop.body, en, bind_tc_ok]
    rw [hx, ve] at h
    have q := h.done
    have l : (Kq.group xs (n.val - 385)).length = n.val - 385 := by simp [Kq.group]
    refine (spec_ok _).2 ⟨_, rfl, List.forall₂_of_length_eq_of_get (q.1.trans l.symm) fun i a b => ?_, g⟩
    have := q.2 i a
    beta_reduce at this; rwa [getElem!_pos (Kq.group xs (n.val - 385)) i b] at this
theorem mask_values_spec (x : Slice U64) (v) (h : Holding x.val v) (hv : 15 ≤ v.length) : relation.weigh.mask_values x ⦃ r => AreE r.val.val 3 ((Kq.group v 3)[·]!) ⦄ := by
  have lx : x.val.length = v.length := by simpa [nats] using congrArg List.length h
  unfold relation.weigh.mask_values relation.weigh.mask_values_loop
  simp only [zn, bind_tc_ok]
  refine index_loop _ (fun j (o : zeroize.Zeroizing (Std.Array field.K 3#usize)) => Filled o.val.val 3 (v[·]!) j) _ _ _ _ (by simp) (filled_zero 3 _) ?_ ?_
  · intro j it it' o hj en ho
    have hj : j.val < 15 := hj
    have lo := ho.1
    simp only [relation.weigh.mask_values_loop.body, en, bind_tc_ok, zm, uncurry_apply_pair]
    step as ⟨f, ef⟩; step as ⟨q, eq⟩; step as ⟨r, er⟩; step as ⟨y, back, ey, eb⟩; step as ⟨z, ez⟩
    refine ⟨_, rfl, ?_⟩
    simp only [eb, ez, ey, Array.set_val_eq]
    exact ho.next (fun _ _ => rfl) q r (by scalar_tac) (by scalar_tac) _ (by rw [ef, getElem!_pos v j.val (by omega)]; simpa [nats, Word] using List.getElem_of_eq h (i := j.val) (by simp [nats]; omega))
  · intro it it' o en ho
    simp only [relation.weigh.mask_values_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, Filled.done ho⟩
theorem mask_keys_spec (x : Slice field.K) (n M) (h : AreE x.val n M) (hn : 15 ≤ n) : relation.weigh.mask_keys x ⦃ r => AreE r.val.val 3 (maskKey M) ⦄ := by
  let T (j i : ℕ) : Kq := ∑ c ∈ range 5, if 5 * i + c < j then AdjoinRoot.root _ ^ c * M (5 * i + c) else 0
  unfold relation.weigh.mask_keys relation.weigh.mask_keys_loop
  simp only [zn, bind_tc_ok]
  refine index_loop _ (fun j (o : zeroize.Zeroizing (Std.Array field.K 3#usize)) => AreE o.val.val 3 (T j)) _ _ _ _ (by simp) ((zeros 3).congr fun i _ => (sum_eq_zero fun _ _ => if_neg (Nat.not_lt_zero _)).symm) ?_ ?_
  · intro j it it' o hj en ho
    have hj : j.val < 15 := hj
    simp only [relation.weigh.mask_keys_loop.body, en, bind_tc_ok, zm, zd, uncurry_apply_pair]
    step as ⟨r, er⟩; step as ⟨u, eu⟩; step as ⟨q, eq⟩
    have r5 : r.val < 5 := by scalar_tac
    have hu : IsE u (AdjoinRoot.root _ ^ r.val) := by
      rw [IsE, Kq.coords_root ⟨r.val, r5⟩, eu]; exact isK_set Quintic.Laws.zero r r5 fp_one
    refine spec_bind (aidx ho q (j.val / 5) eq (by omega)) fun a ha => spec_bind (idx h j _ rfl (by omega)) fun b hb => spec_bind (e_mul hb hu) fun c hc =>
      spec_bind (e_add ha hc) fun d hd => ?_
    step as ⟨q2, eq2⟩
    refine spec_bind (upd ho q2 (j.val / 5) eq2 (by omega) hd) fun z hz => (spec_ok _).2 ⟨_, rfl, hz.congr fun i _ => ?_⟩
    by_cases e : i = j.val / 5
    · subst e
      rw [Function.update_self, ← sub_eq_zero, add_comm, add_sub_assoc, ← sum_sub_distrib, sum_eq_single r.val (fun c _ ne => ?_) (fun h => absurd (mem_range.2 r5) h)]
      · rw [if_neg (by scalar_tac), if_pos (by scalar_tac), show 5 * (j.val / 5) + r.val = j.val by scalar_tac]; ring
      · rw [if_congr (show _ ↔ 5 * (j.val / 5) + c < j.val + 1 by scalar_tac) rfl rfl, sub_self]
    · rw [Function.update_of_ne e]; exact sum_congr rfl fun c hc => if_congr (by have := mem_range.1 hc; omega) rfl rfl
  · intro it it' o en ho
    simp only [relation.weigh.mask_keys_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho.congr fun i hi => sum_congr rfl fun c hc => if_pos (by have := mem_range.1 hc; simp; omega)⟩
omit [Quintic.Laws] in
theorem moved_spec (out base b : Slice field.K) {n A B C x u} (ho : AreE out.val n A) (h0 : AreE base.val n B) (hb : AreE b.val n C) (hx : Word x u)
    (e : ∀ i < n, ∀ d : Fin 5, d.val ≠ 0 → (A i).coords d = (B i).coords d ∧ (C i).coords d = 0) :
    relation.weigh.moved out base b x ⦃ r => AreE r.val n fun i => B i + inK u * C i ⦄ := by
  have co (i d) : (B i + inK u * C i).coords d = (B i).coords d + u * (C i).coords d := by rw [inK, ← Algebra.smul_def, Kq.coords_add, Kq.coords_smul]; rfl
  unfold relation.weigh.moved relation.weigh.moved_loop
  refine index_loop _ (fun j (o : Slice field.K) => AreE o.val n fun i => if i < j then B i + inK u * C i else A i) _ _ _ _ (by simp) (ho.congr (by simp)) ?_ ?_
  · intro j it it' o hj en h
    have hj : j.val < n := ho.1 ▸ hj
    have lo := h.1
    simp only [relation.weigh.moved_loop.body, en, bind_tc_ok]
    refine spec_bind (idx h0 j _ rfl hj) fun a ha => spec_bind (cell ha 0#usize (by simp)) fun f hf => spec_bind (idx hb j _ rfl hj) fun c hc =>
      spec_bind (cell hc 0#usize (by simp)) fun g hg => spec_bind (fp_mul hx hg) fun p hp => spec_bind (fp_add hf hp) fun q hq => ?_
    step as ⟨y, back, ey, eb⟩; step as ⟨z, ez⟩
    refine ⟨_, rfl, ?_⟩
    simp only [eb, ez, ey, Slice.set_val_eq]
    refine All.set (P' := fun i a => IsE a (if i < j.val + 1 then B i + inK u * C i else A i)) h.all ?_ fun i _ ne y hy => hy.to (if_congr (by omega) rfl rfl)
    refine isK_congr (isK_set (h.2 _ (by omega)) 0#usize (by simp) hq) fun d => ?_
    rw [if_pos (by omega), co]
    by_cases q : d = ⟨(0#usize).val, by simp⟩
    · subst q; rw [Function.update_self]
    · have := e _ hj d fun x => q (Fin.ext x)
      rw [Function.update_of_ne q]; beta_reduce; rw [if_neg (by omega), this.1, this.2, mul_zero, add_zero]
  · intro it it' o en h
    simp only [relation.weigh.moved_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun i hi => if_pos (by have := ho.1; scalar_tac)⟩

end Refine.GlazeSamples.Score.Weighing
