import Refine.Ogive.Proof.Blocks.Public
import Refine.Ogive.Statement.Blocks
import Refine.Ogive.Proof.Nonce
import Refine.Ogive.Proof.Score
import Refine.Rime.Proof.Pack
/-! # What Commit draws for one attempt -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}
open Desk (vec_at vec_at_mut remove_at rel_get rel_set rel_erase rel_concat vec_part vec_index slice_index vec_index_mut nats_part part_get get_set)
open Blocks
variable {x : group.Group} {g : Group}

theorem coins_spec (hX : Computes φ) {l : link.Link} {G : Link} (hl : IsLink l G) (j : U16) :
    block.coins l j ⦃ r => ∀ m : Fin 64, (r.val[m.val]!).val = Rime.le (coins φ G j.val m) ⦄ := by
  have big := usize_big
  unfold block.coins
  simp only [lift, bind_tc_ok, wiped_new]
  refine spec_bind (stream_lit hX hl "accept") fun f0 h0 => spec_bind (word_spec hX h0 _) fun f1 h1 =>
    spec_bind (stream_spec hX h1 _) fun b hb => ?_
  have lb : b.val.length = 512 := by rw [← bytes_length, hb, read_length]; rfl
  unfold block.coins_loop
  refine index_loop _ (fun i (z : alloc.vec.Vec U8 × Array U64 64#usize) => z.1 = b ∧
    Filled z.2.val 64 i fun m => number (read (G.flow φ "accept" [le 2 j.val]) (8 * m) 8)) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, z⟩ hi e ⟨rfl, hz⟩
    have hi : i.val < 64 := hi
    simp only [block.coins_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    refine spec_bind (bits_at_spec _ a _ (by simp) (by rw [Slice.length, deref_val, lb]; simp; omega) (by simp; omega)) fun u hu => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, rfl, ?_⟩
    rw [hw, Array.set_val_eq]
    refine hz.set hi ?_
    rw [hu, deref_val, hb, ha, show 64 * i.val = 8 * (8 * i.val) by omega, show (64#usize).val = 8 * 8 from rfl, field_bytes, num,
      part_read _ _ _ _ _ (by simp; omega), Nat.zero_add]; rfl
  · rintro it it' ⟨_, z⟩ e ⟨rfl, hz⟩
    simp only [block.coins_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨z, rfl, fun m => ?_⟩
    rw [hz.2 m.val m.isLt, Rime.Tie.le_number, coins, Rime.B.bytes, ofFn_fix _ _ (read_length ..)]
theorem group_draw_spec (hX : Computes φ) (h : IsGroup x g) {l : link.Link} {G : Link} (hl : IsLink l G) (toss : Array U8 64#usize)
    (j : U16) : block.draw x l toss j ⦃ r =>
      Option.Rel (fun y d => IsDrawn y.1 d.1 ∧ IsValues g.τ.row y.2.val d.2) r (draw φ g G (bytes toss.val) j.val) ⦄ := by
  unfold block.draw draw
  refine spec_bind (draw_spec hX h hl toss j) fun o ho => ?_
  generalize nonce φ g.τ.row g.A G (bytes toss.val) j.val = y at ho ⊢
  cases ho with
  | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 .none
  | @some v n hv =>
    have vals : IsValues g.τ.row v.w.val n.w := ⟨hv.len, fun p hp => ⟨hv.w p hp, hv.below p hp⟩⟩
    simp only [branch_some, bind_tc_ok, form_eq, h.terms.form, form_three, wiped_new, Option.bind_eq_bind, Option.bind_some]
    by_cases c : g.τ.form = .three
    · rw [if_pos (decide_eq_true c), if_pos c]
      refine spec_bind (noise_spec hX h hl toss j) fun o ho => ?_
      generalize noise φ G (bytes toss.val) j.val = y at ho ⊢
      cases ho with
      | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 .none
      | @some u e hu =>
        simp only [branch_some, bind_tc_ok]
        refine (spec_ok _).2 (.some ⟨⟨hv.y, hu, fun m => ?_⟩, vals⟩)
        rw [Array.repeat_val, getElem!_pos _ _ (by simp), List.getElem_replicate]; simp [Rime.le]
    · rw [if_neg (by simpa using c), if_neg c]
      refine spec_bind (coins_spec hX hl j) fun w hw => (spec_ok _).2 (.some ⟨⟨hv.y, ?_, hw⟩, vals⟩)
      refine ⟨by simp, by simp, by simp, by simp, by simp⟩
theorem put_attempt_spec (hX : Computes φ) (h : IsGroup x g) {p : pool.Pool} {a : Pool} (hp : IsPool g.τ p a) (j : U16)
    (pad : Slice U16) (out : alloc.vec.Vec U8) (lp : pad.val.length = 768) (bp : ∀ y ∈ nats pad.val, y < g.τ.row.m)
    (lo : out.val.length ≤ 2 ^ 20) : block.put_attempt x p j pad out ⦃ o out' => match attempt φ g a j.val (nats pad.val) with
      | none => o = none
      | some y => ∃ v, o = some v ∧ AreDrawn g.τ v.val y.1 ∧ bytes out'.val = bytes out.val ++ y.2 ∧ y.2.length ≤ 960 ⦄ := by
  have big := usize_big
  have hb := Row.h_bounds h.terms.row.1
  have ll := hp.links.1.length_eq
  have own : a.links.length = g.τ.own := hp.links.2.1
  have two : 1 ≤ g.τ.own ∧ g.τ.own ≤ 2 := by unfold Terms.own; split <;> omega
  unfold block.put_attempt block.put_attempt_loop0 attempt
  rw [mapM_places]
  refine span_loop stepsSize _ (fun i (z : alloc.vec.Vec keeper.Drawn × alloc.vec.Vec (alloc.vec.Vec (Array U32 256#usize))) =>
    ∃ l, (List.range i).mapM (fun m => draw φ g a.links[m]! a.toss j.val) = some l ∧ l.length = i ∧
      List.Forall₂ (fun y d => IsDrawn y d.1) z.1.val l ∧ List.Forall₂ (fun v d => IsValues g.τ.row v.val d.2) z.2.val l) _ _ _ _
    ⟨[], rfl, rfl, .nil, .nil⟩ ?_ ?_
  · rintro i it it' ⟨dr, im⟩ - hi e ⟨l, el, li, r1, r2⟩
    have hi : i.val < a.links.length := by simpa [ll] using hi
    have l1 := r1.length_eq; have l2 := r2.length_eq
    simp only [block.put_attempt_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ i (by omega)) fun y hy => spec_bind (group_draw_spec hX h (rel_get hp.links.1 hy) p.toss j) fun o ho => ?_
    rw [hp.names.2.2.1] at ho
    generalize d : draw φ g a.links[i.val]! a.toss j.val = u at ho
    cases ho with
    | none =>
      simp only [branch_none, bind_tc_ok, from_residual_eq]
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [somes_none el d hi]; rfl
    | @some v u hv =>
      obtain ⟨v1, v2⟩ := v
      simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by dsimp only at l1; omega)) fun dr' e1 =>
        spec_bind (alloc.vec.Vec.push_spec _ _ (by dsimp only at l2; omega)) fun im' e2 =>
        (spec_ok _).2 (.inl ⟨_, rfl, _, somes_succ el d, by simp [li], ?_, ?_⟩)
      · exact e1 ▸ rel_concat r1 hv.1
      · exact e2 ▸ rel_concat r2 hv.2
  rintro it it' ⟨dr, im⟩ e ⟨l, el, li, r1, r2⟩
  rw [show max (0#usize).val p.links.len.val = a.links.length by simp [ll]] at el li
  have l2 : im.val.length = l.length := r2.length_eq
  simp only [block.put_attempt_loop0.body, e, bind_tc_ok, half_w, wiped_new, lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => spec_bind (vec_at _ _ (by simp; omega)) fun w0 e0 => ?_
  step as ⟨n, en⟩
  refine spec_bind (vec_at _ n (by scalar_tac)) fun w1 e1 => ?_
  have k0 : IsValues g.τ.row w0.deref.val l.head!.2 := by
    rw [deref_val, show l.head! = l[0]! by cases l <;> rfl]; exact rel_get r2 e0
  have k1 : IsValues g.τ.row w1.deref.val l.getLast!.2 := by
    rw [deref_val, List.getLast!_eq_getElem!, show l.length - 1 = n.val by scalar_tac]; exact rel_get r2 e1
  refine spec_bind (code_spec h.terms.row _ p.at _ _ _ k0 k1 lz) fun s hs => ?_
  rw [h.terms.form, hp.places.2.2.1] at hs
  obtain ⟨s1, s2⟩ := partAt_shape h.terms.row.1 g.τ.form a.p l.head!.2 l.getLast!.2
  generalize eP : g.τ.row.partAt g.τ.form a.p l.head!.2 l.getLast!.2 = P at hs s1 s2
  have ls : s.val.length = 768 := by rw [← nats_length, hs, s1]
  have lq : (plus g.τ.row.m P (nats pad.val)).length = 768 := by rw [plus, List.length_zipWith, s1, nats_length, lp]; rfl
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U16 => nats v.val = plus g.τ.row.m P (nats pad.val)) ?_ fun v hv => ?_
  · unfold block.put_attempt_loop0_loop0
    refine index_loop _ (fun i (v : alloc.vec.Vec U16) => Filled v.val 768 i (fun m => (plus g.τ.row.m P (nats pad.val))[m]!) ∧
      ∀ m, i ≤ m → (v.val[m]!).val = P[m]!) _ _ _ _ (by simp) ⟨⟨ls, by simp⟩, fun m _ => by rw [← hs, nats_get]; rfl⟩ ?_ ?_
    · rintro i it it' v hi e ⟨f1, f2⟩
      have hi : i.val < 768 := hi
      simp only [block.put_attempt_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (vec_index v i (by rw [f1.1]; exact hi)) fun u hu => spec_bind (slice_index pad i (by omega)) fun t ht =>
        spec_bind (half_modulus h.terms.row) fun m em => ?_
      have eu : u.val = P[i.val]! := hu ▸ f2 _ le_rfl
      have bu : u.val < g.τ.row.m := eu ▸ s2 _ (by rw [getElem!_pos P _ (by omega)]; exact List.getElem_mem _)
      have bt : t.val < g.τ.row.m := bp _ (ht ▸ nats_mem (by omega))
      refine spec_bind (add_spec _ _ m (by simp; omega) (by omega)) fun d ed => spec_bind (vec_index_mut v i (by rw [f1.1]; exact hi)) ?_
      rintro ⟨_, back⟩ ⟨-, hback⟩
      have bd : d.val < m.val := ed ▸ Nat.mod_lt _ (by omega)
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hback]
      refine ⟨f1.set hi ?_, fun m hm => by rw [get_set _ _ _ _ (by rw [f1.1]; exact hi), if_neg (by omega)]; exact f2 m (by omega)⟩
      rw [cast16' d (by omega), ed, plus, zip_get _ _ _ (by omega) (by rw [nats_length]; omega), nats_get, ← ht, ← eu, em]; simp
    · rintro it it' v e ⟨f1, -⟩
      simp only [block.put_attempt_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨v, rfl, by rw [Filled.nats f1, ← lq, self_upTo]⟩
  refine spec_bind (put_half_spec h.terms.row _ out (by rw [Slice.length, deref_val, ← nats_length, hv, lq]) ?_ (by scalar_tac))
    fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
  · rw [deref_val, hv, plus]
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    rw [List.getElem_zipWith]; exact Nat.mod_lt _ (by omega)
  rw [el]
  refine ⟨dr, rfl, ⟨List.forall₂_map_right_iff.2 r1, by rw [List.length_map, li, own]⟩, ?_, ?_⟩
  · rw [ho, deref_val, hv, ← eP]
  · show (g.τ.row.enc _).length ≤ 960
    rw [eP, enc_length h.terms.row.1 lq]; omega
end Refine.Ogive
