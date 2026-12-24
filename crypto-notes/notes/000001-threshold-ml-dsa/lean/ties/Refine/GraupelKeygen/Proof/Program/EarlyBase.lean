import Refine.GraupelKeygen.Proof.Program.Rows
import Refine.GraupelKeygen.Proof.Program.Gadgets
import Refine.GraupelKeygen.Proof.Program.Points
/-! # Small steps of rounds 4 and 5 -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program.Early
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
open graupel_keygen (draws.places.MAIN draws.places.OPENING draws.places.LOCK_KEY draws.places.LOCK_KEYS draws.places.OK
  draws.places.G draws.places.G_OK)

variable {R : Prog.Run} {p p' : program.Program} {ls ms : List Line} {h c d n : ℕ} {u : program.Wires} {X : ℕ → Val}

theorem main_val : draws.places.MAIN.val = 61440 := by unfold draws.places.MAIN; rfl
theorem opening_val : draws.places.OPENING.val = 15360 := by unfold draws.places.OPENING; rfl
theorem lock_key_val : draws.places.LOCK_KEY.val = 960 := by unfold draws.places.LOCK_KEY; rfl
theorem lock_keys_val : draws.places.LOCK_KEYS.val = 5 := by unfold draws.places.LOCK_KEYS; rfl
theorem row_val : graupel_keygen.slots.ROW.val = 256 := by unfold graupel_keygen.slots.ROW; rfl
theorem points_val : graupel_keygen.slots.POINTS.val = 119 := by unfold graupel_keygen.slots.POINTS; rfl
theorem stride_val : graupel_keygen.program.STRIDE.val = 16 := by unfold graupel_keygen.program.STRIDE; rfl
theorem candidates_val : graupel_keygen.program.CANDIDATES.val = 6 := by unfold graupel_keygen.program.CANDIDATES; rfl
theorem bits_val : graupel_keygen.program.CANDIDATE_BITS.val = 44 := by unfold graupel_keygen.program.CANDIDATE_BITS; rfl
theorem ok_val : draws.places.OK ⦃ r => r.start.val = 122880 ∧ r.end.val = 138240 ⦄ := by
  unfold draws.places.OK
  refine spec_bind (Pl.mul_is (n := 122880) (by simp [main_val]) (by norm_num)) fun a ha => ?_
  refine spec_bind (Pl.mul_is (n := 122880) (by simp [main_val]) (by norm_num)) fun b hb => ?_
  refine spec_bind (Pl.add_is (n := 138240) (by rw [hb, opening_val]) (by norm_num)) fun e he => ?_
  exact spec.ret ⟨ha, he⟩
theorem g_val : draws.places.G ⦃ r => r.start.val = 138240 ∧ r.end.val = 143040 ⦄ := by
  unfold draws.places.G
  refine spec_bind ok_val fun a ha => spec_bind ok_val fun b hb => ?_
  refine spec_bind (Pl.mul_is (n := 4800) (by rw [lock_keys_val, lock_key_val]) (by norm_num)) fun i hi => ?_
  refine spec_bind (Pl.add_is (n := 143040) (by rw [hb.2, hi]) (by norm_num)) fun e he => ?_
  exact spec.ret ⟨ha.2, he⟩
theorem g_ok_val : draws.places.G_OK ⦃ r => r.start.val = 143040 ⦄ := by
  unfold draws.places.G_OK
  refine spec_bind g_val fun a ha => spec_bind g_val fun b hb => ?_
  refine spec_bind (Pl.mul_is (n := 76800) (by rw [lock_keys_val, opening_val]) (by norm_num)) fun i hi => ?_
  refine spec_bind (Pl.add_is (n := 219840) (by rw [hb.2, hi]) (by norm_num)) fun e he => ?_
  exact spec.ret ha.2
theorem lock_products_val : graupel_keygen.program.LOCK_PRODUCTS ⦃ r => r.val = 30464 ⦄ := by
  unfold graupel_keygen.program.LOCK_PRODUCTS
  exact Pl.mul_is (by rw [points_val, row_val]) (by norm_num)

theorem pre (e : ls = order.take ls.length) : ls <+: order := e ▸ List.take_prefix _ _
theorem prefix_step {f : ℕ → Line} {j : ℕ} (hp : ls ++ (List.range n).map f <+: order) (hj : j < n) :
    ls ++ (List.range j).map f ++ [f j] <+: order := by
  refine List.IsPrefix.trans ?_ hp
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n from hj)
  rw [List.range_add, List.map_append, List.range_succ, List.map_append, ← List.append_assoc, ← List.append_assoc]
  exact List.prefix_append _ _
theorem go_of {ns : List Line} {c' : ℕ} (l : Later R p p') (s : St R p' ns h c') (e : ns = ls ++ ms) (hc : c' ≤ c + d) :
    Go R p p' ls ms h c d := ⟨l, (e ▸ s).weaken hc⟩
theorem quiet (s : St R p ls h c) (q : Quiet R p p' d) : St R p' ls h (c + d) := (s.quiet q).st0
theorem thin_mono {t j} (a : ThinIs R p t j) (l : Later R p p') : ThinIs R p' t j :=
  ⟨a.sources.mono l, a.masks.mono l, a.inverses.mono l⟩
variable {v : List program.Wires} {len : ℕ} {Z : ℕ → ℕ → Val}
theorem each_push {w} (a : Each R p v n len Z) (hw : Has R p w len (Z n)) : Each R p (v ++ [w]) (n + 1) len Z := by
  refine ⟨by simp [a.1], fun k hk => ?_⟩
  rw [Pl.bang_push, a.1]
  split_ifs with e
  · exact e ▸ hw
  · exact a.2 k (by omega)
theorem each_rdy (a : Each R p v n len Z) (r : AllRdy p v) (l : Later R p p') {k : ℕ} (hk : k < n) :
    Has R p' v[k]! len (Z k) ∧ Rdys p' v[k]! :=
  ⟨(a.2 k hk).mono l, (r _ (by rw [getElem!_pos v k (a.1 ▸ hk)]; exact List.getElem_mem _)).mono (a.2 k hk).valid l⟩
theorem rdys_of_none (w : p.waiting.val = []) (u) : Rdys p u := fun _ _ => rdy_of_none w _
theorem all_mono (a : Each R p v n len Z) (r : AllRdy p v) (l : Later R p p') : AllRdy p' v := fun w hw => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  have := (each_rdy a r l (a.1 ▸ hk)).2
  rwa [getElem!_pos v k hk] at this
theorem all_rdy (a : Each R p v n len Z) (w : p.waiting.val = []) (l : Later R p p') : AllRdy p' v :=
  all_mono a (fun u _ => rdys_of_none w u) l
theorem secret_ok {V} {i : ℕ} (hi : i < 15360) : okey V i = secret V (122880 + i) := by
  unfold secret
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem secret_g {V} {i : ℕ} (hi : i < 4800) : lockKey V i = secret V (138240 + i) := by
  unfold secret
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem secret_lock {V} {j i : ℕ} (hj : j < 5) (hi : i < 15360) : lockOk V j i = secret V (143040 + 15360 * j + i) := by
  unfold secret
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (143040 + 15360 * j + i - 143040) / 15360 = j by omega, show (143040 + 15360 * j + i - 143040) % 15360 = i by omega]
theorem array_some {α : Type} {N : Usize} (x : Array α N) {i : Usize} {a : α} (e : x.val[i.val]? = some a) :
    Array.index_usize x i ⦃ y => y = a ⦄ := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact spec_mono (Array.index_usize_spec x i (by first | exact lt | simpa using lt)) fun _ e => by first | exact e | simpa using e

variable [graupel_keygen.Ext]
theorem has_slice (g : Formed R p) (a : Has R p u n X) {s e : Usize} (hs : s.val ≤ e.val) (he : e.val ≤ n) :
    u.slice s e ⦃ r => Has R p r (e.val - s.val) (fun i => X (s.val + i)) ∧ (Rdys p u → Rdys p r) ⦄ :=
  spec_mono (slice_spec g a.valid hs (a.len ▸ he)) fun r ⟨b, _⟩ => ⟨b.has fun i hi => a.den _ (by omega), fun y i hi => by
    rw [b.len] at hi; rw [b.wire i hi]; exact y _ (by rw [a.len]; omega)⟩
theorem at_slice (g : Formed R p) {f : ℕ → ℕ} (a : At p u n f) {s e : Usize} (hs : s.val ≤ e.val) (he : e.val ≤ n) :
    u.slice s e ⦃ r => At p r (e.val - s.val) fun i => f (s.val + i) ⦄ :=
  spec_mono (slice_spec g a.valid hs (a.len ▸ he)) fun r ⟨b, _⟩ => b.congr fun i hi => a.wire _ (by omega)
theorem has_at (g : Formed R p) (a : Has R p u n X) {i : Usize} (hi : i.val < n) :
    p.at u i ⦃ w => Is R p w (X i) ∧ (Rdys p u → Rdy p w.val) ⦄ :=
  spec_mono (at_spec g a.valid (a.len ▸ hi)) fun w ⟨e, lt⟩ => ⟨⟨lt, e ▸ a.den i hi⟩, fun r => e ▸ r i (a.len ▸ hi)⟩
theorem list_is (g : Good R p) {l : Slice U32} (len : l.val.length = n)
    (a : ∀ i < n, Is R p l.val[i]! (X i) ∧ Rdy p l.val[i]!.val) (room : Room p (n + 1)) :
    p.list l ⦃ y => Quiet R p y.2 (n + 1) ∧ Has R y.2 y.1 n X ∧ Rdys y.2 y.1 ⦄ := by
  subst len
  refine spec_mono (list_spec g (fun w hw => ?_) room) fun y ⟨q, b⟩ =>
    ⟨q, b.has fun i hi => ((a i hi).1.mono q.toLater).2, fun i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have := (a i hi).1.1
    rwa [getElem!_pos l.val i hi] at this
  · rw [b.len] at hi; rw [b.wire i hi]; exact q.toLater.rdy _ (a i hi).1.1 (a i hi).2
theorem concat_points (g : Good R p) {w : alloc.vec.Vec program.Wires}
    (a : Each R p w.val 119 256 fun k t => smallPoints X (256 * k + t)) (r : AllRdy p w.val) (room : Room p 30465) :
    p.concat w.deref ⦃ y => Quiet R p y.2 30465 ∧ Has R y.2 y.1 30464 (smallPoints X) ∧ Rdys y.2 y.1 ⦄ :=
  spec_mono (concat_each g (v := w.deref) (n := 119) (len := 256) (Z := fun k t => smallPoints X (256 * k + t)) (by first | exact a | simpa using a) room) fun y ⟨q, b, e⟩ =>
    ⟨q, Has.congr (n := 30464) b fun i _ => by simp only [Nat.div_add_mod], e (by first | exact r | simpa using r)⟩
theorem spread_spec (g : Good R p) (a : Has R p u 960 X) (rdy : Rdys p u) (room : Room p 15363) :
    graupel_keygen.program.spread p u ⦃ y => Quiet R p y.2 15363 ∧
      Has R y.2 y.1 15360 (fun i => if i % 256 < 16 then X (16 * (i / 256) + i % 256) else 0) ∧ Rdys y.2 y.1 ⦄ := by
  unfold graupel_keygen.program.spread
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (sum_spec g (n := 0) (x := fun _ => 0) (A := fun _ => 0) (by simp) (fun i hi => absurd hi (Nat.not_lt_zero _))
    (by unfold Room at room ⊢; omega)) ?_
  rintro ⟨z, p2⟩ ⟨q, hz, -, rz⟩
  have hz : Is R p2 z 0 := by simpa using hz
  have rz : Rdy p2 z.val := rz fun i hi => absurd hi (Nat.not_lt_zero _)
  have a2 := a.mono q.toLater
  have r2 := rdy.mono a.valid q.toLater
  unfold graupel_keygen.program.spread_loop
  refine spec_bind (push_loop (fun (w : U32) (x : Val) => Is R p2 w x ∧ Rdy p2 w.val) (fun v : alloc.vec.Vec U32 => v.val)
    (fun i : Fin 15360 => if i.val % 256 < 16 then X (16 * (i.val / 256) + i.val % 256) else 0) _ opening_val rfl
    (fun i it it' v hi e hv => ?_) fun it it' v e => ?_) fun v hv => ?_
  · simp only [graupel_keygen.program.spread_loop.body, e, bind_tc_ok]
    refine spec_bind (Pl.div_is row_val (by norm_num)) fun k hk => spec_bind (Pl.rem_is row_val (by norm_num)) fun m hm => ?_
    have hv : v.val.length = i.val := hv
    refine Pl.ite_spec (fun lt => ?_) fun ge => ?_
    · have lt : m.val < 16 := stride_val ▸ lt
      refine spec_bind (Pl.mul_is (n := 16 * k.val) (by rw [stride_val]) (by omega)) fun i1 h1 => ?_
      refine spec_bind (Pl.add_is (n := 16 * k.val + m.val) (by rw [h1]) (by omega)) fun i2 h2 => ?_
      refine spec_bind (has_at q.good.toFormed a2 (by omega)) fun w hw => ?_
      refine spec_bind (Pl.push_is _ _ (by omega)) fun v' h' => spec.ret ⟨v', w, rfl, h', ?_, hw.2 r2⟩
      rw [if_pos (by omega), ← hk, ← hm, ← h2]; exact hw.1
    · have ge : ¬ m.val < 16 := stride_val ▸ ge
      refine spec_bind (Pl.push_is _ _ (by omega)) fun v' h' => spec.ret ⟨v', z, rfl, h', ?_, rz⟩
      rw [if_neg (by omega)]; exact hz
  · simp only [graupel_keygen.program.spread_loop.body, e, bind_tc_ok]; rfl
  · have := q.size
    refine spec_mono (list_is q.good (l := v.deref) (n := 15360) (by simpa using hv.1) (fun i hi => by simpa using hv.2 ⟨i, hi⟩ hi)
      (by unfold Room at room ⊢; omega)) fun y ⟨q', b⟩ => ⟨(q.trans q').weaken (by omega) (by simp), b⟩
theorem product_masks_spec (g : Formed R p) {x : graupel_keygen.program.Secrets}
    (a : At p x.products.val[0]! 153728 (twin · 0) ∧ At p x.products.val[1]! 153728 (twin · 1)) {first count : Usize}
    (hf : first.val + count.val ≤ 153728) : graupel_keygen.program.Secrets.product_masks x first count ⦃ y =>
      At p y.val[0]! count.val (fun i => twin (first.val + i) 0) ∧ At p y.val[1]! count.val fun i => twin (first.val + i) 1 ⦄ := by
  unfold graupel_keygen.program.Secrets.product_masks
  refine spec_bind (Pl.array_at _ (by decide)) ?_
  rintro _ rfl
  refine spec_bind (Pl.add_is rfl (by omega)) fun i hi => ?_
  refine spec_bind (at_slice g (show At p x.products.val[(0#usize).val]! 153728 (twin · 0) from a.1) (by omega) (by omega)) fun w hw => ?_
  refine spec_bind (Pl.array_at _ (by decide)) ?_
  rintro _ rfl
  refine spec_bind (Pl.add_is rfl (by omega)) fun j hj => ?_
  refine spec_bind (at_slice g (show At p x.products.val[(1#usize).val]! 153728 (twin · 1) from a.2) (by omega) (by omega)) fun w' hw' => ?_
  rw [hi, Nat.add_sub_cancel_left] at hw
  rw [hj, Nat.add_sub_cancel_left] at hw'
  exact spec.ret ⟨hw, hw'⟩
end Refine.GraupelKeygen.Program.Early
