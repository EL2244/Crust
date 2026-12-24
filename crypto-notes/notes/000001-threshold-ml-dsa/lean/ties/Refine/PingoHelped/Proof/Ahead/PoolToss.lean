import Refine.PingoHelped.Proof.Ahead.PoolOpen
import Refine.PingoHelped.Proof.Steps.Toss
import Refine.PingoHelped.Proof.Desk.Base
/-! # Helpers ahead: tags, Toss and Ready -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open ControlFlow
variable {Γ : Family} [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live)
include c

theorem tag_spec {z} (hz : IsSizes z Γ H.Z) (q a b : Place Γ) (x y w : Usize) (hx : x.val = q) (hy : y.val = a) (hw : w.val = b) (pid tr : Digest) :
    pool.tag (partsOf key) x pid y w tr ⦃ r => bytes r.val = H.tag (bytes pid.val) (bytes tr.val) q a b ⦄ := by
  have mx := c.c.words.max
  have o : nats (partsOf key).set.val = ofFn H.K.party := by rw [partsOf, deref_val]; exact c.c.isKey.set.2.2.1
  have ol : (partsOf key).set.val.length = Γ.row.T := by simpa using congrArg List.length o
  have og (p : Place Γ) (i : ℕ) (e : i = p) (hi : i < (partsOf key).set.val.length) : (partsOf key).set.val[i].val = H.K.party p := by
    subst e; simpa [nats] using List.getElem_of_eq o (i := p.val) (by simpa using hi)
  have la : y.val < (partsOf key).set.val.length := by rw [ol, hy]; exact a.2
  have lb : w.val < (partsOf key).set.val.length := by rw [ol, hw]; exact b.2
  unfold pool.tag
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (input_spec c.c.words pid _ (by simp)) fun u hu => ?_
  have eu : bytes u.val = input (bytes pid.val) [H.K.party a, H.K.party b] := by
    rw [hu, ← og a _ hy la, ← og b _ hw lb]; simp [nats, hi, hj]
  have lu : u.val.length = 68 := by simpa [input, two] using congrArg List.length eu
  step as ⟨v, hv⟩
  refine spec_bind (with_spec (c.rigged hz) (l := "pingo/helped-echo") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ q x hx _) fun s hs => ?_
  rw [deref_val, hv, bytes_append, eu, to_slice_val] at hs
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  step with Mldsa.squeeze_spec s _ hs as ⟨t', o', h1, h2, h3⟩
  rw [Glaze.back_val _ _ (by simpa using h1), h2]
  simp [Holder.tag]; rfl
omit [glaze_helped.Ext] c in
theorem tag_length (pid tr q a b) : (H.tag pid tr q a b).length = 32 := by simp [Holder.tag, Mldsa.read]

theorem add_tags_spec {z} (hz : IsSizes z Γ H.Z) (pid tr : Digest) (out : alloc.vec.Vec U8) (ho : out.val = []) :
    pool.add_tags (partsOf key) z.signers pid tr out ⦃ r => r.length ≤ 2 ^ 10 ∧
      bytes r.val = ((signing Γ).filter (· ≠ H.K.j)).flatMap fun a => H.tag (bytes pid.val) (bytes tr.val) a H.K.j a ⦄ := by
  have mx := c.c.words.max
  have f := c.c.facts
  have n := hz.2.2.2.2.2.1
  have pl := c.place
  unfold pool.add_tags pool.add_tags_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => v.val.length ≤ 32 * k ∧ bytes v.val =
    (((finRange _).take k).filter (· ≠ H.K.j)).flatMap fun a => H.tag (bytes pid.val) (bytes tr.val) a H.K.j a) _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · intro i it it' v hi e ⟨h1, h2⟩
    have iT : i.val < Γ.row.T := by omega
    simp only [pool.add_tags_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_succ_eq_append_getElem (by simpa using iT), List.getElem_finRange, List.filter_append, List.flatMap_append, ← h2]
    by_cases q : i.val = H.K.j
    · rw [if_neg (by simp [partsOf]; scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [Fin.ext_iff, q]⟩
    · rw [if_pos (by simp [partsOf]; scalar_tac)]
      refine spec_bind (tag_spec c hz ⟨i.val, iT⟩ H.K.j ⟨i.val, iT⟩ i _ i rfl pl rfl pid tr) fun a ha => ?_
      simp only [lift, bind_tc_ok]
      step as ⟨o, ho'⟩
      exact ⟨_, rfl, by simp [ho']; omega, by rw [ho', bytes_append, to_slice_val, ha]; simp [Fin.ext_iff, q]⟩
  · intro it it' v e ⟨h1, h2⟩
    simp only [pool.add_tags_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by show v.val.length ≤ _; omega, by rw [h2, signing, n]⟩

omit [glaze_helped.Ext] c in
theorem skip_eq (j : ℕ) : ∀ n, j < n → (range n).filter (· ≠ j) = (range (n - 1)).map fun m => if m < j then m else m + 1
  | n + 1, h => by
    rw [List.range_succ, List.filter_append]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | h
    · rw [List.filter_eq_self.2 fun m hm => by simpa using (List.mem_range.1 hm).ne]
      simpa using (List.map_congr_left fun m hm => if_pos (List.mem_range.1 hm)).trans (List.map_id' _) |>.symm
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [skip_eq j _ h, Nat.add_sub_cancel, Nat.add_sub_cancel, List.range_succ, List.map_append]
      simp [show ¬ n < j by omega, show n + 1 ≠ j by omega]
/-- The other place number m. -/
def other (j : Place Γ) (m : ℕ) : Place Γ := if h : (if m < j.val then m else m + 1) < Γ.row.T then ⟨_, h⟩ else j
omit [glaze_helped.Ext] c in
theorem others_eq (j : Place Γ) : (finRange _).filter (· ≠ j) = (range (Γ.row.T - 1)).map (other j) := by
  refine List.map_injective_iff.2 Fin.val_injective ?_
  rw [List.map_map, List.map_congr_left (g := fun m => if m < j.val then m else m + 1) fun m hm => by
    have := List.mem_range.1 hm
    rw [Function.comp, other, dif_pos (by split <;> omega)], ← skip_eq _ _ j.2, ← List.map_coe_finRange_eq_range, List.filter_map]
  congr 2; funext a; simp [Fin.ext_iff]

theorem tags_gap {z} (hz : IsSizes z Γ H.Z) (pid tr : Digest) (x : Slice U8) (hx : x.val.length = 32 * (Γ.row.T - 1)) :
    pool.gap (partsOf key) z.holders pid tr x ⦃ d => (d = 0#u8 ↔
      bytes x.val = ((finRange _).filter (· ≠ H.K.j)).flatMap fun q => H.tag (bytes pid.val) (bytes tr.val) q q H.K.j) ⦄ := by
  have mx := c.c.words.max
  have f := c.c.facts
  have n := hz.2.2.2.2.1
  have pl : (partsOf key).place.val = H.K.j := c.place
  have jT := H.K.j.2
  unfold pool.gap pool.gap_loop0
  step as ⟨t, ht⟩
  set g := fun q => H.tag (bytes pid.val) (bytes tr.val) q q H.K.j with hg
  have gl (k) : (((range k).map (other H.K.j)).flatMap g).length = 32 * k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append, ih]; simp [hg, tag_length]; ring
  refine index_loop _ (fun k (d : U8) => d = 0#u8 ↔ (bytes x.val).take (32 * k) = ((range k).map (other H.K.j)).flatMap g) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro m it it' d hm e hd
    simp only [pool.gap_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Pₘ := fun o : Usize => o.val = other H.K.j m.val) ?_ fun o ho => ?_
    · rw [other, dif_pos (by split <;> omega)]
      split
      · simp only [spec_ok]; rw [if_pos (by scalar_tac)]
      · step as ⟨o, ho⟩; rw [if_neg (by scalar_tac)]; exact ho
    refine spec_bind (tag_spec c hz _ _ H.K.j o o _ ho ho pl pid tr) fun a ha => ?_
    simp only [zeroize.Zeroizing.new, bind_tc_ok]
    refine spec_bind (Pₘ := fun d' : U8 => d' = 0#u8 ↔ d = 0#u8 ∧ ∀ i < 32, a.val[i]! = x.val[32 * m.val + i]!) ?_ fun d' hd' => ?_
    · unfold pool.gap_loop0_loop0
      refine index_loop _ (fun k (d' : U8) => d' = 0#u8 ↔ d = 0#u8 ∧ ∀ i < k, a.val[i]! = x.val[32 * m.val + i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro i it it' u hi e hu
        simp only [pool.gap_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
        have hi : i.val < 32 := hi
        step as ⟨v, hv⟩
        step as ⟨i2, h2⟩
        step as ⟨i3, h3⟩
        step as ⟨w, hw⟩
        refine ⟨_, rfl, ?_⟩
        have e1 : a.val[i.val]! = v := by rw [hv, getElem!_pos]
        have e2 : x.val[32 * m.val + i.val]! = w := by rw [hw, ← h2, ← h3, getElem!_pos]
        have z : (u ||| (v ^^^ w)) = 0#u8 ↔ u = 0#u8 ∧ v = w := by
          simp only [UScalar.eq_equiv_bv_eq, UScalar.bv_or, UScalar.bv_xor]; simp [BitVec.or_eq_zero_iff]
        rw [z, hu, Nat.forall_lt_succ_right, e1, e2, and_assoc]
      · intro it it' u e hu
        simp only [pool.gap_loop0_loop0.body, e, bind_tc_ok]
        exact ⟨_, rfl, hu⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hd', hd, List.range_succ, List.map_append, List.flatMap_append, Nat.mul_succ, List.take_add]
    simp only [List.map_singleton, List.flatMap_singleton]
    have l1 : ((bytes x.val).take (32 * m.val)).length = 32 * m.val := by rw [List.length_take, bytes_length]; omega
    have one : (∀ i < 32, a.val[i]! = x.val[32 * m.val + i]!) ↔ ((bytes x.val).drop (32 * m.val)).take 32 = g (other H.K.j m.val) := by
      rw [hg]; dsimp only
      rw [← ha, ← bytes_drop, ← bytes_take, bytes_inj]
      refine ⟨fun h => List.ext_getElem (by simp; omega) fun i h1 h2 => ?_, fun h i hi => ?_⟩
      · have hi : i < 32 := by simpa using h2
        have := h i hi
        rw [getElem!_pos a.val _ h2, getElem!_pos x.val _ (by omega)] at this
        simp [this]
      · rw [← h, getElem!_pos (List.take 32 _) _ (by simp; omega), getElem!_pos x.val _ (by omega)]; simp
    rw [one]
    exact ⟨fun h => by rw [h.1, h.2], fun h => List.append_inj h (l1.trans (gl _).symm)⟩
  · intro it it' d e hd
    simp only [pool.gap_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hd, others_eq, List.take_of_length_le (by rw [bytes_length]; omega), show t.val = Γ.row.T - 1 by omega]

omit [glaze_helped.Ext] c in
theorem roots_read (Z : Form) (b s : Bytes) : (∃ y, (within b (Z.readRoots Γ) s).run = some (.ok (y, s))) ∨
    (within b (Z.readRoots Γ) s).run = some (.error .Malformed) := by
  rw [run_within, Form.readRoots, run_bind, signed, run_bind, run_take]
  by_cases q : ((Refine.Pingo.Signer.kappaWidths Γ).sum + 7) / 8 ≤ b.length
  swap
  · rw [if_neg q]; exact .inr rfl
  simp only [if_pos q, run_orElse, Option.bind_eq_bind, Option.bind_some]
  cases getSigned _ _
  · exact .inr rfl
  simp only [Option.elim_some, run_bind, run_take, Option.bind_eq_bind, Option.bind_some]
  by_cases q2 : 64 * Z.series ≤ (b.drop (((Refine.Pingo.Signer.kappaWidths Γ).sum + 7) / 8)).length
  swap
  · rw [if_neg q2]; exact .inr rfl
  simp only [if_pos q2, run_pure, Option.map_some]
  split
  exacts [.inl ⟨_, rfl⟩, .inr rfl]

theorem read_all_spec {z} (hz : IsSizes z Γ H.Z) (l : Slice (alloc.vec.Vec U8)) (s : Bytes) : Runs (pool.read_all key z l)
    ((owned l.val).mapM (within · (H.Z.readRoots Γ)) s).run (Res fun a y => List.Forall₂ (IsRoots H.Z) a.val y.1 ∧ y.1.length = l.length ∧ y.2 = s) := by
  have big : l.val.length ≤ Usize.max := l.property
  let I (k : ℕ) (x : alloc.vec.Vec glaze_helped.ahead.Roots × Bool) : Prop := x.1.val.length ≤ k ∧
    let y := (((owned l.val).take k).mapM (within · (H.Z.readRoots Γ)) s).run
    if x.2 then ∃ ys, y = some (.ok (ys, s)) ∧ List.Forall₂ (IsRoots H.Z) x.1.val ys ∧ ys.length = k else y = some (.error .Malformed)
  have lp : pool.read_all_loop ⟨0#usize, l.len⟩ key z l (alloc.vec.Vec.with_capacity _ l.len) true ⦃ r => I l.val.length r ⦄ := by
    unfold pool.read_all_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], [], rfl, .nil, rfl⟩ ?_ ?_
    · rintro k it it' ⟨out, fine⟩ hk e ⟨h1, h2⟩
      have kl : k.val < l.val.length := by simpa using hk
      simp only [pool.read_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, arc_deref]
      step as ⟨v, hv⟩
      have rd := read_roots_spec c.c.words c.row hz (alloc.vec.Vec.deref v) s
      rw [deref_val] at rd
      have cut : (((owned l.val).take (k.val + 1)).mapM (within · (H.Z.readRoots Γ)) s).run =
          (((owned l.val).take k.val).mapM (within · (H.Z.readRoots Γ)) s).run >>= fun
            | .ok y => ((within (bytes v.val) (H.Z.readRoots Γ) >>= fun a => pure (y.1 ++ [a]) : P _) y.2).run
            | .error e => some (.error e) := by
        rw [owned_take _ _ kl, List.mapM_append, run_bind, ← hv]; simp
        congr 1; funext y; cases y <;> rfl
      dsimp only at h1 h2
      rcases roots_read (Γ := Γ) H.Z (bytes v.val) s with ⟨y, q⟩ | q <;> rw [q] at rd <;> refine spec_bind rd fun r hr => ?_ <;>
        rcases r with r | r <;> first | exact hr.elim | skip
      · step as ⟨o, ho⟩
        refine ⟨_, rfl, by simp [ho]; omega, ?_⟩
        dsimp only
        rw [cut]
        cases fine
        · rw [if_neg (by simp)] at h2 ⊢; rw [h2]; rfl
        · obtain ⟨ys, g1, g2, g3⟩ := h2
          refine ⟨ys ++ [y], by rw [g1]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [run_bind, q]; rfl, ?_, by simp [g3]⟩
          rw [ho]; exact List.rel_append g2 (.cons hr.1 .nil)
      · refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, ?_⟩
        dsimp only
        rw [cut, if_neg (by simp)]
        cases fine
        · rw [if_neg (by simp)] at h2; rw [h2]; rfl
        · obtain ⟨ys, g1, -⟩ := h2
          rw [g1]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [run_bind, q]; rfl
    · rintro it it' ⟨out, fine⟩ e h
      simp only [pool.read_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact ⟨_, rfl, by simpa using h⟩
  obtain ⟨⟨out, fine⟩, e, -, h⟩ := spec_imp_exists lp
  unfold pool.read_all
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  rw [List.take_of_length_le (by simp [owned])] at h
  cases fine
  · rw [if_neg (by simp)] at h ⊢; rw [h]; exact Runs.ok rfl
  · obtain ⟨ys, g1, g2, g3⟩ := h
    rw [if_pos rfl, g1]; exact Runs.ok ⟨g2, g3, rfl⟩

theorem toss_point_spec (lst : Digest) : seeds.Seeds.common key.seeds (Rust.toStr "pingo/toss") lst.to_slice ⦃ f =>
    Is f (Γ.places.point (fun U => drawF (H.K.ofSet "pingo/toss" (bytes lst.val) U) 0) H.K.j) ⦄ := by
  have := (masked c.c.laws c.c.words _ _ _ _ _ _ _ c.c.isKey.group.row.2.2 c.c.isKey.seeds _ "pingo/toss" lst.to_slice (Std.Array.empty U8).to_slice
    0#usize (named' _ (by simp)) (by simp) (by simp [List.eq_nil_of_length_eq_zero (show (Std.Array.empty U8).val.length = 0 by simp)])
    (by simp) (by simp)).2.2
  simpa [element, place, Signer.ofSet] using this

variable {p s} (h : Stands key H O live p s)
include h
theorem toss_step (x : Slice U8) : Runs (pool.Pool.toss p x) (Holder.pooling H.toss (bytes x.val) s) (Gave (Stands key H O live)) := by
  obtain ⟨hk, hz, hs⟩ := h
  have en : Stands key H O live { p with stage := .Ended } .ended := ⟨hk, hz, trivial⟩
  unfold pool.Pool.toss
  cases e : p.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at hs <;> cases s <;>
    first | exact hs.elim | exact gave_err en _ | skip
  rename_i q own y _
  obtain ⟨hr, rfl, ho⟩ := hs
  have r0 := (hr [] []).1
  have fin (dg : Digest) (roots) (m) (hm : List.Forall₂ (IsRoots H.Z) roots.val m) (lm : Signs H.rig → m.length = Γ.row.active) : (do
      let lst ← glaze_helped.ahead.list q.pid dg
      let f ← seeds.Seeds.common key.seeds (Rust.toStr "pingo/toss") lst.to_slice
      let point ← ct.open field.Fe.Insts.CoreMarkerCopy f
      let a ← field.Fe.encode point
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 a.to_slice
      ok (core.result.Result.Ok v, ({ p with stage := .Tossed q (lst, point) roots } : pool.Pool))) ⦃ r =>
      let lst := listName y.pid (bytes dg.val); let t := Γ.places.point (fun U => drawF (H.K.ofSet "pingo/toss" lst U) 0) H.K.j
      Gave (Stands key H O live) r (.ok (putF t), .tossed y lst t m) ⦄ := by
    refine spec_bind (list_spec c.c.words q.pid dg) fun lst hl => ?_
    refine spec_bind (toss_point_spec c lst) fun f hf => ?_
    simp only [ct.open, bind_tc_ok]
    refine spec_bind (Pingo.encode_spec f hf.1) fun a ha => ?_
    rw [r0] at hl
    rw [hl] at hf
    simp only [to_vec_eq, bind_tc_ok, spec_ok]
    exact ⟨by show bytes _ = _; rw [← hf.2, ← ha]; simp, hk, hz, hr, hl, hf, hm, lm⟩
  simp only [arc_deref, bind_tc_ok, hk, lift]
  refine Runs.step (spec_mono (reader_new_spec x) fun r ⟨_, h0⟩ => ?_)
  rw [signs_spec c (q := { p with stage := .Ended }) hk hz, bind_tc_ok, Holder.pooling, Holder.toss, Option.map_eq_bind]
  by_cases g : Signs H.rig
  · obtain ⟨_, -, l1, l2⟩ := spec_imp_exists (sizes_spec c.c.words c.row hz).2.2.2.2.2.2.1
    have lo : own.val.length < 2 ^ 30 := by have := ho g; rw [bytes_length] at this; omega
    simp only [g, decide_true, if_true, run_bind, bind_assoc, Option.bind_eq_bind, Option.bind_assoc]
    have rd := listed_reads c.c.words c.row hz H key.place c.place g (alloc.vec.Vec.deref own) (by simp; omega) h0
    rw [deref_val] at rd
    refine rd.bind (fun u r2 m s2 _ ⟨b1, b2, b4⟩ b3 _ => ?_) fun e r2 _ => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact gave_err en _
    subst b1
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done, Option.bind_some]
    refine Runs.step (spec_mono (done_spec b3) ?_)
    rintro _ rfl
    split
    swap
    · simp only [branch_err, bind_tc_ok, residual_err]; exact gave_err en _
    simp only [branch_ok, bind_tc_ok, Option.bind_assoc]
    have ra := read_all_spec c hz (alloc.vec.Vec.deref u) s2
    rw [deref_val] at ra
    refine Runs.bind ra ?_
    rintro (a | a) (v | v) - hv <;> first | exact hv.elim | skip
    swap
    · cases (show a = v from hv)
      simp only [branch_err, bind_tc_ok, residual_err]; exact gave_err en _
    simp only [branch_ok, bind_tc_ok]
    refine Runs.step (spec_mono (Pingo.list_spec q.pid (alloc.vec.Vec.deref u) fun w hw => ?_) fun dg hd => ?_)
    · have := b4 (bytes w.val) (List.mem_map_of_mem (by simpa using hw))
      simp at this ⊢; omega
    have := fin dg a v.1 hv.1 fun _ => by rw [hv.2.1, ← b2]; simp [owned]
    rw [hd, deref_val, r0] at this
    exact Runs.some this
  · simp only [g, decide_false, Bool.false_eq_true, if_false, run_bind, bind_assoc, Option.bind_eq_bind, Option.bind_assoc]
    refine (array_reads h0 64#usize).bind (fun u r2 m s2 _ b1 b3 _ => ?_) fun e r2 _ => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact gave_err en _
    subst b1
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done, Option.bind_some]
    refine Runs.step (spec_mono (done_spec b3) ?_)
    rintro _ rfl
    split
    swap
    · simp only [branch_err, bind_tc_ok, residual_err]; exact gave_err en _
    simp only [branch_ok, bind_tc_ok]
    exact Runs.some (fin u _ [] .nil fun q => absurd q g)

theorem ready_step (x : Slice U8) : Runs (pool.Pool.ready p x) (Holder.pooling H.ready (bytes x.val) s)
    (fun r y => Res (fun _ b => b = []) r.1 y.1 ∧ Stands key H O live r.2 y.2) := by
  obtain ⟨hk, hz, hs⟩ := h
  have en : Stands key H O live { p with stage := .Ended } .ended := ⟨hk, hz, trivial⟩
  have f := c.c.facts
  have mx := c.c.words.max
  have n := hz.2.2.2.2.1
  unfold pool.Pool.ready
  cases e : p.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at hs <;> cases s <;>
    first | exact hs.elim | exact Runs.ok ⟨rfl, en⟩ | skip
  rename_i q y
  simp only [arc_deref, bind_tc_ok, hk, Holder.pooling, Holder.ready, run_bind, run_get, run_need, Option.bind_eq_bind, Option.bind_some, bytes_length, parts_eq']
  refine Runs.step ?_; step as ⟨a, ha⟩
  refine Runs.step ?_; step as ⟨i, hi⟩
  by_cases g : x.val.length = 32 * (Γ.row.T - 1)
  swap
  · rw [if_pos (by simp; scalar_tac), if_neg g]; exact Runs.ok ⟨rfl, en⟩
  rw [if_neg (by simp; scalar_tac), if_pos g]
  refine Runs.step (spec_mono (tags_gap c hz q.pool.pid q.tr x g) fun d hd => ?_)
  rw [hs.2.1.1, hs.2.2.1] at hd
  simp only [core.hint.black_box, ct.open, bind_tc_ok, run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  by_cases g2 : d = 0#u8
  · rw [if_neg (by simp [g2]), if_pos (hd.1 g2)]; exact Runs.ok ⟨rfl, hk, hz, hs⟩
  · rw [if_pos (by simpa using g2), if_neg (mt hd.2 g2)]; exact Runs.ok ⟨rfl, en⟩

end Refine.PingoHelped.Ahead
