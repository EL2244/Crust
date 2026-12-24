import Refine.GlazeLasting.Proof.Setup.Forms
import Refine.GlazeLasting.Proof.Setup.Shape
import Refine.MoulinUnaided.Proof.Program.Keep
/-! # The shares that step 1 hands over -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup.Prg
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_lasting Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Holding)
variable {a : Ask}

theorem before : ∀ N < 33, ∀ l < N, ∑ i ∈ range l, (N - 1 - i) = l * (2 * N - l - 1) / 2 ∧ ∑ i ∈ range l, (N - 1 - i) + (N - 1 - l) ≤ N * (N - 1) / 2 := by
  decide +kernel
/-- A slot of a pair lies in a group of the layout. -/
theorem grouped_eq (fit : a.Fits) {j h s : ℕ} (hj : j < a.N) (hh : h < a.N) (ne : j ≠ h) (hs : s < 54) :
    ∃ g < a.groups, ∃ r < 16384, ∀ c, a.grouped j h s c = 16384 * (14 + 9 * g + c) + r := by
  have := (before a.N (by have := fit.2.2.2; omega) (min j h) (by omega)).2
  exact ⟨_, by unfold Ask.groups; omega, _, Nat.mod_lt _ (by norm_num), fun _ => rfl⟩
theorem grouped_lt (fit : a.Fits) {j h s c : ℕ} (hj : j < a.N) (hh : h < a.N) (ne : j ≠ h) (hs : s < 54) (hc : c < 9) : a.grouped j h s c < 16384 * a.ciphertexts := by
  obtain ⟨g, hg, r, hr, e⟩ := grouped_eq fit hj hh ne hs
  rw [e, Ask.ciphertexts]; omega
theorem grouped_joins (fit : a.Fits) {j h s u t : ℕ} (hj : j < a.N) (hh : h < a.N) (ne : j ≠ h) (hs : s < 54) (hu : u < 4) (ht : t < 5) :
    let x := a.grouped j h s u; let y := a.grouped j h s (4 + t)
    Joins a.pairs (a.pairs.idxOf (x / 16384, y / 16384)) x y ∧ a.product x y < oneOf a := by
  obtain ⟨g, hg, r, hr, e⟩ := grouped_eq fit hj hh ne hs
  refine joins fit (by rw [e, e]; omega) ?_
  rw [e, e, show (16384 * (14 + 9 * g + u) + r) / 16384 = 14 + 9 * g + u by omega, show (16384 * (14 + 9 * g + (4 + t)) + r) / 16384 = 14 + 9 * g + (4 + t) by omega]
  exact mem_group hg hu ht
theorem handOver_lt (fit : a.Fits) {h : ℕ} (hh : h < a.N) : ∀ w ∈ a.handOver h, w < oneOf a := by
  intro w hw
  obtain ⟨j, hj, m⟩ := List.mem_flatMap.1 hw
  obtain ⟨ne, lt⟩ := mem_others.1 hj
  have up {x} (e : x < 16384 * a.ciphertexts) : x < oneOf a := by unfold oneOf; omega
  split at m
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    have := List.mem_range.1 hx
    exact up (grouped_lt fit hh lt ne.symm (by omega) (by omega))
  rcases List.mem_append.1 m with m | m <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m <;> have := List.mem_range.1 hx
  · exact up (grouped_lt fit hh lt ne.symm (by omega) (by omega))
  · exact (grouped_joins fit hh lt ne.symm (by omega) (by omega) (by omega)).2
theorem handOver_length (h : ℕ) : (a.handOver h).length = a.handed h := by
  rw [Ask.handOver, List.length_flatMap, Ask.handed]
  exact congrArg List.sum (List.map_congr_left fun j _ => by unfold handedFor; split <;> simp)

variable [X : glaze_lasting.Ext] {s : setup.shape.Shape} (hs : ShapeIs s a) {R : Prog.Run} {p : moulin_mpc.program.Program} (g : Good R p)
  (hL : Prog.LayoutIs p.layout a.ciphertexts a.pairs a.shown)
include hs
theorem grouped_spec (j h t c : Usize) (hj : j.val < a.N) (hh : h.val < a.N) (ne : j.val ≠ h.val) (ht : t.val < 54) (hc : c.val < 9) :
    s.grouped j h t c ⦃ r => r.val = a.grouped j.val h.val t.val c.val ⦄ := by
  have := big32
  have sv := slots_val
  obtain ⟨-, -, n, fit⟩ := id hs
  have N := fit.2.2.2
  unfold setup.shape.Shape.grouped
  refine spec_bind (Pₘ := fun x : Usize × Usize => x.1.val = min j.val h.val ∧ x.2.val = max j.val h.val) (by split <;> simp <;> scalar_tac) ?_
  rintro ⟨l, u⟩ ⟨el, eu⟩
  dsimp only at el eu
  have lu : l.val < u.val ∧ u.val < a.N := by omega
  obtain ⟨b1, b2⟩ := before a.N (by omega) l.val (by omega)
  have b3 := (groups_le fit).1
  have b4 : l.val * (2 * a.N - l.val - 1) ≤ 32 * 64 := Nat.mul_le_mul (by omega) (by omega)
  unfold Ask.grouped
  rw [← el, ← eu, b1]
  simp only [uncurry_apply_pair]
  step as ⟨i0, e0⟩; step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
  have e2 : i2.val = 2 * a.N - l.val - 1 := by omega
  refine spec_bind (Usize.mul_spec (by rw [e2]; omega)) fun i3 e3 => ?_
  rw [e2] at e3
  generalize l.val * (2 * a.N - l.val - 1) = m at b4 e3
  clear b1 b2 e0 e1 e2
  step*
  all_goals scalar_tac

include g hL
omit hs in
theorem share_at {w : Usize} (fit : a.Fits) (hw : w.val < oneOf a) {out : alloc.vec.Vec U64} (ho : out.val.length < 2 ^ 20) {β} {k : _ → Result β} {post}
    (next : ∀ v : alloc.vec.Vec U64, (∀ y, Holding out.val y → Holding v.val (y ++ [R.σ w.val])) → k v ⦃ post ⦄) :
    (do let x ← program.Wire.slot w
        let f ← moulin_mpc.program.Program.share p x
        let v ← moulin_core.secret.SecretVec.push moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f
        k v) ⦃ post ⦄ := by
  have := big32
  have := sizes fit
  have one : oneAt p = oneOf a := by rw [oneAt, oneOf, hL.cts_eq, ← hL.pairs_eq, List.length_map]
  refine spec_bind (slot_spec (by omega)) fun x ex => spec_bind (share_base g (by omega)) fun f ef => spec_bind (secret_push _ out f (by omega)) fun v ev => next v fun y hy => ?_
  rw [ev, Holding, List.map_append, ← show _ = _ from hy, ← ex]
  simp [nats, show f.val = _ from ef]
omit hs g hL X in
/-- A loop that pushes the share at the place w x in turn x. -/
theorem push_shares {β : Type} (body : Span × alloc.vec.Vec U64 → Result (ControlFlow (Span × alloc.vec.Vec U64) β)) (n : Usize) (w : ℕ → Fp) (fin : alloc.vec.Vec U64 → β)
    (out : alloc.vec.Vec U64) {y} (h0 : Holding out.val y) (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec U64), i.val < n.val → nextOf it = ok (some i, it') →
      v.val.length = y.length + i.val → body (it, v) ⦃ r => ∃ v', r = .cont (it', v') ∧ ∀ z, Holding v.val z → Holding v'.val (z ++ [w i.val]) ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (.done (fin v))) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => ∃ v, r = fin v ∧ Holding v.val (y ++ (List.range n.val).map w) ⦄ := by
  refine index_loop body (fun k v => Holding v.val (y ++ (List.range k).map w)) _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
  · intro i it it' v hi nx h
    refine spec_mono (hs i it it' v hi nx (by simpa using h.size_eq)) ?_
    rintro _ ⟨v', rfl, e⟩
    exact ⟨_, rfl, by rw [List.range_succ, List.map_append, ← List.append_assoc]; exact e _ h⟩
  · intro it it' v nx h
    rw [hd it it' v nx]
    exact (spec_ok _).2 ⟨_, rfl, v, rfl, h⟩

theorem handed_call (h : Usize) (hh : h.val < a.N) : setup.program.handed s p h ⦃ r => Holding r.val ((a.handOver h.val).map R.σ) ⦄ := by
  have := big32
  have wv := wide_val
  have bv := base_val
  obtain ⟨-, -, n, fit⟩ := id hs
  have N := fit.2.2.2
  have up {x} (e : x < 16384 * a.ciphertexts) : x < oneOf a := by unfold oneOf; omega
  unfold setup.program.handed setup.program.handed_loop0
  refine spec_bind (handed_spec hs h) fun _ _ => ?_
  simp only [moulin_core.secret.Secret.new, bind_tc_ok]
  let part (j : ℕ) : List ℕ := if Grows h.val j then (List.range 270).map fun x => a.grouped h.val j (x / 5) (4 + x % 5)
    else (List.range 216).map (fun t => a.grouped h.val j (t / 4) (t % 4)) ++
      (List.range 1080).map fun x => a.product (a.grouped h.val j (x / 5 / 4) (x / 5 % 4)) (a.grouped h.val j (x / 5 / 4) (4 + x % 5))
  refine index_loop _ (fun k (x : moulin_mpc.program.Program × alloc.vec.Vec U64) => x.1 = p ∧ Holding x.2.val ((((List.range k).erase h.val).flatMap part).map R.σ) ∧
    x.2.val.length ≤ 1296 * k) _ _ _ _ (by simp) ⟨rfl, rfl, by simp⟩ ?_ ?_
  swap
  · rintro it it' ⟨_, v⟩ nx ⟨rfl, hv, -⟩
    simp only [setup.program.handed_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [n] at hv; exact hv⟩
  rintro j it it' ⟨p', v⟩ hj nx ⟨e, hv, lv⟩
  obtain rfl : p = p' := Eq.symm e
  dsimp only at hv lv
  have hj : j.val < a.N := n ▸ hj
  simp only [setup.program.handed_loop0.body, nx, bind_tc_ok, uncurry_apply_pair, erase_succ]
  by_cases c : j = h
  · simp only [c, bne_self_eq_false, Bool.false_eq_true, if_false, if_true, List.append_nil]
    exact (spec_ok _).2 ⟨_, rfl, rfl, c ▸ hv, by dsimp only; rw [← c]; omega⟩
  have ne : h.val ≠ j.val := fun e => c (UScalar.eq_of_val_eq e.symm)
  have ly := hv.size_eq
  simp only [bne_iff_ne.2 c, if_true, if_neg ne.symm, List.flatMap_append, List.map_append, List.flatMap_singleton]
  refine spec_bind (shape_grows h j) fun b hb => ?_
  cases b with
  | true =>
    rw [if_pos rfl, show part j.val = _ from if_pos (hb.1 rfl), List.map_map]
    refine spec_bind (Usize.mul_spec (by rw [wv, bv]; omega)) fun i2 e2 => spec_bind (Usize.div_spec _ (by simp)) fun i3 e3 => ?_
    have e3 : i3.val = 270 := by rw [e3, e2, wv, bv]; rfl
    refine spec_bind (push_shares _ i3 (fun x => R.σ (a.grouped h.val j.val (x / 5) (4 + x % 5))) id v hv (fun x it it' u hx nx lu => ?_)
      fun it it' u nx => by simp only [setup.program.handed_loop0_loop0.body, nx, bind_tc_ok]; rfl) ?_
    · simp only [setup.program.handed_loop0_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (Usize.div_spec _ (by omega)) fun q eq => spec_bind (Usize.rem_spec _ (by omega)) fun r er => ?_
      rw [wv] at eq er
      refine spec_bind (Usize.add_spec (by show 4 + _ ≤ _; omega)) fun t et => ?_
      have et : t.val = 4 + x.val % 5 := er ▸ et
      refine spec_bind (grouped_spec hs h j q t hh hj ne (by omega) (by omega)) fun z ez => ?_
      rw [eq, et] at ez
      exact share_at g hL fit (ez ▸ up (grouped_lt fit hh hj ne (by omega) (by omega))) (by omega) fun v' e => (spec_ok _).2 ⟨_, rfl, ez ▸ e⟩
    rintro _ ⟨u, rfl, hu⟩
    rw [e3] at hu
    exact (spec_ok _).2 ⟨_, rfl, rfl, hu, by have := hu.size_eq; simp at this ly ⊢; omega⟩
  | false =>
    rw [if_neg (by simp), show part j.val = _ from if_neg (by simpa using hb), List.map_append, List.map_map, List.map_map, ← List.append_assoc]
    refine spec_bind (push_shares _ params.BASE (fun x => R.σ (a.grouped h.val j.val (x / 4) (x % 4))) id v hv (fun x it it' u hx nx lu => ?_)
      fun it it' u nx => by simp only [setup.program.handed_loop0_loop1.body, nx, bind_tc_ok]; rfl) ?_
    · simp only [setup.program.handed_loop0_loop1.body, nx, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (Usize.div_spec _ (by simp)) fun q eq => spec_bind (Usize.rem_spec _ (by simp)) fun r er => ?_
      have eq : q.val = x.val / 4 := eq
      have er : r.val = x.val % 4 := er
      refine spec_bind (grouped_spec hs h j q r hh hj ne (by omega) (by omega)) fun z ez => ?_
      rw [eq, er] at ez
      exact share_at g hL fit (ez ▸ up (grouped_lt fit hh hj ne (by omega) (by omega))) (by omega) fun v' e => (spec_ok _).2 ⟨_, rfl, ez ▸ e⟩
    rintro u ⟨u0, e0, hu⟩
    obtain rfl : u = u0 := e0
    rw [bv] at hu
    have lu' := hu.size_eq
    refine spec_bind (Usize.mul_spec (by rw [wv, bv]; omega)) fun i2 e2 => ?_
    have e2 : i2.val = 1080 := by rw [e2, wv, bv]
    refine spec_bind (push_shares _ i2 (fun x => R.σ (a.product (a.grouped h.val j.val (x / 5 / 4) (x / 5 % 4)) (a.grouped h.val j.val (x / 5 / 4) (4 + x % 5)))) (p, ·) u hu
      (fun x it it' u hx nx lu => ?_) fun it it' u nx => by simp only [setup.program.handed_loop0_loop2.body, nx, bind_tc_ok]; rfl) ?_
    · simp only [setup.program.handed_loop0_loop2.body, nx, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (Usize.div_spec _ (by omega)) fun q eq => spec_bind (Usize.div_spec _ (by simp)) fun q1 e1 => spec_bind (Usize.div_spec _ (by omega)) fun q' eq' =>
        spec_bind (Usize.rem_spec _ (by simp)) fun r er => ?_
      rw [wv] at eq eq'
      have e1 : q1.val = x.val / 5 / 4 := eq ▸ e1
      have er : r.val = x.val / 5 % 4 := eq' ▸ er
      refine spec_bind (grouped_spec hs h j q1 r hh hj ne (by omega) (by omega)) fun z ez => spec_bind (Usize.rem_spec _ (by omega)) fun r' er' => ?_
      rw [wv] at er'
      refine spec_bind (Usize.add_spec (by show 4 + _ ≤ _; omega)) fun t et => ?_
      have et : t.val = 4 + x.val % 5 := er' ▸ et
      refine spec_bind (grouped_spec hs h j q1 t hh hj ne (by omega) (by omega)) fun z' ez' => ?_
      rw [e1, er] at ez; rw [e1, et] at ez'
      obtain ⟨jn, lt⟩ := grouped_joins fit hh hj ne (s := x.val / 5 / 4) (u := x.val / 5 % 4) (t := x.val % 5) (by omega) (by omega) (by omega)
      rw [← ez, ← ez'] at jn lt ⊢
      refine spec_bind (Prog.product_spec hL jn) fun pl ep => ?_
      have ep : pl.val = a.product z.val z'.val := ep
      exact share_at g hL fit (ep ▸ lt) (by simp at lu ly; omega) fun v' e => (spec_ok _).2 ⟨_, rfl, ep ▸ e⟩
    rintro _ ⟨u', rfl, hu'⟩
    rw [e2] at hu'
    exact (spec_ok _).2 ⟨_, rfl, rfl, hu', by have := hu'.size_eq; simp at this ly ⊢; omega⟩

end Refine.GlazeLasting.Setup.Prg
