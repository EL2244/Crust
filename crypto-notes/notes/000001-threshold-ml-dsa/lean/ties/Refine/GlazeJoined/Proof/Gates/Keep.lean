import Refine.GlazeJoined.Proof.Gates.Levels
import Refine.MoulinUnaided.Proof.Program.Waits
/-! # The shares that a party keeps, and the links -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.JoinedGates.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_joined Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.Joined.OnEngine
open _root_.Glaze.Game.Joined.OnEngine.Sign _root_.Glaze.Game.Joined.OnEngine.Fresh

variable [X : glaze_joined.Ext] {r : Request} {R : Prog.Run} {p : program.Program} {g : gates.Gates} {h c : ℕ}
omit X in
theorem mask_lt (F : Fits r) {k} (hk : k < r.A) : k < 16384 * cts r := addr_mask (r := r) k ▸ addr_lt F hk (x := mask) trivial
theorem masks_spec (C : Core r g) : g.masks ⦃ v => nats v.deref.val = (List.range r.A).map id ⦄ := by
  have := few C.placed.fits; have A := C.placed.attempts
  unfold gates.Gates.masks gates.Gates.masks_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range k).map id) _ _ _ _ (by simp) rfl (fun k it it' v hk e hv => ?_)
    fun it it' v e hv => ?_ <;> simp only [gates.Gates.masks_loop.body, place.Placement.mask, e, bind_tc_ok, bind_assoc]
  · refine spec_bind (Pl.div_is (d := 4) rfl (by omega)) fun a ha => spec_bind (Pl.rem_is (d := 4) rfl (by omega)) fun b hb => ?_
    refine spec_bind (Pl.mul_is (n := 4 * (k.val / 4)) (by rw [ha]; rfl) (by omega)) fun d hd => spec_bind (Pl.add_is (n := k.val) (by omega) (by omega)) fun x hx => ?_
    exact spec_bind (Pl.push_is _ _ (by rw [Pl.nats_len hv]; omega)) fun v' e' => spec.ret ⟨v', rfl, e' ▸ Pl.nats_push hv hx⟩
  · exact spec.ret ⟨_, rfl, by simpa [A] using hv⟩
omit X in
theorem column_at (lam : Columns) {i j : ℕ} (hi : i < 4) (hj : j < 4) : Glaze.fp lam.val[i]!.val[j]! = (columnsOf lam).getD (4 * i + j) 0 := by
  have four {α : Type} (x : Std.Array α 4#usize) : ∃ b c d e, x.val = [b, c, d, e] := List.length_eq_four.1 (by simp)
  obtain ⟨a0, a1, a2, a3, e⟩ := four lam
  obtain ⟨_, _, _, _, e0⟩ := four a0; obtain ⟨_, _, _, _, e1⟩ := four a1; obtain ⟨_, _, _, _, e2⟩ := four a2; obtain ⟨_, _, _, _, e3⟩ := four a3
  interval_cases i <;> interval_cases j <;> simp [columnsOf, e, e0, e1, e2, e3]
/-- The word of the proofs' field holds v. -/
def Moved (a : glaze_proof.field.Fp) (v : Fp) : Prop := Glaze.Canon a ∧ Glaze.fp a = v
omit X in
theorem moved_spec {x : U64} {v : Fp} (h : Word x v) {β} {f : glaze_proof.field.Fp → Result β} {Q} (hf : ∀ y, Moved y v → f y ⦃ Q ⦄) :
    (do let i ← moulin_core.field.Fp.value x; let y ← glaze_proof.field.Fp.new i; f y) ⦃ Q ⦄ := by
  rw [fp_value, bind_tc_ok]
  exact spec_bind (Glaze.new_spec x) fun y e => hf y ⟨e.1, by rw [e.2, h, ZMod.natCast_zmod_val]⟩
variable (C : Core r g) (st : St r R p (order r) h c) (E : Lanes r R p g.e (·.E r.n r.far r.w)) (rdy : Rdys p g.e)
include C st E rdy
theorem keep_spec : gates.Gates.keep g p ⦃ y => y.e.val.map Glaze.fp = (List.range r.A).map (fun k => val r ((wires r R.vals k).E r.n r.far r.w) R.σ) ∧
    y.mu.val.map Glaze.fourOf = (List.range r.G).map (fun q (j : Fin 4) => -R.σ (4 * q + j)) ∧
    GlazeJoined.Words (y.e.val ++ y.mu.val.flatMap (·.val)) ⦄ := by
  have F := C.placed.fits; have := few F; have A : r.A = 4 * r.G := rfl
  unfold gates.Gates.keep gates.kept gates.kept_loop0 gates.kept_loop1
  refine spec_bind (masks_spec C) fun m hm => ?_
  have len : m.deref.len.val = r.A := Pl.nats_len hm
  refine spec_bind (Pl.div_is (d := 4) rfl (by omega)) fun _ _ => spec_bind (Pₘ := fun v => v.val.map Glaze.fp =
    (List.range r.A).map (fun k => val r ((wires r R.vals k).E r.n r.far r.w) R.σ) ∧ ∀ x ∈ v.val, Glaze.Canon x) ?_ fun u hu => ?_
  · refine index_loop _ (fun n (v : alloc.vec.Vec glaze_proof.field.Fp) => v.val.map Glaze.fp =
      (List.range n).map (fun k => val r ((wires r R.vals k).E r.n r.far r.w) R.σ) ∧ ∀ x ∈ v.val, Glaze.Canon x) _ _ _ _ (by simp) ⟨rfl, nofun⟩
      (fun k it it' v hk e hv => ?_) fun it it' v e hv => ?_ <;> simp only [gates.kept_loop0.body, e, bind_tc_ok]
    · rw [len] at hk
      have lv : v.val.length = k.val := by simpa using congrArg List.length hv.1
      refine spec_bind (at_spec st.good.toFormed E.valid (E.len ▸ hk)) fun w hw => ?_
      refine spec_bind (share_spec st.good ⟨hw.2, hw.1 ▸ E.den _ hk⟩ (hw.1 ▸ rdy _ (E.len ▸ hk))) fun x hx => moved_spec hx fun y hy => ?_
      refine spec_bind (Pl.push_is _ _ (by omega)) fun v' e' => spec.ret ⟨v', rfl, ?_, fun z hz => ?_⟩
      · rw [e', List.map_append, hv.1, List.range_succ, List.map_append, List.map_singleton, hy.2]; rfl
      · exact (List.mem_append.1 (e' ▸ hz)).elim (hv.2 z) fun q => List.mem_singleton.1 q ▸ hy.1
    · exact spec.ret ⟨_, rfl, len ▸ hv⟩
  refine spec_bind (Pl.div_is (d := 4) rfl (by omega)) fun n hn => spec_bind (Pₘ := fun v => v.val.map Glaze.fourOf =
    (List.range r.G).map (fun q (j : Fin 4) => -R.σ (4 * q + j)) ∧ ∀ x ∈ v.val, ∀ y ∈ x.val, Glaze.Canon y) ?_ fun v hv => spec.ret ⟨hu.1, hv.1, fun x hx =>
      (List.mem_append.1 hx).elim (hu.2 x) fun q => let ⟨a, ha, hx⟩ := List.mem_flatMap.1 q; hv.2 a ha x hx⟩
  replace hn : n.val = r.G := by rw [hn, len]; omega
  refine index_loop _ (fun n (v : alloc.vec.Vec (Std.Array glaze_proof.field.Fp 4#usize)) => v.val.map Glaze.fourOf =
    (List.range n).map (fun q (j : Fin 4) => -R.σ (4 * q + j)) ∧ ∀ x ∈ v.val, ∀ y ∈ x.val, Glaze.Canon y) _ _ _ _ (by simp) ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
    (fun q it it' v hq e hv => ?_) fun it it' v e hv => ?_ <;> simp only [gates.kept_loop1.body, e, bind_tc_ok]
  swap
  · exact spec.ret ⟨_, rfl, hn ▸ hv⟩
  have lv : v.val.length = q.val := by simpa using congrArg List.length hv.1
  refine spec_bind (Pₘ := fun z => ∀ j < 4, Moved z.val[j]! (-R.σ (4 * q.val + j))) ?_ fun z hz => ?_
  · unfold gates.kept_loop1_loop0
    refine index_loop _ (fun n (z : Std.Array glaze_proof.field.Fp 4#usize) => ∀ j < n, Moved z.val[j]! (-R.σ (4 * q.val + j))) _ _ _ _ (by simp) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun j it it' z hj e hz => ?_) fun it it' z e hz => ?_ <;> simp only [gates.kept_loop1_loop0.body, e, bind_tc_ok]
    · have hj : j.val < 4 := hj
      refine spec_bind (Pl.mul_is (n := 4 * q.val) rfl (by omega)) fun a ha => spec_bind (Pl.add_is (n := 4 * q.val + j.val) (by rw [ha]) (by omega)) fun b hb => ?_
      refine spec_bind (Pl.nats_slice_at hm (by omega)) fun x hx => spec_bind (slot_spec (by rw [hx, id]; omega)) fun w hw => ?_
      have base := st.good.den_base (w := w.val) (by have := mask_lt F (k := b.val) (by omega); rw [st.one, oneOf, hw, hx, id]; omega)
      refine spec_bind (share_spec st.good ⟨base.2.2, base.1⟩ base.2.1) fun y hy => moved_spec hy fun u hu => spec_bind (Glaze.neg_spec u hu.1) fun u' hu' => ?_
      step as ⟨z', ez⟩
      refine ⟨_, rfl, fun t ht => ?_⟩
      rw [ez, Std.Array.set_val_eq, get_set]
      split_ifs with c
      · exact ⟨hu'.1, by rw [hu'.2, hu.2, hw, hx, id, hb, c.1]; rfl⟩
      · exact hz t (by simp at c; omega)
    · exact spec.ret ⟨_, rfl, hz⟩
  refine spec_bind (Pl.push_is _ _ (by omega)) fun v' e' => spec.ret ⟨v', rfl, ?_, fun a ha y hy => ?_⟩
  · rw [e', List.map_append, hv.1, List.range_succ, List.map_append]
    refine congrArg (_ ++ [·]) (funext fun j => ?_)
    beta_reduce
    rw [← (hz j j.2).2, Glaze.fourOf, getElem!_pos z.val _ (by simp)]
    simp [Glaze.four]
  · rcases List.mem_append.1 (e' ▸ ha) with q | q
    · exact hv.2 a q y hy
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_singleton.1 q ▸ hy)
      have := (hz i (by simpa using hi)).1
      rwa [getElem!_pos z.val i hi] at this
theorem links_spec (hc : c + 2 ^ 24 < 2 ^ 31) (lam : Columns) (hl : GlazeJoined.Words (lam.val.flatMap (·.val))) :
    gates.Gates.links g p lam ⦃ q => ∃ d m, Step R p q d ((r.links (squares r R.vals) (told r R.vals) (columnsOf lam)).map (val r)) m ⦄ := by
  have F := C.placed.fits; have := few F; have A : r.A = 4 * r.G := rfl; have pos := F.1
  let W := wires r R.vals
  let Y (j k : ℕ) : Val := ∑ i ∈ range 4, (columnsOf lam).getD (4 * i + j) 0 • val r ((W (4 * k + i)).E r.n r.far r.w) - cell (4 * k + j)
  unfold gates.Gates.links gates.linked gates.linked_loop0 gates.linked_loop1
  refine spec_bind (masks_spec C) fun m hm => spec_bind (Pl.div_is (d := 4) rfl (by omega)) fun n hn => ?_
  replace hn : n.val = r.G := by rw [hn, show m.deref.len.val = r.A from Pl.nats_len hm]; omega
  let By (q : program.Program) (v : List program.Wires) (k : ℕ) : Prop := v.length = k ∧ ∀ i < k,
    Has R q v[i]! r.G (fun j => val r ((W (4 * j + i)).E r.n r.far r.w)) ∧ Rdys q v[i]!
  refine spec_bind (Pₘ := fun y => Quiet R p y.1 (2 ^ 18 * 4) ∧ By y.1 y.2.val 4) ?_ ?_
  · refine index_loop _ (fun k (y : program.Program × alloc.vec.Vec program.Wires) => Quiet R p y.1 (2 ^ 18 * k) ∧ By y.1 y.2.val k) _ _ _ _ (by simp)
      ⟨Step.refl st.good, rfl, nofun⟩ ?_ ?_
    · rintro i it it' ⟨p1, v⟩ hi e ⟨q, lv, hv⟩
      have hi : i.val < 4 := hi
      have E1 := E.mono q.toLater
      simp only [gates.linked_loop0.body, e, bind_tc_ok]
      refine spec_bind (stride_spec q.good E1.valid (fun _ => by rw [E1.len, hn]; simp; omega) ((st.after q).room (by omega))) ?_
      rintro ⟨w, p2⟩ ⟨q2, hw⟩
      rw [hn] at q2 hw
      have inside (j) (hj : j < r.G) : i.val + (4#usize).val * j < g.e.len.val := by rw [E1.len]; simp; omega
      refine spec_bind (Pl.push_is _ _ (by dsimp only at lv; omega)) fun v' e' => spec.ret ⟨_, rfl, Quiet.then q q2 (by omega), by simp [e', lv], fun j hj => ?_⟩
      dsimp only at lv ⊢
      rw [e', Pl.bang_push, lv]
      split_ifs with c
      · refine ⟨hw.has fun k hk => (q2.den _ (E1.valid.below _ (inside k hk))).trans ((E1.den _ (E1.len ▸ inside k hk)).trans ?_), fun k hk => ?_⟩
        · rw [c, add_comm]; rfl
        · rw [hw.wire k (hw.len ▸ hk)]
          exact q2.rdy _ (E1.valid.below _ (inside k (hw.len ▸ hk))) (rdy.mono E.valid q.toLater _ (inside k (hw.len ▸ hk)))
      · exact ⟨(hv j (by omega)).1.mono q2.toLater, (hv j (by omega)).2.mono (hv j (by omega)).1.valid q2.toLater⟩
    · rintro it it' ⟨p1, v⟩ e h
      simp only [gates.linked_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, h⟩
  rintro ⟨p1, v⟩ ⟨q1, lv, hv⟩
  dsimp only at q1 lv hv
  have s1 := st.after q1
  refine spec_bind (Pₘ := fun y => Step R p1 y.1 (2 ^ 20 * 4) [] {s | s % 4 < 4} ∧ y.2.val.length = 4 ∧ ∀ j < 4, Has R y.1 y.2.val[j]! r.G (Y j) ∧ Rdys y.1 y.2.val[j]!)
    ?_ ?_
  · refine index_loop _ (fun k (y : program.Program × alloc.vec.Vec program.Wires) => Step R p1 y.1 (2 ^ 20 * k) [] {s | s % 4 < k} ∧ y.2.val.length = k ∧
      ∀ j < k, Has R y.1 y.2.val[j]! r.G (Y j) ∧ Rdys y.1 y.2.val[j]!) _ _ _ _ (by simp) ⟨(Step.refl s1.good).weaken le_rfl (by simp), rfl, nofun⟩ ?_ ?_
    swap
    · rintro it it' ⟨p2, u⟩ e h
      simp only [gates.linked_loop1.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, h⟩
    rintro j it it' ⟨p2, u⟩ hj e ⟨q2, lu, hu⟩
    have hj : j.val < 4 := hj
    have sz : size p2 + 2 ^ 21 < 2 ^ 31 := by have := q2.size; have := s1.size; dsimp only at *; omega
    dsimp only at q2 lu hu
    simp only [gates.linked_loop1.body, gates.linked_loop1_loop0, gates.linked_loop1_loop1, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun l => l.val.length = 4 ∧ ∀ i < 4, l.val[i]!.wires = v.val[i]! ∧
      Scales R p2 l.val[i]!.factor 0 r.G fun _ => (columnsOf lam).getD (4 * i + j.val) 0) ?_ fun l ⟨ll, hl'⟩ => ?_
    · refine index_loop _ (fun k (l : alloc.vec.Vec program.Input) => l.val.length = k ∧ ∀ i < k, l.val[i]!.wires = v.val[i]! ∧
        Scales R p2 l.val[i]!.factor 0 r.G fun _ => (columnsOf lam).getD (4 * i + j.val) 0) _ _ _ _ (by simp) ⟨rfl, nofun⟩
        (fun i it it' l hi e h => ?_) fun it it' l e h => ?_ <;> simp only [gates.linked_loop1_loop0.body, e, bind_tc_ok, Std.lift]
      swap
      · exact spec.ret ⟨_, rfl, h⟩
      have hi : i.val < 4 := hi
      refine spec_bind (Pl.array_at _ hi) fun a ha => spec_bind (Pl.array_at _ hj) fun f hf => ?_
      have mem : f ∈ lam.val.flatMap (·.val) := List.mem_flatMap.2 ⟨a, ha ▸ getElem!_pos lam.val i.val (by simpa) ▸ List.getElem_mem _,
        hf ▸ getElem!_pos a.val j.val (by simpa) ▸ List.getElem_mem _⟩
      have can : Glaze.Canon f := hl f mem
      have ef : Glaze.fp f = (columnsOf lam).getD (4 * i.val + j.val) 0 := by rw [hf, ha]; exact column_at lam hi hj
      refine spec_bind (Glaze.to_u64_spec f can) fun t ht => spec_bind (signed (ht ▸ (ZMod.val_lt _).trans (by decide))) fun x hx => ?_
      rw [ht, ef] at hx
      refine spec_bind (factor_number R p2 0 r.G (hx.congr (ZMod.natCast_zmod_val _))) fun y hy => ?_
      refine spec_bind (Pl.vec_at _ (by omega)) fun w hw => spec_bind (Pl.push_is _ _ (by omega)) fun l' e' => spec.ret ⟨_, rfl, by simp [e', h.1], fun k hk => ?_⟩
      rw [e', Pl.bang_push, h.1]
      split_ifs with c
      exacts [c ▸ ⟨hw, hy⟩, h.2 k (by omega)]
    refine spec_bind (slot_loop (A := n) (a := fun k => 4 * k + j.val) (fun k => do let i ← 4#usize * k; let i ← i + j; m.deref.index_usize i) (fun k hk =>
      spec_bind (Pl.mul_is (n := 4 * k.val) rfl (by omega)) fun a ha => spec_bind (Pl.add_is (n := 4 * k.val + j.val) (by rw [ha]) (by omega)) fun b hb =>
        spec_mono (Pl.nats_slice_at hm (by omega)) fun _ e => e.trans hb) (fun k hk => by omega) (by omega) _
      (fun _ _ _ _ e => by simp only [gates.linked_loop1_loop1.body, e, bind_tc_ok, bind_assoc]; rfl) fun _ _ _ e => by
        simp only [gates.linked_loop1_loop1.body, e, bind_tc_ok]; rfl) fun z hz => ?_
    rw [hn] at hz
    have dl : l.deref.val = l.val := by simp
    have dz : z.deref.val = z.val := by simp
    refine spec_bind (lanes_spec q2.good (inputs := l.deref) (dl ▸ ll) (by decide) (n := r.G) (Nat.zero_le _) (fun i hi => by
      rw [dl, (hl' i hi).1]; exact ⟨(hv i hi).1.mono q2.toLater, (hl' i hi).2⟩) (by unfold Prog.Room; omega)) ?_
    rintro ⟨s, p3⟩ ⟨q3, hs, -, -, rs⟩
    replace rs := rs (Nat.zero_le _) fun i hi => by rw [dl, (hl' i hi).1]; exact (hv i hi).2.mono (hv i hi).1.valid q2.toLater
    have lay : p3.layout.ciphertexts.val = cts r := by rw [q3.layout, q2.layout]; exact s1.layout.cts_eq
    have lt (k) (hk : k < r.G) : 4 * k + j.val < 16384 * cts r := mask_lt F (by omega)
    have z3 := q3.size
    refine spec_bind (list_spec q3.good (l := z.deref) (fun w hw => ?_) (by rw [dz, Pl.nats_len hz]; unfold Prog.Room; dsimp only at *; omega)) ?_
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (dz ▸ hw)
      have := Pl.nats_at hz (Pl.nats_len hz ▸ hi); have := lt i (Pl.nats_len hz ▸ hi)
      have := (q3.good.den_base le_rfl).2.2
      rw [getElem!_pos z.val i hi, oneAt, lay] at *; omega
    rintro ⟨w, p4⟩ ⟨q4, hw⟩
    rw [dz, Pl.nats_len hz] at q4 hw
    have z4 := q4.size
    have un : Unused p4 w r.G fun k => 4 * k + j.val := by
      refine ⟨hw.congr fun i hi => Pl.nats_at hz hi, fun i hi => by rw [q4.layout, lay]; exact lt i hi, fun i hi u => ?_, fun _ _ _ _ e => by omega⟩
      rcases (q4.used _ u).elim (fun u => (q3.used _ u).elim (q2.used _) nofun) nofun with u | u
      · obtain ⟨y, hy, e⟩ := s1.used _ u
        obtain ⟨⟨t, ht⟩, hk⟩ := (mem_order F).1 hy
        rw [← addr_mask (r := r) (4 * i + j.val)] at e
        exact masks_mask ((addr_inj F (x := mask) (by omega) hk trivial ht.used e).2 ▸ ht)
      · have : (4 * i + j.val) % 4 < j.val := u
        omega
    refine spec_bind (less_masks_spec q4.good (hs.mono q4.toLater) un (by unfold Prog.Room; dsimp only at *; omega)) ?_
    rintro ⟨x, p5⟩ ⟨q5, hx, rx⟩
    have l25 := q3.toLater.trans (q4.toLater.trans q5.toLater)
    refine spec_bind (Pl.push_is _ _ (by omega)) fun u' e' => spec.ret ⟨_, rfl, ?_, by simp [e', lu], fun k hk => ?_⟩
    · refine (q2.trans ((q3.trans q4).trans q5)).weaken (by omega) ?_
      rintro s (h | (h | h) | ⟨i, -, rfl⟩)
      exacts [Nat.lt_succ_of_lt h, h.elim, h.elim, show (4 * i + j.val) % 4 < j.val + 1 by omega]
    · dsimp only
      rw [e', Pl.bang_push, lu]
      split_ifs with c
      exacts [c ▸ ⟨hx, rx (rs.mono hs.valid q4.toLater)⟩, ⟨(hu k (by omega)).1.mono l25, (hu k (by omega)).2.mono (hu k (by omega)).1.valid l25⟩]
  rintro ⟨p2, u⟩ ⟨q2, lu, hu⟩
  have du : u.deref.val = u.val := by simp
  refine spec_bind (open_zipped_spec q2.good (vs := u.deref) (du ▸ lu) (by decide) (du ▸ hu)
    (by have := q2.size; have := s1.size; unfold Prog.Room; dsimp only at *; omega)) ?_
  rintro ⟨_, p3⟩ ⟨q3, -⟩
  refine spec.ret ⟨_, _, Eq.mp (congrArg (Step R p p3 _ · _) ?_) ((q1.trans q2).trans q3)⟩
  rw [Request.links, List.map_map, A, mul_comm r.G]
  refine List.map_congr_left fun k hk => ?_
  have hk : k < r.A := List.mem_range.1 hk
  simp only [Function.comp, map_sub, map_sum, map_smul, Y, W, Nat.div_add_mod, mul_comm (k / 4)]
  exact congrArg₂ _ rfl ((addr_mask (r := r) k ▸ val_x F hk (x := mask) trivial :).symm)
end Refine.JoinedGates.Prog
