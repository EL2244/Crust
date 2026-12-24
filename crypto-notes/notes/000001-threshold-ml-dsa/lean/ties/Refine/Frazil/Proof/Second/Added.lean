import Refine.Frazil.Proof.Second.Values
/-! # The replies plus the masks -/
noncomputable section
namespace Refine.Frazil.Second.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.fixed (Moved Layout Masks Mover Host)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp RedP)
open Refine.Frazil.Proof Refine.Frazil.Proof.Keys
open seed_engine.program (Wire Public)
open seed_engine.run (Run)
open Keygen (size Takes Shows residuesIn Hold)
open Keygen.Proof (public_residues_spec shows_spec residues_get residues_fit)
variable [X : Ext]

/-- The replies to the first k pieces. -/
def heard (l : Layout) (r : Run) (k : ℕ) : List ℕ := (l.key.val.take k).flatMap fun w => nats (residuesIn r.store.publics.val[w.2.val]?)
/-- Lane s holds the replies so far plus its masks. -/
def Filled (x : Masks) (y : List ℕ) (s : ℕ) (v : alloc.vec.Vec U32) : Prop := v.val.length = 1280 ∧
  (nats v.val).take y.length = residues y.length fun i => ((nats x.long.val.val)[1280 * (s + 1) + i]! + y[i]! : Fq)
omit X in
theorem residues_add {M a b : ℕ} (f : ℕ → ZMod M) : residues (a + b) f = residues a f ++ residues b fun i => f (a + i) := by
  simp [residues, List.range_add]
theorem add_key (W : Words64) (M : Mover) {p : Profile} (h : Tabled p) {x : Masks} {r : Run} (m : Moved) (hl : Laid p M.layout) (hr : Replied p M.layout r)
    (n11 : m.lanes.val.length ≤ 11) (hx : x.long.val.val.length = (1 + m.lanes.val.length) * 1280 ∧ ∀ y ∈ x.long.val.val, y.val < q)
    (hm : ∀ v ∈ m.lanes.val, v.val.length = 1280) :
    Mover.add_loop0 ⟨0#usize, p.n⟩ M p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards p.levers x r m
      ⦃ a b o => a = M ∧ b = x ∧ o = { m with lanes := o.lanes } ∧ o.lanes.val.length = m.lanes.val.length ∧ (heard M.layout r p.n.val).length = 1280 ∧
        ∀ v ∈ o.lanes.val.zipIdx, Filled x (heard M.layout r p.n.val) v.2 v.1 ⦄ := by
  unfold Mover.add_loop0
  refine index_loop _ (fun k (o : Moved) => o = { m with lanes := o.lanes } ∧ o.lanes.val.length = m.lanes.val.length ∧
    (heard M.layout r k).length = cut p 1280 k ∧ ∀ v ∈ o.lanes.val.zipIdx, Filled x (heard M.layout r k) v.2 v.1) _ _ _ _ (by simp)
    ⟨rfl, rfl, by simp [heard, cut], fun v hv => ⟨hm _ (List.fst_mem_of_mem_zipIdx hv), by simp [heard, residues]⟩⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2, h3, h4⟩
    have hi' : i.val < M.layout.key.val.length := hl.1 ▸ hi
    simp only [Mover.add_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with piece0 h i hi as ⟨a, b, ea, eb, ab, b1⟩
    step as ⟨w, u, hw⟩
    obtain ⟨t1, t2, t3⟩ := hr.1 (M.layout.key.val[i.val], i.val) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi'))
    rw [← hw] at t1 t2 t3
    dsimp only at t1 t2 t3
    step with public_residues_spec r u t1 as ⟨s, hs⟩
    have sz : s.val.length = b.val - a.val := by rw [hs, t2, ea, eb]; rfl
    have lv : ∀ v ∈ o.lanes.val, v.val.length = 1280 := fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact (h4 (_, j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj))).1
    step with (moveSums_holds X s x.long.val.deref (hs ▸ t3) (by rw [deref_val]; exact hx.2)).2 o.lanes.slice a (by show o.lanes.val.length < 32; omega) (by omega) lv
      (by rw [deref_val]; show _ = (1 + o.lanes.val.length) * 1280; rw [h2, hx.1]) as ⟨y, hy⟩
    have next : heard M.layout r (i.val + 1) = heard M.layout r i.val ++ nats s.val := by
      rw [heard, List.take_succ_eq_append_getElem hi', List.flatMap_append, ← hw, hs]; simp [heard]
    have ly : y.val.length = o.lanes.slice.val.length := by simpa using congrArg List.length hy
    replace ly : y.val.length = o.lanes.val.length := ly
    refine ⟨_, rfl, by rw [h1], ly.trans h2, by rw [next, List.length_append, h3, nats_length]; omega, fun v hv => ?_⟩
    obtain ⟨v, j⟩ := v
    have hj : y.val[j]? = some v := List.mem_zipIdx_iff_getElem?.1 hv
    obtain ⟨jl, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    obtain ⟨f1, f2⟩ := h4 (o.lanes.val[j]'(ly ▸ jl), j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _))
    have ev := congrArg (·[j]?) hy
    simp only [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_eq_getElem jl, Option.map_some,
      show o.lanes.slice.val[j]? = some (o.lanes.val[j]'(ly ▸ jl)) from List.getElem?_eq_getElem _, Option.some.injEq] at ev
    dsimp only at f1 f2 ⊢
    have la : (heard M.layout r i.val).length = a.val := h3.trans ea.symm
    refine ⟨by rw [← nats_length, ev]; simp [residues, f1]; omega, ?_⟩
    rw [next, List.length_append, nats_length, ev, la, List.take_left' (by simp [residues, f1]; omega), residues_add, ← la, f2]
    congr 1
    · refine List.map_congr_left fun k hk => ?_
      beta_reduce
      rw [List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (List.mem_range.1 hk), ← List.getElem!_eq_getElem?_getD]
    · refine List.map_congr_left fun k hk => ?_
      beta_reduce
      rw [deref_val, List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        ← List.getElem!_eq_getElem?_getD, Nat.add_assoc]
  · rintro it it' o e ⟨h1, h2, h3, h4⟩
    simp only [Mover.add_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, h1, h2, h3.trans (cut_le h 1280).2.1, h4⟩
theorem add_spec (W : Words64) (M : Mover) {sh : Share} (h : ShareOn Tabled sh) {x : Masks} {r : Run} (m : Moved)
    (hl : Laid sh.group.profile M.layout) (hr : Replied sh.group.profile M.layout r) (hx : Masked sh.group.profile m.names.signers.val sh.me.val x)
    (f : FitMove sh m) : Mover.add M sh.group.profile x r m ⦃ o => o.names = m.names ∧ FitMove sh o ∧ Added M.layout x r o ⦄ := by
  obtain ⟨n11, g128⟩ := kept_le h.group.row m.names.signers.val sh.me.val
  unfold Mover.add
  step with add_key W M h.group.row m hl hr (f.lanes.1 ▸ n11) (f.lanes.1 ▸ hx.1) (fun v hv => (f.lanes.2 v hv).1) as ⟨a, b, o, e1, e2, e3, e4, e5, e6⟩
  subst e1 e2
  have all : ∀ v ∈ o.lanes.val.zipIdx, nats v.1.val = residues 1280 fun i => ((nats b.long.val.val)[1280 * (v.2 + 1) + i]! +
      (a.layout.key.val.flatMap fun w => nats (residuesIn r.store.publics.val[w.2.val]?))[i]! : Fq) := fun v hv => by
    obtain ⟨c1, c2⟩ := e6 v hv
    rwa [e5, List.take_of_length_le (by simp [c1]), heard, List.take_of_length_le hl.1.le] at c2
  have names : o.names = m.names := by rw [e3]
  have gam : o.gamma = m.gamma := by rw [e3]
  have lanes : o.lanes.val.length = keptLanes sh.group.profile o.names.signers.val sh.me.val ∧ ∀ v ∈ o.lanes.val, v.val.length = 1280 ∧ Red v.val :=
    ⟨by rw [e4, names, f.lanes.1], fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact residues_fit (all (_, j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj)))⟩
  cases eg : a.layout.gamma with
  | none => exact (spec_ok _).2 ⟨names, ⟨lanes, names ▸ gam ▸ f.gamma⟩, all, by simp [eg]⟩
  | some w =>
    obtain ⟨w, u⟩ := w
    have three : Three sh.group.profile := hl.2.1 (by simp [eg])
    have lg : o.gamma.val.length = keptGamma sh.group.profile m.names.signers.val sh.me.val := gam ▸ f.gamma.1
    have wide : b.large.val.val.length = 128 + o.gamma.val.length := by rw [hx.2.1, if_pos three, lg]
    have g := gamma_val
    have := umax W
    obtain ⟨s, es, s1, s2, s3⟩ := spec_imp_exists (shows_spec r u (hr.2 (w, u) eg) (by decide))
    have loop : Mover.add_loop1 ⟨0#usize, o.gamma.len⟩ u b r o.gamma ⦃ v => v.val.length = o.gamma.val.length ∧ Hold v.val
        ((List.range o.gamma.val.length).map fun i => (((nats b.large.val.val)[128 + i]! : ℕ) : Fp) + (Keygen.shown r u)[i]!) ⦄ := by
      unfold Mover.add_loop1
      refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = o.gamma.val.length ∧ Hold (v.val.take k) ((List.range k).map fun i =>
        (((nats b.large.val.val)[128 + i]! : ℕ) : Fp) + (Keygen.shown r u)[i]!)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
      · rintro i it it' v hi e ⟨h1, h2⟩
        have hi : i.val < o.gamma.val.length := by simpa using hi
        simp only [Mover.add_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, es]
        step as ⟨j, hj⟩
        step as ⟨k, hk⟩
        have kp : k.val < P := hx.2.2 k (hk ▸ List.getElem_mem _)
        have : i.val < s.val.length := by omega
        step as ⟨y, hy⟩
        step with Keygen.Proof.add_spec _ y ((cast_wide k kp).symm ▸ kp) (s2 y (hy ▸ List.getElem_mem _)) as ⟨d, hd⟩
        step as ⟨_, back, _, hb⟩
        refine ⟨_, rfl, by simp [hb, h1], ?_⟩
        rw [hb, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, List.getElem_set_self,
          List.range_succ, List.map_append]
        refine h2.snoc ?_
        beta_reduce
        rw [← s3, residues_get (v := s.val) (by omega), ← hy, show 128 + i.val = j.val by omega, nats_at' (l := b.large.val.val) (by omega), ← hk, ← cast_wide k kp]
        exact hd
      · rintro it it' v e ⟨h1, h2⟩
        simp only [Mover.add_loop1.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨v, rfl, h1, by rwa [List.take_of_length_le (by simp [h1])] at h2⟩
    dsimp only
    step with loop as ⟨v, v1, v2⟩
    exact ⟨names, ⟨lanes, by rw [v1, lg, names], v2.red⟩, all, fun y hy => by rw [eg] at hy; cases hy; rw [v1]; exact v2⟩

end Refine.Frazil.Second.Proof
