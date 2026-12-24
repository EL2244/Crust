import Refine.NunatakCores.Proof.Batch.Deal.Items
import Refine.NunatakCores.Proof.Batch.Deal.Dithers
import Refine.NunatakCores.Proof.Batch.Deal.Piece
/-! # After Join -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : seed_engine.run.Run} {x x' : Party}

theorem residue_tags_spec (W : Words64) (hs : FitShare sh) (h : Prepares sh b y) (e : residueTags sh sh.group.profile y = .ok y') :
    batch.Batch.residue_tags b sh ⦃ b' => Prepares sh b' y' ∧ Keeps y y' ⦄ := by
  simp only [residueTags, tagged, bind_ok, pure_ok] at e
  obtain ⟨x', e, rfl⟩ := e
  obtain ⟨el, hl⟩ := h.layout
  obtain ⟨-, -, f3, -⟩ := hl.from_length
  have fl := hl.row.f_le
  unfold batch.Batch.residue_tags
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, el]
  have l1 := congrArg List.length h.nonce.1.2
  have l2 := congrArg List.length h.core.1.2
  simp only [List.length_map, h.nonce.2, h.core.2] at l1 l2
  step with residue_forms_spec W sh y.layout.roles b.nonce.val.deref b.core.val.deref (attempts y.order) hs hl.roles.1 f3
    (by simpa [alloc.vec.Vec.deref] using l1) (by simpa [alloc.vec.Vec.deref] using l2) (by simpa [alloc.vec.Vec.deref] using h.nonce.1.1)
    (by simpa [alloc.vec.Vec.deref] using h.core.1.1) as ⟨forms, g1, g2⟩
  have e1 : b.nonce.val.deref.val.map res = y.nonce := by simpa [alloc.vec.Vec.deref] using h.nonce.1.2
  have e2 : b.core.val.deref.val.map res = y.core := by simpa [alloc.vec.Vec.deref] using h.core.1.2
  rw [e1, e2] at g2
  have : batch.Batch.residue_tags_loop ⟨0#usize, forms.len⟩ b.run y.layout.roles y.layout.tags sh forms ⦃ r' => Live r' x' ∧ Still y.x x' ⦄ := by
    unfold batch.Batch.residue_tags_loop
    rw [← g1] at e
    refine each_loop _ (fun k c a => Live c.1 a ∧ Still y.x a ∧ c.2.val.length = forms.val.length ∧
      ∀ v (h1 : v < c.2.val.length) (h2 : v < forms.val.length), k ≤ v → c.2.val[v] = forms.val[v]) _ forms.len _ e
      ⟨h.live W, .refl _, rfl, fun _ _ _ _ => rfl⟩ ?_ ?_
    · rintro v it it' ⟨c, f⟩ a a' hv nx ⟨h1, h2, h3, h4⟩ ea
      have hv : v.val < forms.val.length := hv
      have lt := hl.tags.1
      simp only [batch.Batch.residue_tags_loop.body, nx, bind_tc_ok, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default] at h3 h4 ⊢
      step with tags_of_spec W sh y.layout.roles v hs hl.roles.1 (by unfold T at g1; omega) as ⟨t, et⟩
      rw [← tagPanel_bit] at et
      split
      · rename_i c
        rw [if_pos (et.1 c)] at ea
        step as ⟨g, eg⟩
        rcases hg : g.residues with ⟨pl, mk⟩
        step as ⟨z, back, ez, eb⟩
        obtain ⟨q1, q2⟩ := g2 v.val hv ((tagPanel_bit ..).1 (et.1 c))
        rw [← h4 v.val (by omega) hv le_rfl, ← ez] at q1 q2
        rw [getElem!_pos _ _ (by omega), ← eg, signer, ← q2, hg] at ea
        step with hand_f_spec h1 pl z ea q1 (by simpa [elsF] using congrArg List.length q2) as ⟨r', hr⟩
        refine ⟨_, rfl, hr, h2.trans (hand_still ea), by simp [eb, h3], fun u u1 u2 u3 => ?_⟩
        simp only [eb, alloc.vec.Vec.set_val_eq]
        rw [List.getElem_set_ne (by omega)]
        exact h4 u _ u2 (by omega)
      · rename_i c
        rw [if_neg (fun t => c (et.2 t)), pure_ok] at ea
        exact ⟨_, rfl, ea ▸ h1, ea ▸ h2, h3, fun u u1 u2 u3 => h4 u u1 u2 (by omega)⟩
    · rintro it it' ⟨c, f⟩ nx ⟨h1, h2, -⟩
      simp only [batch.Batch.residue_tags_loop.body, nx, bind_tc_ok]
      exact ⟨_, rfl, h1, h2⟩
  step with this as ⟨r', l, s⟩
  exact ⟨el ▸ h.with l s, rfl, rfl, s⟩
/-- The points of the new items of a side, at their attempts. -/
theorem place_side (h : Prepares sh b y) (side n : Usize) (new t : Slice U32) {v u : List Fq} (hs : side.val < 2)
    (hn : n.val = size sh.group.profile side.val) (hv : HoldsQ new.val v) (lv : v.length = tally y.order side.val false * n.val)
    (hu : HoldsQ t.val u) (lu : u.length = attempts y.order * if side.val = 0 then 1280 else 1536) :
    batch.place core.marker.CopyU32 b.layout.from.deref side n new t ⦃ z => HoldsQ z.val (placed (sideOf y.order side.val) n.val v u) ⦄ := by
  obtain ⟨el, hl⟩ := h.layout
  obtain ⟨f1, f2, f3, f4⟩ := hl.from_length
  obtain ⟨s1, s2, -, -, s3, -⟩ := hl.side hs
  have bl := hl.row.block_eq
  have := size_pos hl.row side.val
  have ef : b.layout.from.deref.val = y.layout.from.val := by simp [alloc.vec.Vec.deref, el]
  have l1 : new.val.length = v.length := by rw [← hv.2, List.length_map]
  have l2 : t.val.length = u.length := by rw [← hu.2, List.length_map]
  refine spec_mono (place_spec _ (fun _ => rfl) _ side n new t sh.group.profile.stages.val hs (by rw [ef]; omega) (by rw [ef]; omega)
    (by rw [ef]; exact f4) (by omega) (by omega) ?_ ?_) fun z ez => ?_
  · rw [ef, s1, s2, l2, lu, hn, size]
    split
    · simp
    · rw [Nat.mul_assoc, bl.1]
  · rw [ef, s1, l1, lv]
    exact fun a ha => Nat.mul_le_mul_right _ (s3 a ha)
  · rw [ef, s1] at ez
    refine ⟨fun a ha => ?_, by rw [ez, placed_map res (by simp [res]; rfl), hv.2, hu.2]⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    simp only [ez, placed, List.getElem_mapIdx]
    split
    · exact getD_prop (P := fun a : U32 => a.val < q) (by decide) hv.1 _
    · exact hu.1 _ (List.getElem_mem _)
theorem placed_length {T : Type} [Inhabited T] (o : List Origin) (n : ℕ) (new t : List T) : (placed o n new t).length = t.length := by
  simp [placed]
theorem joined_spec (W : Words64) (hs : FitShare sh) (h : Prepares sh b y) (e : joined sh sh.group.profile y = .ok y') :
    batch.Batch.joined b sh ⦃ b' => Prepares sh b' y' ∧ Keeps y y' ⦄ := by
  simp only [joined, bind_ok] at e
  obtain ⟨⟨y1, v1⟩, e1, ⟨y2, v2⟩, e2, y3, e3, e⟩ := e
  obtain ⟨y4, e4, e5⟩ : ∃ y4, (match y3.rank, sh.group.profile.form with
      | some j, .Exact => do
        need (y3.mask = [] ∧ y3.low = [])
        let m ← piece sh sh.group.profile y3 j 0 y3.x
        let m' ← piece sh sh.group.profile y3 j 1 m.1
        pure { y3 with x := m'.1, mask := m.2, low := m'.2 }
      | _, _ => pure y3 : Halts State) = .ok y4 ∧ residueTags sh sh.group.profile y4 = .ok y' := by
    refine bind_ok.1 (Eq.trans ?_ e)
    cases y3.rank <;> cases sh.group.profile.form <;> simp only [bind_assoc]
  have hp := h.layout.2.row
  unfold batch.Batch.joined
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  step with items_spec W h 0#usize profile.NONCE (by simp) (by simp [size, profile.NONCE]) e1 as ⟨z1, b1, p1, k1, q1, l1, s1⟩
  have n1 : y1.nonce = y.nonce ∧ y1.core = y.core := by rw [s1]; exact ⟨rfl, rfl⟩
  step with lend' b1.nonce.val as ⟨a1, back1, ea1, eb1⟩
  step with place_side p1 0#usize profile.NONCE z1.val.deref a1 (by simp) (by simp [size, profile.NONCE])
    (by simpa [alloc.vec.Vec.deref] using q1) (k1.1 ▸ l1) (ea1 ▸ p1.nonce.1) (by simpa using p1.nonce.2) as ⟨t1, u1⟩
  have u1 : HoldsQ (back1 t1).val (placed (sideOf y.order 0) 1280 v1 y.nonce) := by simpa [eb1, k1.1, n1.1, profile.NONCE] using u1
  step as ⟨n, en⟩
  have p1' : Prepares sh { b1 with nonce := ⟨back1 t1⟩ } { y1 with nonce := placed (sideOf y.order 0) 1280 v1 y.nonce } :=
    ⟨p1.run, p1.layout, p1.rank, ⟨u1, by rw [placed_length, ← n1.1]; exact p1.nonce.2⟩, p1.core, p1.carried, p1.g, p1.own, p1.masks,
      ⟨p1.joint.1, p1.joint.2.1, by rw [placed_length, ← n1.1]; exact p1.joint.2.2⟩, p1.difference⟩
  step with items_spec W p1' 1#usize n (by simp) (by simp [size, en]) e2 as ⟨z2, b2, p2, k2, q2, l2, s2⟩
  have n2 : y2.core = y.core := by rw [s2]; exact n1.2
  have o2 : y2.order = y.order := k2.1.trans k1.1
  step as ⟨m, em⟩
  step with lend' b2.core.val as ⟨a2, back2, ea2, eb2⟩
  step with place_side p2 1#usize m z2.val.deref a2 (by simp) (by simp [size, em])
    (by simpa [alloc.vec.Vec.deref] using q2) (by rw [l2, k2.1, en, em]; rfl) (ea2 ▸ p2.core.1) (by simpa using p2.core.2) as ⟨t2, u2⟩
  have u2 : HoldsQ (back2 t2).val (placed (sideOf y.order 1) (block sh.group.profile) v2 y.core) := by simpa [eb2, o2, n2, em] using u2
  have p2' : Prepares sh { b2 with core := ⟨back2 t2⟩ }
      { y2 with core := placed (sideOf y.order 1) (block sh.group.profile) v2 y.core } :=
    ⟨p2.run, p2.layout, p2.rank, p2.nonce, ⟨u2, by rw [placed_length, ← n2]; exact p2.core.2⟩, p2.carried, p2.g, p2.own, p2.masks, p2.joint,
      p2.difference⟩
  have k2' : Keeps y { y2 with core := placed (sideOf y.order 1) (block sh.group.profile) v2 y.core } := k1.trans k2
  refine spec_bind (Pₘ := fun b3 => Prepares sh b3 y3 ∧ Keeps y y3) ?_ fun b3 ⟨p3, k3⟩ => ?_
  · have rk := p2.rank.1
    cases hr : b2.rank with
    | none =>
      rw [hr] at rk
      simp only [← rk, Option.map_none, Option.elim, pure_ok] at e3
      subst e3
      exact ⟨by simpa only [hr, ← rk, Option.map_none] using p2', by simpa only [← rk, Option.map_none] using k2'⟩
    | some j =>
      rw [hr] at rk
      generalize ({ y2 with core := placed (sideOf y.order 1) (block sh.group.profile) v2 y.core } : State) = u at e3 p2' k2'
      have ru : u.rank = some j.val := by rw [← p2'.rank.1]; simp [hr]
      rw [hr] at p2'
      exact spec_mono (dithers_spec W p2' j ru (by simpa only [← rk, Option.map_some, Option.elim] using e3)) fun b3 a => ⟨a.1, k2'.trans a.2⟩
  refine spec_bind (Pₘ := fun a => Prepares sh { b3 with run := a.1, rank := a.2.1, mask := a.2.2.1, low := a.2.2.2 } y4 ∧ Keeps y y4) ?_ ?_
  · have rk := p3.rank.1
    cases hr : b3.rank with
    | none =>
      rw [hr] at rk
      simp only [← rk, Option.map_none, pure_ok] at e4
      subst e4
      exact ⟨by simpa only [← hr] using p3, k3⟩
    | some j =>
      rw [hr] at rk
      cases hf : sh.group.profile.form with
      | Coarse =>
        simp only [← rk, hf, Option.map_some, pure_ok] at e4
        subst e4
        simp only [bind_tc_ok]
        exact ⟨by simpa only [← hr] using p3, k3⟩
      | Exact =>
        simp only [← rk, hf, Option.map_some, bind_ok, pure_ok, need_ok] at e4
        obtain ⟨_, ⟨m0, m1⟩, ⟨x1, a1⟩, c1, ⟨x2, a2⟩, c2, rfl⟩ := e4
        have hj := (p3.rank_lt rk.symm).1
        have z1 : b3.mask.val.val = [] := by simpa [m0, nats] using p3.masks.1.2
        have z2 : b3.low.val.val = [] := by simpa [m1, nats] using p3.masks.2.1.2
        simp only [p3.layout.1]
        refine spec_bind (Pₘ := fun a => Live a.1 x2 ∧ Still y3.x x2 ∧ (nats a.2.1.val.val = a1 ∧ ∀ c ∈ a1, c < 2 ^ 16) ∧
          nats a.2.2.val.val = a2 ∧ ∀ c ∈ a2, c < 2 ^ 16) ?_ ?_
        · step with piece_spec hs (p3.live W) p3.layout.2 j 0#usize b3.mask.val hj (by simp) hf z1 c1 as ⟨r1, w1, g1, g2, g3, g4⟩
          step with piece_spec hs g1 (g2.1 ▸ p3.layout.2) j 1#usize b3.low.val hj (by simp) hf z2 c2 as ⟨r2, w2, i1, i2, i3, i4⟩
          exact ⟨i1, g2.trans i2, g3, g4, i3, i4⟩
        rintro ⟨r2, w1, w2⟩ ⟨i1, i2, ⟨g3, g4⟩, i3, i4⟩
        have red {w : List U32} {a : List ℕ} (e : nats w = a) (h : ∀ c ∈ a, c < 2 ^ 16) : HoldsN w a :=
          ⟨fun c hc => (h c.val (e ▸ List.mem_map_of_mem hc)).trans (by decide), e⟩
        have p4 := p3.with i1 i2
        exact ⟨⟨p4.run, ⟨rfl, p4.layout.2⟩, ⟨rfl, rk.trans p3.rank.2⟩, p4.nonce, p4.core, p4.carried, p4.g, p4.own,
          ⟨red g3 g4, red i3 i4, fun _ => g4⟩, p4.joint, p4.difference⟩, k3.1, k3.2.1, k3.2.2.trans i2⟩
  · rintro ⟨r, o, z, z'⟩ ⟨p4, k4⟩
    exact spec_mono (residue_tags_spec W hs p4 e5) fun b5 a => ⟨a.1, k4.trans a.2⟩

end Refine.NunatakCores.Prep
