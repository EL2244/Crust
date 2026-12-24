import Refine.NunatakCores.Proof.Batch.Ring.Cells
/-! # Forms of tags -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open Fips204 (Rq ntt)
open Refine.Mldsa (IsMatrix AllRed vq rq)

@[step] theorem elements_spec (nonce core : Slice U32) (h1 : 1280 ≤ nonce.val.length) (h2 : 1536 ≤ core.val.length) (r1 : Red nonce.val)
    (r2 : Red core.val) : batch.elements nonce core ⦃ r => RedF r.val.val ∧ elsF r.val.val =
      (List.range 256).map (slotF ((polysAt 5 (nonce.val.map res) 0).map ntt) ((polysAt 6 (core.val.map res) 0).map ntt)) ⦄ := by
  unfold batch.elements
  have big := @usize_big
  refine spec_bind (polys_spec 5#usize nonce (by simpa using h1) r1) ?_
  rintro u ⟨u1, u2⟩
  refine spec_bind (polys_spec 6#usize core (by simpa using h2) r2) ?_
  rintro w ⟨w1, w2⟩
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  refine spec_bind (Mldsa.vector_ntt_spec u.to_slice 5#usize (by simpa using u1)) ?_
  rintro a ⟨a1, a2, a3, -⟩
  refine spec_bind (Mldsa.vector_ntt_spec w.to_slice 6#usize (by simpa using w1)) ?_
  rintro b ⟨b1, b2, b3, -⟩
  have ea : (u.from_slice a).to_slice.val = a.val := by
    rw [to_slice_val, Array.from_slice_val _ _ (by simpa using a3)]
  have eb : (w.from_slice b).to_slice.val = b.val := by
    rw [to_slice_val, Array.from_slice_val _ _ (by simpa using b3)]
  have a2 : vq a.val 5 = (polysAt 5 (nonce.val.map res) 0).map ntt := by rw [to_slice_val] at a2; exact a2.trans (congrArg _ u2)
  have b2 : vq b.val 6 = (polysAt 6 (core.val.map res) 0).map ntt := by rw [to_slice_val] at b2; exact b2.trans (congrArg _ w2)
  rw [← a2, ← b2]
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec seed_engine.fq.F => RedF r.val ∧
    elsF r.val = (List.range 256).map (slotF (vq a.val 5) (vq b.val 6))) ?_ fun r hr => ?_
  · unfold batch.elements_loop
    refine index_loop _ (fun i r => r.val.length = i ∧ RedF r.val ∧ elsF r.val = (List.range i).map (slotF (vq a.val 5) (vq b.val 6)))
      _ _ _ _ (by simp) ⟨rfl, by simp [RedF], by simp [elsF]⟩ ?_ ?_
    · rintro i it it' r hi e ⟨h1, h2, h3⟩
      rw [Keys.slots_val] at hi
      simp only [batch.elements_loop.body, e, bind_tc_ok, lift]
      refine spec_bind (slot_spec _ _ i (ea ▸ a1) (eb ▸ b1) hi) fun f hf => ?_
      rw [ea, eb] at hf
      step as ⟨x, hx⟩
      refine ⟨_, rfl, by rw [hx, List.length_append, h1]; rfl, ?_, ?_⟩
      · rw [hx]; intro y hy
        rcases List.mem_append.1 hy with c | c
        · exact h2 y c
        · rw [List.mem_singleton.1 c]; exact hf.1
      · rw [hx, List.range_succ, List.map_append, ← h3]; simp [elsF, hf.2]
    · intro it it' r e h
      simp only [batch.elements_loop.body, e, bind_tc_ok]
      rw [Keys.slots_val] at h
      exact (spec_ok _).2 ⟨r, rfl, h.2⟩
  · refine spec_bind (Mldsa.zeroize_polys_spec _) fun _ _ => spec_bind (Mldsa.zeroize_polys_spec _) fun _ _ => ?_
    exact (spec_ok _).2 hr
@[step] theorem tags_of_spec (W : Words64) (sh : key.Share) (roles : Roles) (v : Usize) (hs : FitShare sh) (hr : IsRoles sh.group.profile roles)
    (hv : v.val < 32) : batch.tags_of sh roles v ⦃ r =>
      (r = true ↔ sh.me.val ∈ panel roles.signers.val roles.preparers.val (2 * sh.group.profile.f.val + 1) v.val) ⦄ := by
  have hp := hs.group.row
  have := hp.f_le
  have := hp.n_le
  have := hs.me
  have := @usize_big
  unfold batch.tags_of
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine spec_bind (panel_spec W roles j v hp hr (by omega) (by omega)) fun u hu => ?_
  step as ⟨x, hx⟩
  simp only [lift, bind_tc_ok, spec_ok, decide_eq_true_eq]
  rw [← show j.val = 2 * sh.group.profile.f.val + 1 by omega, ← hu, SeedEngine.Proof.Naming.members_mem _ _ (by omega), ← hx,
    UScalar.eq_equiv, UScalar.val_and]
  rfl
theorem polysAt_drop (n : ℕ) (v : List U32) (k : ℕ) : polysAt n ((v.drop (256 * n * k)).map res) 0 = polysAt n (v.map res) k := by
  unfold polysAt
  congr 1
  funext l
  simp [List.map_drop]
/-- The turn of one attempt appends one form for each signer toward whom this party sends. -/
theorem forms_once (W : Words64) (sh : key.Share) (roles : Roles) (signers : alloc.vec.Vec Usize)
    (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) (slots : zeroize.Zeroizing (alloc.vec.Vec seed_engine.fq.F))
    (hs : FitShare sh) (hr : IsRoles sh.group.profile roles) (hS : nats signers.val = listed roles.signers.val)
    (hf : forms.val.length = signers.val.length) (hl : ∀ x ∈ forms.val, x.val.length < 64)
    (h1 : slots.val.val.length = 256) (h2 : RedF slots.val.val) :
    batch.residue_forms_loop1_loop0 ⟨0#usize, signers.len⟩ sh roles.signers roles.preparers roles.order signers forms slots ⦃ sh' r =>
      sh' = sh ∧ r.val.length = forms.val.length ∧ ∀ v < forms.val.length,
        if sh.me.val ∈ panel roles.signers.val roles.preparers.val (2 * sh.group.profile.f.val + 1) v then
          ∃ y, (r.val[v]!).val = (forms.val[v]!).val ++ [y] ∧
            IsF y (dot (elsF ((sh.tags.val.drop (256 * (listed roles.signers.val)[v]!)).take 256)) (elsF slots.val.val))
        else r.val[v]! = forms.val[v]! ⦄ := by
  have big := @usize_big
  have hn := hs.group.row.n_le
  have h32 : signers.val.length ≤ 32 := by rw [← nats_length, hS]; exact SeedEngine.Batch.Proof.listed_le _
  unfold batch.residue_forms_loop1_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) => r.val.length = forms.val.length ∧
    ∀ v < forms.val.length,
      if v < k ∧ sh.me.val ∈ panel roles.signers.val roles.preparers.val (2 * sh.group.profile.f.val + 1) v then
        ∃ y, (r.val[v]!).val = (forms.val[v]!).val ++ [y] ∧
          IsF y (dot (elsF ((sh.tags.val.drop (256 * (listed roles.signers.val)[v]!)).take 256)) (elsF slots.val.val))
      else r.val[v]! = forms.val[v]!) _ _ _ _ (by simp) ⟨rfl, fun v _ => by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨g1, g2⟩
    have hi : i.val < signers.val.length := by simpa using hi
    simp only [batch.residue_forms_loop1_loop0.body, e, bind_tc_ok]
    refine spec_bind (tags_of_spec W sh roles i hs hr (by omega)) fun b hb => ?_
    cases b
    · simp only [Bool.false_eq_true, if_false, spec_ok]
      refine ⟨_, rfl, g1, fun v hv => ?_⟩
      have := g2 v hv
      by_cases c : v = i.val
      · subst c
        rw [if_neg (by omega)] at this
        rw [if_neg fun h => by simpa using hb.2 h.2]; exact this
      · exact (if_congr (and_congr_left fun _ => by omega) rfl rfl).mp this
    · simp only [if_true]
      have old := g2 i.val (by omega)
      rw [if_neg (by omega)] at old
      step as ⟨x, back, ex, eb⟩
      have ex' : x = forms.val[i.val]! := by rw [← old, ex, getElem!_pos]
      step as ⟨j, ej⟩
      have ej' : j.val = (listed roles.signers.val)[i.val]! := by
        rw [← hS, ej, getElem!_pos _ _ (by simpa using hi)]; simp [nats]
      have hj : j.val < sh.group.profile.n.val := by
        have m : j.val ∈ listed roles.signers.val := hS ▸ List.mem_map_of_mem (ej ▸ List.getElem_mem _)
        exact Finset.mem_range.1 (SeedEngine.Proof.members_subset hr.1.2.2.2 (hr.1.2.2.1 (Proof.mem_listed.1 m)))
      have := Keys.slots_val
      have := hs.tags.1
      step as ⟨a, ea⟩
      have ea : a.val = 256 * j.val := by rw [ea, Keys.slots_val]
      step as ⟨s, es, ls⟩
      have hfit : key.SLOTS.val ≤ s.val.length := by rw [es, List.length_drop]; omega
      step as ⟨s1, es1, l1⟩
      have e1 : s1.val = (sh.tags.val.drop (256 * (listed roles.signers.val)[i.val]!)).take 256 := by
        rw [es1, es, ← ej', ea, Keys.slots_val]; rfl
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      refine spec_bind (SeedEngine.Proof.dotF_spec s1 _ (fun y hy => hs.tags.2 y (List.mem_of_mem_drop (List.mem_of_mem_take (e1 ▸ hy))))
        (by rw [deref_val]; exact h2) (by rw [e1, deref_val, h1, ← ej']; simp; omega)) fun f hf' => ?_
      have hx : x.val.length < 64 := hl x (by rw [ex', getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
      step as ⟨y, ey⟩
      refine ⟨_, rfl, by simp [eb, g1], fun v hv => ?_⟩
      rw [eb, alloc.vec.Vec.set_val_eq]
      by_cases c : v = i.val
      · subst c
        rw [if_pos ⟨by omega, hb.1 rfl⟩]
        refine ⟨f, ?_, by rw [e1, deref_val] at hf'; exact hf'⟩
        rw [← ex', ← ey]; simp [g1, hv]
      · rw [show (r.val.set i.val y)[v]! = r.val[v]! by simp [List.getElem?_set_ne (Ne.symm c)]]
        exact (if_congr (and_congr_left fun _ => by omega) rfl rfl).mp (g2 v hv)
  · rintro it it' r e ⟨g1, g2⟩
    simp only [batch.residue_forms_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, g1, fun v hv => ?_⟩
    exact (if_congr (and_iff_right (by simpa [← hf] using hv)) rfl rfl).mp (g2 v hv)
/-- One list for each signer, which holds the forms of all attempts where this party sends them. -/
@[step] theorem residue_forms_spec (W : Words64) (sh : key.Share) (roles : Roles) (nonce core : Slice U32) (n : ℕ) (hs : FitShare sh)
    (hr : IsRoles sh.group.profile roles) (hn : n ≤ 64) (h1 : nonce.val.length = n * 1280) (h2 : core.val.length = n * 1536)
    (r1 : Red nonce.val) (r2 : Red core.val) :
    batch.residue_forms sh roles nonce core ⦃ r => r.val.length = T sh.group.profile ∧ ∀ v (h : v < r.val.length),
      sh.me.val ∈ panel roles.signers.val roles.preparers.val (2 * sh.group.profile.f.val + 1) v →
      RedF r.val[v].val ∧ elsF r.val[v].val = (List.range n).map fun k =>
        dot (elsF ((sh.tags.val.drop (256 * (listed roles.signers.val)[v]!)).take 256))
          ((List.range 256).map (slotF ((polysAt 5 (nonce.val.map res) k).map ntt) ((polysAt 6 (core.val.map res) k).map ntt))) ⦄ := by
  have big := @usize_big
  have hN : profile.NONCE.val = 1280 := by unfold profile.NONCE; rfl
  have hC : profile.CORE.val = 1536 := by unfold profile.CORE; rfl
  unfold batch.residue_forms
  step as ⟨count, ec⟩
  have ec : count.val = n := by simp only [ec, Slice.len_val, Slice.length, h1, hN]; omega
  refine spec_bind (SeedEngine.Batch.Proof.members_spec roles.signers) fun signers hS => ?_
  have hT : signers.val.length = T sh.group.profile := by rw [← nats_length, hS, Proof.listed_length]; exact hr.1.1
  have h32 : signers.val.length ≤ 32 := by rw [← nats_length, hS]; exact SeedEngine.Batch.Proof.listed_le _
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F) =>
    r.val.length = signers.val.length ∧ ∀ x ∈ r.val, x.val = []) ?_ ?_
  · unfold batch.residue_forms_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) => r.val.length = k ∧ ∀ x ∈ r.val, x.val = [])
      _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' r hi e ⟨g1, g2⟩
      have hi : i.val < signers.val.length := by simpa using hi
      simp only [batch.residue_forms_loop0.body, e, bind_tc_ok]
      step as ⟨y, ey⟩
      refine ⟨_, rfl, by simp [ey, g1], fun x hx => ?_⟩
      rcases List.mem_append.1 (ey ▸ hx) with c | c
      exacts [g2 x c, by rw [List.mem_singleton.1 c]; rfl]
    · rintro it it' r e h
      simp only [batch.residue_forms_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  rintro forms ⟨f1, f2⟩
  unfold batch.residue_forms_loop1
  refine index_loop _ (fun k (x : key.Share × alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) => x.1 = sh ∧
    x.2.val.length = signers.val.length ∧ ∀ v < signers.val.length, (x.2.val[v]!).val.length ≤ k ∧
      (sh.me.val ∈ panel roles.signers.val roles.preparers.val (2 * sh.group.profile.f.val + 1) v →
        RedF (x.2.val[v]!).val ∧ elsF (x.2.val[v]!).val = (List.range k).map fun k =>
          dot (elsF ((sh.tags.val.drop (256 * (listed roles.signers.val)[v]!)).take 256))
            ((List.range 256).map (slotF ((polysAt 5 (nonce.val.map res) k).map ntt) ((polysAt 6 (core.val.map res) k).map ntt)))))
    _ _ _ _ (by simp) ⟨rfl, f1, fun v hv => ?_⟩ ?_ ?_
  · have : (forms.val[v]!).val = [] := f2 _ (by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
    simp [this, RedF, elsF, -List.getElem!_eq_getElem?_getD]
  · rintro k it it' ⟨sh', r⟩ hk e ⟨rfl, g1, g2⟩
    dsimp only at g1 g2
    have hk : k.val + 1 ≤ n := by omega
    have a1 : (k.val + 1) * 1280 ≤ n * 1280 := Nat.mul_le_mul_right _ hk
    have a2 : (k.val + 1) * 1536 ≤ n * 1536 := Nat.mul_le_mul_right _ hk
    simp only [batch.residue_forms_loop1.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨s, es⟩
    step as ⟨b, eb⟩
    step as ⟨t, et⟩
    have es' : s.val = nonce.val.drop (256 * 5 * k.val) := by rw [es, ea, hN]
    have et' : t.val = core.val.drop (256 * 6 * k.val) := by rw [et, eb, hC]
    refine spec_bind (elements_spec s t (by rw [es', List.length_drop]; omega) (by rw [et', List.length_drop]; omega)
      (fun x hx => r1 x (List.mem_of_mem_drop (es' ▸ hx))) (fun x hx => r2 x (List.mem_of_mem_drop (et' ▸ hx)))) ?_
    rintro slots ⟨s1, s2⟩
    rw [es', et', polysAt_drop, polysAt_drop] at s2
    refine spec_bind (forms_once W sh' roles signers r slots hs hr hS g1 (fun x hx => ?_)
      (by simpa [elsF] using congrArg List.length s2) s1) ?_
    · obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hx
      have := (g2 v (by omega)).1
      rw [getElem!_pos r.val _ hv] at this
      omega
    rintro ⟨sh2, r2'⟩ ⟨rfl, j1, j2⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, j1.trans g1, fun v hv => ?_⟩
    have j := j2 v (by omega)
    obtain ⟨g3, g4⟩ := g2 v hv
    dsimp only at j ⊢
    split_ifs at j with c
    · obtain ⟨y, y1, y2⟩ := j
      obtain ⟨g5, g6⟩ := g4 c
      refine ⟨by rw [y1, List.length_append]; exact Nat.succ_le_succ g3, fun _ => ⟨fun x hx => ?_, ?_⟩⟩
      · rcases List.mem_append.1 (y1 ▸ hx) with d | d
        exacts [g5 x d, by rw [List.mem_singleton.1 d]; exact y2.1]
      · rw [y1, List.range_succ (n := k.val), List.map_append, ← g6, List.map_singleton, ← s2, ← y2.2]; simp [elsF]
    · exact ⟨by rw [j]; omega, fun h => absurd h c⟩
  · rintro it it' ⟨sh', r⟩ e ⟨-, g1, g2⟩
    simp only [batch.residue_forms_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g1.trans hT, fun v hv h => ?_⟩
    have := (g2 v (by dsimp only at g1; omega)).2 h
    rw [getElem!_pos r.val _ hv, ec] at this
    exact this

end Refine.NunatakCores.Prep
