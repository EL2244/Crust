import Refine.NunatakCores.Proof.Batch.Deal.Base
/-! # Dealt bits -/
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

theorem inputs_loop (L : Live r x) (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (i n : Usize) (d) {l : List ℕ} (hi : i.val < v.val.length)
    (hv : v.val[i.val].val.length = n.val) (hn : 22 ≤ n.val ∧ n.val ≤ 31) (hd : Left d.val.val (n.val + 1) 0 l)
    (h : each n.val x (fun x e => enter x (nats (lists v.val)[i.val]!)[e]! (if 22 < e then e + 1 else e) l) = .ok x') :
    batch.deal_one_loop0 ⟨0#usize, n⟩ r v i d ⦃ r' => Live r' x' ∧ Still x x' ⦄ := by
  unfold batch.deal_one_loop0
  refine each_loop _ (fun e s a => Live s.1 a ∧ Still x a ∧ Left s.2.val.val (n.val + 1) (if 22 < e then e + 1 else e) l) _ n _ h
    ⟨L, .refl _, hd⟩ ?_ ?_
  · rintro e it it' ⟨s, d⟩ a a' he nx ⟨h1, h2, h3⟩ ea
    have ld := h3.1
    simp only [batch.deal_one_loop0.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default] at ld ⊢
    step as ⟨u, eu⟩
    step as ⟨w, ew⟩
    have hb : (UScalar.cast_fromBool .Usize (e > 22#usize)).val = if 22 < e.val then 1 else 0 := by
      by_cases t : 22 < e.val <;> simp [t]
    have : (UScalar.cast_fromBool .Usize (e > 22#usize)).val ≤ 1 := by rw [hb]; split <;> omega
    step as ⟨k, ek⟩
    have ek' : k.val = if 22 < e.val then e.val + 1 else e.val := by
      rw [ek, hb]; split <;> rfl
    have : k.val < d.val.val.length := by rw [ek']; split <;> omega
    step as ⟨z, back, ez, eb⟩
    have ew' : (nats (lists v.val)[i.val]!)[e.val]! = w.val := by
      rw [getElem!_pos (lists v.val) _ (by simpa [lists] using hi)]
      simp only [lists, List.getElem_map]
      rw [nats_at _ _ (by omega), ew]; simp only [eu]
    rw [ew', ← ek'] at ea
    step with enter_spec h1 w z ea (ez ▸ h3.2 _ this (by omega)) as ⟨s', hs'⟩
    refine ⟨_, rfl, hs', h2.trans (enter_still ea), ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    exact (h3.set (by omega) _).mono (by rw [ek']; split <;> split <;> omega)
  · rintro it it' ⟨s, d⟩ nx ⟨h1, h2, -⟩
    simp only [batch.deal_one_loop0.body, nx, bind_tc_ok]
    exact ⟨_, rfl, h1, h2⟩
theorem set_loop (L : Live r x) (v : alloc.vec.Vec Usize) (g n : Usize) (d) {top : ℕ} {l : List ℕ} (hv : v.val.length = n.val)
    (hn : n.val = g.val + top ∧ g.val ≤ 23 ∧ top ≤ 9) (hd : Left d.val.val (23 + top) 0 l)
    (h : each n.val x (fun x e => enter x (nats v.val)[e]! (23 - g.val + e) l) = .ok x') :
    batch.deal_one_loop1 ⟨0#usize, n⟩ r g v d ⦃ r' => Live r' x' ∧ Still x x' ⦄ := by
  unfold batch.deal_one_loop1
  refine each_loop _ (fun e s a => Live s.1 a ∧ Still x a ∧ Left s.2.val.val (23 + top) (23 - g.val + e) l) _ n _ h
    ⟨L, .refl _, hd.mono (by omega)⟩ ?_ ?_
  · rintro e it it' ⟨s, d⟩ a a' he nx ⟨h1, h2, h3⟩ ea
    have ld := h3.1
    simp only [batch.deal_one_loop1.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default] at ld ⊢
    step as ⟨w, ew⟩
    step as ⟨j, ej⟩
    step as ⟨k, ek⟩
    have : k.val < d.val.val.length := by omega
    step as ⟨z, back, ez, eb⟩
    rw [nats_at _ _ (by omega), ← ew, show 23 - g.val + e.val = k.val by omega] at ea
    step with enter_spec h1 w z ea (ez ▸ h3.2 _ this (by omega)) as ⟨s', hs'⟩
    refine ⟨_, rfl, hs', h2.trans (enter_still ea), ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    exact (h3.set (by omega) _).mono (by omega)
  · rintro it it' ⟨s, d⟩ nx ⟨h1, h2, -⟩
    simp only [batch.deal_one_loop1.body, nx, bind_tc_ok]
    exact ⟨_, rfl, h1, h2⟩
theorem known_q_spec (L : Live r x) (w : Usize) {c : ℕ} (h : IsWire x.plan w.val .Residue c) :
    seed_engine.run.Run.known_residues r w ⦃ s => HoldsQ s.val (x.mem.values w.val).qs ∧ s.val.length ≤ c ⦄ := by
  refine spec_mono (((tells L.W r x L.ok L.runs).2.2.2.2 w).1 h.1).2.2.2.1 fun s e => ?_
  have e := (L.runs.store.values.2 w.val (L.runs.store.values.1 ▸ h.1)).asQ h.2.1 e
  refine ⟨e, ?_⟩
  by_cases t : (x.mem.values w.val).There
  · have := (L.runs.store.values.2 w.val (L.runs.store.values.1 ▸ h.1)).qs_length h.2.1 t
    rw [← e.2, List.length_map, h.2.2] at this; exact this.le
  · have := congrArg List.length e.2
    rw [not_not.1 t] at this
    simp only [List.length_map, Vec.qs, List.length_nil] at this; omega
theorem deal_one_spec (L : Live r x) (F : Fresh) (i : Usize) (hl : i.val < F.xi.val.length)
    (h : (let words := (x.mem.values (nats F.xi.val)[i.val]!).qs.map word
      if words = [] then pure x
      else if i.val < F.inputs.val.length then
        each (22 + F.top.val) x fun x e => enter x (nats (lists F.inputs.val)[i.val]!)[e]! (if 22 < e then e + 1 else e) words
      else each (F.digits.val + F.top.val) x fun x d => enter x (nats F.set.val)[d]! (23 - F.digits.val + d) words) = .ok x')
    (hx : ∀ w ∈ F.xi.val, ∃ c < 2 ^ 32, IsWire x.plan w.val .Residue c)
    (ht : F.top.val ≤ 9 ∧ F.digits.val ≤ 23) (hi : ∀ v ∈ F.inputs.val, v.val.length = 22 + F.top.val)
    (hs : F.inputs.val.length < F.xi.val.length → F.set.val.length = F.digits.val + F.top.val) :
    batch.deal_one r F i ⦃ r' => Live r' x' ∧ Still x x' ⦄ := by
  obtain ⟨c, hc, hw⟩ := hx _ (List.getElem_mem hl)
  rw [nats_at _ _ hl] at h
  unfold batch.deal_one
  step as ⟨w, ew⟩
  subst ew
  step with known_q_spec L _ hw as ⟨s, es, ls⟩
  simp only [core.slice.Slice.is_empty, bind_tc_ok]
  split
  · rename_i e
    have : (x.mem.values F.xi.val[i.val].val).qs = [] := by rw [← es.2]; simpa using e
    simp only [this, List.map_nil, if_true, pure_ok] at h
    exact h ▸ ⟨L, .refl _⟩
  · rename_i e
    have : (x.mem.values F.xi.val[i.val].val).qs.map word ≠ [] := by rw [← es.2]; simpa using e
    simp only [this, if_false] at h
    step as ⟨w, ew⟩
    subst ew
    step with known_q_spec L _ hw as ⟨s', es', ls'⟩
    step as ⟨n, en⟩
    step with digits_of_spec L.W s' n (by omega) es'.1 (by omega) as ⟨d, d1, d2⟩
    have hd : Left d.val.val (23 + F.top.val) 0 ((x.mem.values F.xi.val[i.val].val).qs.map word) :=
      .of (by omega) (by rw [← es'.2]; simpa using d2)
    split
    · rename_i lt
      have lt : i.val < F.inputs.val.length := by scalar_tac
      step as ⟨m, em⟩
      rw [if_pos lt, ← em] at h
      exact inputs_loop L _ i m d lt (by rw [hi _ (List.getElem_mem lt), em]) (by omega) (by rwa [em, show 22 + F.top.val + 1 = 23 + F.top.val by omega]) h
    · rename_i lt
      have lt : ¬ i.val < F.inputs.val.length := by scalar_tac
      step as ⟨m, em⟩
      rw [if_neg lt, ← em] at h
      exact set_loop L _ _ m d (by rw [hs (by omega), em]) ⟨em, ht.2, ht.1⟩ hd h
/-- deal reads lengths alone from the layout. -/
theorem deal_spec (L : Live r x) (F : Fresh) (h : deal F x = .ok x') (hx : ∀ w ∈ F.xi.val, ∃ c < 2 ^ 32, IsWire x.plan w.val .Residue c)
    (ht : F.top.val ≤ 9 ∧ F.digits.val ≤ 23) (hi : ∀ v ∈ F.inputs.val, v.val.length = 22 + F.top.val)
    (hs : F.inputs.val.length < F.xi.val.length → F.set.val.length = F.digits.val + F.top.val) :
    batch.deal r F ⦃ r' => Live r' x' ∧ Still x x' ⦄ := by
  unfold batch.deal batch.deal_loop
  refine each_loop _ (fun _ s a => Live s a ∧ Still x a) _ F.xi.len _ h ⟨L, .refl _⟩ ?_ ?_
  · rintro i it it' s a a' hi' nx ⟨h1, h2⟩ ea
    simp only [batch.deal_loop.body, nx, bind_tc_ok]
    step with deal_one_spec h1 F i hi' ea (h2.1 ▸ hx) ht hi hs as ⟨s', a1, a2⟩
    exact ⟨_, rfl, a1, h2.trans a2⟩
  · rintro it it' s nx h
    simp only [batch.deal_loop.body, nx, bind_tc_ok]
    exact ⟨_, rfl, h⟩

end Refine.NunatakCores.Prep
