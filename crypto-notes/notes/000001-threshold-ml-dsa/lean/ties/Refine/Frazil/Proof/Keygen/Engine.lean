import Refine.Frazil.Statement.Keygen
import Refine.Frazil.Proof.Keygen.Roots
import Refine.Frazil.Proof.Keygen.Tree
import Refine.Frazil.Proof.Keys
import Refine.SeedEngine.Proof.Plan.Reduced
/-! # What key generation reads from a run, and gives to it -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program (Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (vec word set)
open Refine.SeedEngine.Large (P Fp RedP IsP resP)
open Refine.SeedEngine (q Fq)
open Refine.SeedEngine.Batch (InRange)
open Refine.SeedEngine.Batch.Proof.Range (reduced_ok)

theorem vec_val {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (vec l).val = l := by simp [Refine.Frazil.Script.vec, h]
theorem vec_eq {α : Type} {v : alloc.vec.Vec α} {l : List α} (h : v.val = l) : v = vec l :=
  alloc.vec.Vec.ext _ _ (by rw [vec_val (h ▸ v.property), h])
theorem word_eq (x : Usize) : word x.val = x := by
  obtain ⟨b⟩ := x
  exact congrArg UScalar.mk (BitVec.ofNat_toNat ..) |>.trans (by rw [BitVec.setWidth_eq])
theorem word_of {x : Usize} {n : ℕ} (h : x.val = n) : x = word n := h ▸ (word_eq x).symm
theorem set_of {x : U32} {n : ℕ} (h : x.val = n) : x = set n := by
  subst h
  obtain ⟨b⟩ := x
  exact (congrArg UScalar.mk (BitVec.ofNat_toNat ..) |>.trans (by rw [BitVec.setWidth_eq])).symm

theorem wide_of (d : Data) : store.Data.wide d ⦃ s => s.val = wideIn (some d) ⦄ := by
  cases d <;> simp [store.Data.wide, wideIn, Shared0Slice.Insts.CoreDefaultDefault.default]
theorem words_of (d : Data) : store.Data.words d ⦃ s => s.val = wordsIn (some d) ⦄ := by
  cases d <;> simp [store.Data.words, wordsIn, Shared0Slice.Insts.CoreDefaultDefault.default]
theorem residues_of (d : Data) : store.Data.residues d ⦃ s => s.val = residuesIn (some d) ⦄ := by
  cases d <;> simp [store.Data.residues, residuesIn, Shared0Slice.Insts.CoreDefaultDefault.default]
theorem lt_of_wide {v : List Data} {i : ℕ} (h : 0 < (wideIn v[i]?).length) : i < v.length := by
  by_contra c
  rw [List.getElem?_eq_none (by omega)] at h
  simp [wideIn] at h
theorem lt_of_words {v : List Data} {i : ℕ} (h : 0 < (wordsIn v[i]?).length) : i < v.length := by
  by_contra c
  rw [List.getElem?_eq_none (by omega)] at h
  simp [wordsIn] at h

theorem wide_spec (r : Run) (w : Wire) (h : w.val < r.store.points.val.length) :
    Run.wide r w ⦃ s => s.val = wideIn r.store.points.val[w.val]? ⦄ := by
  unfold Run.wide store.Store.point
  step as ⟨d, hd⟩
  rw [List.getElem?_eq_getElem h, ← hd]
  exact wide_of d
theorem public_at (r : Run) (u : Public) (h : u.val < r.store.publics.val.length) :
    store.Store.public r.store u ⦃ d => r.store.publics.val[u.val]? = some d ⦄ := by
  unfold store.Store.public
  step as ⟨d, hd⟩
  rw [List.getElem?_eq_getElem h, hd]
theorem has_spec (r : Run) (w : Wire) {n : ℕ} (h : Has r (w, n)) (hn : 0 < n) :
    Run.wide r w ⦃ s => s.val.length = n ∧ RedP s.val ∧ residues s.val = points r w ⦄ :=
  spec_mono (wide_spec r w (lt_of_wide (h.1 ▸ hn))) fun _ e => ⟨e ▸ h.1, e ▸ h.2.1, by rw [e, points]⟩
theorem shows_spec (r : Run) (u : Public) {n : ℕ} (h : Shows r (u, n)) (hn : 0 < n) :
    Run.public_wide r u ⦃ s => s.val.length = n ∧ RedP s.val ∧ residues s.val = shown r u ⦄ := by
  unfold Run.public_wide
  step with public_at r u (lt_of_wide (h.1 ▸ hn)) as ⟨d, hd⟩
  exact spec_mono (wide_of d) fun _ e => by rw [← hd] at e; exact ⟨e ▸ h.1, e ▸ h.2, by rw [e, shown]⟩
theorem public_bits_spec (r : Run) (l) (h : HasRho r.store.publics.val l) :
    Run.public_bits r l.rho ⦃ s => s.val = wordsIn r.store.publics.val[l.rho.val]? ⦄ := by
  unfold Run.public_bits
  step with public_at r l.rho (lt_of_words (lt_of_lt_of_le (by decide) h)) as ⟨d, hd⟩
  exact hd ▸ words_of d
theorem public_residues_spec (r : Run) (u : Public) (h : u.val < r.store.publics.val.length) :
    Run.public_residues r u ⦃ s => s.val = residuesIn r.store.publics.val[u.val]? ⦄ := by
  unfold Run.public_residues
  step with public_at r u h as ⟨d, hd⟩
  exact hd ▸ residues_of d

theorem ring_same (a : program.Ring) (h : a = .Large ∨ a = .Residue) : program.Ring.Insts.CoreCmpPartialEqRing.eq a a = ok true := by
  rcases h with rfl | rfl <;> simp [program.Ring.Insts.CoreCmpPartialEqRing.eq] <;> rfl
theorem given_true (r : Run) (w : Wire) {ring n} (hr : ring = .Large ∨ ring = .Residue) (h : Takes r ring (w, n)) :
    Run.impl.given r w ring = ok true := by
  obtain ⟨hs, -, node, hn, e1, e2, -, e4⟩ := h
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hn
  have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node) r.plan.nodes w = ok node := by
    obtain ⟨x, ex, rfl⟩ := spec_imp_exists (show alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node) r.plan.nodes w
      ⦃ x => x = node ⦄ by step as ⟨x, hx⟩; rw [hx, e])
    exact ex
  unfold Run.impl.given Run.open_until
  rw [this]
  simp only [bind_tc_ok, e1, ring_same ring hr, e2, if_true]
  have e4' : r.done ≤ node.ready := e4
  rcases hs with hs | hs <;> rw [hs] <;> simp [run.Stage.Insts.CoreCmpPartialEqStage.eq, e4']
theorem count_spec (r : Run) (w : Wire) {ring n} (h : Takes r ring (w, n)) : program.Plan.count r.plan w ⦃ c => c.val = n ⦄ := by
  obtain ⟨-, -, node, hn, -, -, e3, -⟩ := h
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hn
  unfold program.Plan.count
  step as ⟨x, hx⟩
  rw [hx, e]; exact e3
theorem words_eq {v : alloc.vec.Vec U64} {l : List Fp} (h : Hold v.val l) : v = vec (l.map fun x => ⟨.ofNat _ x.val⟩) := by
  refine vec_eq (Refine.Frazil.Proof.Keys.nats_inj ?_)
  rw [h, nats, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  have := ZMod.val_lt x
  have := P_eq
  simp only [Function.comp, UScalar.val, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)).symm
theorem small_eq {v : alloc.vec.Vec U32} {l : List Fq} (h : nats v.val = l.map ZMod.val) : v = vec (l.map fun x => ⟨.ofNat _ x.val⟩) := by
  refine vec_eq (Refine.Frazil.Proof.Keys.nats_inj ?_)
  rw [h, nats, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  have : x.val < 8380417 := ZMod.val_lt x
  simp only [Function.comp, UScalar.val, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)).symm
theorem give_large_spec (r : Run) (w : Wire) (v : alloc.vec.Vec U64) {n : ℕ} {l : List Fp} (h : Takes r .Large (w, n)) (hv : Hold v.val l)
    (hl : l.length = n) : Run.give_large r w v ⦃ r' => r' = give r (large w l) ⦄ := by
  unfold Run.give_large
  rw [given_true r w (Or.inl rfl) h]
  obtain ⟨-, hw, node, hn, -, -, e3, -⟩ := h
  obtain ⟨hl', e⟩ := List.getElem?_eq_some_iff.1 hn
  have := hv.length
  simp only [bind_tc_ok, massert, if_true]
  step as ⟨x, hx⟩
  rw [if_pos (UScalar.eq_of_val_eq (by rw [hx, e, e3]; simp; omega))]
  simp only [reduced_ok (show InRange .Large (.Wide v) by simpa [InRange] using hv.red), bind_tc_ok]
  step as ⟨y, back, hy, hb⟩
  simp only [give, large, ← words_eq hv, hb]
  congr 2
  exact vec_eq (by simp)
theorem give_small_spec (r : Run) (w : Wire) (v : alloc.vec.Vec U32) {n : ℕ} {l : List Fq} (h : Takes r .Residue (w, n))
    (hv : nats v.val = l.map ZMod.val) (hl : l.length = n) : Run.give_residues r w v ⦃ r' => r' = give r (small w l) ⦄ := by
  unfold Run.give_residues
  rw [given_true r w (Or.inr rfl) h]
  obtain ⟨-, hw, node, hn, e1, -, e3, -⟩ := h
  obtain ⟨hl', e⟩ := List.getElem?_eq_some_iff.1 hn
  have : v.val.length = l.length := by simpa [nats] using congrArg List.length hv
  have red : InRange .Residue (.Residues v) := by
    simp only [InRange, reduceCtorEq, if_false]
    intro a ha
    obtain ⟨y, -, ey⟩ := List.mem_map.1 (show a.val ∈ l.map ZMod.val from hv ▸ List.mem_map_of_mem ha)
    exact ey ▸ ZMod.val_lt y
  simp only [bind_tc_ok, massert, if_true]
  step as ⟨x, hx⟩
  rw [if_pos (UScalar.eq_of_val_eq (by rw [hx, e, e3]; simp; omega))]
  step as ⟨x', hx'⟩
  simp only [hx', e, e1, reduced_ok red, bind_tc_ok]
  step as ⟨y, back, hy, hb⟩
  simp only [give, small, ← small_eq hv, hb]
  congr 2
  exact vec_eq (by simp)

/-- r' is r after some gifts to given wires. -/
structure After (r r' : Run) : Prop where
  same : r' = { r with store.points := r'.store.points }
  length : r'.store.points.val.length = r.store.points.val.length
  kept : ∀ w : ℕ, (∀ node ∈ r.plan.nodes.val[w]?, node.op ≠ .Given) → r'.store.points.val[w]? = r.store.points.val[w]?
theorem After.refl (r : Run) : After r r := ⟨rfl, rfl, fun _ _ => rfl⟩
theorem After.plan {r r'} (h : After r r') : r'.plan = r.plan ∧ r'.done = r.done ∧ r'.stage = r.stage ∧ r'.store.publics = r.store.publics := by
  rw [h.same]; exact ⟨rfl, rfl, rfl, rfl⟩
theorem After.takes {r r' ring x} (h : After r r') (t : Takes r ring x) : Takes r' ring x := by
  obtain ⟨e1, e2, e3, -⟩ := h.plan
  unfold Takes at *
  rwa [e1, e2, e3, h.length]
theorem After.has {r r' x} (h : After r r') (t : Has r x) : Has r' x ∧ points r' x.1 = points r x.1 := by
  have := h.kept _ t.2.2
  unfold Has points at *
  rw [this, h.plan.1]
  exact ⟨t, rfl⟩
theorem After.shows {r r' x} (h : After r r') (t : Shows r x) : Shows r' x ∧ shown r' x.1 = shown r x.1 := by
  unfold Shows shown at *
  rw [h.plan.2.2.2]
  exact ⟨t, rfl⟩
theorem After.give {r r' ring w n} (h : After r r') (t : Takes r ring (w, n)) (d : Data) : After r (give r' (w, d)) := by
  have e : (Keygen.give r' (w, d)).store.points.val = r'.store.points.val.set w.val d := vec_val (by simpa using r'.store.points.property)
  refine ⟨by rw [Keygen.give, h.same], by rw [e, List.length_set, h.length], fun j hj => ?_⟩
  obtain ⟨-, -, node, hn, -, e2, -⟩ := t
  rw [e, List.getElem?_set_ne (fun (c : w.val = j) => hj node (c ▸ hn) e2), h.kept j hj]

end Refine.Frazil.Keygen.Proof
