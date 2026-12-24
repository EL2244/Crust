import Refine.Frazil.Proof.Batch.MadeAttempt
import Refine.Frazil.Proof.Batch.MadeKit
/-! # What a batch has made -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.Frazil.Proof
variable {p : Profile}

theorem snoc_at {α : Type} {l : List α} {a x : α} {k y : ℕ} (hl : l.length = k) (h : (l ++ [a])[y]? = some x) :
    y < k ∧ l[y]? = some x ∨ y = k ∧ x = a := by
  rcases lt_trichotomy y k with c | rfl | c
  · exact .inl ⟨c, by rwa [List.getElem?_append_left (by omega)] at h⟩
  · exact .inr ⟨rfl, by simpa [← hl] using h.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h
    cases h

variable [X : Ext]
theorem attempts_loop (W : Words64) (B : batch.Batch) (out : Made) (h : Loose p) (ho : Admits p B.order) (S : Shaped p B.order B.layout)
    (R : Passed p B.order B.layout B.run) (F : Formed p B) {j : ℕ} (hl : B.drawn.attempts.val.length = B.order.attempts.val)
    (sh : ∀ y, ∀ d ∈ B.drawn.attempts.val[y]?, Shape p j B.order.turn.val y d) (hout : out.nonces.val = [] ∧ out.attempts.val = []) :
    batch.Batch.made_loop0 ⟨0#usize, B.order.attempts⟩ B p out ⦃ B' out' => B' = { B with drawn.attempts := B'.drawn.attempts } ∧
      out' = { out with nonces := out'.nonces, attempts := out'.attempts } ∧
      out'.nonces.val.length = B.order.attempts.val ∧ out'.attempts.val.length = B.order.attempts.val ∧
      (∀ y, ∀ x ∈ out'.nonces.val[y]?, FitNonce p j B.order.turn.val y x) ∧ (∀ z ∈ out'.attempts.val, FitAttempt p z) ∧
      ∀ y, ∀ d ∈ B.drawn.attempts.val[y]?, ∀ x ∈ out'.nonces.val[y]?, ∀ z ∈ out'.attempts.val[y]?, MadeAttempt p B B.run y d x z ⦄ := by
  have a128 := ho.1
  unfold batch.Batch.made_loop0
  refine index_loop _ (fun k (s : batch.Batch × Made) => s.1 = { B with drawn.attempts := s.1.drawn.attempts } ∧
    (∀ y, k ≤ y → s.1.drawn.attempts.val[y]? = B.drawn.attempts.val[y]?) ∧
    s.2 = { out with nonces := s.2.nonces, attempts := s.2.attempts } ∧ s.2.nonces.val.length = k ∧ s.2.attempts.val.length = k ∧
    (∀ y, ∀ x ∈ s.2.nonces.val[y]?, FitNonce p j B.order.turn.val y x) ∧ (∀ z ∈ s.2.attempts.val, FitAttempt p z) ∧
    ∀ y, ∀ d ∈ B.drawn.attempts.val[y]?, ∀ x ∈ s.2.nonces.val[y]?, ∀ z ∈ s.2.attempts.val[y]?, MadeAttempt p B B.run y d x z)
    _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, rfl, by simp [hout.1], by simp [hout.2], by simp [hout.1], by simp [hout.2], by simp [hout.1]⟩ ?_ ?_
  · rintro i it it' ⟨B1, o1⟩ hi e ⟨eB, same, eo, l1, l2, f1, f2, made⟩
    dsimp only at eB same eo l1 l2 f1 f2 made
    obtain ⟨A, rfl⟩ : ∃ A, B1 = { B with drawn.attempts := A } := ⟨_, eB⟩
    obtain ⟨d, hd⟩ : ∃ d, B.drawn.attempts.val[i.val]? = some d := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    simp only [batch.Batch.made_loop0.body, e, bind_tc_ok]
    apply spec_bind (attempt_spec W { B with drawn.attempts := A } i o1 h ho hi S R F ((same _ le_rfl).trans hd) (sh _ d hd)
      ⟨by omega, by omega⟩)
    rintro ⟨B2, o2⟩ ⟨d', x, z, rfl, e2, n2, a2, m, fx, fz⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, fun y hy => ?_, ?_, by simp [n2, l1], by simp [a2, l2], fun y x' hx' => ?_, fun z' hz' => ?_,
      fun y d'' hd'' x' hx' z' hz' => ?_⟩
    · rw [← same y (by omega)]
      simp [List.getElem?_set_ne (show i.val ≠ y by omega)]
    · dsimp only
      rw [e2, eo]
    · dsimp only at hx'
      rcases snoc_at l1 (n2 ▸ hx') with ⟨-, c⟩ | ⟨rfl, rfl⟩
      · exact f1 y x' c
      · exact fx
    · dsimp only at hz'
      rcases List.mem_append.1 (a2 ▸ hz') with c | c
      · exact f2 z' c
      · exact List.mem_singleton.1 c ▸ fz
    · dsimp only at hx' hz'
      rcases snoc_at l1 (n2 ▸ hx') with ⟨c, c1⟩ | ⟨rfl, rfl⟩ <;> rcases snoc_at l2 (a2 ▸ hz') with ⟨c', c2⟩ | ⟨c', rfl⟩
      · exact made y d'' hd'' x' c1 z' c2
      · omega
      · omega
      · obtain rfl : d = d'' := Option.some.inj (hd.symm.trans hd'')
        exact ⟨m.slot, m.points, m.moved, m.u, m.gamma⟩
  · rintro it it' ⟨B1, o1⟩ e ⟨eB, -, rest⟩
    simp only [batch.Batch.made_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, eB, rest⟩

theorem kits_loop (W : Words64) (B : batch.Batch) (n : Usize) (out : Made) (h : Loose p) (ho : Admits p B.order)
    (hn : n.val = madeKits p B.order) (S : Shaped p B.order B.layout) (R : Passed p B.order B.layout B.run)
    (hm : Sized (madeKits p B.order) (m₀ p) B.drawn.masks.val) (hout : out.kits.val = []) :
    batch.Batch.made_loop1 ⟨0#usize, n⟩ B p out ⦃ out' => out' = { out with kits := out'.kits } ∧ out'.kits.val.length = n.val ∧
      ∀ y, ∀ x ∈ out'.kits.val[y]?, FitKit p (cells p) x ∧ x.slot.val = y % p.slots.val ∧
        ∀ l ∈ B.layout.kits.val[y % p.slots.val]?, MadeKit p B B.run y l x ⦄ := by
  have mk : madeKits p B.order ≤ 512 := by have := ho.1; have := ho.2.1; unfold madeKits; split <;> omega
  have bg := big
  unfold batch.Batch.made_loop1
  refine index_loop _ (fun k (o : Made) => o = { out with kits := o.kits } ∧ o.kits.val.length = k ∧
    ∀ y, ∀ x ∈ o.kits.val[y]?, FitKit p (cells p) x ∧ x.slot.val = y % p.slots.val ∧
      ∀ l ∈ B.layout.kits.val[y % p.slots.val]?, MadeKit p B B.run y l x) _ _ _ _ (by simp) ⟨rfl, by simp [hout], by simp [hout]⟩ ?_ ?_
  · rintro i it it' o hi e ⟨eo, l, made⟩
    simp only [batch.Batch.made_loop1.body, e, bind_tc_ok]
    apply spec_bind (kit_spec W B i h ho (by omega) S R hm)
    intro x hx
    step as ⟨v, hv⟩
    refine ⟨_, rfl, by rw [eo], by simp [hv, l], fun y x' hx' => ?_⟩
    dsimp only at hx'
    rcases snoc_at l (hv ▸ hx') with ⟨-, c⟩ | ⟨rfl, rfl⟩
    · exact made y x' c
    · exact hx
  · rintro it it' o e I
    simp only [batch.Batch.made_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, I⟩

theorem made_spec (W : Words64) (B : batch.Batch) (g : Digest) (h : Loose p) (ho : Admits p B.order) (S : Shaped p B.order B.layout)
    (R : Passed p B.order B.layout B.run) {j : ℕ} (D : Drawn p j B) (F : Formed p B) :
    batch.Batch.made B p g ⦃ m _ => IsMade p B B.run g m ∧ FitMade p j m ⦄ := by
  obtain ⟨σ, -, rfl, D⟩ := D
  unfold batch.Batch.made
  simp only [Run.impl.rid, take_vec, bind_tc_ok]
  step as ⟨n, hn⟩
  apply spec_bind (attempts_loop (j := σ.me) W
    { B with drawn := { B.drawn with steps := alloc.vec.Vec.new U32, own_step := alloc.vec.Vec.new U32 } } _ h ho S R F D.attempts.1
    (fun y d hd => by obtain ⟨c, rfl⟩ := List.getElem?_eq_some_iff.1 hd; exact shape_of (D.attempts.2 y c))
    (by simp [alloc.vec.Vec.with_capacity]))
  rintro ⟨B1, o1⟩ ⟨eB, eo, l1, l2, f1, f2, made⟩
  obtain ⟨A, rfl⟩ : ∃ A, B1 = { B with
    drawn := { B.drawn with attempts := A, steps := alloc.vec.Vec.new U32, own_step := alloc.vec.Vec.new U32 } } := ⟨_, eB⟩
  obtain ⟨N, T, rfl⟩ : ∃ N T, o1 = ⟨B.order, B.run.rid, g, N, T, alloc.vec.Vec.with_capacity items.Kit n, B.drawn.steps,
    B.drawn.own_step⟩ := ⟨_, _, eo⟩
  apply spec_bind (kits_loop W { B with
    drawn := { B.drawn with attempts := A, steps := alloc.vec.Vec.new U32, own_step := alloc.vec.Vec.new U32 } } n _ h ho hn S R
    (sized_of (m₀_pos p) D.masks) (by simp [alloc.vec.Vec.with_capacity]))
  rintro o2 ⟨e2, l3, kits⟩
  obtain ⟨K, rfl⟩ : ∃ K, o2 = ⟨B.order, B.run.rid, g, N, T, K, B.drawn.steps, B.drawn.own_step⟩ := ⟨_, e2⟩
  rw [spec_ok]
  refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨l1, l2, l3.trans hn⟩, fun y d hd x hx z hz => ?_, fun y x hx l hl => ?_⟩,
    ho, ⟨l1, fun a ha => f1 a _ (List.getElem?_eq_getElem ha)⟩, ⟨l2, f2⟩, ⟨l3.trans hn, fun y hy => ?_⟩,
    sized_of (M₀_pos p) D.steps, sized_of (M₀_pos p) D.ownStep⟩
  · have m := made y d hd x hx z hz
    exact ⟨m.slot, m.points, m.moved, m.u, m.gamma⟩
  · have m := (kits y x hx).2.2 l hl
    exact ⟨m.slot, m.mask, m.bits⟩
  · have m := kits y _ (List.getElem?_eq_getElem hy)
    exact ⟨m.1, m.2.1⟩

theorem finishes_holds : Finishes := by
  intro W sh B reply a r p
  refine ⟨?_, fun h ho e => ?_⟩
  · unfold batch.Batch.waits_for_verdict Run.waits_for_verdict seed_engine.run.Stage.Insts.CoreCmpPartialEqStage.eq
    cases B.run.stage <;> simp [read_discriminant, seed_engine.run.Stage.read_discriminant]
  · cases a with
    | Err x =>
      simp [batch.Batch.finish, e, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok g =>
      intro j S R D F
      simp only [batch.Batch.finish, e, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
      apply spec_bind (made_spec (j := j) W { B with run := r } g h ho S R D F)
      rintro ⟨m, B'⟩ ⟨hm, fm⟩
      refine (spec_ok _).2 ⟨m, rfl, ⟨hm.names, hm.counts, fun y d hd x hx z hz => ?_, fun y x hx l hl => ?_⟩, fm⟩
      · have m := hm.attempts y d hd x hx z hz
        exact ⟨m.slot, m.points, m.moved, m.u, m.gamma⟩
      · have m := hm.kits y x hx l hl
        exact ⟨m.slot, m.mask, m.bits⟩

omit X in
theorem forms_holds : Forms := by
  intro sh B d r p h ho L
  have sz := h.sizes
  have dg := h.deg_le
  split
  · rename_i none
    simp only [worked, formed, none, List.takeWhile_nil, List.map_nil, List.append_nil, toVec_self]
  · rename_i some
    intro empty pass
    obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ some
    obtain ⟨m₀, due⟩ := List.mem_filter.1 hx₀
    have all : dueNonces B.layout r = B.layout.nonces.val.zipIdx := List.filter_eq_self.2 fun x hx => by
      rw [L.level x.1 (List.fst_mem_of_mem_zipIdx hx) x₀.1 (List.fst_mem_of_mem_zipIdx m₀)]; exact due
    have whole : (dueNonces B.layout r).takeWhile (fun x => ¬ OddIn r (ofNonces x.1 0 ++ ofNonces x.1 1)) = B.layout.nonces.val.zipIdx := by
      rw [← all]
      exact List.takeWhile_eq_self_iff.2 fun x hx => decide_eq_true fun c => pass (.inr (.inl ⟨x, hx, c⟩))
    have len : B.layout.nonces.val.length ≤ 9 := by rw [L.shaped.slots.1]; omega
    have e : (worked sh B d r).x.val.val = B.layout.nonces.val.zipIdx.map fun x =>
        let part (a : ℕ) := words (planes (places a * tries p B.order x.2) (nonce p B.order r 64 x a))
        Array.make 2#usize [part 0, part 1] := by
      simp only [worked, formed, empty, List.nil_append]
      rw [whole, toVec_val (by simp; omega)]
    refine ⟨by rw [e]; simp [worked], fun ⟨v, s⟩ hv a ha => ?_⟩
    rw [e, List.mk_mem_zipIdx_iff_getElem?, List.getElem?_map, List.getElem?_zipIdx] at hv
    obtain ⟨⟨l, s'⟩, hl, rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨l', -, hl'⟩ := Option.map_eq_some_iff.1 hl
    obtain ⟨-, rfl⟩ : l' = l ∧ 0 + s = s' := Prod.mk.inj hl'
    have tr : tries p B.order (0 + s) ≤ 128 := (inSlot_le (p := p) h _ _).trans ho.1
    have fit (b : ℕ) : (words (planes (places b * tries p B.order (0 + s)) (nonce p B.order r 64 (l, 0 + s) b))).val.length =
        deg p * (places b * tries p B.order s) := by
      have := Nat.mul_le_mul dg.2.1 (Nat.mul_le_mul (places_le b).2 tr)
      rw [words_length (by rw [planes_length]; omega), planes_length, Nat.zero_add]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · exact fit 0
    · exact fit 1

end Refine.Frazil.Batch
