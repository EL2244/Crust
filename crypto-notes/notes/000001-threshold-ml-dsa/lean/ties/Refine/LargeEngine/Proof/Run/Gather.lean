import Refine.LargeEngine.Proof.Run.Kit
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- One turn of gathered. -/
def gatherTurn (P : Plan) (part : Grid) (y : Grid × ℕ) (i : ℕ) : Grid × ℕ := match (nodeAt P i).op with
  | .Drawn x => (gather y.1 y.2 part x.at.val (nodeAt P i).count.val, y.2 + (nodeAt P i).count.val)
  | _ => y
theorem gathered_eq (P : Plan) (k planes : ℕ) (part : Grid) :
    gathered P k planes part = ((drawnOf P k).foldl (gatherTurn P part) (Grid.zero planes (drawnLanes P k), 0)).1 := rfl
theorem gatherTurn_shape (P : Plan) (part : Grid) (l : List ℕ) (y : Grid × ℕ) :
    (l.foldl (gatherTurn P part) y).1.planes = y.1.planes ∧ (l.foldl (gatherTurn P part) y).1.count = y.1.count := by
  induction l generalizing y with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    unfold gatherTurn; split <;> simp [gather]
theorem gathered_shape (P : Plan) (k planes : ℕ) (part : Grid) :
    (gathered P k planes part).planes = planes ∧ (gathered P k planes part).count = drawnLanes P k := gatherTurn_shape ..
theorem mem_drawnOf {P : Plan} {k i : ℕ} (h : i ∈ drawnOf P k) :
    i < P.nodes.val.length ∧ ∃ x, (nodeAt P i).op = .Drawn x ∧ x.pool.val = k := by simpa [drawnOf] using h
theorem drawn_lies {P : Plan} (hP : Formed P) {i : ℕ} {x : Words} (hi : i < P.nodes.val.length) (h : (nodeAt P i).op = .Drawn x) :
    x.at.val + (nodeAt P i).count.val ≤ (poolAt P x.pool.val).2.val := by
  have := (hP.nodes i hi).2.2.2
  simp only [h] at this
  rcases this.2.2 with h | h
  · exact h.2.2
  · exact h.2.2.2

theorem gathered_spec {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ] (P : Plan) (hP : Formed P)
    (k : ℕ) (hk : k < P.pools.val.length) (nodes : Slice Usize) (lanes planes : Usize) (part : base.Data) (g : Grid)
    (hn : nats nodes.val = drawnOf P k) (hl : lanes.val = drawnLanes P k) (hd : IsData part (some (ρ, g))) (hp : planes.val ≤ g.planes)
    (hc : g.count = (poolAt P k).2.val) : run.gathered H P (nodes, lanes) part planes ⦃ r => Holds ρ r (gathered P k planes.val g) ⦄ := by
  have : Fact Words64 := ⟨Laws.words64 H.BaseInst⟩
  have um := Calls.wide
  have caps := hd.caps
  have le := (hP.pools.2 k hk).2.2.1
  have ln : nodes.val.length = (drawnOf P k).length := by rw [← hn]; simp [nats]
  unfold run.gathered run.gathered_loop
  simp only [uncurry_apply_pair]
  step with Calls.Planes.new_spec H.BaseInst planes lanes (by omega) (by omega) as ⟨out, ho⟩
  refine index_loop _ (fun i (s : Planes Self (UScalar ty) × Usize) =>
    let y := ((drawnOf P k).take i).foldl (gatherTurn P g) (Grid.zero planes.val (drawnLanes P k), 0)
    Holds ρ s.1 y.1 ∧ s.2.val = y.2 ∧ y.2 = (((drawnOf P k).take i).map fun i => (nodeAt P i).count.val).sum) _ _ _ _ (by simp)
    ⟨hl ▸ ho, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨x, a⟩ hi e ⟨h1, h2, h3⟩
    have hi' : i.val < (drawnOf P k).length := by simpa [← ln] using hi
    have ei : nodes.val[i.val].val = (drawnOf P k)[i.val] := by simp [← hn, nats]; rfl
    obtain ⟨m1, w, m2, m3⟩ := mem_drawnOf (List.getElem_mem hi')
    have lies := drawn_lies hP m1 m2
    have sh := gatherTurn_shape P g ((drawnOf P k).take i.val) (Grid.zero planes.val (drawnLanes P k), 0)
    have sum : (((drawnOf P k).take (i.val + 1)).map fun i => (nodeAt P i).count.val).sum ≤ drawnLanes P k :=
      List.Sublist.sum_le_sum ((List.take_sublist _ _).map _) (by simp)
    rw [List.take_succ_eq_append_getElem hi', List.map_append, List.sum_append, ← h3] at sum
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at sum
    dsimp only at h1 h2
    simp only [run.gathered_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, ej⟩
    have jj : j.val = (drawnOf P k)[i.val] := ej ▸ ei
    step as ⟨n, en⟩
    have nn : n = nodeAt P (drawnOf P k)[i.val] := by rw [en, Build.nodeAt_lt m1]; simp [jj]
    rw [nn, m2]
    dsimp only
    step as ⟨j', ej'⟩
    have jj' : j'.val = (drawnOf P k)[i.val] := ej' ▸ ei
    step as ⟨n', en'⟩
    have nn' : n' = nodeAt P (drawnOf P k)[i.val] := by rw [en', Build.nodeAt_lt m1]; simp [jj']
    subst nn'
    step with gathered_holds.2 H ρ x _ part g w.at a _ h1 hd (by rw [sh.1]; exact hp) (by rw [hc, ← m3]; exact lies)
      (by rw [sh.2, h2]; exact sum) as ⟨x', hx'⟩
    step as ⟨a', ea⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rw [List.take_succ_eq_append_getElem hi', List.foldl_append] <;>
      simp only [List.foldl_cons, List.foldl_nil, gatherTurn, m2]
    · exact h2 ▸ hx'
    · omega
    · rw [List.map_append, List.sum_append, h3]; simp
  · rintro it it' ⟨x, a⟩ e ⟨h1, -, -⟩
    simp only [run.gathered_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [← ln])] at h1

theorem stored_spec [Fact Words64] (k : Keys) (h : Fit k) : run.stored k ⦃ r => bytes r.val.val = storedOf k ⦄ := by
  have := Pairs.umax; have := h.terms.small; have := h.pairs
  simp only [run.stored, lift, bind_tc_ok]
  step as ⟨v, hv⟩
  step with Pairs.flattened k.pairs.deref (by simp [alloc.vec.Vec.deref]; omega) as ⟨f, hf⟩
  step with SeedEngine.Proof.digest_spec "large-engine/stored" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨d, hd⟩
  rw [Calls.to_vec _ (fun _ => rfl)]
  simp only [bind_tc_ok, zeroize.Zeroizing.new, spec_ok]
  have e : bytes (alloc.vec.Vec.val ⟨d.to_slice⟩) = bytes d.val := by simp [alloc.vec.Vec.val]
  rw [e, hd, storedOf, keptKeys, ← Pairs.byte_cast, ← hv]
  simp [joined, parts, Array.make, hf, keyList, bytes, List.flatMap, List.map_flatten, Function.comp_def]

end Refine.LargeEngine
