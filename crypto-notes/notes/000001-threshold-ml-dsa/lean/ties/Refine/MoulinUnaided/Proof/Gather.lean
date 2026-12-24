import Refine.MoulinUnaided.Proof.GatherClose
/-! # src/gather.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] (w : Wide) {G : gather.Gather} {g : Gather}
include w

theorem gather_new {fs : alloc.vec.Vec wire.Field} {p ps fl} (hp : PartiesAre p ps) (hf : FieldsAre fs.val ps fl) :
    gather.Gather.new fs p ⦃ G => GatherIs G ⟨fl, ps, fun _ => none⟩ ⦄ := opening_spec hp hf
variable (h : GatherIs G g)
include h
theorem gather_owing : gather.Gather.owing G ⦃ l => nats l.val = g.owing ⦄ := owing_spec h
theorem gather_take (j : Usize) (y : Slice U8) : gather.Gather.take G j y ⦃ r => match g.take j.val (bytes y.val) with
    | .ok g' => r.1 = .Ok () ∧ GatherIs r.2 g'
    | .error a => r.1 = .Err a ∧ r.2 = G ⦄ := take_spec w h j y
theorem gather_products : gather.Gather.products G ⦃ s => nats s.val = g.products ⦄ := products_spec h
theorem gather_close (all : g.owing = []) {v : alloc.vec.Vec (alloc.vec.Vec U64)} {handed}
    (hv : List.Forall₂ (fun x y => Holding x.val y) v.val handed) (hh : Hands g handed) :
    gather.Gather.close G v ⦃ r => LandedIs r.1 (g.landed handed) ∧ (owned r.2.val =
      (g.parties.places .all).map fun j => g.fields.zipIdx.flatMap fun (f, i) => g.own handed j i f) ∧
      ∀ x ∈ r.2.val, x.val.length ≤ 2 ^ 60 ⦄ := by
  refine spec_mono (close_spec w h all hv hh) fun r hr => ⟨hr.1, hr.2, fun x hx => ?_⟩
  have mem : bytes x.val ∈ owned r.2.val := List.mem_map_of_mem hx
  obtain ⟨j, -, e⟩ := List.mem_map.1 (hr.2 ▸ mem)
  have := h.fields.few
  rw [← bytes_length, ← e]
  exact (flatMap_le (B := 2 ^ 50) fun y hy => (h.whole all).own_le hh (List.fst_mem_of_mem_zipIdx hy) _ _).trans (by simp; omega)
omit X w in
/-- The coordinator's reply has the round's form. -/
theorem landed_formed (all : g.owing = []) {handed} (hh : Hands g handed) {ch : Chan} (hp : g.parties = ch.parties)
    (hc : ¬ ch.party) : (g.landed handed).Formed ch := by
  refine ⟨hp, fun i f hf => ⟨fun _ => ?_, fun c => absurd c hc⟩⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hf
  have hi' : i < g.fields.length := hi
  rw [← hp, List.getD_eq_getElem _ _ (by simpa [Gather.landed] using hi')]
  simpa [Gather.landed] using (h.whole all).common_fits hh hi'
end Refine.MoulinUnaided.Wire
