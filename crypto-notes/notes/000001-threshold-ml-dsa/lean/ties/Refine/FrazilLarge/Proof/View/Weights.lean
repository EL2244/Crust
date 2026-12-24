import Refine.FrazilLarge.Proof.View.Base
/-! # Points and weights of ranks -/
noncomputable section
namespace Refine.FrazilLarge.View
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open large_engine.base (Ring)
open large_engine.points (Terms)
open Common (Bytes Vec)
open Refine.LargeEngine.Proof Refine.LargeEngine.Calls
variable {Self : Type} {ty : UScalarTy} (B : large_engine.base.Base Self (UScalar ty)) {ρ : Ring} [L : Laws B ρ]

theorem elems_push {l : List Element} {y : List (Pt ρ)} {a x} (h : AreElems ρ l y) (ha : IsElem ρ a x) : AreElems ρ (l ++ [a]) (y ++ [x]) :=
  List.rel_append h (.cons ha .nil)
theorem nats_succ {ty} (l : List (UScalar ty)) {i : ℕ} (h : i < l.length) : (nats l).take (i + 1) = (nats l).take i ++ [l[i].val] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]; simp [nats]
include L
@[step] theorem nodes_spec (p : Profile) (hp : Seated p) (P : Slice Usize) (hP : ∀ l ∈ P.val, l.val < p.terms.n.val) :
    view.nodes B p P ⦃ r => AreElems ρ r.val ((nats P.val).map (pointAt p.terms ρ)) ⦄ := by
  have v := seated_valid L.words64 hp
  have := P.property
  unfold view.nodes view.nodes_loop
  refine index_loop _ (fun i (o : alloc.vec.Vec Element) => o.val.length = i ∧ AreElems ρ o.val (((nats P.val).take i).map (pointAt p.terms ρ)))
    _ _ _ _ (by simp) ⟨by simp, by simpa using .nil⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < P.val.length := by simpa using hi
    simp only [view.nodes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, hj⟩
    refine spec_bind (Terms.point_spec B p.terms j (number_lt v (hP _ (hj ▸ List.getElem_mem hi)))) fun a ha => ?_
    refine spec_bind (alloc.vec.Vec.push_spec o a (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, by simp [ho', h1], ?_⟩
    rw [ho', nats_succ _ hi, List.map_append, ← hj]
    exact elems_push h2 ha
  · rintro it it' o e ⟨-, h2⟩
    simp only [view.nodes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h2⟩
/-- The product of the differences of x from the points of the others. -/
theorem product_spec (e : ρ ≠ .Huge) (t : Terms) (v : Valid t) (P : Slice Usize) (hP : ∀ l ∈ P.val, l.val < t.n.val) (j : Usize) (a b : Element)
    (x y : Pt ρ) (ha : IsElem ρ a x) (hb : IsElem ρ b y) : view.weights_loop0 B ⟨0#usize, P.len⟩ t P j a b ⦃ r =>
      IsElem ρ r (y * (((nats P.val).filter (· ≠ j.val)).map fun l => x - pointAt t ρ l).prod) ⦄ := by
  unfold view.weights_loop0
  refine index_loop _ (fun i (o : Element) => IsElem ρ o (y * ((((nats P.val).take i).filter (· ≠ j.val)).map fun l => x - pointAt t ρ l).prod))
    _ _ _ _ (by simp) (by simpa using hb) ?_ ?_
  · rintro i it it' o hi e' h
    have hi : i.val < P.val.length := by simpa using hi
    simp only [view.weights_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    step as ⟨k, hk⟩
    rw [nats_succ _ hi, List.filter_append, List.map_append, List.prod_append, ← mul_assoc, ← hk]
    split <;> rename_i c
    · have c : k.val ≠ j.val := by scalar_tac
      step as ⟨k', hk'⟩
      obtain rfl : k' = k := hk'.trans hk.symm
      refine spec_bind (Terms.point_spec B t k' (number_lt v (hP _ (hk ▸ List.getElem_mem hi)))) fun u hu => ?_
      refine spec_bind (points.sub_spec B e _ _ _ _ ha hu) fun d hd => spec_bind (points.mul_spec B e _ _ _ _ h hd) fun o' ho' => ?_
      exact (spec_ok _).2 ⟨_, rfl, by simpa [c] using ho'⟩
    · have c : k.val = j.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simpa [c] using h⟩
  · rintro it it' o e' h
    simp only [view.weights_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
@[step] theorem weights_spec (e : ρ ≠ .Huge) (p : Profile) (hp : Seated p) (P : Slice Usize) (hP : ∀ l ∈ P.val, l.val < p.terms.n.val)
    (j count : Usize) (hj : j.val < p.terms.n.val) (hc : count.val ≤ 256) :
    view.weights B p P j count ⦃ r => AreElems ρ r.val ((List.range count.val).map (weightOver ρ p.terms (nats P.val) j.val)) ⦄ := by
  have v := seated_valid L.words64 hp
  have := usize_big
  unfold view.weights
  refine spec_bind (Terms.point_spec B p.terms j (number_lt v hj)) fun x hx => ?_
  refine spec_bind (points.constant_spec _ _ (scalar_one ρ)) fun one h1 => ?_
  refine spec_bind (product_spec B e _ v P hP j _ _ _ _ hx h1) fun d hd => spec_bind (points.inverse_spec B e _ _ hd) fun u hu => ?_
  unfold view.weights_loop1
  refine index_loop _ (fun i (o : alloc.vec.Vec Element) => o.val.length = i ∧
    AreElems ρ o.val ((List.range i).map (weightOver ρ p.terms (nats P.val) j.val))) _ _ _ _ (by simp) ⟨by simp, by simpa using .nil⟩ ?_ ?_
  · rintro s it it' o hs e' ⟨h2, h3⟩
    simp only [view.weights_loop1.body, e', bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Terms.slot_spec B p.terms s (by omega)) fun a ha => ?_
    refine spec_bind (show view.weights_loop1_loop0 B _ _ P j u a ⦃ _ ⦄ from product_spec B e _ v P hP j _ _ _ _ ha hu) fun w hw => ?_
    refine spec_bind (alloc.vec.Vec.push_spec o w (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, by simp [ho', h2], ?_⟩
    rw [ho', List.range_succ, List.map_append]
    refine elems_push h3 ?_
    rwa [weightOver, mul_comm, ← one_mul (List.prod (List.map (fun l => pointAt _ _ _ - _) _)), ← Int.cast_one]
  · rintro it it' o e' ⟨-, h3⟩
    simp only [view.weights_loop1.body, e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h3⟩

end Refine.FrazilLarge.View
