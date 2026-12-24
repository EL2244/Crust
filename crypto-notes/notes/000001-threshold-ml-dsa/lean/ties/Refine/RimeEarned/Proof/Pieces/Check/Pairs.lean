import Refine.RimeEarned.Proof.Pieces.Check.Words
import Refine.RimeEarned.Proof.Spectrum
/-! # Samples in the form that the tables read -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext]
theorem places_of_spec {c z} (h : IsSparse c z) (sign : I16) (hs : sign.val ≠ 0) :
    check.places_of c sign ⦃ r => nats r.val = ((List.range 256).filter (co z · = sign.val)).map (255 - ·) ⦄ := by
  have := usize_big
  have ls := h.support_all
  have hl := h.len_le
  unfold check.places_of check.places_of_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length ≤ k ∧
    nats o.val = (((support z 256).take k).filter (co z · = sign.val)).map (255 - ·)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' o hi e ⟨o1, o2⟩
    obtain ⟨p1, p2, -⟩ := h.place hi
    have t : (support z 256).take (i.val + 1) = (support z 256).take i.val ++ [(support z 256)[i.val]!] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), getElem!_pos _ _ (by omega)]; rfl
    unfold check.places_of_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (sign_at_spec h i hi) fun u hu => ?_
    split
    · next q =>
      refine spec_bind (aget c.at i (by simp; omega)) fun v hv => ?_
      rw [← hv] at p1
      step as ⟨w, hw⟩
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, by simp [ho', o1], ?_⟩
      rw [t, List.filter_append, List.map_append, ← o2, List.filter_cons, ← hu, q, decide_eq_true rfl, if_pos rfl, ho', ← p1]
      simp [nats, hw]
    · next q =>
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [t, List.filter_append, List.filter_cons, ← hu, decide_eq_false fun d => q (IScalar.eq_of_val_eq d), if_neg nofun,
        List.filter_nil, List.append_nil, o2]
  · rintro it it' o e ⟨-, o2⟩
    unfold check.places_of_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [o2, List.take_of_length_le (by omega), support, List.filter_filter]
    refine congrArg _ (List.filter_congr fun a _ => ?_)
    by_cases q : co z a = sign.val <;> simp [q, hs]
theorem pairs_of_spec {ρ : Row} (hk : ρ.k = 6) (hP : ρ.nP = 1536) (found : Slice samples.Sample) {ys}
    (h : List.Forall₂ (IsSample ρ) found.val ys) : check.pairs_of found ⦃ r => List.Forall₂ (IsDrawn ρ.m) r.val ys ⦄ := by
  have ll := h.length_eq
  have := found.property
  unfold check.pairs_of check.pairs_of_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec check.Pair) => List.Forall₂ (IsDrawn ρ.m) o.val (ys.take k)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ho
    have hi : i.val < found.val.length := by simpa using hi
    have lo : o.val.length = i.val := by rw [ho.length_eq, List.length_take]; omega
    have d := h.get hi (ll ▸ hi)
    simp only [List.get_eq_getElem] at d
    unfold check.pairs_of_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    rw [← hx] at d
    refine spec_bind (places_of_spec d.c.1 1#i16 (by simp)) fun v hv => spec_bind (places_of_spec d.c.1 (-1)#i16 (by simp)) fun w hw => ?_
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', List.take_add_one, List.getElem?_eq_getElem (ll ▸ hi), Option.toList_some]
    exact List.rel_append ho (.cons ⟨d.c.1.ball, d.auto, hv, hw, by have := d.sets; rwa [hk, hP] at this⟩ .nil)
  · rintro it it' o e ho
    unfold check.pairs_of_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at ho⟩
end Refine.RimeEarned.Pieces.Check
