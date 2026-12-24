import Refine.RimeEarned.Proof.Lists
import Refine.Mldsa.Proof.Params
/-! # The calls of params.rs -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

open Basics ControlFlow
namespace Basics
theorem nats_get (l : List U64) (i : ℕ) : (nats l)[i]! = (l[i]!).val := by
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl
theorem cast_val (ty : UScalarTy) (u : U64) (h : u.val < 2 ^ ty.numBits) : (UScalar.cast ty u).val = u.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt h]
theorem cast_size (u : U64) (h : u.val < 2 ^ 32) : (UScalar.cast .Usize u).val = u.val :=
  cast_val _ u (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])))
end Basics
theorem coarse_step_spec (h : IsRow x ρ) : params.Row.coarse_step x ⦃ r => r.val = ρ.dA ⦄ := by
  have := h.sizes.L
  have hl := h.l
  unfold params.Row.coarse_step params.CELL
  step as ⟨r, hr⟩
  rw [hr, hl]; rfl
theorem fine_step_spec (h : IsRow x ρ) : params.Row.fine_step x ⦃ r => r.val = ρ.dB ⦄ := by
  have := h.sizes.L
  have := h.sizes.L'
  have hl := h.l
  have hr := h.ratio
  unfold params.Row.fine_step params.CELL
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hb, ha, hl, hr]; rfl
theorem steps_spec (h : IsRow x ρ) (p : Usize) : params.Row.steps x p ⦃ r => r.val = ρ.steps p.val ⦄ := by
  unfold params.Row.steps
  rw [Row.steps_eq, ← h.l0, ← h.l]
  split_ifs with a b b <;> first | exact (spec_ok _).2 rfl | scalar_tac
theorem cell_val : params.CELL.val = 523776 := by unfold params.CELL; rfl
theorem l1_spec (h : IsRow x ρ) : params.Row.l1 x ⦃ r => r.val = ρ.l ⦄ := by
  unfold params.Row.l1; step as ⟨p, hp⟩; rw [hp.l, h.set]
theorem k2_spec (h : IsRow x ρ) : params.Row.k2 x ⦃ r => r.val = ρ.k ⦄ := by
  unfold params.Row.k2; step as ⟨p, hp⟩; rw [hp.k, h.set]
theorem both_spec (h : IsRow x ρ) : params.Row.both x ⦃ r => r.val = ρ.l + ρ.k ⦄ := by
  have := h.sizes.k
  unfold params.Row.both
  refine spec_bind (l1_spec h) fun a ha => spec_bind (k2_spec h) fun b hb => ?_
  step as ⟨c, hc⟩; omega
theorem row_places_spec (h : IsRow x ρ) : params.Row.places x ⦃ r => r.val = ρ.nP ⦄ := by
  have := h.sizes.k
  unfold params.Row.places
  refine spec_bind (k2_spec h) fun b hb => ?_
  step as ⟨c, hc⟩; rw [hc, hb]; rfl
theorem scored_spec (h : IsRow x ρ) : params.Row.scored x ⦃ r => r.val = ρ.k - 1 ⦄ := by
  have := h.sizes.k
  unfold params.Row.scored
  refine spec_bind (k2_spec h) fun b hb => ?_
  step as ⟨c, hc⟩; omega
theorem row_refined_spec (h : IsRow x ρ) : params.Row.refined x ⦃ r => r.val = ρ.nR ⦄ := by
  have := h.sizes.nR; have hm := h.m; have := @usize_big
  unfold params.Row.refined
  refine spec_bind (scored_spec h) fun b hb => ?_
  have e : b.val * x.m.val = ρ.nR := by rw [hb, hm]; rfl
  step as ⟨c, hc⟩; omega
theorem row_terms_spec (h : IsRow x ρ) : params.Row.terms x ⦃ r => r.val = ρ.P.tau - 1 ⦄ := by
  have := h.sizes.shape
  unfold params.Row.terms; step as ⟨p, hp⟩
  have e := hp.tau; rw [h.set] at e
  have : 1 ≤ p.tau.val := by omega
  step as ⟨c, hc⟩; omega
theorem tilde_spec (h : IsRow x ρ) : params.Row.tilde x ⦃ r => r.val = ρ.P.lambda / 4 ⦄ := by
  unfold params.Row.tilde; step as ⟨p, hp⟩; rw [hp.hash, h.set]
theorem kind_eq (a b : params.Kind) : params.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (kind a = kind b)) := by
  cases a <;> cases b <;>
    simp [params.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, params.Kind.read_discriminant, kind]
theorem set_len_spec (h : IsRow x ρ) : params.Row.set_len x ⦃ r => r.val = ρ.setLen ⦄ := by
  unfold params.Row.set_len Row.setLen; rw [kind_eq, ← h.kind]; cases x.kind <;> simp [kind]
theorem tag_len_spec (h : IsRow x ρ) : params.Row.tag_len x ⦃ r => r.val = ρ.tagLen ⦄ := by
  unfold params.Row.tag_len Row.tagLen; rw [kind_eq, ← h.kind]; cases x.kind <;> simp [kind]
theorem first_party_spec (h : IsRow x ρ) : params.Row.first_party x ⦃ r => r.val = ρ.base ⦄ := by
  unfold params.Row.first_party Row.base; rw [kind_eq, ← h.kind]; cases x.kind <;> simp [kind]
theorem holders_spec (h : IsRow x ρ) : params.Row.holders x ⦃ r => r.val = ρ.N - ρ.T + 1 ⦄ := by
  have := h.sizes.N; have := h.n; have := h.t
  unfold params.Row.holders
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; omega
/-- Entry i of the places, as the calls row and place give it. -/
theorem IsPlaces.entry {u I} (hρ : ρ.Sizes) (hu : IsPlaces ρ u I) {i} (hi : i < ρ.nR) :
    i < u.at.val.length ∧ 0 < ρ.m ∧ i / ρ.m < ρ.k - 1 ∧ 256 * (1 + i / ρ.m) + (u.at.val[i]!).val = I[i]! := by
  obtain ⟨-, h2, h3, -, h5⟩ := hu
  have l : u.at.val.length = ρ.nR := by simpa [h3] using congrArg List.length h2
  have e := congrArg (·[i]?) h2
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (l ▸ hi : i < u.at.val.length), List.getElem?_eq_getElem (h3 ▸ hi : i < I.length),
    Option.map_some, Option.some.injEq] at e
  have := h5 i hi
  have := hρ.m
  rw [getElem!_pos I i (h3 ▸ hi)] at *
  rw [getElem!_pos _ i (l ▸ hi), e]
  exact ⟨l ▸ hi, by omega, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi), by omega⟩
theorem IsPlaces.length {u I} (hu : IsPlaces ρ u I) : u.at.val.length = ρ.nR := by simpa [hu.2.2.1] using congrArg List.length hu.2.1
theorem places_row_spec {u I} (hρ : ρ.Sizes) (hu : IsPlaces ρ u I) (i : Usize) (hi : i.val < ρ.nR) :
    params.Places.row u i ⦃ r => r.val = 1 + i.val / ρ.m ⦄ := by
  obtain ⟨-, h0, h5, -⟩ := hu.entry hρ hi
  have := hu.1; have := hρ.k
  unfold params.Places.row
  step as ⟨a, ha⟩
  rw [hu.1] at ha
  step as ⟨b, hb⟩
  rw [hb, ha]
theorem places_place_spec {u I} (hρ : ρ.Sizes) (hu : IsPlaces ρ u I) (i : Usize) (hi : i.val < ρ.nR) :
    params.Places.place u i ⦃ r => r.val = I[i.val]! ∧ 256 ≤ r.val ∧ r.val < ρ.nP ⦄ := by
  obtain ⟨hl, h0, h5, e⟩ := hu.entry hρ hi
  have := hρ.k; have := hρ.nP
  unfold params.Places.place
  refine spec_bind (places_row_spec hρ hu i hi) fun a ha => ?_
  step as ⟨b, hb⟩
  refine spec_bind (vec_index u.at i hl) fun c hc => ?_
  have : c.val < 256 := by scalar_tac
  simp only [lift, bind_tc_ok]
  step as ⟨d, hd⟩
  have : d.val = b.val + c.val := by rw [hd]; simp
  rw [← hc, ← ha] at e
  generalize i.val / ρ.m = k at *
  omega
theorem Basics.vec_clone' {T : Type} (i : core.clone.Clone T) (hc : ∀ x, i.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone i v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := v.slice) fun x _ => hc x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem Basics.size_clone (s : params.Size) : params.Size.Insts.CoreCloneClone.clone s = ok s := by
  unfold params.Size.Insts.CoreCloneClone.clone
  simp only [lift, bind_tc_ok, vec_clone' core.clone.CloneI64 fun _ => rfl]
@[step] theorem row_clone_spec (x : params.Row) : params.Row.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  unfold params.Row.Insts.CoreCloneClone.clone
  simp only [lift, bind_tc_ok, vec_clone' core.clone.CloneU64 fun _ => rfl, vec_clone' params.Size.Insts.CoreCloneClone size_clone,
    params.Kind.Insts.CoreCloneClone.clone, mldsa.params.Set.Insts.CoreCloneClone.clone, spec_ok]
@[step] theorem places_clone_spec (u : params.Places) : params.Places.Insts.CoreCloneClone.clone u ⦃ r => r = u ⦄ := by
  unfold params.Places.Insts.CoreCloneClone.clone
  simp only [lift, bind_tc_ok, vec_clone, spec_ok]
end Refine.RimeEarned
