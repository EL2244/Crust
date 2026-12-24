import Refine.GlazeDealer.Proof.Whole
/-! # The first check that fails, and small shared facts -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq modq ntt)
open Mldsa (par read_spec set_get Poly Red AllRed rq vq ri vi IsMatrix)
open Listed (slice_read)
open List (range Forall₂)


section
variable {α : Type} (S : α → dealer.Member × R → Prop) (v : key.Rest → Except key.KeyCheck (R × R))
/-- The call on one member gave a value for its kappa, or the refusal of the check. -/
def One (m : dealer.Member) : core.result.Result α key.KeyCheck → Prop
  | .Ok a => ∃ z, v (restOf m) = .ok z ∧ S a (m, z.1)
  | .Err e => v (restOf m) = .error e
/-- The state of the loop after the members M. -/
def Sofar (M : List dealer.Member) (out : List α) : Option key.KeyCheck → Prop
  | none => ∃ κ, checked v M = .ok κ ∧ κ.length = M.length ∧ Forall₂ S out (M.zip κ)
  | some e => checked v M = .error (.Check e)
variable {S v} {M : List dealer.Member} {out : List α} {m : dealer.Member}
theorem checked_concat : checked v (M ++ [m]) =
    checked v M >>= fun κ => ((v (restOf m)).map (·.1)).mapError .Check >>= fun x => pure (κ ++ [x]) := by
  simp [checked, List.mapM_append]
theorem Sofar.stay {e} (h : Sofar S v M out (some e)) : Sofar S v (M ++ [m]) out (some e) := by
  rw [Sofar, checked_concat, show checked v M = _ from h]; rfl
theorem Sofar.fail {e} (h : Sofar S v M out none) (h' : One S v m (.Err e)) : Sofar S v (M ++ [m]) out (some e) := by
  obtain ⟨κ, e, -⟩ := h
  rw [Sofar, checked_concat, e, show v _ = _ from h']; rfl
theorem Sofar.push {a} (h : Sofar S v M out none) (h' : One S v m (.Ok a)) : Sofar S v (M ++ [m]) (out ++ [a]) none := by
  obtain ⟨κ, e, l, f⟩ := h
  obtain ⟨z, e', s⟩ := h'
  refine ⟨κ ++ [z.1], by rw [checked_concat, e, e']; rfl, by simp [l], ?_⟩
  rw [List.zip_append l.symm]
  exact List.rel_append f (.cons s .nil)
theorem Sofar.length (h : Sofar S v M out none) : out.length = M.length := by
  obtain ⟨κ, -, l, f⟩ := h
  simp [f.length_eq, l]
end

theorem clone_vec {T : Type} (i : core.clone.Clone T) (h : ∀ x, i.clone x = ok x) (v : Vec T) : alloc.vec.CloneVec.clone i v = ok v := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e]
theorem clone_arrays {T : Type} {N : Usize} (i : core.clone.Clone T) (h : ∀ x, i.clone x = ok x) (v : Vec (Std.Array T N)) :
    alloc.vec.CloneVec.clone (core.clone.CloneArray N i) v = ok v := clone_vec _ (fun a => by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec i a fun x _ => h x)
  exact e) v
theorem copy_set (s : Slice Usize) : alloc.slice.Slice.to_vec core.clone.CloneUsize s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize s fun _ _ => rfl)
  rw [e]; exact (spec_ok _).2 rfl
theorem key_name_spec (p : fips.Public) (h : p.pk.length < 2 ^ 30) : session.key_name p ⦃ g => bytes g.val = nameOf p ⦄ := by
  unfold session.key_name
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, nameOf, text] using hr
theorem formats_differ (a b : params.Format) :
    core.cmp.PartialEq.ne.trait_default params.Format.Insts.CoreCmpPartialEqFormat a b = ok (!decide (a = b)) :=
  ne_of_eq _ (by cases a <;> cases b <;> simp [params.Format.Insts.CoreCmpPartialEqFormat.eq, read_discriminant, params.Format.read_discriminant])

end Refine.Glaze.Dealer
