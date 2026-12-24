import Refine.NunatakCores.Proof.Keys.Write
import Refine.SeedEngine.Proof.Sealed.Process
/-! # The own key from sealed keys, and keys after a sealed salt -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open Keys

theorem derive_own_spec (W : Words64) (sh : Share) (h : FitShare sh) (k : seed_engine.keys.Keys) :
    Share.derive_own sh k ⦃ r sh' => match sealedOwn sh k with
      | none => r = .Err .Order ∧ sh' = sh
      | some x => r = .Ok () ∧ sh' = { sh with own := sh'.own } ∧ bytes sh'.own.val = x ⦄ := by
  unfold Share.derive_own
  step with vector_bytes_spec W _ h.group.row as ⟨n, _⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new,
    lift, bind_tc_ok, uncurry_apply_pair, full_slice, Array.to_slice_mut]
  step with put_vectors_spec W sh (alloc.vec.Vec.with_capacity U8 n) h (by simp) as ⟨v, hv⟩
  step with group_encode_spec W _ h.group as ⟨g, hg⟩
  step with digest_spec "nunatak-cores/share" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
  refine spec_bind (Sealed.derives_holds k a).1 fun o ho => ?_
  have e : o.map (bytes ·.val.val) = sealedOwn sh k := by
    rw [ho, ha, sealedOwn, Deal.joined_two, deref_val, deref_val, hg, hv]; simp
  rw [← e]
  cases o with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Array.from_slice]
  | some x =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Option.map_some]
    step as ⟨s, hs⟩
    subst s
    rw [Array.from_slice_val _ _ (by simp), to_slice_val]
theorem fit_own {sh : Share} (h : FitShare sh) (x) : FitShare { sh with own := x } :=
  ⟨h.group, h.me, h.s1, h.s2, h.tag, h.bitTag, h.tags, h.bitTags, h.sigmas⟩

/-- k' is k but for the count of its seal. -/
def Salted (k k' : seed_engine.keys.Keys) : Prop := k' = k ∨ ∃ s ∈ k.«seal», ∃ z, k' = { k with «seal» := some { s with drawn := z } }
/-- A sealed salt returns, changes the count alone, and refuses plain keys. -/
theorem sealed_salt (k : seed_engine.keys.Keys) (kid share fresh : Std.Array U8 64#usize) :
    seed_engine.name.Salt.sealed k kid share fresh ⦃ r k' => Salted k k' ∧ match r with
      | .Ok s => k.«seal».isSome ∧ s.kid = kid ∧ s.setup = k.«name»
      | .Err e => e = .Order ⦄ := by
  refine spec_mono (Sealed.salts_holds k kid share fresh) ?_
  rintro ⟨r, k'⟩ h
  simp only [uncurry'_pair] at h ⊢
  split at h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨.inl rfl, rfl⟩
  · rename_i s e
    obtain ⟨x, z, rfl, rfl, -, -, h1, h2, -⟩ := h
    have e' := (Option.filter_eq_some_iff.1 e).1
    exact ⟨.inr ⟨s, e', z, rfl⟩, by simp [e'], h1, h2⟩
namespace Salted
variable {k k' : seed_engine.keys.Keys} (h : Salted k k')
include h
theorem same : k'.terms = k.terms ∧ k'.me = k.me ∧ k'.«name» = k.«name» ∧ k'.«seal».isSome = k.«seal».isSome ∧ Seal.delta k' = Seal.delta k ∧
    (∀ l, markOf k' l = markOf k l) ∧ tape k' = tape k := by
  rcases h with rfl | ⟨s, e, z, rfl⟩
  · simp
  · have e : k.«seal» = some s := e
    refine ⟨rfl, rfl, rfl, by simp [e], by simp only [Seal.delta, e]; rfl, fun l => by simp only [markOf, e]; rfl, ?_⟩
    funext l a x
    simp only [tape, markOf, e]; rfl
theorem either (f : Either k) : Either k' := by
  rcases h with rfl | ⟨s, e, z, rfl⟩
  · exact f
  · have e : k.«seal» = some s := e
    refine ⟨f.fit, fun t ht => ?_, fun _ => ?_⟩
    · cases ht; exact f.marks.1 s e
    · have := f.marks.2 (by simp [e])
      simp only [markOf, e] at this ⊢; exact this
theorem admitted {sh : Share} (a : HasAdmitted sh k) : HasAdmitted sh k' := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := h.same
  unfold HasAdmitted Suits at *
  rwa [h1, h2, h4, h5]
end Salted

end Refine.NunatakCores.Proof
