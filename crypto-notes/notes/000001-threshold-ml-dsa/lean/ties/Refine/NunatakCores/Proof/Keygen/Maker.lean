import Refine.NunatakCores.Statement.Maker
import Refine.NunatakCores.Proof.Keygen.Claims
import Refine.NunatakCores.Proof.Keygen.Program
import Refine.NunatakCores.Proof.Keys.Record
import Refine.NunatakCores.Proof.Keys.Sealed
/-! # Key generation in the sealed form -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof
open nunatak_cores.keygen.sealed (Maker)

theorem begins_holds [nunatak_cores.Ext] : Begins := fun W => by
  refine ⟨fun _ => rfl, fun _ => rfl, fun m p o h fresh hk few => ?_⟩
  have v : Valid m.keys.terms := hk.elim (·.fit.valid) (·.1)
  unfold Maker.start
  simp only [Std.uncurry_apply_pair]
  by_cases z : p.sealed
  swap
  · simp [z]
  simp only [z, if_true, recorded_eq W _ o few, bind_tc_ok, true_and]
  by_cases eo : OnRecord m.keys o h
  swap
  · simp [eo]
  rw [if_pos (decide_eq_true eo)]
  refine spec_bind (program_spec W p _) fun r hr => ?_
  cases r with
  | Err e =>
    simp only [Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok, uncurry'_pair]
    rw [if_neg fun c => hr.2 c.2, hr.1]; exact ⟨rfl, trivial⟩
  | Ok a =>
    obtain ⟨P, L⟩ := a
    simp only [Roots.branch_ok, bind_tc_ok, Std.uncurry_apply_pair, eo, hr.1, hr.2.1, and_self, if_true]
    refine spec_bind (stand_in_spec p _ hr.1 v) fun kid hkid => ?_
    obtain ⟨⟨x, k⟩, e, c, hx⟩ := spec_imp_exists (sealed_salt m.keys kid kid fresh)
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    cases x with
    | Err a =>
      simp only [Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok, uncurry'_pair]
      exact ⟨kid, _, hkid, e, rfl, trivial⟩
    | Ok s =>
      have f := c.either (hk.resolve_right fun n => by simp [n.2] at hx)
      obtain ⟨e1, e2, -, e4, -⟩ := c.same
      simp only [Roots.branch_ok, bind_tc_ok]
      step as ⟨a1, ha1⟩
      step as ⟨s3, hs3⟩
      step as ⟨out, hout⟩
      refine spec_bind (Sealed.delta_spec W f.fit.by f.marks.1) fun d hd => ?_
      step as ⟨a2, ha2⟩
      refine spec_bind (fromElem_spec _ _ (clonePoly _) _) fun v hv => ?_
      refine spec_bind (fromElem_spec _ _ (clonePoly _) _) fun v1 hv1 => (spec_ok _).2 ?_
      refine ⟨kid, _, hkid, e, ⟨out, rfl, by rw [hout, hs3, ha1, to_slice_val]⟩, _, P, ⟨⟨rfl, ⟨e1 ▸ hr, f.fit.me⟩, ⟨rfl, ?_⟩,
        ⟨.none, fun _ h => nomatch h⟩, ⟨by simp [hv], hv ▸ zero_polys 5⟩, by simp [hv1], hv1 ▸ zero_polys 6⟩,
        ⟨f, e4.trans hx.1⟩, z, rfl, rfl, ha2 ▸ hd⟩, rfl, by simp [bytes]; rfl⟩
      rintro _ ⟨⟩; exact ⟨rfl, rfl⟩

theorem makes_holds : Makes := fun W X aes A L m b => by
  refine ⟨fun n => ⟨by simp [Maker.step, n], by simp [Maker.waits_for_verdict, n], fun held => ?_⟩, fun g P x H => ?_⟩
  · cases m; cases n
    simp [Maker.finish, core.option.Option.take, core.option.Option.ok_or, Roots.branch_err, Roots.residual]
  obtain ⟨⟨w, S⟩, ⟨f, on⟩, z, e1, e2, e3⟩ := H
  obtain ⟨s1, s2⟩ := steps_of programs_holds W X aes A L g P x S
  refine ⟨by unfold Maker.waits_for_verdict; rw [w]; exact s1, fun e x' he => ?_, fun held e he => ?_⟩
  · unfold Maker.step
    rw [w]
    refine spec_bind ((s2 b).1 _ e x' f he) fun ⟨r, g'⟩ ⟨h1, h2, h3⟩ => (spec_ok _).2 ⟨h1, rfl, g', h2, ⟨rfl, h3⟩, ⟨f, on⟩, ?_⟩
    obtain ⟨k1, k2, k3, k4, -⟩ := h2
    rw [k1, k2, k3, k4]; exact ⟨z, e1, e2, e3⟩
  unfold Maker.finish
  simp only [w, core.option.Option.take, core.option.Option.ok_or, Std.uncurry_apply_pair, bind_tc_ok, Roots.branch_ok]
  refine spec_bind ((s2 b).2 e he) fun r hr => ?_
  cases r <;> cases e <;> try exact hr.elim
  swap
  · cases hr
    simp [Roots.branch_err, Roots.residual]
  rename_i sh a
  have kid : bytes sh.group.kid.val = digest "seed-engine/keyname" a.1 := hr.group.2.2.2.1
  have fit : FitShare sh := hr.fit.1
  simp only [Roots.branch_ok, bind_tc_ok]
  rw [contains_eq _ (fun x y => array_eq x y), bind_tc_ok]
  have mem : sh.group.kid ∈ held.val ↔ digest "seed-engine/keyname" a.1 ∈ held.val.map (bytes ·.val) := by
    rw [← kid]
    exact (List.mem_map_of_injective (f := fun y : Array U8 64#usize => bytes y.val) fun _ _ c => Aeneas.Std.Array.ext _ _ (bytes_injective c)).symm
  simp only [decide_eq_true_eq, mem]
  split
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  refine spec_bind (derive_own_spec W sh fit m.keys) fun ⟨r, sh'⟩ hd => ?_
  obtain ⟨t, et⟩ := Option.isSome_iff_exists.1 on
  simp only [sealedOwn, et, Option.map_some, uncurry'_pair] at hd
  obtain ⟨rfl, e', ho⟩ := hd
  generalize sh'.own = u at e' ho
  subst e'
  simp only [Std.uncurry_apply_pair, Roots.branch_ok, bind_tc_ok]
  refine spec_bind (Sealed.delta_spec W f.fit.by f.marks.1) fun d hd => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Keys.full_slice, bind_tc_ok]
  refine spec_bind (NunatakCores.Proof.bind_spec W _ (fit_own fit u) .Run _) fun y ⟨ey, bx⟩ => (spec_ok _).2 ⟨rfl, y, rfl, ?_⟩
  generalize y.setup = v at ey
  subst ey
  rw [to_slice_val, hd] at bx
  refine ⟨⟨sh, hr, by rw [← hr.fit.2.2.1]⟩, by simp only [sealedOwn, et, Option.map_some, ho]; rfl, fit_with (fit_own fit u) _ v, ⟨?_, ?_, ?_, ?_⟩, bx⟩
  · exact e1 ▸ hr.group.2.1 ▸ S.plan.1.2.1
  · exact e1 ▸ hr.group.2.2.1.symm
  · exact e2.symm.trans hr.fit.2.1.symm
  · exact (congrArg (·.sealed) hr.group.2.1).trans (z.trans on.symm)

end Refine.NunatakCores.Keygen
