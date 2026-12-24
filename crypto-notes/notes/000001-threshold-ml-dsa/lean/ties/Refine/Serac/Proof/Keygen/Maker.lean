import Refine.Serac.Statement.Maker
import Refine.Serac.Proof.Keygen.Program
import Refine.Serac.Proof.Keygen.Finish
import Refine.NunatakCores.Proof.Keys.Sealed
/-! # Key generation in the sealed form -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.Serac.Keygen
variable [X : serac.Ext]

theorem keygenBegins : Begins := by
  intro W p k d fresh hk few
  have on := NunatakCores.Proof.recorded_eq W k none few
  have v : Valid k.terms := hk.elim (·.fit.valid) (·.1)
  refine ⟨fun c => by rcases c with c | c <;> simp [keygen.Keygen.sealed, on, family_eq, family_empty, c], fun l c z e => ?_⟩
  obtain ⟨_, g, rfl, h⟩ := spec_imp_exists (Scripts.OnKeys.new_runs W p k.terms l e)
  unfold keygen.Keygen.sealed
  simp only [uncurry_apply_pair, on, family_eq, family_empty, bind_tc_ok]
  rw [if_neg (by simp [c, z, show k.tag.digest.val = [] from hk.elim (·.fit.tag.1) (·.2.2)]), g, bind_tc_ok]
  rename_i l
  cases l with
  | Err x => simp [Roots.branch_err, Roots.residual]
  | Ok a =>
    obtain ⟨hp, sv, sh⟩ := h a rfl
    obtain ⟨L, P⟩ := a
    simp only [Roots.branch_ok, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (standIn_spec k.terms hp v) fun kid hkid => ?_
    obtain ⟨⟨x, k'⟩, es, c, hx⟩ := spec_imp_exists (NunatakCores.Proof.sealed_salt k kid kid fresh)
    simp only [es, bind_tc_ok, uncurry_apply_pair]
    cases x with
    | Err a =>
      simp only [Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok, uncurry'_pair]
      exact ⟨kid, _, hkid, es, rfl⟩
    | Ok s =>
      have f := c.either (hk.resolve_right fun n => by simp [n.2.1] at hx)
      obtain ⟨e1, e2, e3, -, e5, -⟩ := c.same
      simp only [Roots.branch_ok, bind_tc_ok]
      step as ⟨a1, ha1⟩
      step as ⟨s3, hs3⟩
      step as ⟨out, hout⟩
      refine spec_bind (digest_either W k' f) fun d hd => ?_
      simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
      step as ⟨y, hy⟩
      simp only [keygen.compare.Nodes.Insts.CoreDefaultDefault.default, zeroize.Zeroizing.Insts.CoreDefaultDefault.default,
        alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
      refine spec_bind (Batch.Proof.fromElem_spec _ _ (NunatakCores.Keygen.clonePoly _) _) fun v hv => ?_
      refine spec_bind (Batch.Proof.fromElem_spec _ _ (NunatakCores.Keygen.clonePoly _) _) fun v1 hv1 => ?_
      have me : k'.me.val < k'.terms.n.val := f.fit.me
      rw [e1, sv.1] at me
      exact .ret ⟨kid, _, hkid, es, rfl, ⟨⟨hp, me, sh, rfl⟩, by simp [Keygen.HoldsP, hy, RedP],
        ⟨rfl, by simp [Keygen.HoldsP, RedP], by simp [Keygen.HoldsP, RedP]⟩, ⟨by simp [hv], hv ▸ NunatakCores.Keygen.zero_polys 5⟩, by simp [hv1],
        hv1 ▸ NunatakCores.Keygen.zero_polys 6⟩, rfl, e2, e3, hd.trans e5, rfl, by simp [bytes]; rfl, rfl, rfl, by rw [hout, hs3, ha1, to_slice_val]⟩
theorem keygenEnds : Ends := by
  intro W g y k held b H hk
  have H' : Holds { g with shut := false } y := ⟨H.1, H.2, H.3, H.4, H.5⟩
  have start {post : Answer key.Share → Prop} (a : g.shut = false ∨ Seal.delta k ≠ bytes g.keys.val → post (.Err .Order))
      (c : ∀ d : zeroize.Zeroizing (Array U8 64#usize), bytes d.val.val = Seal.delta k → g.shut → Seal.delta k = bytes g.keys.val →
        keygen.Keygen.finish { g with shut := false } b ⦃ r => match r with
          | .Err e => post (.Err e)
          | .Ok x => (x.group.kid ∈ held.val → post (.Err .Used)) ∧ (x.group.kid ∉ held.val →
              sealed.Share.derive_own x k ⦃ s => key.Share.bind s .Run d.val.to_slice ⦃ t => post (.Ok t) ⦄ ⦄) ⦄) :
      keygen.Keygen.finish_sealed g k held b ⦃ r => post r ⦄ := by
    unfold keygen.Keygen.finish_sealed
    refine spec_bind (digest_either W k hk) fun d hd => ?_
    split
    swap
    · exact .ret (a (.inl (by simp_all)))
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, NunatakCores.Proof.Keys.full_slice, bind_tc_ok]
    refine spec_bind (same_spec _ _) fun s hs => ?_
    rw [to_slice_val, to_slice_val, ← bytes_inj, hd] at hs
    split
    swap
    · exact .ret (a (.inr (mt hs.2 ‹_›)))
    refine spec_bind (c d hd ‹_› (hs.1 ‹_›)) fun r hr => ?_
    cases r with
    | Err e => simpa [Roots.branch_err, Roots.residual] using hr
    | Ok x =>
      simp only [Roots.branch_ok, bind_tc_ok]
      rw [contains_eq _ (fun x y => array_eq x y), bind_tc_ok]
      split
      · exact .ret (hr.1 (by simp_all))
      · exact spec_bind (hr.2 (by simp_all)) fun s u => spec_bind u fun t v => .ret v
  obtain ⟨-, -, f1, f2⟩ := Keygen.steps W _ y b H'
  refine ⟨fun c => start (fun _ => rfl) fun d _ z e => ?_, fun x a z e r ea => start (fun c => by simp_all) fun d hd _ _ => ?_⟩
  · refine spec_mono (f1 (.inr (by simp_all))) ?_
    rintro _ rfl; rfl
  refine spec_mono (f2 x a rfl r ea) fun o ho => ?_
  cases o <;> cases a <;> try exact ho.elim
  swap
  · cases ho; rfl
  rename_i sh v
  have mem : sh.group.kid ∈ held.val ↔ digest "seed-engine/keyname" (bytes v.1.val) ∈ held.val.map (bytes ·.val) := by
    rw [← ho.group.2.2.2.2.1]
    exact (List.mem_map_of_injective (f := fun y : Array U8 64#usize => bytes y.val) fun _ _ c => Aeneas.Std.Array.ext _ _ (bytes_injective c)).symm
  have fit : FitShare sh := ho.group.1
  refine ⟨fun c => (if_pos (mem.1 c)).mpr rfl, fun c => spec_mono (derive_own_spec W sh k fit) fun s ⟨e1, e2⟩ => ?_⟩
  generalize s.own = u at e1 e2
  subst e1
  refine spec_mono (bind_spec W _ .Run _ (fit.with' u sh.origin sh.keys)) fun t ⟨e3, e4⟩ =>
    (if_neg (mt mem.2 c)).mpr ⟨t, rfl, sh, ⟨ho.1, ho.2, ho.3, ho.4⟩, ?_⟩
  generalize t.keys = w at e3 e4
  subst e3
  rw [to_slice_val, hd] at e4
  exact ⟨by rw [← ho.own.2.2.1], e2, e4⟩

end Refine.Serac.Proof
