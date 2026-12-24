import Sylvanite.Proof.Leak.Witness
/-! The generated traces show a branch with equal arms, the arm of a match, and an index:
translated functions fail the claim of constant time when the value that they use in this way is hidden. -/
open Aeneas Aeneas.Std Result sylvanite_core
namespace Sylvanite.Leak.Witness
open Of.sylvanite_core

/-- Two runs that return, declassify the same values and have different traces refute the claim. -/
theorem refused {X α} {f : X → Result α} {t : X → Trace} {s : X → Sim α} (x y : X) {a b} (ex : f x = ok a) (ey : f y = ok b)
    (p : pubs (t x) = pubs (t y)) (n : t x ≠ t y) (w) :
    ¬ Claim.Calls.ConstantTime ⟨fun _ : PUnit => Claim.Call.mk f (fun _ => ()) (fun _ => ()) t s w⟩ := fun h => by
  obtain ⟨F, hF⟩ := (h ⟨⟩).1.simulates.leaksOnly
  exact n ((hF _ _ ex).trans ((congrArg (F ()) p).trans (hF _ _ ey).symm))

theorem secret_if (g : params.Group) (w) : ¬ Claim.Calls.ConstantTime ⟨fun _ : PUnit => Claim.Call.mk
    (fun b => nizk.spectral_len { g with spectral := b } 0#usize) (fun _ => ()) (fun _ => ())
    (fun b => nizk.spectral_len.tr { g with spectral := b } 0#usize)
    (fun b => nizk.spectral_len.sim { g with spectral := b } 0#usize) w⟩ :=
  by refine refused true false (a := 0#usize) (b := 0#usize) rfl rfl rfl ?_ w; simp [nizk.spectral_len.tr, Tr.arm]

theorem secret_match (w) : ¬ Claim.Calls.ConstantTime ⟨fun _ : PUnit => Claim.Call.mk
    api.widen (fun _ => ()) (fun _ => ()) api.widen.tr api.widen.sim w⟩ :=
  by refine refused .Verify .Blind (a := .Verify) (b := .Blind) rfl rfl rfl ?_ w; simp [api.widen.tr, Tr.arm]

theorem secret_index (a : Array (Array U32 8#usize) 1#usize) (w) : ¬ Claim.Calls.ConstantTime ⟨fun _ : PUnit => Claim.Call.mk
    (fp_lanes.get32 a 0#usize) (fun _ => ()) (fun _ => ()) (fp_lanes.get32.tr a 0#usize) (fp_lanes.get32.sim a 0#usize) w⟩ := by
  obtain ⟨r, e, -⟩ := WP.spec_imp_exists (Array.index_usize_spec a 0#usize (by simp))
  obtain ⟨x, ex, -⟩ := WP.spec_imp_exists (Array.index_usize_spec r 0#usize (by simp))
  obtain ⟨y, ey, -⟩ := WP.spec_imp_exists (Array.index_usize_spec r 1#usize (by simp))
  exact refused 0#usize 1#usize (a := x) (b := y) (by simp [fp_lanes.get32, e, ex]) (by simp [fp_lanes.get32, e, ey])
    (by simp [fp_lanes.get32.tr, Tr.seq, Tr.after, e, Prim.Array.index_usize, pubs])
    (by simp [fp_lanes.get32.tr, Tr.seq, Tr.after, e, Prim.Array.index_usize, Obs.obs]) w

end Sylvanite.Leak.Witness
