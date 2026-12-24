import Nunatak.Engine.Keygen.Proof.Signed.Order
/-! # Matched pairs under real signatures, as one event -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed
open Classical Function Common Nunatak.Protocol Nunatak.Whole
open Bind (OProg Lock Stale Clash tracedOn hostOn draws law_leaves)

theorem matched : Matched := by
  intro G κ Γ _ Yb _ _ L C nm Mac F expandA c code dg α B n h hn
  refine (timed_le c C nm Mac F expandA dg h B
    (A₁ := fun _ _ N => (Forged N ∨ Bind.Unbound c (bases N) ∨ Split c N ∨ Bind.Shared c (bases N)) ∨ Collides N)
    (A₂ := fun _ past N => ¬ Forged N ∧ Stale c past (bases N)) fun _ past s t x => ?_).trans
    (add_le_add ((same_game G κ Γ Yb L C nm Mac F expandA c code dg α
      (fun _ N => (Forged N ∨ Bind.Unbound c (bases N) ∨ Split c N ∨ Bind.Shared c (bases N)) ∨ Collides N) B).trans_le ?_)
      (recent G κ Γ Yb L C nm Mac F expandA c code dg α B n h hn))
  · rcases x with x | ⟨k, i, m, a, e, pa, ol⟩
    · exact .inl (.inl x)
    by_cases f : Forged (s.map Run.note)
    · exact .inl (.inl (.inl f))
    have eb : bases (s.map Run.note) = (s.map Run.base).map Bind.Run.note := by simp only [bases, List.map_map]; rfl
    obtain ⟨hi, x⟩ := Bind.passed_cases (t.2 (not_exists.1 (mt forged_iff.2 f))) (eb ▸ e) pa
    exact x.imp (fun z => .inr (collides_of z)) fun z => ⟨f, k, i, a, hi, eb ▸ z, ol⟩
  have fg := forged_le c C nm Mac F expandA dg h B
  have cl := (strip_le c C nm Mac F expandA dg h (fun _ b => Clash c b) B).trans (Bind.clash_rare c C nm Mac F expandA flat _
    (strip_starts c code dg (hn.of_le (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) h <;> exact h))))
  have inv := play_inv c C nm Mac F expandA dg h B
  refine le_trans ?_ (add_le_add fg cl)
  rw [chance, chance]
  generalize play c code C nm Mac F expandA dg B = p at *
  refine Env.pr_le_add_of_imp (Env.random Call.law) p fun y hy x => ?_
  by_cases f : Forged (y.2.map Run.note)
  · exact .inl (.inl f)
  have no := not_exists.1 (mt forged_iff.2 f)
  have t := (Bind.law_leaves _ inv y hy).1.2 no
  have e : bases (y.2.map Run.note) = (y.2.map Run.base).map Bind.Run.note := by simp only [bases, List.map_map]; rfl
  rcases x with x | x
  · rcases x.resolve_left f with x | x | x
    · exact (Bind.unbound_cases t (e ▸ x)).imp (fun z => .inr (collides_of z)) fun z => ⟨clash_low z, no⟩
    · exact .inl (.inr (split_collides t x))
    · exact .inr ⟨clash_low (Bind.shared_clash t (e ▸ x)), no⟩
  · exact .inl (.inr x)
end Nunatak.Engine.Keygen.Signed
