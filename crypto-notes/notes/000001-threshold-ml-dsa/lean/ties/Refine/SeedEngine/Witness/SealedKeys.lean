import Refine.SeedEngine.Proof.Sealed.Load
/-! # Sealed keys exist, draw a salt and are read again -/
noncomputable section
namespace Refine.SeedEngine.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Refine.SeedEngine.Seal Refine.SeedEngine.Proof Refine.SeedEngine.Proof.Sealed

theorem lives_inj {p p' q} (L : Lives p q) (L' : Lives p' q) : p = p' := by
  obtain ⟨a, b, c, ⟨d⟩⟩ := p
  obtain ⟨a', b', c', ⟨d'⟩⟩ := p'
  rw [Std.Array.ext a a' (bytes_injective (L.build.trans L'.build.symm)), UScalar.eq_of_val_eq (i := b) (j := b') (L.made.trans L'.made.symm),
    alloc.vec.Vec.ext c c' (List.map_injective_iff.2 Setup.held_inj (L.names.trans L'.names.symm)),
    alloc.vec.Vec.ext d d' (List.map_injective_iff.2 (fun x y e => Std.Array.ext _ _ (bytes_injective e)) (L.digests.trans L'.digests.symm))]

theorem sealedMet : Seal.Met := by
  intro W t V j hj build kid share fresh
  obtain ⟨_ | all, -, D⟩ := spec_imp_exists (deals W t build (Array.repeat 64#usize 1#u8))
  · exact absurd ⟨V, ones_differ⟩ D
  obtain ⟨F, -, e1, e2, -, -, -, -, dealt, -⟩ := D.2.2 j (D.2.1 ▸ hj)
  generalize all.val[j]'(D.2.1 ▸ hj) = k at F e1 e2 dealt
  obtain ⟨p, ep, L⟩ := spec_imp_exists (starts_holds build)
  have takes (k : keys.Keys) : (⟨bytes build.val, 0, []⟩ : Process).takes k =
      (.ok k, ⟨bytes build.val, 1, [((bytes k.«name».val, k.me.val), delta k)]⟩) := by
    simp [Process.takes, Process.Spent, Process.names, Process.next]
  obtain ⟨⟨r, p'⟩, ea, A⟩ := spec_imp_exists (attaches_holds W p _ L k (Array.repeat 32#usize 1#u8) (.inl F.either))
  obtain ⟨s, -, -, S, P, M, L'⟩ := (if_neg (by simp [dealt, F.tag.1, F.plain]; decide)).mp A
  generalize hk : ({ k with «seal» := some s } : keys.Keys) = k' at S P M L'
  have es : k'.«seal» = some s := by rw [← hk]
  rw [takes] at M L'
  rcases r with k'' | _
  swap
  · exact M.elim
  obtain rfl : k'' = k' := M
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (form_spec W S.1.fit.by S.1.marks.1)
  have can : ∃ x, Sealed x ∧ form x = bytes b.val.deref.val := ⟨k'', S, by rw [deref_val, hb]⟩
  refine ⟨k, _, p, k'', p', b, F, e1, e2, ep, ea, ?_, eb, ?_, ?_⟩
  · obtain ⟨⟨r, u⟩, e, H⟩ := spec_imp_exists (salts_holds k'' kid share fresh)
    rw [es, Option.filter_some_pos (by simp [(P s es).2])] at H
    obtain ⟨x, -, rfl, -⟩ := H
    exact ⟨x, u, e⟩
  · obtain ⟨⟨r, u⟩, e, H⟩ := spec_imp_exists (loads_holds W p _ L b.val.deref)
    obtain ⟨x, c, S', P', M', L''⟩ := (if_pos can).mp H
    obtain rfl : x = k'' := form_inj S' S (by rw [c, deref_val, hb]) P' P
    rw [takes] at M' L''
    rcases r with y | _
    · rw [e, show y = x from M', lives_inj L'' L']
    · exact M'.elim
  · have big := @usize_big
    let other : Array U8 64#usize := .from (unbytes (turned (delta k''))) (by simp [turned_length, delta_length])
    have O : Lives { p' with digests := ⟨.from [other] (by simp; omega)⟩ }
        ⟨bytes build.val, 1, [((bytes k''.«name».val, k''.me.val), turned (delta k''))]⟩ :=
      ⟨L'.build, L'.made, L'.names, by simp [other], le_rfl⟩
    obtain ⟨⟨r, u⟩, e, H⟩ := spec_imp_exists (loads_holds W _ _ O b.val.deref)
    obtain ⟨x, c, S', -, M', -⟩ := (if_pos can).mp H
    obtain ⟨s', es'⟩ := Option.isSome_iff_exists.1 S'.2
    obtain ⟨same, -, -, d⟩ := form_bare S' S es' es (by rw [c, deref_val, hb])
    rw [Process.takes, if_neg (by simp [Process.Spent]), if_pos ⟨_, List.mem_singleton_self _,
      (congrArg (fun k : keys.Keys => (bytes k.«name».val, k.me.val)) same.symm :), d ▸ (turned_ne (delta_length _)).symm⟩] at M'
    rcases r with _ | err
    · exact M'.elim
    · exact ⟨_, _, u, O, by rw [e, show err = .Used from M']⟩

end Refine.SeedEngine.Witness
