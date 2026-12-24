import Refine.RimeOpen.Proof.GameReads
import Refine.RimeOpen.Proof.GameTop
/-! # The judge accepts what the crate accepts -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
theorem of_ok {α : Type} {y : Result α} {x} {P : α → Prop} (h : y ⦃ P ⦄) (e : y = ok x) : P x := by rw [e] at h; exact (WP.spec_ok _).1 h
theorem judged (R : Refines) : Judged := by
  intro X φ ℓ hℓ κ O hc p d b x pk gid c e sig hp hd h1 h2 h3 h4
  obtain ⟨D, L, M⟩ := meets R hℓ hc
  obtain ⟨d', e1, e2⟩ := slice_ok _ (description_room hℓ hp)
  obtain ⟨e3, K, -⟩ := M p hp
  obtain rfl : d' = D p := Option.some.inj ((returned_ok _).symm.trans ((congrArg returned (e1.symm.trans e3)).trans (returned_ok _)))
  obtain rfl : d = D p := Slice.ext _ _ (Rust.bytes_injective (hd.trans e2.symm))
  obtain ⟨a1, a2, a3⟩ := of_ok (K.check b) h1
  obtain ⟨y, hy⟩ : ∃ y, IsRecord p (bytes b.val) y := by
    by_contra n
    by_cases h : headBytes p <+: bytes b.val
    · obtain ⟨_, h, -⟩ := a2 h (not_exists.1 n); cases h
    · obtain ⟨_, h, -⟩ := a1 h; cases h
  refine ⟨y, hy, fun k least s hs w new => ?_⟩
  have a := a3 y hy
  beta_reduce at a
  cases ch : run O () (check (T := T φ κ) p y) with
  | none => rw [ch] at a; obtain ⟨_, h, -⟩ := a; cases h
  | some g =>
    rw [ch] at a; obtain ⟨_, ⟨⟩, a⟩ := a
    obtain ⟨s1, s2, -⟩ := K.shows x g a
    have hA : g.A = O.matrix g.rho := by
      rw [run_check O () p y hy] at ch; split at ch <;> cases ch; rfl
    have v := (of_ok (hc.stock .MlDsa65 pk c e sig) h4).1 rfl
    rw [of_ok s1 h2] at v
    obtain ⟨l, pt⟩ := points_of φ κ O g _ _ _ hA v
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 pt
    unfold run at ch
    simp only [Outer.final, hs, Option.elim_some, value_bind, ch, value_map, verdict, value_pure, decide_eq_true w, Bool.and_true]
    refine @decide_eq_true _ (_) ⟨l, z, hz, fun i S ct h => ?_⟩
    obtain ⟨⟨a, b⟩, h, rfl⟩ := List.mem_map.1 h
    obtain ⟨h, q⟩ := List.mem_filter.1 h
    exact new i S ct (of_ok s2 h3 ▸ (of_decide_eq_true q : a = g.gid) ▸ h)
end Rime.Tie.OpenTie.Code
