import Sylvanite.Spec.Code.Pw.Exec
import Sylvanite.Spec.Lemmas.Code.Pw.Strings
import Sylvanite.Spec.Lemmas.Code.SchemeNames
import Sylvanite.Spec.Lemmas.Math.Passwords.Enc
import Sylvanite.Gen.Pw.Refs
/-!
`refs.code` returns a suite byte exactly when the key reference names a tagged one-output scheme (`Names`);
`refs.lengths` then returns its request and response lengths.
-/
open Aeneas Aeneas.Std sylvanite_pw Result
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Scheme

/-- `kref` has the suite byte and the length of the tagged one-output scheme `c`, whose shape is `s`. -/
def Names (kref : Str) (c : U8) (s : sylvanite_core.scheme.Shape) : Prop :=
  sylvanite_core.scheme.shape c = ok (some s) ∧ s.tagged ∧ s.outputs.val = 1 ∧
    s.key_ref.val = kref.length ∧ kref.val.head? = some c

private theorem shape_facts (c : U8) : ∃ o, sylvanite_core.scheme.shape c = ok o ∧
    ∀ s ∈ o, Known c.val ∧ s.key_ref.val = num(digestBytes + 1) ∧ s.response.val < 2 ^ 20 := by
  by_cases h : Known c.val
  · obtain ⟨s, es, hs⟩ := naming.shape c h
    obtain ⟨_, e, t, rfl, hs⟩ := WP.spec_imp_exists hs
    refine ⟨_, e, fun _ ht => ?_⟩
    cases ht
    exact ⟨h, hs.2.2.2.2.1, hs.2.2.2.2.2.2.2.2 ▸ (suite_small es).2.2.2⟩
  · exact ⟨_, naming.unknown c h, by simp⟩

theorem code_spec (kref : Str) : refs.code kref ⦃ o =>
    (∀ c ∈ o, ∃ s, Names kref c s) ∧ (o = none → ∀ c s, ¬ Names kref c s) ⦄ := by
  unfold refs.code
  dsimp only
  split
  · have : kref.val = [] := List.length_eq_zero_iff.1 (by scalar_tac)
    simp [Names, this]
  have hk : 0 < kref.val.length := by scalar_tac
  step as ⟨c, hc⟩
  have hd : kref.val.head? = some c := by rw [hc, List.head?_eq_getElem?, List.getElem?_eq_getElem hk]
  obtain ⟨o, e, -⟩ := shape_facts c
  have no (f : ∀ s, o = some s → s.tagged → s.outputs.val = 1 → s.key_ref.val = kref.length → False) :
      (∀ c ∈ (none : Option U8), ∃ s, Names kref c s) ∧ ((none : Option U8) = none → ∀ c s, ¬ Names kref c s) := by
    refine ⟨by simp, fun _ d s n => ?_⟩
    cases hd.symm.trans n.2.2.2.2
    exact f s (Result.ok_injective (e.symm.trans n.1)) n.2.1 n.2.2.1 n.2.2.2.1
  simp only [e, bind_tc_ok]
  rcases o with _ | s
  · exact (WP.spec_ok _).2 (no nofun)
  dsimp only
  split
  · split
    · split
      · exact (WP.spec_ok _).2 ⟨fun _ q => by cases q; exact ⟨s, e, ‹_›, by scalar_tac, by scalar_tac, hd⟩, nofun⟩
      · exact (WP.spec_ok _).2 (no fun _ q _ _ _ => by cases q; scalar_tac)
    · exact (WP.spec_ok _).2 (no fun _ q _ _ _ => by cases q; scalar_tac)
  · exact (WP.spec_ok _).2 (no fun _ q t _ _ => by cases q; exact ‹¬ _› t)

/-- The lengths are those of the scheme that the reference names, if there is one. -/
theorem lengths_spec (kref : Str) : refs.lengths kref ⦃ o =>
    (∀ x ∈ o, x.response.val < 2 ^ 20 ∧ ∃ c s, Names kref c s ∧
      x = ⟨s.verifiable, s.min_request, s.max_request, s.response⟩) ∧
    (o = none → ∀ c s, ¬ Names kref c s) ⦄ := by
  unfold refs.lengths
  step with code_spec as ⟨o, h1, h2⟩
  rcases o with _ | c
  · exact (WP.spec_ok _).2 ⟨by simp, fun _ => h2 rfl⟩
  obtain ⟨s, n⟩ := h1 c rfl
  obtain ⟨o, e, ho⟩ := shape_facts c
  obtain rfl : o = some s := Result.ok_injective (e.symm.trans n.1)
  simp only [e, bind_tc_ok, WP.spec_ok]
  exact ⟨fun _ h => by cases h; exact ⟨(ho s rfl).2.2, c, s, n, rfl⟩, by simp⟩

end Sylvanite.Impl.Pw
