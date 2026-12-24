import Refine.Glaze.Proof.Shape
import Refine.Glaze.Proof.Wide
import Refine.Glaze.Proof.JoinedListed
/-! # The key that load gives -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (par)
open Nonce (restOf)

theorem loaded_of (hS : Shapes) (hP : Listed.Passes) (hR : Listed.AtRows) (hL : Listed.Loads) : Loaded := by
  intro _ g l e r d y hw hr num names ed stamp short ok
  have good := (Wide.listed_good hr).1.derives
  rw [ed] at good
  obtain ⟨D, S⟩ := (spec_ok _).1 good
  have load := (hL g l e hw).2 r d hr num names ed
  rw [if_pos ⟨stamp, short, _, ok, half_back _ (by simp [ints])⟩] at load
  obtain ⟨κ, eκ, load⟩ := load
  rw [← eκ] at ok
  obtain ⟨-, -, P⟩ := passed_of hP hR (.inr hr) D S ok
  have k1 := P.short
  have sz : 1 ≤ e.scale.val ∧ e.scale.val ≤ 2520 := by
    by_contra c
    rw [Listed.verdict, if_neg fun z => c z.2] at ok
    cases ok
  obtain ⟨T, eT, keeps, kin, nr⟩ := spec_imp_exists (hS r d _ κ _ hw P)
  obtain ⟨c1, c2, c3, c4, c5⟩ := keeps.copied
  refine ⟨⟨e.id, e.share, e.scale, T, e.pairs, e.set, g, some l⟩, by rw [load, eT, bind_tc_ok]; rfl, rfl, by rw [← eκ, ← c2]; rfl, c2 ▸ keeps, ?_, kin, by
    simp only [keyOf, c2]; exact ⟨P, nr⟩, ?_⟩
  · show Small 31 (ip T.kappa)
    rw [c2]
    refine small_iff.2 fun i hi => ?_
    have := k1.le i hi
    rw [← getElem!_pos _ i hi, ip_get! _ _ hi]
    omega
  · rintro G O rfl rfl dg tag
    have v := keeps.variances
    obtain ⟨p, p', ap⟩ := List.length_eq_two.1 (show T.variances.val.length = 2 by simp)
    simp only [ap, pairs, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, and_true] at v
    obtain ⟨⟨m1, m2, m3⟩, -, m4, m5, m6, -⟩ := names
    have s : 1 ≤ e.scale.val ∧ e.scale.val ≤ 2520 := sz
    refine ⟨dg, ?_, by simp only [keyOf, c4]; rfl, c5.trans (by rw [D.format.1]; rfl), ?_, (List.length_map _).trans m5,
      (List.length_map _).trans m4, by simp only [keyOf, c1], by show 0 < e.scale.val; omega,
      by show e.scale.val < _; rw [Ans.q_eq]; omega, ⟨Start.mem_nats.2 m1, (List.length_map _).trans m2, ?_⟩, congrArg (·.val) c3, tag, v.2.2⟩
    · simp only [keyOf, setting, ap, pairs, List.map_cons, List.map_nil, v.1, v.2.1]
    · simp only [keyOf, c1]; exact m6
    · exact m3.imp (fun z => by rw [z]; rfl) id

theorem loadedParts_of (hL : Listed.Loads) (hD : Loaded) : LoadedParts := by
  intro _ g l e w
  by_cases nm : ∃ r, IsListed r ∧ r.number = e.row ∧ Listed.Names l r e
  swap
  · rw [(hL g l e w).1 nm]; exact (spec_ok _).2 nofun
  obtain ⟨r, hr, n, nm⟩ := nm
  obtain ⟨d, ed, D, S⟩ := spec_imp_exists (Wide.rowsHold.1 r hr)
  have ld := (hL g l e w).2 r d hr n nm ed
  split at ld
  swap
  · rw [ld]; exact (spec_ok _).2 nofun
  rename_i c
  obtain ⟨st, sh, ⟨κ, y⟩, v, half⟩ := c
  have eκ : κ = KeyCheck.selfAdjoint (ints e.kappa.val) := by
    have v := v
    simp only [Listed.verdict, Listed.check] at v
    split_ifs at v
    obtain rfl := (Prod.mk.inj (Except.ok.inj v)).1
    rw [Listed.kappa, half_back _ (by simp)] at half
    rw [← half, Listed.kappa]
  subst eκ
  obtain ⟨K, h1, h2, h3, h4, h5, h6, -⟩ := hD g l e r d y w hr n nm ed st sh v
  rw [h1]
  refine (spec_ok _).2 fun K' e' G A L file Z m n' pr => ?_
  cases e'
  obtain ⟨o, -, ho⟩ := spec_imp_exists (Wide.finds.1 e.row)
  obtain rfl : r = G.row := Option.some.inj (((ho r).2 ⟨hr, n⟩).symm.trans ((ho G.row).2 ⟨m.row, n'⟩))
  obtain rfl : d = G.derived := by have := m.derived; rw [ed] at this; simpa using this
  have f : G.derived.format = G.row.format := D.format.1
  refine (joinedListed G A L file K Z w m).2 ⟨?_, h5⟩ ?_ pr
  · intro x hx
    simp only [keyOf, List.mem_map, h2] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact sh.1 y hy
  · have : (setting G).l = (Listed.rowOf G.derived).l ∧ (setting G).k = (Listed.rowOf G.derived).k := by
      simp [setting, Listed.rowOf, KeyCheck.rowOf, f]
    rw [this.1, this.2]; exact h6

end Refine.Glaze.Play
