import MoulinUnaided.Carries.Proof.Played.ValuesRun
import MoulinUnaided.Proof.Played.ValuesKeyed
/-! # The run of the path on a string that gives a key other than 0 -/
open _root_.Common Moulin.Engine MoulinUnaided.Box MoulinUnaided.Engine.Witness MoulinUnaided.Proof
set_option maxRecDepth 8000
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Box.Calm MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Join
open MoulinUnaided.Box.Wit (key1 block0)
open Shared.Games
open Moulin.Engine (Task Form Scene uncell lawD Rules)
open MoulinUnaided.Engine.Witness (Crew Start)
open MoulinUnaided.Engine.Witness.Calm (keptOfC sharesC)
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Small
variable {G : MoulinUnaided.Box.Setup} {z : Engine.Spot → Fp} {σ : Sign → Bool} {t : Engine.Task (eng G)} {D : Scene (eng G)}

section
attribute [local irreducible] Engine.cell uncell Form.on
theorem crew_keyedC {r} {X : Crew (eng G)} (ht : t.Ok) (hD : Start D) (e1 : D.t = t) (e2 : D.L = (placing (kindOf t)).layout (kindOf t) r t.to)
    (hz : ∀ s, s.Uses (kindOf t) → z ((placing (kindOf t)).spot (.sign s)) = sign (σ s)) (hc : (∀ c i a, σ (.bit (.cand c) i a) = false) ∧ Sources z)
    (hv : X.val D = D.L.exact z) (F : Calm.EvenC X D) (wd : ∀ j, (X.τ j).x.loose.2.2 = 0)
    (gv : ∀ j ∈ D.t.new, (∀ p, (X.given D j).1 p = X.val D (.inl (D.L.base p))) ∧ (X.given D j).2 = 0)
    {out e} (ho : (X.ran D).1 = some out) (he : MoulinUnaided.Engine.Witness.Holds D (keptOfC X D out) out e) : ∃ V, Sourced z σ t r e V := by
  have hq := (live ht _ D hD e1 e2 hv hz hc).2
  have hP := placed t ht
  have ran := Calm.truly_ran (X.val D) X.g (fun i => if i ∈ D.t.new then Engine.said X.g (X.given D i) else 0)
    (program D.L (X.shown D) (X.g0 D)) ⟨X.g0 D, 0, []⟩
  rw [← Calm.ran_eq, ho, program, e2] at ran
  obtain ⟨V, v1, v2, v3, -, -, v6, rfl, -, -, v9⟩ := ran_view _ hP _ _ _ _ ran
  have all := (v9 z 0).1 fun y hy => (Calm.truly_true (X.val D) _ _ _ _ y hy).trans
    ((congrArg (fun v => y.1.on v + y.1.2) (e2 ▸ hv)).trans (layout_exact _ _ _ _ _))
  subst e1
  rw [← v1] at all hq hz hP e2 v3 v6 he
  have S : Signs (cellsOf z V.k) V () σ := ⟨fun m hm => all _ hm, fun s hs => v3 ▸ hq s hs, hz⟩
  have sh (j) (hj : j ∈ D.t.old) (x) : unlisted (e.shares j) x = D.share j (Calm.sharesC X D j) ((placing V.k).form V.k (V.held x)) := by
    rw [(he.2.2.1 j hj).1, outs_held, listed_map, unlisted_listed, comp_apply, comp_apply,
      show (keptOfC X D _ j).σ = Calm.sharesC X D j from congrArg (·.σ) (Calm.kept_oldC _ hj)]
  refine ⟨V, ⟨he.1, v1, v2, by rw [he.2.1, outs_told, unlisted_listed]⟩, S, ⟨⟨S.aux, ?_⟩, v6⟩, hc.2, fun x => ?_,
    fun j hj => by rw [(he.2.2.1 j hj).2, Calm.kept_oldC _ hj]; exact wd j, fun j hj => ?_⟩
  · rintro (s | y) hy
    exacts [S.holds hy, all y hy.1]
  · rw [sum_congr rfl fun j hj => sh j hj x, Calm.sum_share D F.old, F.on_shares, hv, e2]
    · exact form_ev _ hP _ _
    · rw [Calm.Fine, e2]
      exact ⟨form_inside hP _, fun p c ⟨s, hs, e'⟩ => e' ▸ held_clear hP V x hs⟩
  · rw [he.2.2.2 j hj, Calm.kept_givenC]
    refine ⟨fun p => ((gv j hj).1 _).trans ?_, (gv j hj).2⟩
    have e : (p.map spotNo id).map spotAt id = p := by rcases p with p | _ <;> simp [Names.spotAt_no]
    rw [hv, Calm.exact_inl, e2]
    exact congrArg (fun p => z ((placing V.k).spot (V.k.base p))) e
end
theorem padded_run_keyedC (hG : G.Ok) (hE : (eng G).Ok) (ht : t.Ok) (hk : kindOf t ∈ [Kind.keygen, .batch 1]) {ρ : Rules (eng G)} {r}
    (hρ : ρ.lay t = (placing (kindOf t)).layout (kindOf t) r t.to) : let D := scene ρ (keyedString G) t
    MoulinUnaided.EngineWire.Played.EndsC D fun a out => (∀ j, t = ⟨.make j⟩ → r = (G.cls j).row → MadeAt (entryOf D a out) j key1) ∧
      ∀ P j no, t = ⟨.batch P j no 4⟩ → TriedZero (entryOf D a out) P r := by
  intro D v hv
  obtain ⟨h, hh⟩ := Small.old_nonempty hE ht
  have hF : (ρ.lay t).Fits t := hρ ▸ Names.fits _ ht (placed t ht) r
  have pl : MoulinUnaided.Engine.Witness.Plain t (ρ.lay t) ((kindOf t).last - 3) := hρ ▸ plain ht (placed t ht) r
  have hD : Start D := ⟨hE, ht, ⟨hF, _, pl⟩, rfl, fun _ _ => In_zero (by norm_num), fun _ _ _ => In_zero (by norm_num)⟩
  have hc : (∀ c i a, pattern (.bit (.cand c) i a) = false) ∧ Sources cells := ⟨fun _ _ _ => rfl, cells_source⟩
  have hz := cells_sign (k := kindOf t) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  obtain ⟨P, h0, cg⟩ : ∃ P : MoulinUnaided.Box.Party G → Engine.O, ∑ j ∈ D.t.old, P j = 0 ∧
      ∀ j, Cong QK (padOf (v j (Calm.openedC D fun i => ((loneCrew h).τ i).x))) (P j) :=
    ⟨_, sum_evened ⟨h, hh⟩ _, cong_evened (hv _)⟩
  have val := pad_val (P := P) (D := D) (z := cells) rfl hh
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (live ht _ D hD rfl hρ val hz hc).1
  obtain ⟨V, E⟩ := crew_keyedC (e := entryOf D (keptOfC (padCrew h P) D out) out) ht hD rfl hρ hz hc val (pad_evenC hD h0) (fun _ => rfl)
    (fun j hj => pad_given hj) ho ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  refine ⟨_, out, pad_calmC hD h0 cg ho, fun j hj => by rw [Calm.kept_oldC out hj], fun j e1 e2 => ?_, fun P j no e1 => ?_⟩
  · subst e1 e2; exact made_keyed hG E
  · subst e1; exact tried_keyed E
end Moulin.Proof.Wit
