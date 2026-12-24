import MoulinUnaided.Carries.Proof.Honest.PathEnter
import MoulinUnaided.Carries.Proof.Honest.PathRun
import MoulinUnaided.Proof.EngineWitness.Path
open _root_.Common Moulin.Engine MoulinUnaided.Box MoulinUnaided.Engine.Witness MoulinUnaided.Proof
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Box.Calm MoulinUnaided.Layout MoulinUnaided.Proof.Names MoulinUnaided.Join
open MoulinUnaided.Box.Wit (block0)
open Shared.Games
open Moulin.Engine (Task World Form Scene uncell lawD Face Upper Rules around)
open MoulinUnaided.Engine.Witness (Crew Used plainTape Start Tosses relaysAtC)
open MoulinUnaided.Engine.Witness.Calm (keptOfC sharesC)
variable {G : MoulinUnaided.Box.Setup} {z : Engine.Spot → Fp} {σ : Sign → Bool} {t : Engine.Task (eng G)}

section
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Small
attribute [local irreducible] Engine.cell uncell Form.on
variable {h : MoulinUnaided.Box.Party G} {D : Scene (eng G)}
theorem lone_gaveC {r} (ht : t.Ok) (hD : Start D) (hs : D.s = strOf z G) (e1 : D.t = t) (hh : h ∈ t.old)
    (e2 : D.L = (placing (kindOf t)).layout (kindOf t) r t.to)
    (hz : ∀ s, s.Uses (kindOf t) → z ((placing (kindOf t)).spot (.sign s)) = sign (σ s)) (hc : (∀ c i a, σ (.bit (.cand c) i a) = false) ∧ Ones z)
    {out e} (ho : ((loneCrew h).ran D).1 = some out) (he : MoulinUnaided.Engine.Witness.Holds D (keptOfC (loneCrew h) D out) out e) : ∃ V, Gave z σ t r e V := by
  have hv := lone_val hs (e1 ▸ hh)
  have hq := (live' ht _ D hD e1 e2 hv hz hc).2
  have hP := placed t ht
  have gv j hj := lone_given (h := h) (D := D) (j := j) hj
  have F := (lone_fairC (h := h) hD).even
  have wd (j) : ((loneCrew h).τ j).x.loose.2.2 = 0 := rfl
  generalize loneCrew h = X at *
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
  · rw [sum_congr rfl fun j hj => sh j hj x, Calm.sum_share D ⟨h, hh⟩, F.on_shares, hv, e2]
    · exact form_ev _ hP _ _
    · rw [Calm.Fine, e2]
      exact ⟨form_inside hP _, fun p c ⟨s, hs, e'⟩ => e' ▸ held_clear hP V x hs⟩
  · rw [he.2.2.2 j hj, Calm.kept_givenC]
    refine ⟨fun p => ((gv j hj).1 _).trans ?_, (gv j hj).2⟩
    have e : (p.map spotNo id).map spotAt id = p := by rcases p with p | _ <;> simp [Names.spotAt_no]
    rw [hv, Calm.exact_inl, e2]
    exact congrArg (fun p => z ((placing V.k).spot (V.k.base p))) e
end
variable {e : Entered G} {V : View} {ρ : ℕ}
theorem pathRunC (hG : G.Ok) (hE : (eng G).Ok) (hC : G.C = ∅) (ht : t.Ok) (hk : kindOf t ∈ [Kind.keygen, .batch 1]) {F : Face (eng G)} {U : Upper F} {base coins}
    (hU : Tosses 0 U base coins) {ρ : Rules (eng G)} {r} (hρ : ρ.lay t = (placing (kindOf t)).layout (kindOf t) r t.to) {w₀ ts κ}
    (u : Used w₀ ts κ) (new : t ∉ ts) (hR : t.to.isSome → κ < G.coins) (hn : w₀.runs.length + #(t.old ∪ t.new) ≤ ρ.nb) :
    ∃ e l w, e.t = t ∧ (∀ j, t = ⟨.make j⟩ → r = (G.cls j).row → MadeZero e j) ∧ (∀ P j no, t = ⟨.batch P j no 4⟩ → TriedZero e P r) ∧
      List.length l ≤ (if t.to.isSome then 1 else 0) ∧ Used w (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧
      w.runs.length = w₀.runs.length + #(t.old ∪ t.new) ∧ ∀ v y a y', (base y).length < G.coins → (some a, y') ∈ (distM 0 (U.enter v e y)).support →
        ((some a, w), coins y' (l ++ base y)) ∈ (distM 0 (((relaysAtC w₀.runs.length t (ρ.lay t) ((kindOf t).last + 4) v).serve
          (Engine.answerC ρ (pathString G) (realC ρ (pathString G))) w₀).serve (around U) y)).support := by
  obtain ⟨h, hh⟩ := Small.old_nonempty hE ht
  have hF : (ρ.lay t).Fits t := hρ ▸ Names.fits _ ht (placed t ht) r
  have pl : MoulinUnaided.Engine.Witness.Plain t (ρ.lay t) ((kindOf t).last - 3) := hρ ▸ plain ht (placed t ht) r
  let D := scene ρ (pathString G) t
  have hD : Start D := ⟨hE, ht, ⟨hF, _, pl⟩, rfl, fun _ _ => In_zero (by norm_num),
    fun _ _ _ => In_zero (by norm_num)⟩
  have hc : (∀ c i a, pattern (.bit (.cand c) i a) = false) ∧ Ones cells' := ⟨fun _ _ _ => rfl, ones_cells⟩
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (live' ht (loneCrew h) D hD rfl hρ (lone_val rfl hh) (sign_cells hk) hc).1
  obtain ⟨e, l, w, he, hl, u', hw, go⟩ := Enter.At.entersAtC (eng G) _ 0 U _ _ ρ (pathString G) t _ 0
    _ (keptOfC (loneCrew h) D out) out w₀ ts κ hE ht u new hR hn
    (by rw [show (eng G).C = ∅ from hC]; exact disjoint_empty_right _) hU hF pl (lone_calmC hD ho)
    (fun j hj => if_pos hj) fun j hj => by rw [Calm.kept_oldC out hj]
  obtain ⟨V, E⟩ := lone_gaveC ht hD rfl rfl hh hρ (sign_cells hk) hc ho he
  refine ⟨e, l, w, he.1, fun j e1 e2 => ?_, fun P j no e1 => ?_, hl, u', hw, fun v y a y' h1 h2 => ?_⟩
  · subst e1 e2; exact made_zero hG E
  · subst e1; exact tried_zero E
  · rw [show (kindOf t).last + 4 = (kindOf t).last - 3 + 7 by cases kindOf t <;> rfl]
    exact go v y a y' h1 h2
end Moulin.Proof.Wit
