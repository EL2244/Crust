import Block.Active.Proof.Played.Base
import Block.Joined.Proof.Path.Zero
/-! # The run of the path under pads that cancel -/
open _root_.Common Moulin.Proof MoulinBlock.Engine MoulinBlock.Engine.Witness
noncomputable section
namespace Block.Joined.Path
open Classical Finset Function MoulinUnaided.Box Block.Joined.Layout Block.Joined.Names Shared.Games
open MoulinUnaided.Join (eng upPlaces)
open MoulinUnaided.Proof.Names (listed_map spotAt_no)
open Moulin.Proof.Wit (modP_inj mask_plus gateOn_low gateOn_high)
open MoulinBlock.Engine.Witness.Calm (keptOf shares)
open MoulinBlock.Engine.Witness.Small
open MoulinTracked.Signer (lines18)
open Block.Witness (level)
variable {G : MoulinUnaided.Box.Setup} {z : MoulinBlock.Engine.Spot → Fp} {σ : Sign → Bool} {t : Task (eng G)}

section
attribute [local irreducible] Moulin.Engine.cell uncell Form.on
variable {h : Moulin.Engine.Party (eng G)} {D : Scene (eng G)} {y : MoulinBlock.Engine.Signs}
/-- What `lone_gave` shows, for any crew with the values of the path. -/
theorem crew_gave {r} {X : Crew (eng G)} (hD : Start D) (e1 : D.t = t) (hh : h ∈ t.old)
    (e2 : D.L = (placing (kindOf t)).layout (kindOf t) r t.to)
    (hz : ∀ s, s.Uses (kindOf t) → z ((placing (kindOf t)).spot (.sign s)) = Moulin.Proof.sign (σ s)) (hc : (∀ c i a, σ (.bit (.cand c) i a) = false) ∧ Ones z)
    (hv : X.val D = D.L.exact z) (F : Calm.Even X D) (wd : ∀ j, (X.τ j).x.loose.2.2 = 0) (hy : (X.coins D).1.2 = y)
    (gv : ∀ j ∈ D.t.new, (∀ p, (X.given D j).1 p = X.val D (.inl (D.L.base p))) ∧ (X.given D j).2 = 0)
    {out e} (ho : (X.ran D).1 = some out) (he : MoulinBlock.Engine.Witness.Holds D (keptOf X D out) out e) : ∃ V, Gave z σ y t r e V := by
  subst e1
  have hP := placed (kindOf D.t)
  have hq := (live _ D hD hP e2 hv hz hc.1 fun hk i => by rw [hk, hc.2 i]; exact one_ne_zero).2
  have ran := Calm.truly_ran (X.val D) X.g (fun i => if i ∈ D.t.new then Moulin.Engine.said X.g (X.given D i) else 0)
    (program D.L (X.shown D) (X.g0 D) (X.coins D).1.2) ⟨X.g0 D, 0, []⟩
  rw [← Calm.ran_eq, ho, program, e2] at ran
  obtain ⟨V, v1, v2, v3, -, vp, -, v6, rfl, -, -, v9⟩ := ran_view _ hP _ _ _ _ _ ran
  have all := (v9 z 0).1 fun y hy => (Calm.truly_true (X.val D) _ _ _ _ y hy).trans
    ((congrArg (fun v => y.1.on v + y.1.2) (e2 ▸ hv)).trans (layout_exact _ _ _ _ _))
  rw [← v1] at all hq hz hP e2 v3 v6 he
  have S : Signs (cellsOf (placing V.k) z) V () σ := ⟨fun m hm => all _ hm, fun s hs => v3 ▸ hq s hs, hz⟩
  have sh (j) (hj : j ∈ D.t.old) (x) : unlisted (e.shares j) x = D.share j (Calm.shares X D j) ((placing V.k).form V.k (V.held x)) := by
    rw [(he.2.2.1 j hj).1, outs_held, listed_map, unlisted_listed, comp_apply, comp_apply,
      show (keptOf X D _ j).σ = Calm.shares X D j from congrArg (·.σ) (Calm.kept_old _ hj)]
  refine ⟨V, ⟨he.1, v1, v2, by rw [he.2.1, opened_outs]⟩, ⟨by rw [he.2.1, coinOf_outs, vp, hy], hy ▸ vp⟩, S, ⟨⟨S.aux, ?_⟩, v6⟩, hc.2, fun x => ?_,
    fun j hj => by rw [(he.2.2.1 j hj).2, Calm.kept_old _ hj]; exact wd j, fun j hj => ?_⟩
  · rintro (s | y) hy
    exacts [S.holds hy, all y hy.1]
  · rw [sum_congr rfl fun j hj => sh j hj x, Calm.sum_share D ⟨h, hh⟩, F.on_shares, hv, e2]
    · exact form_ev _ hP _ _
    · rw [Calm.Fine, e2]
      exact ⟨form_inside hP _, fun p c ⟨s, hs, e'⟩ => e' ▸ held_clear hP V x hs⟩
  · rw [he.2.2.2 j hj, Calm.kept_given]
    refine ⟨fun p => ((gv j hj).1 _).trans ?_, (gv j hj).2⟩
    have e : (p.map spotNo id).map spotAt id = p := by rcases p with p | _ <;> simp [spotAt_no]
    rw [hv, Calm.exact_inl, e2]
    exact congrArg (fun p => z ((placing V.k).spot (V.k.base p))) e
variable {P : MoulinUnaided.Box.Party G → Moulin.Engine.O}
def padCrew (h : MoulinUnaided.Box.Party G) (y : MoulinBlock.Engine.Signs) (P : MoulinUnaided.Box.Party G → Moulin.Engine.O) : Crew (eng G) :=
  ⟨fun j => { (loneCrew h y).τ j with pad := P j }, fun _ _ => ((0, y), 0, 1, 0), 0⟩
theorem pad_val (hs : D.s = strOf z) (hh : h ∈ D.t.old) : (padCrew h y P).val D = D.L.exact z := lone_val (y := y) hs hh
theorem pad_given {j} (hj : j ∈ D.t.new) : (∀ p, ((padCrew h y P).given D j).1 p = (padCrew h y P).val D (.inl (D.L.base p))) ∧
    ((padCrew h y P).given D j).2 = 0 := lone_given (h := h) (y := y) hj
theorem pad_even (hD : Start D) (h0 : ∑ j ∈ D.t.old, P j = 0) : Calm.Even (padCrew h y P) D :=
  ⟨ownR, sums_hold, hD, fun j hj => ((lone_fair (h := h) (y := y) hD).ranged j hj).toSized.padded _, h0⟩
theorem pad_calm (hD : Start D) (hh : h ∈ D.t.old) (h0 : ∑ j ∈ D.t.old, P j = 0)
    {v : Moulin.Engine.Party (eng G) → MoulinBlock.Engine.Body (eng G) → Fin 728 → MoulinBlock.Engine.Cell → Fp}
    (cg : ∀ j, Cong QK (padOf (v j (Calm.opened D fun i => ((loneCrew h y).τ i).x))) (P j)) {out} (ho : ((padCrew h y P).ran D).1 = some out) :
    (fun j => if j ∈ D.t.old ∪ D.t.new then some (keptOf (padCrew h y P) D out j) else none) ∈
      (honestRun D 0 fun j => .mk (naming (v j) (do D.party j (← drawn j D.L.block) : Steps (eng G) _).run)).support := by
  have c0 := coins_plain (padCrew h y P) D rfl ⟨h, hh⟩
  have go (j) : ((padCrew h y P).τ j).Goes ((padCrew h y P).late D) j (challenge ((padCrew h y P).coins D).2.2) :=
    (goes_pad _ _ _ _ _).2 (goes_plain _ j (by rw [late_c1, c0]) (late_lane _ _ c0) (bit_mem j) _ _)
  have eq := (pad_even (h := h) (y := y) hD h0).named_eq (skip := ∅) (v := v) (fun j _ => cg j) (by simp) (by simp)
  rw [Calm.outcome, ho, Option.elim_some, if_pos fun j _ => Calm.pass_of_goes (go j)] at eq
  have e (j) : ((padCrew h y P).τ j).replay D j ∅ ((padCrew h y P).c j) = ((loneCrew h y).τ j).replay D j ∅ ((loneCrew h y).c j) := replay_pad ..
  rw [lifts_named, PMF.mem_support_bind_iff]
  refine ⟨(loneCrew h y).τ, by
    rw [lawD_eq]
    exact (mem_support_family _).2 fun j => lawD_eq false (taped j D.L.block) ▸ (nulls (eng G) j _ 0 rfl _ (bit_mem j)).1, ?_⟩
  rw [PMF.mem_support_bind_iff]
  simp only [e] at eq
  exact ⟨(loneCrew h y).c, PMF.mem_support_uniformOfFintype _, (congrArg (_ ∈ PMF.support ·) eq).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩
end
/-- All that the parties hold. -/
def entryOf (D : Scene (eng G)) (a : Moulin.Engine.Party (eng G) → Kept (eng G)) (out : Results) : Outputs (eng G) :=
  ⟨D.t, out.told, fun j => out.held.map (D.share j (a j).σ), fun j => (a j).given, fun j => (a j).lo.2.2⟩
theorem padded_run (hG : G.Ok) (hE : (eng G).Ok) (ht : t.Ok) (hk : kindOf t ≠ .reshare) {ρ : Rules (eng G)} {r}
    (hρ : ρ.lay t = (placing (kindOf t)).layout (kindOf t) r t.to) : let D := scene ρ (pathString G) t
    MoulinBlock.EngineWire.Played.Ends D fun a out => (∀ j, t = ⟨.make j⟩ → r = (G.cls j).row → MadeZero (entryOf D a out) j) ∧
      ∀ P j no K, t = ⟨.batch P j no K⟩ → TriedZero (entryOf D a out) P r := by
  intro D v hv
  obtain ⟨h, hh⟩ := Small.old_nonempty hE ht
  obtain ⟨y, hy⟩ := streams level
  have hF : (ρ.lay t).Fits t := hρ ▸ Names.fits _ t (placed _) r
  have pl : Plain t (ρ.lay t) ((kindOf t).last - 3) := hρ ▸ plain (placed _) r
  have hD : Start D := ⟨hE, ht, ⟨hF, _, pl⟩, rfl, fun _ _ => Moulin.Engine.In_zero (by norm_num), fun _ _ _ => Moulin.Engine.In_zero (by norm_num)⟩
  have hc : (∀ c i a, pattern (.bit (.cand c) i a) = false) ∧ Ones cells := ⟨fun _ _ _ => rfl, ones_cells⟩
  obtain ⟨P, h0, cg⟩ : ∃ P : MoulinUnaided.Box.Party G → Moulin.Engine.O, ∑ j ∈ D.t.old, P j = 0 ∧
      ∀ j, Cong QK (padOf (v j (Calm.opened D fun i => ((loneCrew h y).τ i).x))) (P j) :=
    ⟨_, sum_evened ⟨h, hh⟩ _, cong_evened (hv _)⟩
  have val := pad_val (P := P) (y := y) (D := D) (z := cells) rfl hh
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (live (padCrew h y P) D hD (placed _) hρ val (sign_cells hk) hc.1
    fun e i => by rw [e, hc.2 i]; exact one_ne_zero).1
  obtain ⟨V, E⟩ := crew_gave (y := y) (e := entryOf D (keptOf (padCrew h y P) D out) out) hD rfl hh hρ (sign_cells hk) hc val (pad_even hD h0) (fun _ => rfl)
    (by rw [coins_plain (padCrew h y P) D rfl ⟨h, hh⟩]) (fun j hj => pad_given hj) ho ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  refine ⟨_, out, pad_calm hD hh h0 cg ho, fun j hj => by rw [Calm.kept_old out hj], fun j e1 e2 => ?_, fun P j no K e1 => ?_⟩
  · subst e1 e2; exact made_zero hG E
  · subst e1; exact tried_zero hy E
end Block.Joined.Path
