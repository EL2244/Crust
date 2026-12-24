import Block.Played.Proof.Session
import Block.Joined.Proof.Path.Zero
/-! # Each kind of session has an honest run on the string of the path -/
open _root_.Common Moulin.Proof MoulinBlock.Engine MoulinBlock.Engine.Witness
noncomputable section
namespace Block.Played
open Classical Finset Function MoulinUnaided.Box Block.Joined Block.Joined.Layout Block.Joined.Names Block.Joined.Path
open MoulinUnaided.Join (eng)
open MoulinBlock.Engine.Witness.Calm (keptOf)
variable {G : MoulinUnaided.Box.Setup} {t : Task (eng G)}

theorem all_cells (k) (s : Sign) (hs : s.Uses k) : Path.cells ((placing k).spot (.sign s)) = Moulin.Proof.sign (pattern s) := by
  refine sign_cells (fun e => ?_) s hs
  subst e
  rcases s with _ | ⟨_ | _ | _⟩ | _ | _ | _ | _ <;> cases hs
theorem some_run (hE : (eng G).Ok) (ht : t.Ok) {ρ : Rules (eng G)} {r}
    (hρ : ρ.lay t = (placing (kindOf t)).layout (kindOf t) r t.to) : let D := scene ρ (pathString G) t
    (ρ.lay t).Fits t ∧ Plain t (ρ.lay t) ((kindOf t).last - 3) ∧ ∃ k, ∃ (a : _ → Kept (eng G)) (out : Results),
      k ∈ (honestRun D 0 fun j => do D.party j (← drawn j D.L.block)).support ∧ (∀ j ∈ t.old ∪ t.new, k j = some (a j)) ∧
      (∀ j ∈ t.old, (a j).out = some out) ∧ (kindOf t = .block → ∀ i, takenBy (opened out.told) i = some 0) := by
  intro D
  obtain ⟨h, hh⟩ := Small.old_nonempty hE ht
  have hF : (ρ.lay t).Fits t := hρ ▸ Names.fits _ t (placed _) r
  have pl : Plain t (ρ.lay t) ((kindOf t).last - 3) := hρ ▸ plain (placed _) r
  have hD : Start D := ⟨hE, ht, ⟨hF, _, pl⟩, rfl, fun _ _ => Moulin.Engine.In_zero (by norm_num),
    fun _ _ _ => Moulin.Engine.In_zero (by norm_num)⟩
  have hc : (∀ c i a, pattern (.bit (.cand c) i a) = false) ∧ Ones Path.cells := ⟨fun _ _ _ => rfl, ones_cells⟩
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (live (loneCrew h 0) D hD (placed _) hρ (lone_val rfl hh) (all_cells _) hc.1
    fun e i => by rw [e, hc.2 i]; exact one_ne_zero).1
  let a := keptOf (loneCrew h 0) D out
  refine ⟨hF, pl, _, a, out, lone_calm hD hh ho, fun j hj => if_pos hj, fun j hj => by rw [show a j = _ from Calm.kept_old out hj], fun hb i => ?_⟩
  obtain ⟨V, E⟩ := lone_gave (e := ⟨t, out.told, fun j => out.held.map (D.share j (a j).σ), fun j => (a j).given, fun j => (a j).lo.2.2⟩)
    ht hD rfl rfl hh hρ (all_cells _) hc ho ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨-, e2, -, e4⟩ := E.task
  replace hb : V.k = .block := e2.trans hb
  rw [show opened out.told = V.sh from e4]
  exact if_pos ((E.true.1.2 (.inr (.good (.try i 0))) ⟨hb, nofun⟩).trans (E.signs.good (c := .try i 0) hb fun _ _ => rfl))
end Block.Played
