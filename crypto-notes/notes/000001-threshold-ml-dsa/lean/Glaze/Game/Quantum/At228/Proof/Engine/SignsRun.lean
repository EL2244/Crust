import Glaze.Game.Proof.Engine.SignsLined
import Glaze.Game.Quantum.At228.Proof.Honest.Correct
import Glaze.Game.Quantum.At228.Proof.Honest.WholeSigns
import Glaze.Game.Proof.Engine.SignsRun
/-! # The honest run on stored coins, where the network's calls of the ideal coins are refused -/
namespace Glaze.Game.At228.OnEngine.Stored
export Glaze.Game.OnEngine.Stored (hushed lead_summed)
end Glaze.Game.At228.OnEngine.Stored
namespace Glaze.Game.At228.Run
export Glaze.Game.Run (Cpl Entered Hall Trusts afterDraws afterDraws_refused coinOf hall lawWith_serve' lead_sign lead₂_eq padded pairOf round_cpl run_bind sound_values step stepBy_cpl sum_coinOf)
end Glaze.Game.At228.Run
namespace Glaze.Game.At228.Run.Cpl
export Glaze.Game.Run.Cpl (graph imp map_left)
end Glaze.Game.At228.Run.Cpl
namespace Glaze.Game.At228.Run.Job
export Glaze.Game.Run.Job (blocks₂)
end Glaze.Game.At228.Run.Job
noncomputable section
namespace Glaze.Game.At228.OnEngine.Stored
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest At228.Run
open Finset hiding image pi
variable {Γ : Setting} {α : Type}

variable (G : Table₄ Γ) (bad : Party Γ.ρ → Prop) (J : Job Γ)
/-- The host of the coordinator over the board. -/
abbrev calm := under (hushed G bad ((scheme₃ Γ).step · 0) J.S) marked
theorem calm_round (x s) : calm G bad J (.round x) s = upper G bad J.S (.round x) s := rfl
theorem calm_boarded : under (calm G bad J) (boarded (step := step₂)) = under (upper G bad J.S) boarded := by
  funext x s
  rcases x with (_ | _) | _ | _ <;> rfl
variable {G bad}
def hall (kept : Party Γ.ρ → Kept) (z : Ideal Γ) : Hall (step := step₂) G.two J (calm G bad J) (Own × Ideal Γ) :=
  let D := hall₃ (G := G) (bad := bad) J kept z; ⟨D.st, D.I, D.L, D.z, D.tabled, D.still⟩
variable {J} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {z : Ideal Γ} {i₀ : Party Γ.ρ} {u : ℕ → Party Γ.ρ → Coin}
variable (G J K u) in
/-- The coins of member `i`, from the stored shares and the pads. -/
def padded (i : Party Γ.ρ) : ℕ → Coin := coinOf G.two 0 J.id J.S (J.B * Γ.ρ.K) (pairOf K i) i u
/-- The first round: each member takes its shares, draws and commits. -/
theorem round_stored (full : J.B ≠ 0) (ls : Γ.Δ.listed J.S) {m} {st : Party Γ.ρ → State₂ Γ × Kept}
    (hW : ∀ i ∈ J.S, Run.Start J k d K i (st i).1 ∧ (st i).1.1.2.1.pools J.id = none) (hc : z.coins J.id = some ⟨J.S, J.B, i₀, 0, ∅, some u⟩) :
    Cpl (fun r a => (∀ i, ∀ o ∈ r.2.1.1 i, Bare o → r.2.1.2) ∧ ∀ i : J.S, ∃ y, r.1 i = some y ∧
        Entered G.two J k d K (padded G J K u i) i (rooted (a i)) y (r.2.2.1 i).1 ((r.2.2.1 i).2.1 J.id = J.B ∧
          (r.2.2.1 i).2.2 J.id = some (a i).2.1 ∧ a i ∈ (draws₃ G J d (padded G J K u i) i).support))
      (calm G bad J (.round (.inr (.pool1 J.id J.S J.B))) (m, st, z)) (pi fun i : J.S => draws₃ G J d (padded G J K u i) i) := by
  rw [calm_round, upper_round, direct_round₃ _ _ _ _ _ _ fun _ _ e => full (by injection e with e; injection e)]
  refine Cpl.map_left (Cpl.imp (stepBy_cpl (S := J.S) (Z := Ideal Γ) _
    (fun i s z => Run.Start J k d K i s.1 ∧ s.1.1.2.1.pools J.id = none ∧ ∃ tk, z.coins J.id = some ⟨J.S, J.B, i₀, 0, tk, some u⟩ ∧ i.1 ∉ tk)
    (fun i a y s _ => Entered G.two J k d K (padded G J K u i) i (rooted a) y.1 s.1
      (s.2.1 J.id = J.B ∧ s.2.2 J.id = some a.2.1 ∧ a ∈ (draws₃ G J d (padded G J K u i) i).support)) (fun _ => True)
    (fun i z z' => ∀ tk u, z.coins J.id = some ⟨J.S, J.B, i₀, 0, tk, u⟩ → z'.coins J.id = some ⟨J.S, J.B, i₀, 0, insert i.1 tk, u⟩)
    ?_ ?_ trivial fun i => ⟨(hW i i.2).1, (hW i i.2).2, ∅, hc, notMem_empty _⟩) fun r a e =>
      ⟨fun i o m b => .inr ⟨i, o, m, b⟩, fun i => let ⟨y, e, h⟩ := e.1 i; ⟨y.1, congrArg (Option.map (·.1)) e, h⟩⟩)
  · rintro i s z - ⟨h, new, tk, hc, hi⟩
    rw [move_one₃ hc i.2 ls hi new h.key, h.pair]
    refine (PMF.pure_bind ..).symm ▸ Cpl.graph _ _ fun a ha => ⟨h.entered _ _ fun fits => ⟨update_self .., ?_, ha⟩, trivial, fun _ _ e => ?_⟩
    · exact (congrFun (if_pos fits) _).trans (update_self ..)
    · cases hc.symm.trans e; exact update_self ..
  · rintro i j s z z' ne coins
    exact ⟨fun ⟨h, new, tk, hc, hi⟩ => ⟨h, new, _, coins _ _ hc, by simp [hi, show j.1 ≠ i.1 from fun e => ne (Subtype.ext e.symm)]⟩,
      fun _ _ => id⟩
/-- **The run at a table**, from coins that are stored with shares of the values `x`. -/
theorem lead_stored (complete : Complete) (row : Γ.ρ ∈ rows) (tame : Γ.R.Tame) (sup : ∀ y, G y ∈ (laws₃ y).support) (size : #J.S = Γ.ρ.T)
    (full : J.B ≠ 0) (ls : Γ.Δ.listed J.S) {x} (hx : x ∈ (each (J.B * Γ.ρ.K) fun _ => Γ.ρ.values).support) (sum : ∀ n, ∑ i ∈ J.S, u n.val i = x n)
    (hc : z.coins J.id = some ⟨J.S, J.B, i₀, 0, ∅, some u⟩) (last) :
    Cpl (fun r o => (r.2.1.2 ∧ ¬ Works G.three) ∨ r.1 = o) (lawWith (calm G bad J) (J.lead₂ (step := step₂) (k, d.estimate ∅) last).run
      ((fun _ => none, False), fun i => ((dealt k d K i, fun _ => none), 0, fun _ => none), z))
      ((pi fun i : J.S => draws₃ G J d (padded G J K u i) i).bind fun a => afterDraws J k d G.two 0 x fun i => rooted (a i)) := by
  have hs : Trusts (Γ := Γ) step₂ (∑ i ∈ J.S, (0 : Party Γ.ρ → Score) i = 0) := .inl ⟨rfl, sum_const_zero⟩
  rw [lead₂_eq]
  refine lead_sign (d := d) (K := K) (hall J (fun _ => (0, fun _ => none)) z) hs ⟨rfl, fun _ _ => rfl, nofun⟩ (fun _ => by rfl) ?_
  rintro _ ⟨m, st, z'⟩ ⟨e, -⟩ hst
  obtain rfl : z = z' := e.symm
  have make : ∃ m', lawWith (calm G bad J) (act (𝒮 := pooled step₂) (.net (.make J.id J.S J.B last 0))).run (m, st, z) =
      .pure (some (), m', st, z) := by
    refine ⟨(m.1, m.2 ∨ ∃ i, ∃ o ∈ m.1 i, Bare o), ?_⟩
    change PMF.bind (PMF.map _ (PMF.bind (PMF.pure _) _)) _ = _
    erw [PMF.pure_bind, PMF.pure_map, PMF.pure_bind]; rfl
  obtain ⟨m, make⟩ := make
  rw [run_bind, lawWith_seq, make, PMF.pure_bind, Option.elim_some]
  refine round_cpl (round_stored full ls hst hc) ?_ ?_
  · rintro r s a i ⟨-, h⟩ no
    obtain ⟨y, e, h⟩ := h i
    rw [afterDraws_refused (a := fun i => rooted (a i)) h (e ▸ no)]
    exact Coupled.pure (.inr rfl)
  rintro r ⟨m, st, z⟩ a lines ⟨flag, h⟩ said
  refine lead_summed (hall J (fun i => (st i).2) z) hs (E := 0) (by simp) (coins := padded G J K u)
    (fun n => (sum_coinOf n.2).trans (by rw [sum])) ⟨rfl, fun _ _ => rfl, flag⟩ (sound_values hx) h said (fun _ _ _ _ _ => PMF.pure_map ..) ?_
  rintro bound ⟨⟨os, f⟩, st', _⟩ p P ⟨rfl, kept, flag⟩ ok has
  rw [Job.blocks₂, lawWith_map, lawWith_serve', PMF.map_comp, List.range_eq_range', calm_boarded]
  refine Cpl.map_left ((bench complete row tame sup ok).blocks row size J.B (by omega)
    ⟨_, ⟨os, rfl, fun i => ⟨.inr rfl, flag i⟩⟩, fun i hi => ?_, fun i hi => (has ⟨i, hi⟩).1⟩)
  obtain ⟨-, held, own, coin⟩ := has ⟨i, hi⟩
  obtain ⟨s, m, ha⟩ := bound ⟨i, hi⟩
  rw [own, coin]
  exact ⟨held, keeps_of (i := ⟨i, hi⟩) ((congrArg (·.1 J.id) (kept i hi)).trans s) ((congrArg (·.2 J.id) (kept i hi)).trans m) ha⟩

end Glaze.Game.At228.OnEngine.Stored
