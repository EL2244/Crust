import RimeCapped.Levers.Proof.Any.Rejection.CoinsBase
import RimeCapped.Levers.Proof.Rejection.Levels
/-! # The game with late draws and the game with early draws give one law -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open RimeCapped.Reject (chal)
open RimeCapped.Any.Teams (spread_nil late_run)
open Reject (Deal)
open scoped ENNReal
namespace Toss
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G} {a : Name G → Held G.ρ} {b : Name G → Late}

theorem revealed_teams {n u aim I k r} (h : (t.log.aims n u aim).filter (fun z => ¬ ∃ j, asked z I k r j ∈ t.met) = none) (o : Deal G.ρ) :
    (t.revealed g n u aim I k r o).log.teams = t.log.teams := by
  unfold Shared.revealed
  rcases hz : t.log.aims n u aim with _ | z
  · rfl
  · rw [hz, Option.filter_eq_none_iff] at h
    have : ∃ j, asked z I k r j ∈ t.met := by simpa using h z rfl
    simp only [Option.elim_some, if_pos this]; rfl
theorem aimed_teams {n u aim I k r z} (h : (t.log.aims n u aim).filter (fun z => ¬ ∃ j, asked z I k r j ∈ t.met) = some z) (o : Deal G.ρ) :
    (t.revealed g n u aim I k r o).log.teams =
      (chosen g z I k r o).elim t.log.teams fun p => update t.log.teams z.1 (some { z.2.1 with aim := some (I, p.1), val := p.2 }) := by
  obtain ⟨hz, new⟩ := Option.filter_eq_some_iff.1 h
  simp only [Shared.revealed, hz, Option.elim_some, if_neg (of_decide_eq_true new)]; rfl
/-- The game that arms by an exact draw of a fit value. -/
abbrev exact (G : Sharing) (g : Seed → Out) := early G g ((fitLaw G.ρ (chal g)).map some)
theorem act_comm {ℓ} (F : Fit G κ ℓ) (fit : ∃ o, G.ρ.Fits (chal g o)) (W : Wf key t) {c : Core.Call G} (p : Plan G c) (V : p.Valid key t)
    (φ : c.Reply × Known G × (Name G → Cell G) → ℝ≥0∞) :
    mean (cells ((fitLaw G.ρ (chal g)).map some) ((t, a), b)) (fun s => mean ((exact G g).act κ A g key t a s p) φ) =
      mean ((late G).act κ A g key t a b p) fun r => mean (cells ((fitLaw G.ρ (chal g)).map some) r.2) fun s => φ (r.1, r.2.1, s) := by
  have calm (r : c.Reply) (t' : Shared G) (e : t'.log.teams = t.log.teams) : mean (cells ((fitLaw G.ρ (chal g)).map some) ((t, a), b)) (fun s => mean (.pure (r, (t', a), s)) φ) =
      mean (.pure (r, (t', a), b)) fun r : c.Reply × Known G × (Name G → Late) => mean (cells ((fitLaw G.ρ (chal g)).map some) r.2) fun s => φ (r.1, r.2.1, s) := by
    simp only [mean_pure, cells, e]
  cases p with
  | calm r k books => exact calm _ _ rfl
  | drop => exact calm _ _ rfl
  | unkept n aim u => exact still (t := t) (a := a) (unif (Fin G.ρ.k)) (fun ν => (some ((a n).1, none, ν), t.ended n u, a)) (fun _ => rfl) φ
  | refuse => exact calm _ _ rfl
  | hash y => exact still (ro (fun _ => unif Out) y t.table) (fun r => (r.1, t.hashed y r.2, a)) (fun _ => rfl) φ
  | refine n how u e I =>
    exact still (idealFiner (a n).1 I) (fun r => (r.isSome, t.refined κ n u e I r.isSome, update a n ((a n).1, r.getD 0))) (fun _ => rfl) φ
  | draw i ℓ join =>
    refine (congrArg (mean _) (funext fun s => congrArg (mean · φ) (act_draw (exact G g) s i ℓ join))).trans
      (Eq.trans ?_ (congrArg (mean · _) (act_draw (late G) b i ℓ join)).symm)
    refine one (t := t) (a := a) (W.next_mem V) (fun _ => (exact G g).first join) ((late G).first join)
      (fun r => (some (Row.low r.1, r.2), t.drawn κ i ℓ join (Row.low r.1) r.2, update a (t.next i) (r.1, 0))) (fun ψ => ?_) (fun r m hm => ?_) φ
    · refine (mean_const ..).trans ((mean_first ..).trans (Eq.trans ?_ (mean_first ..).symm))
      refine congrArg _ (funext fun k => congrArg _ (funext fun keys => ?_))
      simp only [Shared.drawn, drawn_teams]
      rcases join with _ | x
      · simp only [Option.elim_none, W.next_team]; exact (mean_pure (none : Late) fun h => mean (post _ none h) fun v => ψ ((k, keys), v)).symm
      · simp only [Option.elim_some, update_self]
        refine Eq.trans ?_ (mean_pure (none : Late) _).symm
        rw [join_law rfl]; rfl
    · simp only [Shared.drawn, drawn_teams]
      cases join
      exacts [rfl, update_of_ne hm ..]
  | reveal n aim u v =>
    simp only [Toss.act]
    rcases hz : (t.log.aims n u aim).filter _ with _ | z
    · exact still (t := t) (a := a) (unif (Deal G.ρ)) (fun d => (some ((a n).1, some (steps v.I (a n).2), d.2), t.revealed g n u aim v.I (a n).1 (a n).2 d, a))
        (revealed_teams hz) φ
    obtain ⟨-, team, -, -, -, no⟩ := aims_eq.1 (Option.filter_eq_some_iff.1 hz).1
    let s := z.2.2.1.rate v.I (spot z v.I (a n).1 (a n).2)
    refine one (t := t) (a := a) (W.teams_mem team) ((exact G g).aim z.2.1.S s) ((late G).aim z.2.1.S s (b z.1))
      (fun o => (some ((a n).1, some (steps v.I (a n).2), o.2), t.revealed g n u aim v.I (a n).1 (a n).2 o, a)) (fun ψ => ?_) (fun r m hm => ?_) φ
    · simp only [exact, early, late, mean_map, aimed_teams hz, team]
      refine (aim_law F fit no (T' := fun d => (chosen g z v.I (a n).1 (a n).2 d).elim z.2.1 fun p => { z.2.1 with aim := some (v.I, p.1), val := p.2 })
        (fun d => ?_) s _ ψ).trans (congrArg _ (funext fun d => ?_))
      · simp only [chosen, picked, pick_eq]
        split_ifs with c
        · obtain ⟨j, e⟩ := (numbers_rank (s := s (chal g ∘ d.1))).exists_among c (d.2.2.trans_le F.row.1.pick.1)
          simp [s, e] at e ⊢
        · simp only [among_none c, Option.map_none, Option.elim_none]
      · rcases chosen g z v.I (a n).1 (a n).2 d with _ | p
        · simp only [Option.elim_none, team]
        · simp only [Option.elim_some, update_self]
    · rw [aimed_teams hz]
      cases chosen g z v.I (a n).1 (a n).2 r
      exacts [rfl, update_of_ne hm ..]
  | flag n u T I y v =>
    obtain ⟨⟨-, -, ⟨m, hm, team⟩, aim, -⟩, -⟩ := V
    simp only [Toss.act, hm, Option.getD_some]
    refine one (t := t) (a := a) (W.teams_mem team) ((exact G g).flag n.1) ((late G).flag n.1 (b m)) (fun r => (r, t.flagged κ key n u T I y r, a))
      (fun ψ => ?_) (fun _ _ _ => rfl) φ
    have e (r) : (t.flagged κ key n u T I y r).log.teams m = some T := team
    simp only [exact, early, late, mean_map, team, e]
    exact flag_law (by simp [aim]) _ _ ψ
  | answer n u T I =>
    obtain ⟨⟨y, -, -, ⟨m, hm, team⟩, -⟩, -⟩ := V
    by_cases lead : u.team = some n
    swap
    · simp only [Toss.act, if_neg lead]; exact calm _ _ rfl
    obtain rfl : m = n := Option.some.inj (hm.symm.trans lead)
    refine (congrArg (mean _) (funext fun s => congrArg (mean · φ) (act_lead (exact G g) s T I lead))).trans
      (Eq.trans ?_ (congrArg (mean · _) (act_lead (late G) b T I lead)).symm)
    refine one (t := t) (a := a) (W.teams_mem team) (fun h => ((exact G g).lead (summedLaw A key t T I) h).map ((), ·))
      (((late G).lead (summedLaw A key t T I) (b m)).map ((), ·)) (fun _ => (some none, t.answered m u T I, a)) (fun ψ => ?_) (fun _ _ _ => rfl) φ
    have e : (t.answered m u T I).log.teams m = some T := team
    simp only [exact, early, late, mean_map, mean_pure, team, e]
    exact lead_law _ _ _ fun v => ψ ((), v)
  | release n u T I =>
    obtain ⟨⟨y, -, -, ⟨m, hm, team⟩, -⟩, -⟩ := V
    simp only [Toss.act, hm, Option.getD_some]
    refine one (t := t) (a := a) (W.teams_mem team) ((exact G g).last (summedLaw A key t T I)) ((late G).last (summedLaw A key t T I) (b m))
      (fun z => (some (some (response key T z)), t.released κ key n u T I, a)) (fun ψ => ?_) (fun _ _ _ => rfl) φ
    have e : (t.released κ key n u T I).log.teams m = some T := team
    simp only [exact, early, late, mean_map, team, e]
    exact last_law _ _ _ ψ
end Toss

theorem coins_of (K : Keeps) : Coins := fun G κ ℓ F A g key hg φ B => by
  have := late_run (h := (Toss.exact G g).host κ A g key) (h' := (late G).host κ A g key) (P := Toss.cells ((fitLaw G.ρ (chal g)).map some)) (Inv := fun s => Wf key s.1.1)
    ((late G).host_wf K) (fun c s W ψ => Toss.act_comm F (Reject.exists_fit F.row.1 hg) W _ (valid ..) ψ) (fun o s => φ o s.1) B ((.start g, 0), fun _ => none) Wf.start
  have e : Toss.cells ((fitLaw G.ρ (chal g)).map some) ((.start g, 0), fun _ => none) = .pure fun _ : Name G => (Toss.exact G g).nil := spread_nil (fun _ => rfl) _
  exact this.symm.trans ((congrArg (mean · _) e).trans (mean_pure ..))
end RimeCapped.Levers.Any.Teams
