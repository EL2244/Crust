import RimeCapped.Proof.Any.Rejection.ToSimLink
/-! # The early game, written out -/
noncomputable section
namespace RimeCapped.Any.Teams.Follow
open Classical Finset Function Common Row
open scoped ENNReal
variable {G : Sharing} (κ : Choice) (A : Mat) (g : Seed → Out) (key : Key G)

def tossed (S : Signers G) : PMF (Cell G) :=
  (coins G).bind fun b => if ∀ l ∈ S.honest, b l then (unif Out).map fun o => (b, some o, none) else .pure (b, none, none)
def earlyAct (t : Shared G) (a : Name G → Held G.ρ) (b : Name G → Cell G) : {c : Core.Call G} → Plan G c → PMF (c.Reply × Whole G)
  | _, .calm r k books => .pure (r, ({ t with key := k, books := books }, a), b)
  | _, .hash y => (ro (fun _ => unif Out) y t.table).map fun r => (r.1, (t.hashed y r.2, a), b)
  | _, .draw i ℓ join => (unif G.ρ.Index).bind fun k => (unif G.ρ.Keys).bind fun keys =>
      (join.elim (.pure (fun _ => false, none, none)) (tossed ·.S)).map fun h =>
      (some (low k, keys), (t.drawn κ i ℓ join (low k) keys, update a (t.next i) (k, 0)), update b (t.next i) h)
  | _, .drop n _ u => .pure (false, (t.dropped n u, a), b)
  | _, .refine n _ u e I => (idealFiner (a n).1 I).map fun r =>
      (r.isSome, (t.refined κ n u e I r.isSome, update a n ((a n).1, r.getD 0)), b)
  | _, .unkept n _ u => .pure (some ((a n).1, none), (t.ended n u, a), b)
  | _, .reveal n aim u v => ((t.log.aims n u aim).filter fun z => input A z.2.2.1 z.2.2.2 v.I (a n).1 (a n).2 ∉ t.met).elim
      (.pure (some ((a n).1, some (steps v.I (a n).2)), (t.revealed A g n u aim v.I (a n).1 (a n).2 0, a), b)) fun z =>
        ((b z.1).2.1.elim (unif Out) .pure).map fun o => (some ((a n).1, some (steps v.I (a n).2)),
          (t.revealed A g n u aim v.I (a n).1 (a n).2 o, a), update b z.1 ((b z.1).1, none, (b z.1).2.2))
  | _, .refuse n u far => .pure (false, (t.refused n u far, a), b)
  | _, .flag n u T I y _ => (coin (1 / G.ρ.M)).map fun x => ((b (u.team.getD n)).1 n.1, (t.flagged κ key n u T I y ((b (u.team.getD n)).1 n.1), a),
      update b (u.team.getD n) (update (b (u.team.getD n)).1 n.1 x, (b (u.team.getD n)).2))
  | _, .answer n u T I => if u.team = some n then
      (summedLaw A key t T I).map fun z => (some none, (t.answered n u T I, a), update b n ((b n).1, (b n).2.1, some z))
    else .pure (some none, (t.answered n u T I, a), b)
  | _, .release n u T I => ((b (u.team.getD n)).2.2.elim (summedLaw A key t T I) .pure).map fun z =>
      (some (some (response key T z)), (t.released κ key n u T I, a), update b (u.team.getD n) ((b (u.team.getD n)).1, (b (u.team.getD n)).2.1, none))
theorem act_eq (t : Shared G) (a : Name G → Held G.ρ) (b : Name G → Cell G) {c : Core.Call G} (p : Plan G c) :
    (early G).act κ A g key t a b p = earlyAct κ A g key t a b p := by
  cases p
  case reveal =>
    simp only [Toss.act, earlyAct]
    generalize Option.filter _ _ = z
    rcases z with _ | z
    exacts [rfl, PMF.map_comp ..]
  case flag | release => exact PMF.map_comp ..
  case answer =>
    simp only [Toss.act, earlyAct]
    split_ifs
    exacts [PMF.map_comp .., rfl]
  all_goals rfl
theorem mean_host (c : Core.Call G) (u : Whole G) (F : c.Reply × Whole G → ℝ≥0∞) :
    mean ((early G).host κ A g key c u) F = mean (earlyAct κ A g key u.1.1 u.1.2 u.2 (plan A key c u.1.1)) F :=
  congrArg (mean · F) (act_eq ..)
end RimeCapped.Any.Teams.Follow
