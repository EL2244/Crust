import Gyre.Async.Proof.Digests.NamedSend
import Gyre.Async.Proof.Digests.View
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Digests
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {t : Tabs L} {σ : State ℕ (V L)}

theorem step_idle {c : Ctx Fq (V L) ℕ} {pid b} (h : σ.running pid = none) : c.step .none (.loc pid b) σ = none := by
  simp only [Ctx.step, h, Option.bind_none]
theorem step_unjoined {c : Ctx Fq (V L) ℕ} {pid x s b ks N} (h : σ.running pid = some x) (hj : x.joinedAt s = none) :
    c.step .none (.loc pid (.deal (.deal s b ks N))) σ = none := by
  have : c.live x s = none := by simp [Ctx.live, hj]
  simp only [Ctx.step, h, Option.bind_some, Ctx.act, Ctx.actDealing, Ctx.actDeal, this, Option.bind_none, Option.map_none]
theorem behind_fun (hB : Blind p) (hr : (first p t).Reachable .none σ) :
    behind p (held p t σ) = (mv p t).leaf ∘ behind p σ.procs := funext (behind_held hB hr)
theorem resolve_inject (τ τ' ς) (m : Mv Fq (V L) ℕ) (pid q y) :
    p.resolve τ' ς (m.state σ) (.inject pid q (onMsg m.leaf y)) = (p.resolve τ ς σ (.inject pid q y)).map (m.act σ) := by
  rcases y with ⟨s, _, _, _, _, y⟩ | _ | _ <;> try rfl
  cases y <;> try rfl
  exact congrArg (fun pf => some (Act.inject pid q (.frame ⟨s, _, _, _, _, .proofEcho _ _ _ pf⟩))) (unveil_mv m σ _ _ _ _ _)

theorem resolved_key (hB : Blind p) (hr : (first p t).Reachable .none σ) (a) :
    ((named p (held p t σ) a).bind (p.resolve (retable p t.τ t.τ) t.ς ((mv p t).state σ))).bind
        ((second p t).step .none · ((mv p t).state σ)) =
      (((named p (p.hide σ).procs a).bind (p.resolve (plain t.τ) t.ς σ)).bind ((first p t).step .none · σ)).map
        (mv p t).state := by
  have R := rel (t := t) hB
  have key b : (second p t).step .none ((mv p t).act σ b) ((mv p t).state σ) =
      ((first p t).step .none b σ).map (mv p t).state := step_key R hr b
  have via {o o' : Option (Act ℕ (V L))} (e : o' = o.map ((mv p t).act σ)) :
      o'.bind ((second p t).step .none · ((mv p t).state σ)) =
        (o.bind ((first p t).step .none · σ)).map (mv p t).state := by
    subst e
    cases o with
    | none => rfl
    | some b => exact key b
  have hide : behind p (p.hide σ).procs = behind p σ.procs := funext behind_hide
  rcases a with _ | _ | ⟨pid, y⟩ | ⟨pid, b⟩ | _ | ⟨pid, q, y⟩ | ⟨pid, w, e⟩
  · exact via rfl
  · exact via rfl
  · refine via ?_
    cases y <;> try rfl
    simp only [named, Option.bind_some, Setup.resolve]
    split_ifs <;> rfl
  · have run := running_mv (mv p t) σ pid
    have same {b : Local ℕ (V L)} (hb : ∀ q, (mv p t).local q b = b) : (mv p t).act σ (.loc pid b) = .loc pid b := by
      simp only [Mv.act]
      cases σ.running pid <;> simp [hb]
    rcases b with b | b | b | b | _ | _ | _ | ⟨s, l, y⟩
    · rcases b with ⟨s, b, ks, N⟩ | ⟨s, i, H⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _
      · simp only [named, Option.bind_some, Setup.resolve, Setup.resolve₂, run]
        cases hx : σ.running pid with
        | none => rfl
        | some x =>
          rw [hx] at run
          simp only [Option.map_some, Option.bind_some, positionOf_proc]
          cases hj : x.joinedAt s with
          | none => rw [step_unjoined hx hj, step_unjoined run (by rw [joinedAt_proc, hj])]; rfl
          | some y =>
            have hm : x ∈ σ.procs := List.mem_of_getElem? (Option.mem_filter_iff.1 hx).1
            have := (here_of_reach R hr hm).position s y hj
            rw [← key, keys_retable]
            simp only [Mv.act, hx, Option.elim_some, Mv.local, this, positionOf, hj, Option.map_some, Option.getD_some]
      · simp only [named, Option.bind_some, behind_fun hB hr, hide, ← hd_hd]
        cases hx : σ.running pid with
        | none => exact (step_idle (by rw [run, hx]; rfl)).trans (congrArg (Option.map (mv p t).state) (step_idle hx)).symm
        | some x =>
          refine via (o := some _) ?_
          simp only [Option.map_some, Mv.act, hx, Option.elim_some, Mv.local]
          rfl
      all_goals exact via (o := some _) (congrArg some (same fun _ => rfl).symm)
    · cases b
      case mulSend s st _ =>
        refine via ?_
        simp only [named, Option.bind_some, Setup.resolve, Setup.resolve₂, run]
        cases σ.running pid with
        | none => rfl
        | some x => simp only [Option.map_some, positionOf_proc]; exact congrArg some (same fun _ => rfl).symm
      all_goals exact via (o := some _) (congrArg some (same fun _ => rfl).symm)
    · exact via (o := some _) (congrArg some (same fun _ => rfl).symm)
    · exact via (o := some _) (congrArg some (same fun _ => rfl).symm)
    · exact via (o := some _) (congrArg some (same fun _ => rfl).symm)
    · exact via (o := some _) (congrArg some (same fun _ => rfl).symm)
    · exact via (o := some _) (congrArg some (same fun _ => rfl).symm)
    · refine via ?_
      rw [held, send_resolve, send_resolve, run]
      cases hx : σ.running pid with
      | none => rfl
      | some x =>
        simp only [Option.map_some, Option.bind_some, sel_proc, Option.map_map]
        congr 1
        funext z
        simp only [Function.comp, Mv.act, hx, Option.elim_some, Mv.local]
  · exact via rfl
  · refine via ?_
    simp only [named, Option.bind_some, behind_fun hB hr, hide, ← msg_msg]
    exact resolve_inject _ _ _ _ _ _ _
  · refine via ?_
    simp only [named, Option.bind_some, behind_fun hB hr, hide, ← entry_entry]
    rfl

theorem move_key (hB : Blind p) (hr : (first p t).Reachable .none σ) (a) :
    (named p (held p t σ) a).bind (p.move (retable p t.τ t.τ) t.ς ((second p t).step .none) · ((mv p t).state σ)) =
      ((named p (p.hide σ).procs a).bind (p.move (plain t.τ) t.ς ((first p t).step .none) · σ)).map (mv p t).state := by
  have out (τ) (step : Act ℕ (V L) → State ℕ (V L) → Option (State ℕ (V L))) (σ) (o : Option (Act ℕ (V L))) :
      o.bind (p.move τ t.ς step · σ) = ((o.bind (p.resolve τ t.ς σ)).bind (step · σ)).filter fun σ' => p.Capped σ' := by
    cases o <;> rfl
  rw [out, out, resolved_key hB hr]
  generalize Option.bind _ (fun a => (first p t).step .none a σ) = o
  cases o with
  | none => rfl
  | some σ' => by_cases h : p.Capped σ' <;> simp [Option.filter, capped_mv, h]
end Gyre.Async.Digests
