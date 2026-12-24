import LedgerRules.HostileBlockCheck
import LedgerRules.PassiveSimInterface
import LedgerRules.PassiveSimFrame
import LedgerRules.PassiveSimShowMoves
import LedgerRules.PassiveSimAskJobSend
import LedgerRules.PassiveSimPackMoves
import LedgerRules.PassiveSimMining
import LedgerRules.PassiveSimRun
import LedgerRules.PassiveNamedPlans
import LedgerRules.PassiveWordWorld
import LedgerRules.PassiveUniqueness
import LedgerRules.PassivePlanMoves
import LedgerRules.PassiveJoinPlan
import LedgerRules.PassiveShowBags
import LedgerRules.DeliveredNoteNamesLemmas
import LedgerRules.ActiveSimInterface
import LedgerRules.ActiveSimShowMoves
import LedgerRules.ActiveSimPackMoves
/-! The simulation proof with hostile objects: blocks. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.QuadFileSlot.HostPresses
open LedgerRules.BuiltQuadSlot LedgerRules.Priv.DeliverySim.PostAnswers
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial}
  {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {accts : List Acct} {roles : List LedgerRules.Role}
theorem block_ok {tip b tab held vs G hon} (i : Inv E w G) (e : addBlock E w tip b tab held vs hon = v) :
    (∃ ep, v = w.emit (.block 0 tip ep vs [] hon false) (if hon then .n 0 else .list [.n tip, dBlk b])) ∨ ∃ n st ep fm n', w.nodes[tip]? = some n ∧
      apply (symOps lt) P (hx P two Kc) n.st b = .ok st ∧ n'.path = w.nodes.length :: n.path ∧ n'.chain = b :: n.chain ∧ n'.st = st ∧
      v.ev = .block w.nodes.length tip ep vs fm hon true :: w.ev ∧
      BG (fun (f : IForm) (y : Body Term × Nat × Term) => f.plan = planOf w ((cD lt P two Kc).head y.1).txid ∧ f.fee = ((cD lt P two Kc).head y.1).fee) fm (List.flatten b) ∧ (v.plans = w.plans ∧ v.got = w.got ∧ v.bad = w.bad ∧ v.hkeys = w.hkeys) ∧
      v.t = w.t + 1 ∧ v.taint = w.taint ∧ v.packs = w.packs ∧ v.nodes = w.nodes ++ [n'] ∧
      v.inbox = w.inbox ++ ((List.flatten b).flatMap fun y => madeBy w ((cD lt P two Kc).head y.1)).filterMap
        (fun m => (acctOf (cD lt P two Kc) E m.pk).map fun a => (a, m, w.nodes.length)) ∧
      v.view = .list [.n tip, .list (vs.filterMap fun u => (w.pack? u).map fun k => relW E k.rel), dBlk b, bagN (owed E w ((List.flatten b).map (·.1)))] :: w.view := by
  unfold addBlock at e; split at e
  · exact .inl ⟨_, e.symm⟩
  · rename_i n' tb ss x
    replace x : extend E w tip b tab held = some (n', tb, ss) := by generalize (if hon = true then _ else w.KC) = kc at x; split at x; exact x; cases x
    obtain ⟨n, a, x⟩ := bind_some x; obtain ⟨⟨st, fs, ss'⟩, ap, x⟩ := bind_some x; obtain ⟨tb', -, x⟩ := bind_some x; obtain ⟨_, -, x⟩ := bind_some x
    cases x; obtain ⟨st', ap', q⟩ := Option.map_eq_some_iff.1 ap; cases q
    have ap2 : apply (symOps lt) P (hx P two Kc) n.st b = .ok st := by revert ap'; cases apply (symOps lt) P (hx P two Kc) n.st b <;> rintro ⟨⟩; rfl
    obtain ⟨ls, W⟩ := i.node tip n a; have l := (List.getElem?_eq_some_iff.1 a).1
    dsimp only at e
    rw [List.filter_append, List.filter_eq_nil_iff.2 fun y m => by have := W.node_le y m; simp; omega,
      List.filter_eq_self.2 fun y m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; simp, List.nil_append] at e
    generalize hw : World.nameChg w _ = w1 at e
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ nameChg_eq ..
    subst e
    refine .inr ⟨n, st, _, _, _, a, ap2, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, congrArg (w.inbox ++ ·) ?_, congrArg (· :: w.view) ?_⟩
    · have z : ∀ {α β γ δ : Type} (R : δ → α → Prop) (F : β → γ) (k : α → β) (G : (γ × β) × Nat → δ) (l : List α) (j : Nat), (∀ y i, R (G ((F (k y), k y), i)) y) →
          All2 R (((((l.map k).map F).zip (l.map k)).zipIdx j).map G) l := fun R F k G l j h => by induction l generalizing j with | nil => exact .nil | cons y _ ih => exact .cons (h y _) (ih _)
      refine (all2_perm (List.mergeSort_perm _ _).symm (z _ _ (fun y : Body Term × Nat × Term => y.1) _ _ 0 fun y _ => ?_)).imp fun _ q => ⟨q.1, q.2.symm⟩
      exact ⟨rfl, rfl⟩
    · rw [List.filterMap_flatMap, List.flatMap_map]; exact List.flatMap_map ..
    · have oc : ∀ u : World (cD lt P two Kc), u.plans = w.plans ∧ u.hkeys = w.hkeys ∧ u.bad = w.bad → owed E u = owed E w := fun u a => by
        unfold owed madeBy plansOf World.planL hostileKey; rw [a.1, a.2.1, a.2.2]
      rw [oc]; rfl; exact ⟨by simp only [World.name, World.nameS], by simp only [World.name, World.nameS], by simp only [World.name, World.nameS]⟩
end LedgerRules.Priv.DeliverySim.QuadFileSlot.HostPresses
