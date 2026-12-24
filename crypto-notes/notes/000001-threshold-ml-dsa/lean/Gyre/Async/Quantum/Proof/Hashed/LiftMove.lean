import Gyre.Async.Quantum.Proof.Hashed.Keep
import Gyre.Async.Quantum.Proof.Hashed.LiftInv
import Gyre.Async.Quantum.Proof.Hashed.LiftRel
import Gyre.Async.Quantum.Proof.Hashed.OpensBase
open Gyre.Async.Digests Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Lifts
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical
open Gyre.Async.Digests (mv findSome_comp sel)
variable {L : Type} [Field L] [Algebra Fq L] {S : Scene L} {σ : State ℕ (V L)} {x : Proc ℕ (V L)} {O : Opn ℕ (V L)}
theorem used_state (O : Opn ℕ (V L)) (σ : State ℕ (V L)) : used (O.state σ) = (used σ).map fun y => (y.1, y.2.1, O.pub y.2.2) := by
  simp only [used, Opn.state, List.flatMap_map, List.map_flatMap, Opn.proc, List.filterMap_map, List.map_filterMap]
  refine List.flatMap_congr fun x _ => List.filterMap_congr fun a _ => ?_
  cases a <;> rfl
theorem capped_N (σ : State ℕ (V L)) : S.q.Capped (S.N σ) ↔ S.p.Capped σ := by
  refine (capped_mv _ _).trans (show S.p.Capped _ ↔ _ from ?_)
  unfold Setup.Capped
  rw [used_state, List.filterMap_map, List.filterMap_map, List.flatMap_map]
  refine and_congr (iff_of_eq ?_) (and_congr (iff_of_eq ?_) (iff_of_eq ?_)) <;> congr 4 <;> funext ⟨s, st, y⟩ <;> cases st <;> rfl
theorem running_N [Keep.Inj S.O] (pid) : (S.N σ).running pid = (σ.running pid).map fun x => (mv S.q S.t).proc (S.O.proc x) := by
  rw [Scene.N, running_mv, Keep.running_state, Option.map_map]
  rfl
theorem sel_proc (x : Proc ℕ (V L)) (s l n) : (O.proc x).mem.findSome? (sel s l n) =
    (x.mem.findSome? (sel s l n)).map (O.pay s (Mv.position x.party s)) := by
  refine findSome_comp _ _ _ _ fun a => ?_
  cases a <;> try rfl
  simp only [Opn.fact, sel, Keep.pay_name]
  split_ifs with c
  · obtain ⟨rfl, rfl, -⟩ := c; rfl
  · rfl
theorem veil_corrupt {p : Game.Setup L} {s j} (h : ¬ p.pair s j j) (pf : Proof ℕ (V L)) : p.veil s j pf = pf := by
  simp only [Setup.veil, Luck.veiled_of_corrupt h]
theorem veil_veil (p : Game.Setup L) (s j) (pf : Proof ℕ (V L)) : p.veil s j (p.veil s j pf) = p.veil s j pf := by
  simp only [Setup.veil, Setup.veiled, List.mapIdx_mapIdx]
  congr 2
  funext k e
  simp only [Function.comp]
  split <;> rfl
theorem unveil_eq {p : Game.Setup L} {σ s st run j} {pf : Proof ℕ (V L)}
    (h : ∀ pf', σ.Had (.proved s st run j pf') → p.veil s j pf' = p.veil s j pf → pf' = pf)
    (h' : σ.Had (.proved s st run j pf) ∨ p.veil s j pf = pf) : p.unveil σ s st run j (p.veil s j pf) = pf := by
  unfold Setup.unveil
  rw [veil_veil]
  cases e : σ.procs.findSome? _ with
  | none =>
    refine h'.resolve_left fun ⟨w, hw, hm⟩ => ?_
    simpa using List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 e w hw) _ hm
  | some d =>
    obtain ⟨w, hw, e1⟩ := List.exists_of_findSome?_eq_some e
    obtain ⟨y, hy, e2⟩ := List.exists_of_findSome?_eq_some e1
    split at e2
    · simp only [Option.ite_none_right_eq_some, Prod.mk.injEq, Option.some.injEq] at e2
      obtain ⟨⟨⟨rfl, rfl, rfl, rfl⟩, e3⟩, rfl⟩ := e2
      exact h _ ⟨w, hw, hy⟩ e3
    · cases e2
theorem had_proved {s st run j pf} (h : (O.state σ).Had (.proved s st run j pf)) : ∃ pf', σ.Had (.proved s st run j pf') ∧ pf = O.pf s st run j pf' := by
  obtain ⟨w, hw, hm⟩ := h
  obtain ⟨w, hw', rfl⟩ := proc_of hw
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
  cases y <;> simp only [Opn.fact, reduceCtorEq, Fact.proved.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  exact ⟨_, ⟨w, hw', hy⟩, rfl⟩
theorem echo_back (I : Inv S σ) (U : Pull S.c σ) (s st run j) (pf : Proof ℕ (V L))
    (h : S.p.pair s j j → σ.Had (.proved s st run j pf) ∨ pf = ⟨none, [], [], []⟩) :
    S.q.unveil (S.O.state σ) s st run j (S.q.veil s j (S.O.pf s st run j pf)) = S.O.pf s st run j pf := by
  by_cases hj : S.p.pair s j j
  swap
  · exact unveil_eq (fun pf' _ e => by rwa [veil_corrupt (p := S.q) hj, veil_corrupt (p := S.q) hj] at e) (.inr (veil_corrupt hj _))
  rcases h hj with ⟨w, hw, hm⟩ | rfl
  · refine unveil_eq (fun pf' k _ => ?_) (.inl ⟨_, List.mem_map_of_mem hw, List.mem_map_of_mem hm⟩)
    obtain ⟨pf', k', rfl⟩ := had_proved k
    rw [I.uniq _ _ _ _ _ _ k' ⟨w, hw, hm⟩]
  · have e : S.O.pf s st run j ⟨none, [], [], []⟩ = ⟨none, [], [], []⟩ := by simp [Opn.pf, Opn.hashes]
    rw [e]
    refine unveil_eq (fun pf' k e => ?_) (.inr rfl)
    obtain ⟨pf', ⟨w, hw, hm⟩, rfl⟩ := had_proved k
    obtain ⟨⟨sh, h1⟩, ⟨-, h2, -⟩ | ⟨rfl, v, hv⟩⟩ := I.facts w hw _ hm
    · have := congrArg (·.dg.isSome) e
      simp [Setup.veil, Opn.pf, h2] at this
    · have := congrArg (·.hashes.length) e
      have h3 := List.length_pos_of_mem (Dealing.members_positions (U.position w hw _ _ _ h1).2.1)
      simp only [Setup.veil, Setup.veiled, Opn.pf, Opn.hashes, hv, List.length_mapIdx, List.length_map,
        List.length_nil, OfNat.ofNat_ne_one, if_false] at this
      omega
variable (hS : S.Ok) (R : S.O.Rel S.mid S.c₁) (I : Inv S σ) (U : Pull S.c σ) (hr : S.c₁.Reachable .none (S.O.state σ)) {way : Way (V L)}
include hS R I U hr
theorem resolved (a) (hs : ∀ b, named S.p S.τ S.ς σ a = some b → S.c₁.step .none (S.O.act σ b) (S.O.state σ) =
      (step S.dig S.c way b σ).map S.O.state) :
    ((S.lift σ a).bind (S.q.resolve S.τN S.ς (S.N σ))).bind (S.cN.step .none · (S.N σ)) =
      ((named S.p S.τ S.ς σ a).bind (step S.dig S.c way · σ)).map S.N := by
  have := Keep.inj_of R
  let up (b : Act ℕ (V L)) := (mv S.q S.t).act (S.O.state σ) (S.O.act σ b)
  have key b (hb : named S.p S.τ S.ς σ a = some b) : S.cN.step .none (up b) (S.N σ) = (step S.dig S.c way b σ).map S.N := by
    refine (step_key (Digests.rel (blind S)) hr _).trans ?_
    rw [show (mv S.q S.t).c = S.c₁ from rfl, hs b hb, Option.map_map]
    rfl
  have via {o' : Option (Act ℕ (V L))} (e : o' = (named S.p S.τ S.ς σ a).map up) :
      o'.bind (S.cN.step .none · (S.N σ)) = ((named S.p S.τ S.ς σ a).bind (step S.dig S.c way · σ)).map S.N := by
    subst e
    cases e : named S.p S.τ S.ς σ a with
    | none => rfl
    | some b => exact key b e
  have idle {pid b} (h : σ.running pid = none) : step S.dig S.c way (.loc pid b) σ = none := by simp only [step, h, Option.bind_none]
  rcases a with _ | _ | ⟨pid, y⟩ | ⟨pid, b⟩ | _ | ⟨pid, q, y⟩ | ⟨pid, w, e⟩
  · exact via rfl
  · exact via rfl
  · refine via ?_
    cases y <;> try rfl
    simp only [Scene.lift, named, Option.bind_some, Setup.resolve]
    rw [apply_ite (Option.map up)]
    rfl
  · have run := running_N (S := S) (σ := σ) pid
    have at' {x b} (hx : σ.running pid = some x) : up (.loc pid b) = .loc pid ((mv S.q S.t).local x.party (S.O.local x.party b)) := by
      simp only [up, Mv.act, Opn.act, Keep.running_state, hx, Option.map_some, Option.elim_some]
      rfl
    have same {b : Async.Local ℕ (V L)} (hb : ∀ q, (mv S.q S.t).local q (S.O.local q b) = b) : up (.loc pid b) = .loc pid b := by
      cases hx : σ.running pid with
      | none => simp only [up, Mv.act, Opn.act, Keep.running_state, hx, Option.map_none, Option.elim_none]
      | some x => rw [at' hx, hb]
    have posn (x : Proc ℕ (V L)) (s) : positionOf ((mv S.q S.t).proc (S.O.proc x)) s = positionOf x s := by
      rw [Digests.positionOf_proc, positionOf, Keep.joinedAt_proc, positionOf]
    rcases b with b | b | b | b | _ | _ | _ | ⟨s, l, y⟩
    · rcases b with ⟨s, b, ks, N⟩ | ⟨s, i, H⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _
      · have e : named S.p S.τ S.ς σ (.loc pid (.deal (.deal s b ks N))) =
          (σ.running pid).map fun x => .loc pid (.deal (.deal s b (keys S.τ s b (positionOf x s)) N)) := rfl
        simp only [Scene.lift, Option.bind_some, Setup.resolve, Setup.resolve₂, run, e]
        cases hx : σ.running pid with
        | none => rfl
        | some x =>
          rw [hx] at run e
          simp only [Option.map_some, Option.bind_some, posn]
          cases hj : x.joinedAt s with
          | none =>
            rw [step_unjoined run ((joinedAt_proc _).trans ((Keep.joinedAt_proc _ _).trans hj))]
            have : S.c.live x s = none := by simp [Ctx.live, hj]
            simp only [step, hx, act, dealing, this, Option.bind_some, Option.bind_none, Option.map_none]
          | some y =>
            rw [← key _ e, at' hx, Scene.τN, keys_retable, keys_t S hS.lies]
            simp only [Mv.local, Opn.local, (U.position x (Dealing.running_mem hx) _ _ _ (joinedAt_some hj)).1, positionOf, hj,
              Option.map_some, Option.getD_some]
      · refine via ?_
        show (some (match up (.loc pid (.deal (.good s i H))) with
          | .inject pid q (.frame fr) => Act.inject pid q (.frame { fr with pay := S.p.veilPay fr.sid fr.src False fr.pay })
          | a => a)).bind _ = some (up _)
        cases hx : σ.running pid with
        | none => simp only [up, Mv.act, Opn.act, Keep.running_state, hx, Option.map_none, Option.elim_none]; rfl
        | some x => rw [at' hx]; rfl
      all_goals exact via (congrArg some (same fun _ => rfl).symm)
    · cases b
      case mulSend s st _ =>
        refine via ?_
        simp only [Scene.lift, named, Option.bind_some, Setup.resolve, Setup.resolve₂, run]
        cases σ.running pid with
        | none => rfl
        | some x => simp only [Option.map_some, posn]; exact congrArg some (same fun _ => rfl).symm
      all_goals exact via (congrArg some (same fun _ => rfl).symm)
    iterate 5 exact via (congrArg some (same fun _ => rfl).symm)
    · have e := send_resolve (p := S.q) S.τN S.ς (S.N σ) pid s l y
      have e' : named S.p S.τ S.ς σ (.loc pid (.send s l y)) = _ := named_send (p := S.p) σ.procs pid s l y
      cases hx : σ.running pid with
      | none =>
        rw [run, hx] at e
        refine (congrArg (Option.bind · _) e).trans ?_
        rw [e']
        cases σ.procs[pid]? with
        | none => rfl
        | some x => cases h : x.mem.findSome? (sel s l y.name) <;> simp only [Option.bind_some, h, Option.map_none, Option.map_some,
            Option.bind_none, idle hx]
      | some x =>
        refine via (e.trans ?_)
        rw [run, hx, e', (running_some.1 hx).1]
        simp only [Option.map_some, Option.bind_some, Digests.sel_proc, sel_proc, Option.map_map]
        congr 1
        funext z
        simp only [Function.comp, at' hx]
        rfl
  · exact via rfl
  · rcases y with ⟨s, j, a1, l, a2, y⟩ | _ | _
    rotate_left
    · exact via rfl
    · exact via rfl
    cases y
    case proofEcho st run i pf =>
      refine via (congrArg (fun pf => some (Act.inject pid q (.frame ⟨s, j, a1, l, a2, .proofEcho st run i pf⟩))) ?_)
      refine (unveil_mv (p := S.q) (mv S.q S.t) (S.O.state σ) s st run i (S.q.veil s i _)).trans (congrArg _ (echo_back I U _ _ _ _ _ fun hi => ?_))
      rw [if_pos hi]
      split
      exacts [.inl ‹_›, .inr rfl]
    case proof st pf =>
      by_cases hj : S.p.pair s j j
      swap
      · exact via (congrArg (fun pf => some (Act.inject pid q (.frame ⟨s, j, a1, l, a2, .proof st pf⟩))) (veil_corrupt hj _))
      refine Eq.trans ?_ (key _ rfl)
      have no (pf) : S.cN.step .none (.inject pid q (.frame ⟨s, j, a1, l, a2, .proof st pf⟩)) (S.N σ) = ((S.N σ).running pid).bind fun x =>
          if S.p.cor q then some ((S.N σ).add pid x { facts := [] }) else none := by
        simp only [Ctx.step, none_apply, Bool.false_or, show S.cN.cor = S.p.cor from rfl]
        refine congrArg _ (funext fun x => if_ctx_congr Iff.rfl (fun hq => ?_) fun _ => rfl)
        have : s.party j ≠ some q := fun e => by simpa [e, hq] using hj j (by simp)
        simp [Ctx.take, Ctx.takeFrame, this]
      exact (no _).trans (no _).symm
    case mulVec st xs n =>
      exact via (congrArg (fun y => S.q.resolve S.τN S.ς (S.N σ) (Act.inject pid q (.frame ⟨s, j, a1, l, a2, y⟩)))
        (if_neg id : S.p.veilPay s j False (.mulVec st xs n) = _))
    all_goals exact via rfl
  · exact via rfl
theorem moved (a) (hs : ∀ b, named S.p S.τ S.ς σ a = some b → S.c₁.step .none (S.O.act σ b) (S.O.state σ) =
      (step S.dig S.c way b σ).map S.O.state) :
    (S.lift σ a).bind (S.q.move S.τN S.ς (S.cN.step .none) · (S.N σ)) = (S.go σ (a, way)).map S.N := by
  have out (o : Option (Act ℕ (V L))) : o.bind (S.q.move S.τN S.ς (S.cN.step .none) · (S.N σ)) =
      ((o.bind (S.q.resolve S.τN S.ς (S.N σ))).bind (S.cN.step .none · (S.N σ))).filter fun σ' => S.q.Capped σ' := by
    cases o <;> rfl
  rw [out, resolved hS R I U hr a hs, Scene.go, move]
  generalize Option.bind _ (fun a => step S.dig S.c way a σ) = o
  cases o with
  | none => rfl
  | some σ' => by_cases h : S.p.Capped σ' <;> simp [Option.filter, capped_N, h]
end Gyre.Async.Hashed.Lifts
