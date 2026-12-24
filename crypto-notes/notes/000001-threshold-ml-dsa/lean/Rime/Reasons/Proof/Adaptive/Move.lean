import Rime.Proof.Adaptive.MoveFaces
import Rime.Reasons.Proof.Adaptive.Base
import Rime.Reasons.Statement.AdaptiveReductions
open Common.Hop Rime.Model Rime.Model.Adaptive Rime.Model.Adaptive.Moves
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Reasons.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model.Adaptive (Act)
open Rime.Model.Adaptive.Moves hiding move carry backCall carryBack
variable {ρ : Row} {W : World ρ.n} {α β : Type} (cs : Finset (Fin ρ.n) × Fin ρ.n)

theorem up_lift (p : X (signer ρ W) α) : up cs (OptionT.lift p) = OptionT.lift (p.via (ren cs)) := Hop.via_bind ..
theorem up_attempt (c : Y (signer ρ W) α) : up cs (attempt c) = attempt (up cs c) := up_lift ..
theorem up_failing (c : Party (setting ρ W) → Y (signer ρ W) Unit) (l) :
    up cs (failing c l) = failing (W := recast W cs) (fun j => up cs (c j)) l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [failing, up_bind, up_attempt, up_ite, up_pure, ih]
theorem up_orSay (w) (c : Y (signer ρ W) Unit) : up cs (orSay w c) = orSay w (up cs c) := by
  simp only [orSay, up_bind, up_attempt, up_pure]
theorem up_naming (l) (c : Party (setting ρ W) → Y (signer ρ W) Unit) :
    up cs (naming l c) = naming (W := recast W cs) l fun j => up cs (c j) := by
  simp only [naming, up_bind, up_failing, up_pure]; rfl
theorem up_unnamed (l) (c : Party (setting ρ W) → Y (signer ρ W) Unit) :
    up cs (unnamed l c) = unnamed (W := recast W cs) l fun j => up cs (c j) := by
  simp only [unnamed, up_bind, up_failing, up_pure]
theorem up_namingBelow (i) (c : Party (setting ρ W) → Y (signer ρ W) Unit) :
    up cs (namingBelow i c) = namingBelow (W := recast W cs) i fun j => up cs (c j) := by
  simp only [namingBelow, up_bind, up_failing, up_pure]; rfl
theorem up_cons (c : Y (signer ρ W) (Option Why)) (l d) : up cs (firstOf (c :: l) d) =
    up cs c >>= fun o => o.elim (up cs (firstOf l d)) pure := by
  simp only [firstOf, up_bind, up_elim, up_pure]
theorem up_nil (d : Y (signer ρ W) Why) : up cs (firstOf [] d) = up cs d := rfl
theorem loadWhy_up (i) (P : Public (setting ρ W)) (s : List Key) :
    up cs (loadWhy i P s) = loadWhy (W := recast W cs) i (mvPublic cs P) s := by
  simp only [loadWhy, up_bind, up_expand, up_test, up_ite, up_pure, up_mapM, keyId_up, piece_up, up_attempt, up_cons, up_nil,
    up_orSay, up_namingBelow]
  rfl
theorem roundKeys_up (i) (a : Run (setting ρ W)) (r : Reply (setting ρ W)) :
    up cs (roundKeys i a r) = roundKeys (W := recast W cs) i (mvInst cs a) (Moves.moveReply cs r) := by
  cases a <;> cases r <;> try rfl
  simp only [roundKeys, mvInst, Moves.moveReply, up_bind, up_pure, up_mapM, up_elim, up_ite]
  rfl
theorem roundWhy_up (p i s) (a : Run (setting ρ W)) (r : Reply (setting ρ W)) :
    up cs (roundWhy p i s a r) = roundWhy (W := recast W cs) (mvParams cs p) i s (mvInst cs a) (Moves.moveReply cs r) := by
  cases a <;> cases r <;> try rfl
  all_goals
    simp only [roundWhy, mvInst, Moves.moveReply, up_bind, up_pure, up_test, up_all, up_mapM, up_elim, up_cons, up_nil, up_orSay, up_naming,
      up_unnamed, loadWhy_up]
  · rfl
  · rename_i m e
    rw [← second_eq cs (a := e i) (b := m)]; rfl
  · rename_i m e l
    rw [← third_eq cs (a := e i) (b := m)]; rfl
  · rfl
theorem recoverWhy_up (i) (r : RecoveryData (setting ρ W)) (b) : up cs (recoverWhy i r b) = recoverWhy (W := recast W cs) i (Moves.moveRec cs r) b := by
  simp only [recoverWhy, up_cons, up_nil, up_orSay, up_test, up_elim, up_pure, loadWhy_up]
  rfl
theorem sessionWhy_up (i gid) (y : Masked.Req ρ W) (s) :
    up cs (sessionWhy i gid y s) = sessionWhy (W := recast W cs) i gid (Moves.moveReq cs y) (mvStore cs s) := by
  cases y with
  | offer => rfl
  | commit => simp only [sessionWhy, Moves.moveReq, up_bind, up_test, up_pure]; rfl
  | reveal => simp only [sessionWhy, Moves.moveReq, up_bind, up_test, up_pure]; rfl
  | sign u sd =>
    obtain ⟨o, c, r⟩ := s
    simp only [sessionWhy, Moves.moveReq, mvStore]
    cases r u with
    | none => rfl
    | some v =>
      simp only [up_bind, up_need, up_failing, up_test, up_pure]
      rfl
theorem unboxed_up (p : Description (setting ρ W)) (s : Key) (i : Party (setting ρ W)) (r : RecoveryData (setting ρ W)) :
    up cs (unboxed p s i r) = unboxed (T := signer ρ (recast W cs)) (mvParams cs p) s i (Moves.moveRec cs r) := by
  simp only [unboxed, up_bind, check_up, unbox_up, fm_left]
  rfl
theorem why_up (C) (y : Move ρ W) (s : Model.State ρ W) :
    up cs (why C y s) = why (W := recast W cs) C (Moves.moveMove cs y) (mvState cs s) := by
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  cases y with
  | name => rfl
  | start j => simp only [why, whyWith, Moves.moveMove, mvState, up_bind, up_test, up_pure, Option.isSome_map]
  | ack j => simp only [why, whyWith, Moves.moveMove, up_bind, up_test, up_pure]
  | deliver m r =>
    simp only [why, whyWith, Moves.moveMove, mvState, List.getElem?_map]
    cases params with
    | none => rfl
    | some p =>
      rcases runs[m]? with _ | ⟨j, _ | a⟩
      · rfl
      · rfl
      · show up cs (test _ >>= fun _ => roundKeys j a r >>= fun k => roundWhy p j k a r) = _
        simp only [up_bind, up_test, roundKeys_up, roundWhy_up]
        rfl
  | recover j r =>
    simp only [why, whyWith, Moves.moveMove, mvState]
    cases params with
    | none => rfl
    | some p =>
      show up cs (test _ >>= fun _ => attempt (unboxed p (seed j) j r) >>= fun b => recoverWhy j r b) = _
      simp only [up_bind, up_test, up_attempt, unboxed_up, recoverWhy_up]
      rfl
  | request m y =>
    simp only [why, whyWith, Moves.moveMove, mvState, List.getElem?_map]
    rcases procs[m]? with _ | ⟨g, a⟩
    · rfl
    · show up cs (test _ >>= fun _ => sessionWhy a.i g.gid y (kept m)) = _
      simp only [up_bind, up_test, sessionWhy_up]
      rfl
theorem reason_up (y : Act ρ W) (s : State ρ W) :
    (reason (mvAct cs y) (mvAState cs s)).run = (reason y s).run.via (ren cs) := by
  cases y with
  | move y => exact congrArg OptionT.run (why_up cs s.2.bad y s.1).symm
  | corrupt => rfl
theorem refused_back (y : Act ρ W) (r : (mvAct cs y).Reply) : refused (mvAct cs y) r = refused y (backAct cs y r) := by
  rcases y with (p | j | ⟨m, r'⟩ | ⟨j, r'⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _⟩) | i <;> first | rfl | (cases r <;> rfl)
theorem told_up (x : Tests) (y : Act ρ W) (s : State ρ W) :
    (fun r => ((backAct cs y r.1.1, r.1.2), r.2)) <$> answer x (mvAct cs y) (mvAState cs s) =
    (fun r => (r.1, mvAState cs r.2)) <$> (answer x y s).via (ren cs) := by
  let K (r : y.Reply × State ρ (recast W cs)) : X (signer ρ (recast W cs)) (Told y × State ρ (recast W cs)) :=
    (fun w => ((r.1, w), r.2)) <$> if refused y r.1 then (reason y s).run.via (ren cs) else pure none
  have e := congrArg (· >>= K) (answer_up cs x y s)
  simp only [bind_map_left] at e
  simp only [answer, pm_bind, Hop.via_bind, Functor.map_map, Hop.via_map, Adaptive.Moves.via_ite, Hop.via_pure, refused_back, reason_up]
  exact e

variable (x : Tests)
theorem host_up (y : (typed (signer ρ W)).O ⊕ Act ρ W) (s : State ρ W) :
    (fun r => (backCall cs y r.1, r.2)) <$> host (typed (signer ρ (recast W cs))) x (mvCall cs y) (mvAState cs s) =
    (fun r => (r.1, mvAState cs r.2)) <$> (host (typed (signer ρ W)) x y s).via (ren cs) := by
  rcases y with z | y
  · rfl
  · show _ <$> (answer x (mvAct cs y) (mvAState cs s)).via (fun z => call z) = _ <$> ((answer x y s).via (fun z => call z)).via (ren cs)
    rw [via_call_self, via_call_self]
    exact told_up cs x y s
theorem judged_move (E : State ρ (recast W cs) → Dig → Bytes → Bytes → Prop) (A : Player (typed (signer ρ W)) (Output ρ W)) :
    (judged (typed (signer ρ (recast W cs))) x E).chance (move cs A) =
      (judged (typed (signer ρ W)) x fun s => E (mvAState cs s)).chance A := by
  have e := play_named (ren cs) (mvCall cs) (backCall cs) (mvOut cs) (mvAState cs) _ _
    (fun f s => (Adaptive.judge (E (mvAState cs s)) f s.1).via (typed (signer ρ W)).text) _ _
    (fun f s => (Adaptive.judge (E s) f s.1).via (typed (signer ρ (recast W cs))).text) (opening_typed cs) (host_up cs x) (last_up cs E) A
  unfold judged
  rw [chance_on, chance_on]
  refine (congrArg (fun p => (lazy (typed (signer ρ (recast W cs))).ν p (fun _ => none) true).toReal) e).trans ?_
  exact congrArg ENNReal.toReal (congrArg (· true)
    (Moment.tables.1 _ _ _ _ _ _ _ (mvOra cs) (backOra cs) _ (mvOra_inj cs) (law_mv cs)))
theorem judged_twin (Φ : Face (signer ρ W)) (sh t) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren cs z).via t = Φ.text z)
    (E : State ρ (recast W cs) → Dig → Bytes → Bytes → Prop) (A : Player Φ (Output ρ W)) :
    (judged (twin cs Φ sh t) x E).chance (carry cs A) = (judged Φ x fun s => E (mvAState cs s)).chance A := by
  have face {β : Type} (p : X (signer ρ W) β) : (p.via (ren cs)).via t = p.via Φ.text :=
    (Adaptive.Moves.via_via ..).trans (congrArg (p.via ·) (funext ht))
  have one : (opening (W := recast W cs)).via t =
      (fun r => (r.1, mvAState cs r.2)) <$> ((opening (W := W)).via Φ.text).via fun z => call z := by
    rw [opening_up, Hop.via_map, face, via_call_self]
  have two (y s) : (fun r => (carryBack cs y r.1, r.2)) <$> host (twin cs Φ sh t) x (carryCall cs y) (mvAState cs s) =
      (fun r => (r.1, mvAState cs r.2)) <$> (host Φ x y s).via fun z => call z := by
    rw [via_call_self]
    rcases y with o | y
    · show (fun r : Φ.Rep o × _ => (r.1, r.2)) <$> (·, _) <$> sh o = _ <$> (·, _) <$> Φ.shown o
      rw [hs, Functor.map_map, Functor.map_map]
    · refine (Hop.via_map _ _ _).symm.trans ((congrArg (Prog.via _) (told_up cs x y s)).trans ((Hop.via_map ..).trans ?_))
      exact congrArg _ (face _)
  have three (f : Output ρ W) (s : State ρ W) : (Adaptive.judge (E (mvAState cs s)) (mvOut cs f) (mvAState cs s).1).via t =
      ((Adaptive.judge (E (mvAState cs s)) f s.1).via Φ.text).via fun z => call z := by
    rw [via_call_self, ← face, ← judge_up]; rfl
  have e := play_named (fun z => call z) (carryCall cs) (carryBack cs) (mvOut cs) (mvAState cs) _ _
    (fun f s => (Adaptive.judge (E (mvAState cs s)) f s.1).via Φ.text) _ _ (fun f s => (Adaptive.judge (E s) f s.1).via t) one two three A
  rw [via_call_self] at e
  unfold judged
  rw [chance_on, chance_on]
  exact congrArg (fun p => (lazy Φ.ν p (fun _ => none) true).toReal) e
section
variable (w : Encoding.Wire (setting ρ W)) (E : State ρ (recast W cs) → Dig → Bytes → Bytes → Prop)
theorem judged_bytes (A : Player (bytes (code w) true) (Output ρ W)) :
    (judged (bytes (code (Moves.wire cs w)) true) x E).chance (carry cs A) =
      (judged (bytes (code w) true) x fun s => E (mvAState cs s)).chance A :=
  judged_twin cs x (bytes (code w) true) (bytes (code (Moves.wire cs w)) true).shown (Moves.reads cs w)
    (fun | .o y => congrArg (· <$> call (Whole.Hash.o y)) (funext (shown_any cs true (.inl rfl) y)) | .a _ => rfl) (text_mv cs w) E A
theorem judged_full (A : Player (Shake.full (code w)) (Output ρ W)) :
    (judged (Shake.full (code (Moves.wire cs w))) x E).chance (carry cs A) =
      (judged (Shake.full (code w)) x fun s => E (mvAState cs s)).chance A :=
  judged_twin cs x (Shake.full (code w)) (fun z => call z) (fun z => (Moves.reads cs w z).via (Shake.reads (code w).L)) (fun _ => rfl)
    (fun z => (Adaptive.Moves.via_via ..).symm.trans (congrArg (Prog.via (Shake.reads (code w).L)) (text_mv cs w z))) E A
end

theorem keeps_move (A : Player (typed (signer ρ W)) (Output ρ W)) : (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (move cs A)) ∧
    (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (move cs A) N) ∧
    ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (move cs A i) q :=
  ⟨Moves.named_bounds (mvCall cs) (backCall cs) (mvOut cs) (left_mv cs) A,
    Moves.named_sends (mvCall cs) (backCall cs) (mvOut cs) (left_mv cs) A,
    named_calls (mvCall cs) (backCall cs) (mvOut cs) (left_mv cs) A⟩
theorem keeps_carry {O : Type} {Rep : O → Type} (A : Model.Keys ρ W → Prog (O ⊕ Act ρ W) (Upper ρ W Rep) (Output ρ W)) :
    (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (carry cs A)) ∧
    (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (carry cs A) N) ∧
    ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (carry cs A i) q :=
  ⟨Moves.named_bounds (carryCall cs) (carryBack cs) (mvOut cs) (left_carry cs) A,
    Moves.named_sends (carryCall cs) (carryBack cs) (mvOut cs) (left_carry cs) A,
    named_calls (carryCall cs) (carryBack cs) (mvOut cs) (left_carry cs) A⟩
end Rime.Reasons.Adaptive
