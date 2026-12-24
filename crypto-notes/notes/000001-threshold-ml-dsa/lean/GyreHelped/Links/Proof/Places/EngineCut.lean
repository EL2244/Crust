import GyreHelped.Links.Proof.Places.EngineStep
import GyreHelped.Engine.Proof.Lazy.Tools
/-! # The ideal game reads named streams at near places alone -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common GyreHelped.Engine GyreHelped.Engine.Lazy
variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type}

/-- A host may be read through a map of states that commutes with its answers, along states that keep `I`. -/
theorem serve_abs_inv {X α σ τ : Type} {Y : X → Type} (abs : σ → τ) {h : (x : X) → σ → Prog Q R (Y x × σ)}
    {h' : (x : X) → τ → Prog Q R (Y x × τ)} {I : σ → Prop} (e : ∀ x s, I s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    (k : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (c : Prog X Y α) {s : σ} (hs : I s) :
    (fun r => (r.1, abs r.2)) <$> c.serve h s = c.serve h' (abs s) := by
  induction c using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih _ hs]
  | hc x f ih =>
    simp only [serve_seq, serve_call, ← e x s hs, bind_map_left, _root_.map_bind]
    exact bind_congr_leaves (k x s hs) fun r hr => ih r.1 hr

theorem keyProc_ideal (s : Engine.State p L) (x : Role p) (r : Run p) : (cutState s).keyProc x r = (s.keyProc x r).map cutProc := by
  unfold Engine.State.keyProc
  exact List.find?_map
variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)
theorem batch1Out_cut (s : Engine.State p L) (j : Fin p.M) (r : Run p) : batch1Out ω (cutState s) j r = batch1Out ω s j r := by
  unfold batch1Out
  rw [keyProc_ideal, Option.bind_map]
  exact Option.bind_congr fun x _ => by simp only [Function.comp, ← (twin_cut _ ω x).keyBatch1]; rfl
theorem keyOf_ideal (s : Engine.State p L) (r : Run p) : keyOf E ω (cutState s) r = keyOf E ω s r := by
  unfold keyOf
  simp only [batch1Out_cut]
variable (hp : p.Ok) (hs : L.ℓ * sl.d ≤ 3124)
include hp hs
theorem helperKey_ideal (s : Engine.State p L) (j : Fin p.M) (r : Run p) :
    (helperKey E sl ω s j r).map trim = (helperKey E sl ω (cutState s) j r).map trim := by
  unfold helperKey
  rw [keyProc_ideal, Option.bind_map]
  refine bind_map_congr fun x _ => ?_
  simp only [firstPass_map, keyAt_ideal E sl ω hp hs x, Function.comp]
  rfl
theorem holderKey_ideal (s : Engine.State p L) (i : Fin p.N) (r : Run p) : holderKey E sl ω s i r = holderKey E sl ω (cutState s) i r := by
  have hc := heldCount_lt hp sl hs
  unfold holderKey
  dsimp only
  split_ifs
  · exact NearKey.map_of_trim sl (helperKey_ideal E sl ω hp hs s _ r) _ fun y => rfl
  · rfl
  rw [show (cutState s).accepted = s.accepted.map fun y => (y.1, y.2.1, { y.2.2 with named := cutNamed p y.2.2.named }) from rfl,
    List.find?_map, Option.bind_map]
  refine Option.bind_congr fun y _ => ?_
  simp only [Function.comp]
  have kept (a : Fin p.M) {β : Type} (f f' : Engine.Proc p 1 × KeyOut p L sl → β)
      (hf : ∀ x o o', trim o = trim o' → f (x, o) = f' (cutProc x, o')) :
      ((s.keyProc (.inl a) r).bind fun x => match x.keyAt E sl ω y.2.2.view with
        | .echo (.pass o) => some (x, o) | _ => none).map f =
      (((cutState s).keyProc (.inl a) r).bind fun x => match x.keyAt E sl ω y.2.2.view with
        | .echo (.pass o) => some (x, o) | _ => none).map f' := by
    rw [keyProc_ideal, Option.bind_map]
    refine bind_map_congr fun x _ => ?_
    have e := keyAt_ideal E sl ω hp hs x y.2.2.view
    simp only [Function.comp]
    generalize x.keyAt E sl ω y.2.2.view = c at e
    generalize (cutProc x).keyAt E sl ω y.2.2.view = c' at e
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at e <;> try rfl
    rename_i k k'
    cases k <;> cases k' <;> simp only [Plan.map, Plan.echo.injEq, reduceCtorEq, Plan.pass.injEq] at e <;> try rfl
    exact congrArg some (hf _ _ _ e)
  have e : ∀ (yv yv' mv mv' : Fin p.M → ℕ → Fq) (k k' : Option (Engine.Proc p 1 × KeyOut p L sl)),
      (∀ v < heldCount p.N sl.d, ∀ a, yv a v = yv' a v ∧ mv a v = mv' a v) →
      (k.map fun z => (z.2.rho, z.2.t)) = (k'.map fun z => (z.2.rho, z.2.t)) →
      (k.map fun z => (((fun v => Deal.holderShare yv mv v.val, fun i' c => sl.elt fun d =>
        Deal.holderShare yv mv (5 * 256 + (i'.val * 256 + c.val) * sl.d + d.val)) : Layer.KeyShare L p.N), z.2.rho, z.2.t)) =
      k'.map fun z => (((fun v => Deal.holderShare yv' mv' v.val, fun i' c => sl.elt fun d =>
        Deal.holderShare yv' mv' (5 * 256 + (i'.val * 256 + c.val) * sl.d + d.val)) : Layer.KeyShare L p.N), z.2.rho, z.2.t) := by
    intro yv yv' mv mv' k k' hv hk
    have hw : ∀ v < heldCount p.N sl.d, Deal.holderShare yv mv v = Deal.holderShare yv' mv' v := fun v h => by
      unfold Deal.holderShare
      exact sum_congr rfl fun a _ => by rw [(hv v h a).1, (hv v h a).2]
    have e1 : (fun v : Fin (5 * 256) => Deal.holderShare yv mv v.val) = fun v => Deal.holderShare yv' mv' v.val :=
      funext fun v => hw _ (by have := v.2; unfold heldCount; omega)
    have e2 : (fun (i' : Fin p.N) (c : Fin 256) => sl.elt fun d =>
        Deal.holderShare yv mv (5 * 256 + (i'.val * 256 + c.val) * sl.d + d.val)) = fun i' c => sl.elt fun d =>
          Deal.holderShare yv' mv' (5 * 256 + (i'.val * 256 + c.val) * sl.d + d.val) := by
      funext i' c
      congr 1
      funext d
      refine hw _ ?_
      have : (i'.val * 256 + c.val) * sl.d + d.val < p.N * 256 * sl.d := by nlinarith [i'.2, c.2, d.2]
      unfold heldCount
      omega
    rw [e1, e2]
    cases k <;> cases k' <;> simp_all
  refine e _ _ _ _ _ _ (fun v hv a => ⟨?_, ?_⟩) ?_
  · split_ifs
    · rfl
    · have := kept a (fun z => Deal.masked (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω) (heldValues z.2) v)
        (fun z => Deal.masked (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω) (heldValues z.2) v) fun x o o' ho => by
          rw [← heldValues_trim (m := p.M) o, ← heldValues_trim (m := p.M) o', show o.trim p.M = o'.trim p.M from ho]
          exact Deal.masked_congr fun j => ((twin_cut _ ω x).mask j (by omega)).1
      revert this
      generalize (s.keyProc (.inl a) r).bind _ = k
      generalize ((cutState s).keyProc (.inl a) r).bind _ = k'
      cases k <;> cases k' <;> simp
  · split_ifs
    · exact Deal.maskTaken_congr (if_pos (near_use .mask (by simp [Deal.Use.tag]) (by omega))).symm
        (if_pos (near_use .maskPad (by simp [Deal.Use.tag]) (by omega))).symm
    · have := kept a (fun z => Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω) i
          (Deal.maskSent (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω) (heldCount p.N sl.d) i) v)
        (fun z => Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω) i
          (Deal.maskSent (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω) (heldCount p.N sl.d) i) v) fun x o o' _ => by
          dsimp only
          rw [(twin_cut _ ω x).maskSent sl hp hs]
          exact Deal.maskTaken_congr ((twin_cut _ ω x).mask i (by omega)).1 ((twin_cut _ ω x).mask i (by omega)).2
      revert this
      generalize (s.keyProc (.inl a) r).bind _ = k
      generalize ((cutState s).keyProc (.inl a) r).bind _ = k'
      cases k <;> cases k' <;> simp
  · exact bind_map_congr fun a _ => kept a _ _ fun x o o' ho =>
      Prod.ext (congrArg Key.Held.rho ho :) (congrArg Key.Held.t ho :)

theorem answer_cut (mv : Engine.Move p L) {s : Engine.State p L} (ht : Tidy s) :
    (fun r => (r.1, cutState r.2)) <$> Engine.answer (Q := Q) (R := R) H E sl ω mv s =
      (cutMove mv).serve (Engine.answer H E sl ω) (cutState s) := by
  have hb : (cutState s).batches = s.batches.map cutProc := rfl
  have hk : (cutState s).keys = s.keys.map cutProc := rfl
  have took (a j) : (cutState s).took a j = s.took a j := rfl
  cases mv with
  | deal n | take n | send n | shown n | echo n | pass n | lists n | sealed n | toss n =>
    exact (procStep_cut E sl ω hp hs _ n ht).trans (serve_call ..).symm
  | coin | oracle => simp only [cutMove, serve_call, Engine.answerWith, Functor.map_map]
  | start j r t =>
    have e := helperKey_ideal E sl ω hp hs s j r
    simp only [cutMove, serve_call, Engine.answerWith, map_pure, hb, List.length_map]
    cases h1 : helperKey E sl ω s j r <;> cases h2 : helperKey E sl ω (cutState s) j r <;> rw [h1, h2] at e
    · cases e
    · cases e
    · have e1 := congrArg Key.Held.rho (Option.some.inj e)
      have e2 := congrArg Key.Held.t (Option.some.inj e)
      simp only [Key.Held.trim] at e1 e2
      dsimp only
      split_ifs
      · simp only [cutState, List.map_append, List.map_cons, List.map_nil, e1, e2]; rfl
      · rfl
  | keygen x r =>
    simp only [cutMove, serve_call, Engine.answerWith, map_pure, keyProc_ideal, Option.isNone_map, hk, List.length_map]
    split_ifs
    · simp only [cutState, List.map_append, List.map_cons, List.map_nil]; rfl
    · rfl
  | join n ns =>
    simp only [cutMove, serve_call, Engine.answerWith, map_pure, hb, List.getElem?_map]
    cases s.batches[n]? with
    | none => rfl
    | some x =>
      simp only [Option.map_some, show (cutProc x).party = x.party from rfl, show (cutProc x).nonces = x.nonces from rfl]
      split_ifs
      · simp only [cutState, List.map_set]; rfl
      · rfl
  | nonce i =>
    simp only [cutMove, serve_call, Engine.answerWith, map_pure, show (cutState s).nonces = s.nonces from rfl]
    split_ifs <;> rfl
  | accept i lab named =>
    have e := fun m : List (Fin p.N × Bool) => holderKey_ideal E sl ω hp hs { s with nonces := m } i lab.rid.run
    simp only [cutMove, serve_call, Engine.answerWith, show (cutState s).nonces = s.nonces from rfl, e]
    split
    · simp only [map_pure]
      rw [apply_ite (fun r : Bool × Engine.State p L => (r.1, cutState r.2)), apply_ite (fun r : Bool × Engine.State p L => (r.1, cutState r.2))]
      rfl
    · rfl
  | receive i r rc =>
    have e1 : (((cutState s).keyProc (.inr i) r).map fun x => x.dealNamed ≠ []) = (s.keyProc (.inr i) r).map fun x => x.dealNamed ≠ [] := by
      rw [keyProc_ideal, Option.map_map]
      exact congrArg (Option.map · _) (funext fun x => by simp [cutProc])
    have e2 : ((cutState s).accepted.find? fun y => y.1 = i ∧ y.2.1 = r).isNone = (s.accepted.find? fun y => y.1 = i ∧ y.2.1 = r).isNone := by
      rw [show (cutState s).accepted = s.accepted.map fun y => (y.1, y.2.1, { y.2.2 with named := cutNamed p y.2.2.named }) from rfl,
        List.find?_map, Option.isNone_map]
      rfl
    simp only [cutMove, serve_call, Engine.answerWith, map_pure, e1, e2, show (cutState s).said = s.said from rfl]
    split_ifs
    · simp only [cutState, List.map_append, List.map_cons, List.map_nil]
    · rfl
  | round1 a j msg =>
    simp only [cutMove, serve_call, Engine.answerWith, took, show (cutState s).msg1 = s.msg1 from rfl]
    split
    · split_ifs
      · simp only [_root_.map_bind, map_pure]; rfl
      · rfl
    · rfl
  | round2 a j e =>
    simp only [cutMove, serve_call, Engine.answerWith, took, show (cutState s).msg1 = s.msg1 from rfl,
      show (cutState s).e2 = s.e2 from rfl, ← holderKey_ideal E sl ω hp hs s]
    split
    · split_ifs
      · simp only [_root_.map_bind, map_pure]; rfl
      · rfl
    · rfl
  | round3 a j psi psi' =>
    simp only [cutMove, serve_call, Engine.answerWith, took, show (cutState s).msg1 = s.msg1 from rfl,
      show (cutState s).e2 = s.e2 from rfl, show (cutState s).v3 = s.v3 from rfl, ← holderKey_ideal E sl ω hp hs s]
    split
    · split_ifs
      · rw [_root_.map_bind]
        refine bind_congr fun mu => ?_
        split_ifs
        · simp only [_root_.map_bind, map_pure]; rfl
        · rfl
      · rfl
    · rfl
  | handoff n rq named =>
    simp only [cutMove, serve_call, Engine.answerWith, hb, List.getElem?_map]
    cases s.batches[n]? with
    | none => rfl
    | some x =>
      simp only [Option.map_some, show (cutProc x).party = x.party from rfl, show (cutProc x).nonces = x.nonces from rfl]
      cases x.party with
      | inr => rfl
      | inl a =>
        cases x.nonces with
        | none => rfl
        | some ns =>
          have e := helperKey_ideal E sl ω hp hs s a x.run
          dsimp only
          rw [signAt_ideal]
          simp only [show (cutProc x).run = x.run from rfl, show (cutProc x).view = x.view from rfl,
            show (cutState s).spent = s.spent from rfl]
          cases h1 : helperKey E sl ω s a x.run <;> cases h2 : helperKey E sl ω (cutState s) a x.run <;> rw [h1, h2] at e
          · cases x.signAt E ω x.view <;> rfl
          · cases e
          · cases e
          · rename_i k k'
            cases x.signAt E ω x.view <;> try rfl
            dsimp only
            split_ifs with hr hr' hr'
            rotate_left
            · exact absurd hr hr'
            · exact absurd hr' hr
            · rfl
            · have hl := levels_le hp _ hr.1.2.2.2.1
              have := congrFun (congrArg Key.Held.levels (Option.some.inj e)) rq.level
              simp only [Key.Held.trim, if_pos hl] at this
              simp only [this, _root_.map_bind, map_pure]
              rfl
omit hp hs

theorem engineCut : EngineCut := by
  intro p L sl H E A count n hp hs
  refine congrArg (Layer.W H E).Pr ?_
  unfold Engine.game Engine.play
  refine congrArg (Prog.draw (unif (Table p L))) (funext fun ω => ?_)
  have e := serve_abs_inv (Q := (Layer.W H E).Q ⊕ Oracle p L) (R := Two (Layer.W H E).R Oracle.Reply) cutState
    (h := Engine.answer H E sl ω) (h' := fun mv s => (cutMove mv).serve (Engine.answer H E sl ω) s) (I := Tidy)
    (fun mv s ht => answer_cut H E sl ω hp hs mv ht)
    (fun mv s ht => answerWith_tidy H E sl hp _ ω mv ht) A (s := Engine.State.empty) ⟨nofun, nofun, nofun⟩
  rw [← serve_via, show cutState (Engine.State.empty : Engine.State p L) = Engine.State.empty from rfl] at e
  show (aside Oracle.law _ >>= _) >>= _ = (aside Oracle.law _ >>= _) >>= _
  rw [← e]
  simp only [aside, serve_map, Functor.map_map, bind_map_left, LawfulMonad.bind_assoc, pure_bind, keyOf_ideal]
  rfl
end GyreHelped.Links.Places
