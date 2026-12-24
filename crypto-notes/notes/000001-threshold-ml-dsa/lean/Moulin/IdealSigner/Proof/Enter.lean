import Moulin.IdealSigner.Proof.Masks
import Moulin.Proof.Gauss.Core.Sis
/-! # From the ideal signer to the first game of the chain -/
noncomputable section
namespace Moulin.IdealSigner
open Common Classical Function
open Moulin.Proof.Box (Ora)
open Common.Hop (under fixed_map fixed_bind fixed_pure avg_le_avg eval fixed_eval noDraw_call noDraw_bind chance_on val_ask val_le_rel)
open scoped ENNReal
set_option linter.unusedSimpArgs false

def oldOra : Oracle → Ora | .hash x => .h x | .expandA r => .a r | .weights s d => .tie s d
def back : (z : Oracle) → (oldOra z).Ans → z.Answer | .hash _, o => o | .expandA _, o => o | .weights .., o => o
theorem oldOra_inj : Injective oldOra := by
  rintro (_ | _ | _) (_ | _ | _) h <;> cases h <;> rfl
/-- Each call as one call of the box with a list of keys, under its key 0. -/
def relay : (x : Call) → Prog Proof.Box.Call Proof.Box.Call.Reply x.Reply
  | .oracle z => back z <$> call (Proof.Box.Call.ora (oldOra z))
  | .mask n sid => call (Proof.Box.Call.under 0 (.mask n sid))
  | .seed n => call (Proof.Box.Call.under 0 (.seed n))
  | .sums n => call (Proof.Box.Call.under 0 (.sums n))
  | .publish => call (Proof.Box.Call.under 0 .publish)
  | .block no a => call (Proof.Box.Call.under 0 (.use (.block (enc no) a)))
  | .commit no j m r p => call (Proof.Box.Call.under 0 (.use (.commit (enc no) j m r p)))
  | .test no j c => call (Proof.Box.Call.under 0 (.use (.test (enc no) j c)))
  | .release no j => call (Proof.Box.Call.under 0 (.use (.release (enc no) j)))
/-- A signature with more than 55 hints is dropped. -/
def oldOutput (o : Output) : Proof.Box.Output :=
  ⟨(o.forgery.filter fun f => weight f.2.h ≤ 55).map (0, ·), o.guesses.map (0, ·)⟩
def caller (A : Adversary) : Proof.Box.Caller := fun _ => .ask (.key .c32) fun _ => oldOutput <$> (A ()).via relay

variable (C : Caps) (g : (z : Ora) → z.Ans)
def pull (z : Oracle) : z.Answer := back z (g (oldOra z))
abbrev oldHost := fun x l => fixed g (Proof.Box.answer (Proof.Chain.one (caps C)) (Proof.Rows.step (caps C)) x l)
def Shows (σ : Pair × State) (l : List Proof.Box.KeyState) : Prop := ∃ runs shown live t log,
  l = [⟨.c32, σ.1, runs, shown, live, t⟩] ∧ σ.2 = view runs shown.isSome live t log ∧ log.map Prod.snd = t.mus ∧ (live = none → t = ⟨[], []⟩) ∧ (shown = none → live = none)
theorem under_law (y : Proof.Box.Step) (k : Proof.Box.KeyState) (F) : avg (lawWith (oldHost C g) (call (Proof.Box.Call.under 0 y)) [k]) F =
    avg (fixed g (Proof.Rows.step (caps C) y k)) fun | some r => F (some r.1, [r.2]) | none => F (none, [k]) := by
  refine (avg_bind ..).trans ?_
  simp only [oldHost, Proof.Box.answer, List.getElem?_cons_zero, fixed_map, lawWith, avg_pure]
  refine (Shared.Gauss.Core.avg_map _ _ fun b : _ × _ => F (b.1, b.2)).trans (congrArg _ (funext fun r => ?_))
  cases r <;> rfl
theorem hash_new (x) : fixed (pull g) (call (Oracle.hash x) : Prog Oracle Oracle.Answer Out) = .pure (g (.h x)) := rfl
theorem hash_old (x) : fixed g (call (Proof.Box.Ora.h x) : Proof.Box.X Out) = .pure (g (.h x)) := rfl

theorem modq_shift (y : Vec 5 ℤ) (c : Poly) (s : Vec 5 ℤ) : modq (y + scale c s) = modq y + scale c (modq s) := by
  funext i; simp only [modq, scale, ringMul, Pi.add_apply]; push_cast
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_); split_ifs <;> rfl
theorem enter_step (x : Call) (σ l) (F F' : _ → ℝ≥0∞) (rel : Shows σ l) (H : ∀ r σ' l', Shows σ' l' → F (r, σ') ≤ F' (r, l')) :
    avg (fixed (pull g) ((fun y => (y.1, σ.1, y.2)) <$> answer C σ.1 x σ.2)) F ≤ avg (lawWith (oldHost C g) (relay x) l) F' := by
  obtain ⟨s, σ⟩ := σ
  obtain ⟨runs, shown, live, t, log, rfl, rfl, hl, dead, unshown⟩ := rel
  have same (r) : F (r, s, view runs shown.isSome live t log) ≤ F' (r, [⟨.c32, s, runs, shown, live, t⟩]) :=
    H _ _ _ ⟨_, _, _, _, _, rfl, rfl, hl, dead, unshown⟩
  have len : log.length = t.mus.length := by rw [← hl, List.length_map]
  dsimp only
  rw [fixed_map, Shared.Gauss.Core.avg_map]
  cases x with
  | oracle z => cases z <;> exact (avg_pure ..).trans_le ((same _).trans_eq ((avg_bind ..).trans ((avg_pure ..).trans (avg_pure ..))).symm)
  | mask n sid =>
    refine le_of_le_of_eq ?_ (under_law C g (.mask n sid) _ F').symm
    simp only [answer, Proof.Rows.step, view_starts, caps]
    by_cases h : runs.lookup n = none ∧ runs.length ≤ C.resharings ∧ (n = 0 ∨ live.isSome) <;> simp only [h, if_true, if_false, and_self, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, wide, wideWidth_eq]
    · refine avg_le_avg fun m _ => H _ _ _ ⟨runs ++ [(n, ⟨sid, _, none, none⟩)], shown, live, t, log, rfl, ?_, hl, dead, unshown⟩
      simp only [view, List.map_append]; rfl
    · exact same _
  | seed n =>
    refine le_of_le_of_eq ?_ (under_law C g (.seed n) _ F').symm
    simp only [answer, Proof.Rows.step, view_run]
    rcases runs.lookup n with _ | ⟨rid, D, _ | ω, Xi⟩ <;> simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newRun] <;> try exact same _
    exact avg_le_avg fun ω _ => H _ _ _ ⟨_, shown, live, t, log, rfl, view_setRun n ⟨rid, D, some ω, Xi⟩, hl, dead, unshown⟩
  | sums n =>
    refine le_of_le_of_eq ?_ (under_law C g (.sums n) _ F').symm
    simp only [answer, Proof.Rows.step, view_run]
    rcases runs.lookup n with _ | ⟨rid, D, _ | ω, _ | Xi⟩ <;>
      simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newRun, Option.isSome_some, Option.isSome_none, wide, wideWidth_eq] <;> try exact same _
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    exact avg_le_avg fun m _ => H _ _ _ ⟨_, shown, live, t, log, rfl, view_setRun n ⟨rid, D, some ω, some _⟩, hl, dead, unshown⟩
  | publish =>
    refine le_of_le_of_eq ?_ (under_law C g (.publish) _ F').symm
    have pub : (view runs shown.isSome live t log).published = shown.isSome := rfl
    simp only [answer, Proof.Rows.step, view_run, pub]
    rcases runs.lookup 0 with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rcases shown with _ | sh <;>
      simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newRun, Option.isSome_some, Option.isSome_none, bits_eq] <;> try exact same _
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    exact avg_le_avg fun m _ => H _ _ _ ⟨runs, some _, _, t, log, rfl, rfl, hl, fun _ => dead (unshown rfl), nofun⟩
  | block no a =>
    refine le_of_le_of_eq ?_ (under_law C g (.use (.block (enc no) a)) _ F').symm
    simp only [answer, Proof.Rows.step, view_makes, Proof.Rows.number, kind_enc]
    rcases live with _ | ⟨pk, T⟩
    · rw [if_neg (by simp)]; simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]; exact same _
    simp only [Proof.Box.use, caps, Option.isSome_some, true_and]
    by_cases h : t.blocks.lookup (enc no) = none ∧ t.blocks.length < C.blocks <;> simp only [h, if_true, if_false, and_self, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, dither_eq, Attempt.make, residue_eq, lift_eq, nonce_eq]
    · exact avg_le_avg fun b _ => avg_le_avg fun d _ => H _ _ _ ⟨runs, shown, some (pk, T), _, log, rfl, by rw [view_append]; rfl, hl, nofun, unshown⟩
    · exact same _
  | commit no j m rest pub =>
    refine le_of_le_of_eq ?_ (under_law C g (.use (.commit (enc no) j m rest pub)) _ F').symm
    have k : (view runs shown.isSome live t log).key = live := rfl
    have lg : (view runs shown.isSome live t log).log.length = t.mus.length := len
    simp only [answer, Proof.Rows.step, view_attempt, Proof.Rows.number, kind_enc, k, lg]
    rcases live with _ | ⟨pk, T⟩
    · simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]; exact same _
    simp only [Proof.Box.use, caps]
    rcases t.get (enc no) j with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newAttempt, newStage] <;>
      try exact same _
    by_cases h : t.mus.length < C.attempts <;> simp only [h, if_true, if_false, fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, pick_eq _ (cls no.2), fixed_digest (hash_new g), fixed_digest (hash_old g),
      fixed_steer (hash_new g), fixed_steer (hash_old g)]
    · refine avg_le_avg fun mu _ => avg_le_avg fun p _ => H _ _ _ ⟨runs, shown, some (pk, T), _, (m, mu) :: log, rfl, ?_, congrArg _ hl, nofun, unshown⟩
      exact congrArg (fun b => State.mk _ _ _ b _) (congrArg State.blocks
        (view_setAttempt (runs := runs) (shown := false) (key := none) (log := log) no j ⟨x, gn, gr, a, e, y, .opened mu _ p⟩))
    · exact same _
  | test no j c =>
    refine le_of_le_of_eq ?_ (under_law C g (.use (.test (enc no) j c)) _ F').symm
    simp only [answer, Proof.Rows.step, view_attempt, Proof.Rows.number, kind_enc]
    rcases live with _ | ⟨pk, T⟩
    · obtain rfl := dead rfl; simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]; exact same _
    simp only [Proof.Box.use]
    rcases t.get (enc no) j with _ | ⟨x, gn, gr, a, e, y, _ | ⟨mu, w, p⟩ | _ | _⟩ <;> simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newAttempt, newStage, tilt_eq] <;>
      try exact same _
    exact H _ _ _ ⟨runs, shown, some (pk, T), _, log, rfl, view_setAttempt no j ⟨x, gn, gr, a, e, y, .gated mu w p c _⟩, hl, nofun, unshown⟩
  | release no j =>
    refine le_of_le_of_eq ?_ (under_law C g (.use (.release (enc no) j)) _ F').symm
    simp only [answer, Proof.Rows.step, view_attempt, Proof.Rows.number, kind_enc]
    rcases live with _ | ⟨pk, T⟩
    · obtain rfl := dead rfl; simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none]; exact same _
    simp only [Proof.Box.use]
    rcases t.get (enc no) j with _ | ⟨x, gn, gr, a, e, y, _ | _ | ⟨mu, w, _ | p, c, v⟩ | _⟩ <;>
      simp only [fixed_bind, fixed_map, Shared.Games.Lifted.fixed_sample', fixed_pure, Shared.Gauss.Core.avg_bind', avg_pure, Shared.Gauss.Core.avg_map, Option.map_some, Option.map_none, newAttempt, newStage, accepts_eq, newPick] <;> try exact same _
    by_cases hc : p.c = c
    · simp only [if_pos hc, Option.map_some, show modq (y.1 + scale c s.1) = modq y.1 + scale c (modq s.1) from modq_shift ..]
      exact H _ _ _ ⟨runs, shown, some (pk, T), _, log, rfl, view_setAttempt no j ⟨x, gn, gr, a, e, y, .done⟩, hl, nofun, unshown⟩
    · simp only [if_neg hc, Option.map_none]; exact same _
/-- The values that Verify and the digest give at a fixed hash. -/
def okAt (H : Bytes → Out) (k : PK) (m : Bytes) (σ : Sig) : Prop := eval H (verify (call : Bytes → Common.P Out) k m σ)
def muAt (H : Bytes → Out) (k : PK) (m : Bytes) : Bytes := eval H (digest (call : Bytes → Common.P Out) k m)
theorem fixed_ok (H k m σ) : fixed H (verify call k m σ) = .pure (okAt H k m σ) :=
  fixed_eval H (Shared.Gauss.Core.noDraw_verify (fun x => noDraw_call x) _ _ _)
theorem fixed_mu (H k m) : fixed H (digest call k m) = .pure (muAt H k m) :=
  fixed_eval H (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial)
/-- The verdict at a fixed hash. -/
def WinsAt (H : Bytes → Out) (new : Fresh) (o : Output) (σ : State) : Prop := ∃ k ∈ σ.key,
  (∃ f ∈ o.forgery, (okAt H k.1 f.1 f.2 ∧ weight f.2.h ≤ 55) ∧ new.Holds σ.log f.1 (muAt H k.1 f.1)) ∨
    ∃ x ∈ o.guesses, ValidKey k.1.A k.2 x
theorem pure_le {E : Prop} [Decidable E] {x : ℝ≥0∞} (h : E → 1 ≤ x) : PMF.pure (decide E) true ≤ x := by
  by_cases e : E
  · exact (PMF.coe_le_one _ _).trans (h e)
  · exact (PMF.pure_apply_of_ne _ _ fun c => e (of_decide_eq_true c.symm)).trans_le zero_le
theorem fixed_wins {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {h : Bytes → Prog Z V Out} {H : Bytes → Out}
    (e : ∀ x, fixed g (h x) = .pure (H x)) (new o) (σ : State) : fixed g (wins h new o σ) = .pure (decide (WinsAt H new o σ)) := by
  unfold wins WinsAt
  rcases σ.key with _ | ⟨pk, t⟩
  · simp [fixed_pure]; rfl
  · rcases o.forgery with _ | ⟨m, s⟩ <;>
      simp [accepts, fixed_bind, fixed_pure, fixed_map, fixed_verify e, fixed_digest e, fixed_ok, fixed_mu, PMF.pure_map] <;> rfl
theorem enter_last (o : Output) (σ l) (rel : Shows σ l) :
    fixed (pull g) (wins (call <| Oracle.hash ·) .mu o σ.2) true ≤ fixed g (Proof.Box.verdict (oldOutput o) l) true := by
  obtain ⟨s, σ⟩ := σ
  obtain ⟨runs, shown, live, t, log, rfl, rfl, hl, -⟩ := rel
  rw [fixed_wins (hash_new g)]
  refine pure_le fun w => le_of_eq ?_
  obtain ⟨⟨pk, T⟩, (rfl : live = some _), ⟨⟨m, x⟩, hf, ⟨ok, few⟩, new⟩ | ⟨x, hx, valid⟩⟩ := w
  · have : o.forgery = some (m, x) := hf
    have yes : okAt (fun x => g (.h x)) pk m x ∧ muAt (fun x => g (.h x)) pk m ∉ t.mus := ⟨ok, fun c => new (hl.symm ▸ c : _ ∈ log.map Prod.snd)⟩
    simp only [Proof.Box.verdict, oldOutput, this, Option.filter, decide_eq_true few, if_true, Option.map_some,
      List.getElem?_cons_zero, Proof.Box.forges, fixed_bind, fixed_pure, fixed_verify (hash_old g), fixed_digest (hash_old g),
      fixed_ok, fixed_mu, PMF.pure_bind, decide_eq_true yes, Bool.true_or, PMF.pure_apply_self]
  · have : decide (∃ y ∈ (oldOutput o).guesses, ∃ k ∈ [(⟨.c32, s, runs, shown, some (pk, T), t⟩ : Proof.Box.KeyState)][y.1]?,
        ∃ z ∈ k.live, Proof.Box.Finds z.1.A z.2 y.2) = true :=
      decide_eq_true ⟨(0, x), List.mem_map_of_mem hx, _, rfl, _, rfl, valid⟩
    simp only [Proof.Box.verdict, this, Bool.or_true]
    split <;> (try split) <;> simp only [fixed_bind, fixed_pure, PMF.bind_const, PMF.pure_apply_self]
instance (z : Ora) : Countable z.Ans := by cases z <;> infer_instance
theorem lazy_rename {β : Type} (p : Prog Oracle Oracle.Answer β) : lazy Oracle.law p (fun _ => none) =
    lazy Proof.Box.Ora.law (p.via fun z => back z <$> call (oldOra z)) fun _ => none :=
  (Hop.tables.1 _ _ _ _ _ _ _ oldOra back p oldOra_inj fun z => by cases z <;> exact PMF.map_id _).symm
theorem enter (A : Adversary) :
    (game C .mu).chance A ≤ (Proof.Rows.signs (Proof.Chain.one (caps C))).chance (caller A) := by
  rw [game, Proof.Rows.signs, chance_on, chance_on, lazy_rename]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Proof.OneKey.lazy_le_cover Proof.Box.Ora.law fun g => ?_)
  change fixed g _ true ≤ fixed g _ true
  rw [Proof.OneKey.fixed_via' g (pull g) (fun z => by cases z <;> rfl), Proof.OneKey.fixed_play, Proof.OneKey.fixed_play, fixed_pure, avg_pure,
    caller, val_ask, fixed_map, Shared.Games.Lifted.fixed_sample', Shared.Gauss.Core.avg_map, key_eq]
  have : fixed g (Proof.Box.answer (Proof.Chain.one (caps C)) (Proof.Rows.step (caps C)) (.key .c32) []) =
      Proof.keyLaw.map fun s => (some 0, [⟨.c32, s, [], none, none, ⟨[], []⟩⟩]) := by
    simp only [Proof.Box.answer, Proof.Chain.one, List.length_nil, Nat.lt_one_iff, if_true, fixed_map, Shared.Games.Lifted.fixed_sample']; rfl
  refine le_of_le_of_eq ?_ (congrArg (avg · _) this).symm
  rw [Shared.Gauss.Core.avg_map]
  refine avg_le_avg fun s _ => le_of_le_of_eq ?_ (val_via ..).symm
  exact val_le_rel Shows (enter_last g) (fun x σ l F F' => enter_step C g x σ l F F') _ _ _
    ⟨[], none, none, ⟨[], []⟩, [], rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## The caller keeps the adversary's gains -/
def up {Q β : Type} {R : Q → Type} (p : Prog Q R β) : Prog (Q ⊕ Empty) (Two R Nothing) β := p.via fun x => call (Sum.inl x)
theorem aside_up {Q β : Type} {R : Q → Type} (p : Prog Q R β) : aside (V' := Nothing) (fun e => e.elim) (up p) = p := by
  have e (T) : (up p).serve (keeps (V' := Nothing) fun e => e.elim) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  rw [aside, e, Functor.map_map]; exact id_map p
def entry : Layer Unit Call.Reply Output Unit Proof.Box.Call.Reply Proof.Box.Output where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := .ask (.inl (.key .c32)) fun _ => .ret ((), ())
  host x u := (·, u) <$> up (relay x)
  last o _ := pure (oldOutput o)
theorem entry_run (A : Adversary) : entry.run A = caller A := by
  funext i
  rw [← aside_up (caller A i)]
  refine congrArg (aside _) (congrArg (Prog.ask _) (funext fun _ => ?_))
  change (A ()).serve (fun x u => (·, u) <$> up (relay x)) () >>= (fun r => pure (oldOutput r.1)) = up (oldOutput <$> (A ()).via relay)
  induction A () with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> exact congrArg (Prog.ask _) (funext ih)
theorem caller_keeps {A : Adversary} {v : Gains} {M : ℕ} (hv : v.Bounds Call.isOracle A) (hs : Sends Call.isOracle A M) :
    (v.under id 0).Bounds Proof.Box.Call.isOra (caller A) ∧ Sends Proof.Box.Call.isOra (caller A) (M + 2) := by
  have pr : entry.Profile Call.isOracle Proof.Box.Call.isOra id := by
    rintro ((_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _) s h <;> cases h
    all_goals exact ⟨up (relay _), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  have p := Hop.passes _ _ _ _ _ _ _ _ entry _ _ id pr
  have own (c : Proof.Box.Call → Bool) (w : ℕ) (h : ∀ x : Proof.Box.Call, ¬ x.isOra → (c x).toNat ≤ w) :
      entry.Own Call.isOracle (onBelow c) A (w * (M + 2)) := by
    refine (Hop.owns _ _ _ _ _ _ _ _ entry _ _ A M hs).1 (fun _ => True) w ⟨fun _ => ⟨h _ (by decide), fun _ => trivial⟩, ?_, fun _ _ _ => trivial⟩
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) s o - <;> first | exact (o rfl).elim | exact ⟨h _ Bool.false_ne_true, fun _ => trivial⟩
  rw [← entry_run]
  exact ⟨by simpa using p.1 ⟨()⟩ A v _ (own _ 0 fun x h => by simp [Bool.eq_false_iff.2 h]) hv,
    by simpa using p.2.1 A _ (own _ 1 fun x _ => Bool.toNat_le _)⟩
end Moulin.IdealSigner
