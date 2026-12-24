import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemCoreEarly
/-! # The start, the abort and the reply of a run before its commit point -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Bare
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Adaptive.Code.Game MoulinMajority.Adaptive.Code.Safe MoulinMajority.Safe
open OnBytes (replyEarly)
open OnBytes.Code (started bareReply)
variable {G : Setup} (k : Kit G)

theorem start_eq [Bad] (z : World G) (s j t) : (begin (mode realHooks fun _ _ _ => pure 0) j t z).run s = if Admits z s j t then
    (World.settle { z with runs := z.runs ++ [fresh0 j t] } (real 0) z.runs.length (fresh0 j t) (t.plan.party t j)).run s else pure ((.quiet, z), s) := by
  rw [begin]
  by_cases e : Admits z s j t
  · rw [if_pos e]; refine (congrFun (if_pos e) s).trans ?_; cases t.plan.party t j <;> rfl
  · rw [if_neg e]; exact congrFun (if_neg e) s
theorem admits_made : Made (2 ^ 18) fun g => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) s (j : Party G) t wz ws wt, n < 2 ^ 300 →
    ground β n z wz → state β n s ws → draft β t wt →
    Ev E (pair (pair wz ws) (pair (code j) wt)) (Admits z s j t) (sized 2) g (2 ^ 30 + 2350 * π) :=
  ⟨_, fun E β π _ _ n z s j t wz ws wt hn h₀ h₁ h₂ => by
    have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    refine' ((call1 ((ok_made G).spec k E β π) (fetch h₂)).andThen fun e => ?ga).le ?gb
    case ga =>
      have : Has _ t wt := ⟨h₂.2 e⟩
      have g₀ := (ev_runs (E := E) (v := pair (pair wz ws) (pair (code j) wt)) (fetch h₀)).cnt hn
      have g₁ := use3 (E := E) (v := pair (pair wz ws) (pair (code j) wt)) (fetch h₁) (ev t) (ev j) fun _ _ _ p p' p'' =>
        p''.1 ▸ (recShare_made k).spec E β π n s t j _ _ p p'
      have g₂ := state_flags (E := E) (v := pair (pair wz ws) (pair (code j) wt)) (fetch h₁)
      exact (Ev.want (e := ((j ∈ t.parties ∨ j ∈ t.receivers) ∧ ¬ j ∈ G.corrupt) ∧ z.runs.length < G.maxRuns ∧ (s.share t j).isSome)
        (r := sized 2)).test (by simp)
    case gb => simp only [wd_eq, sizes, add_max, max_add, max_le_iff]; (repeat' apply And.intro) <;> omega, Sized.out.trans (by decide +kernel)⟩
theorem start_made : Made (2 ^ 28 + 2 ^ 26) fun g => ∀ E β π [Lends E G k β π] δ o [Bad] n (z : World G) s (j : Party G) t wz ws wt,
    n + 4 < 2 ^ 299 → z.tables = [] → ground β n z wz → state β n s ws → draft β t wt →
    Cost.Ex E δ (oraPort β o) (pair (pair wz ws) (pair (code j) wt)) ((begin (mode realHooks fun _ _ _ => pure 0) j t z).run s)
      (Cost.both (Cost.both (started j t) (ground β (n + 4))) (state β (n + 4))) g (onwardFee π + 2 ^ 38 + 2400 * π) :=
  ⟨_, fun E β π L δ o _ n z s j t wz ws wt hn e' h₀ h₁ h₂ => by
    rw [start_eq]
    refine' exLe (exIte ((admits_made k).spec E β π n z s j t wz ws wt (by omega) h₀ h₁ h₂) (fun e => ?ga) fun _ =>
      exPure (ev_pair (ev_pair (ev_quiet.as fun _ q => ⟨q, nofun⟩) (fetch (h₀.mono (by omega)))) (fetch (h₁.mono (by omega))))) ?gb
    case ga =>
      have e₀ : j ∈ seats t := mem_seats.2 (mem_sdiff.1 e.2.1).1
      obtain ⟨⟨l, q, p⟩, p', lt, lt'⟩ := id h₀
      have len : l.length = z.runs.length := by simpa using congrArg List.length q
      have g₀ : Ev E (pair (pair wz ws) (pair (code j) wt)) (fresh0 j t) (earlyRun β) _ _ :=
        ev_running e₀ (fun e => by simp [fresh0] at e) (fetch (r := cnt) (u := code j) ⟨rfl, (seat_size j).trans (by decide)⟩)
          (ev_digest0 (fetch (h₂.2 e.1))) (Ev.as (ev_pair (r := atSeats t (maybe arcs)) (x := fun _ => none)
            (evEnd.as fun _ e _ _ => by rw [e]; exact get_zero _) (ev_pair (r := handedAt t) (x := (0 : Bool → Party G → Vals))
              (c := .pair (.num 0) (.num 0)) (m := 3) ⟨_, _, rfl, ⟨⟨fun _ _ => (get_zero _).symm ▸ vals_zero, by decide⟩,
                ⟨fun _ _ => (get_zero _).symm ▸ vals_zero, by decide⟩, rfl⟩, le_rfl⟩
              (diths0_made.spec E _))) fun _ => id) evNone evNone (evEnd.as fun _ e => e)
      have g₁ (u : Val) : Ev E (pair (pair (pair wz ws) (pair (code j) wt)) u) l (earlies β) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 := ⟨_, _, rfl, p, le_rfl⟩
      refine' Ex.mono (exKeep g₀ fun wa ha => exUse2 (s := Cost.both (Cost.both said (ground β (n + 1 + 1))) (state β (n + 4))) (((((use2 (g₁ _) (ev_snd ha)
        fun _ _ p p' => (earlyPush_made G).spec E β _ _ _ _ p p' (by omega)).two (ev_passes (fetch h₀))).as
          (e' := ({ z with runs := z.runs ++ [fresh0 j t] } : World G)) (r' := ground β (n + 1)) ?gd).two (fetch h₁)).two ev_vals0)
        (ev_three ((ev_runs (fetch h₀)).cnt (by omega)) (ev_snd ha) (going.start (K := earlyKind G) (d := ⟨t, []⟩) 30
          (evEnd.as fun _ _ => rfl) (early_within L.ok.1 e.1 j) (by decide) (by simp) (by decide)
          (closes_all (fun _ => trivial) (fun _ => (by decide : 30 ≤ 32)) _) (asks_none _ _))) (n := onwardFee π) ?gc)
        (fun _ _ q => ⟨⟨⟨q.1.1, fun _ _ => ⟨e.1, e₀⟩⟩, q.1.2.mono (by omega)⟩, q.2⟩) le_rfl
      case gd => rintro _ ⟨_, _, rfl, g, g'⟩; exact ⟨⟨_, by simp [q], g⟩, g', by simpa using lt, lt'.trans n.le_succ⟩
      case gc =>
        rintro _ _ ⟨_, _, rfl, ⟨_, _, rfl, p₀, p₁⟩, p₅⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
        exact (onward_made k).spec E β π δ o (n + 1) n _ s _ _ _ _ _ _ _ _ _ _ (by omega) hn e' p₀ p₁ p₅ p₂ ⟨_, fun _ => rfl, p₃⟩ p₄
          ⟨fresh0 j t, by simp, rfl⟩
    case gb => exact billed β π (onwardFee π) n n n L.large.2.1 (by decide +kernel),
  Sized.out.trans (by decide +kernel)⟩

/-- The run stops. -/
theorem ev_halted {E v β n c₀ c₁ c₂ m₀ m₁ m₂} {z : World G} {c : ℕ} {a} (h₀ : Ev E v z (ground β n) c₀ m₀) (h₁ : Ev E v c cnt c₁ m₁)
    (h₂ : Ev E v a (loose β) c₂ m₂) (e : z.runs[c]? = some a) : Ev E v (halted z c a) (ground β (n + 4))
      (.pair (.comp (earlySet_made G).code (three (.comp .fst c₀) c₁ (six (.comp (placeCode 0) c₂) (.comp (placeCode 1) c₂) (.comp (placeCode 2) c₂)
        (.comp (placeCode 3) c₂) (.num 0) (.comp (placeCode 5) c₂)))) (.comp .snd c₀)) (2 * m₀ + m₁ + 5 * m₂ + 2 ^ 14) :=
  (ev_placed (t := z.tags) h₀ h₁ (ev_moved (u := none) h₂ nofun (ev_head h₂) evNone (ev_result h₂)) ⟨a, e, rfl⟩).mono
    (fun _ q => q.mono (by omega)) (by omega)
/-- The tag of what a run says as it is told to abort. -/
abbrev told (c : ℕ) : Rep (Response G) := bareReply 0 false (.move (.abort c))
theorem abort_made : Made (2 ^ 14) fun g => ∀ E β π [Lends E G k β π] δ o [Bad] n (z : World G) s (c : ℕ) wz ws wc,
    ground β n z wz → state β n s ws → cnt c wc → Cost.Ex E δ (oraPort β o) (pair (pair wz ws) wc)
      ((Adaptive.answer Task.plan (mode realHooks fun _ _ _ => pure 0) (.abort c) z).run s)
      (Cost.both (Cost.both (told c) (ground β (n + 4))) (state β (n + 4))) g (2 ^ 20 + 2 ^ 6 * π) :=
  ⟨_, fun E β π L δ o _ n z s c wz ws wc h₀ h₁ h₂ => by
    have quiet {v} : Ev E v (Response.quiet : Response G) (told c) (.num 0) 1 := ⟨_, _, rfl, by simp +decide [bareReply, Val.fst], le_rfl⟩
    have h₁' := h₁.mono (Nat.le_add_right n 4)
    refine' exLe (exAs _ (stop_eq aids (.keygen 0, fun _ => none, 0) z s c) (exSome (ev_runAt (fetch h₀) (fetch h₂))
      (exPure (ev_pair (ev_pair quiet (fetch (h₀.mono (Nat.le_add_right n 4)))) (fetch h₁'))) fun a wa e ha => ?ga)) ?gb
    case ga =>
      have A : Ev E (pair (pair (pair wz ws) wc) wa) a (loose β) _ _ := ev_snd ha
      have := ev_past A; have := ev_waiting A
      have g₀ := Ev.caseOption (r' := sized 2) (fun o : Option (Outgoing G (PartyState G) × Message G) => o.elim True fun y => ¬ isLock y.1.step = true)
        (ev_head A) (ev_true trivial) fun y =>
        have := ev_lock' (E := E) (v := pair (pair (pair (pair wz ws) wc) wa) y.w) (ev y.a.1.step)
        Ev.want (e := ¬ isLock y.a.1.step = true)
      refine' exPure (ev_pair (ev_pair (evIte ((Ev.want (e := (waiting a).isSome ∧ ¬ a.transcript.task.attempts = 0 ∧ ¬ a.transcript.past = [] ∧
        a.log.head?.elim True fun y => ¬ isLock y.1.step = true) (r := sized 2)).test ?gc)
        (fun _ => ⟨_, _, (rfl : run E (.pair (.num 3) (.num 0)) _ = _), by simp +decide [bareReply, Val.fst], le_rfl⟩) fun _ => quiet)
        (ev_halted (fetch h₀) (fetch h₂) A e)) (fetch h₁'))
      case gc =>
        obtain ⟨_, -, ha⟩ := ha
        have : a.wait.isSome → a.log ≠ [] ∧ _ := ha.1.2
        refine and_congr ?_ (and_congr_right fun _ => and_congr_right fun _ => by cases a.log.head? <;> simp)
        unfold waiting; cases e : a.wait <;> cases e' : a.log <;> simp_all
    case gb => simp only [wd_eq, sizes, add_max, max_add, max_le_iff]; (repeat' apply And.intro) <;> omega, Sized.out.trans (by decide +kernel)⟩

/-- The run after the reply r, with the private parts p and the dithers d. -/
def took (a : PrepRun G) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) : PrepRun G := let n := a.transcript.past.length
  { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own := (⟨if n = 0 then p.named else a.own.1.named,
    a.transcript.task.receives n a.own.1.received p.received, ∅⟩, if n = 1 then d else a.own.2) }
def replying [Bad] (c : ℕ) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) (x : Vals) (z : World G) (s : State G) : X ((Response G × World G) × State G) :=
  z.runs[c]?.elim (pure ((.quiet, z), s)) fun a => (takeBy a (fun _ _ => False) r p).elim (pure ((.quiet, halted z c a), s))
    (Sum.elim (fun y => pure ((y, halted z c a), s)) fun y => (z.settle (real x) c (took a r p d) y).run s)
theorem reply_eq [Fair G] [Bad] (c r p d x) (z : World G) (s) : replyEarly c r p d x z s = (fun y => (y.1.1, y.1.2, y.2)) <$> replying c r p d x z s := by
  rw [replyEarly, replying]
  rcases z.runs[c]? with _ | a
  · rfl
  · simp only [Option.elim_some, ← heard_eq]
    rcases a.heard r p with _ | _ | _ <;> rfl
theorem took_made : Made (2 ^ 19) fun c => ∀ E β π [Lends E G k β π] (a : PrepRun G) r p d wa wr wp wd, loose β a wa → common β r wr → privE p wp →
    diths d wd → a.transcript.past.length < 44 → Ev E (pair (pair wa wr) (pair wp wd)) (took a r p d) (loose β) c (10 * 2 ^ 38 + 2 ^ 5 * π) :=
  ⟨_, fun E β π L a r p d wa wr wp wd ⟨f, ef, h₀⟩ h₁ h₂ h₃ e => by
    obtain ⟨b, e₀⟩ : ∃ b, b = renamed a f := ⟨_, rfl⟩
    have : Has (earlyRun β) b wa := ⟨e₀ ▸ h₀⟩; have : Has _ p wp := ⟨h₂⟩; have := L.large
    refine' ((ev_running (x := took b r p d) (K := earlyKind G) (rH := holding) (rK := fun _ o w => w = code o.isSome) (e₀ ▸ h₀.1.1)
      (fun e => by simp [took] at e) (ev b.party)
      (use2 (ev b.transcript) (fetch h₁) fun _ _ q q' => (longer_made G).spec E β b.transcript r _ _ q q' (e₀ ▸ e)) (Ev.as (ev_pair
        (evIte (Ev.want (e := b.transcript.past.length = 0) (r := sized 2)) (fun _ => (Ev.want (e := p.named) (r := table (maybe arcs))).as fun _ q j (_ : j ∈ seats _) => q j)
          fun _ => ev_named (ev b)) (ev_pair (ev_hands (ev b) (ev p))
        (evIte (Ev.want (e := b.transcript.past.length = 1) (r := sized 2)) (fun _ => fetch h₃) fun _ => ev_dith (ev b)))) fun _ => id)
      (ev b.log.head?) evNone (ev b.result)).as fun _ q => ?gb).le ?ga
    case gb =>
      subst e₀
      exact ⟨(took (renamed a f) r p d).own.1.named, fun i => by simp only [took]; split_ifs; exacts [rfl, ef i], q⟩
    case ga => simp only [wd_eq, sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem reply_made : Made (2 ^ 28 + 2 ^ 26) fun g => ∀ E β π [Lends E G k β π] δ o [Bad] n (z : World G) s (c : ℕ) r p d x wz ws wc wr wp wd wx,
    n + 4 < 2 ^ 299 → z.tables = [] → ground β n z wz → state β n s ws → cnt c wc → common β r wr → privE p wp → diths d wd → vals x wx →
    Cost.Ex E δ (oraPort β o) (pair (pair (pair wz ws) wx) (pair (pair wc wd) (pair wr wp))) (replying c r p d x z s)
      (Cost.both (Cost.both said (ground β (n + 4))) (state β (n + 4))) g (onwardFee π + 2 ^ 42 + 2 ^ 9 * π) :=
  ⟨_, fun E β π L δ o _ n z s c r p d x wz ws wc wr wp wd wx hn e' h₀ h₁ h₂ h₃ h₄ h₅ h₆ => by
    have h₁' := h₁.mono (Nat.le_add_right n 4)
    refine' exLe (exSome (ev_runAt (fetch h₀) (fetch h₂)) (exPure (ev_pair (ev_pair ev_quiet (fetch (h₀.mono (Nat.le_add_right n 4)))) (fetch h₁')))
      fun a wa e ha => ?ga) ?gb
    case ga =>
      refine' exKeep (use2 evEnd ((part_of wa).two ((fetch h₃).two (fetch h₄))) (s := Code.took β (earlyKind G) a r) ?gc) fun wy hy =>
        exSome (ev_snd hy.1) (exPure (ev_pair (ev_pair ev_quiet (ev_halted (fetch h₀) (fetch h₂) (fetch ha) e)) (fetch h₁'))) fun y wu ey hu =>
          Ex.caseSum (Sum.elim _ _) (ev_snd hu) (fun u => exPure (ev_pair (ev_pair (ev_snd u.ok) (ev_halted (fetch h₀) (fetch h₂) (fetch ha) e)) (fetch h₁')))
            fun u => Ex.mono (exUse2 (s := Cost.both (Cost.both said (ground β (n + 1))) (state β (n + 4))) (part_of (pair (pair wz ws) wx)) (ev_three (fetch h₂) (use2 (e := took a r p d) (s := loose β)
              ((part_of wa).two (part_of wr)) ((part_of wp).two (part_of wd)) ?gd) (ev_snd u.ok)) (n := onwardFee π) ?ge)
              (fun _ _ q => ⟨⟨q.1.1, q.1.2.mono (by omega)⟩, q.2⟩) le_rfl
      case gc =>
        rintro _ _ - ⟨_, _, rfl, rfl, _, _, rfl, p₁, p₂⟩
        obtain ⟨f, -, ha⟩ := ha
        exact (takingBy_made k (.num 0)).spec E β π _ _ _ _ _ _ _ _ _ (renamed a f) _ r p _ 1 _ _ _ ha p₁ (heeded_early ha p₂) fun _ _ _ _ _ => ev_false id
      case gd =>
        rintro _ _ ⟨_, _, rfl, rfl, rfl⟩ ⟨_, _, rfl, rfl, rfl⟩
        exact (took_made k).spec E β π a r p d _ _ _ _ ha h₃ h₄ h₅ (hy.2 (by rw [ey]; rfl)).1
      case ge =>
        rintro _ _ rfl ⟨_, _, _, rfl, p₂, p₃, p₄⟩
        exact (onward_made k).spec E β π δ o n n z s c _ _ x _ _ _ _ _ _ (by omega) hn e' h₀ h₁ h₆ p₂ p₃ p₄ ⟨a, e, rfl⟩
    case gb => exact billed β π (onwardFee π) n n n L.large.2.1 (by decide +kernel),
  Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Bare
