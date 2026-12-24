import Refine.MoulinMajorityFull.Proof.JoinPlanCalm
import Refine.MoulinMajorityFull.Proof.JoinPlanSpec
import Refine.MoulinMajorityFull.Proof.JoinTakeOrder
open Moulin.Engine MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {X : Tables} {K : Kem} {H : Here G}

def Still (h : Host) (L : Line) : Prop := L.past = [] ∧ L.host = some h ∧ L.stopped = false ∧ L.left = none
def Kept (y : Landing G) (H H' : Here G) : Prop := H'.l = { H.l with taken := H'.l.taken } ∧ H'.seeds = H.seeds ∧
  H'.bare = H.bare ∧ H'.report = H.report ∧ H'.past = y.r :: H.past
omit K in
theorem still_of {α : Type} {q : Prog Query Query.Ans α} (hq : AllQ (fun | .fn _ | .ora _ | .dec _ => True | _ => False) q) {h : Host} :
    ∀ {L a L'}, Still h L → next X q L = .done a L' → Still h L' := by
  induction hq with
  | ret a => intro L a L' s e; cases e; exact s
  | draw p k _ ih => exact fun s e => ih _ s e
  | ask q k hq _ ih =>
    intro L a L' s e
    cases q <;> try exact hq.elim
    · exact ih _ s e
    · exact ih _ s e
    · obtain ⟨past, host, made, out, left, stopped⟩ := L
      obtain ⟨rfl, rfl, rfl, rfl⟩ : past = [] ∧ host = some h ∧ stopped = false ∧ left = none := s
      exact ih _ ⟨rfl, rfl, rfl, rfl⟩ e
theorem calm_keyed (x : Cut G) : AllQ (fun | .fn _ | .ora _ | .dec _ => True | _ => False) (H.keyed K x).run := by
  unfold Here.keyed
  dsimp only
  split_ifs
  all_goals refine allQ_prg_bind (by first | exact allQ_prg_pure _ | exact allQ_prg_map _ (allQ_query _ trivial)) fun y => ?_
  all_goals refine allQ_prg_bind (allQ_prg_mapM _ _ fun c _ => ?_) fun got =>
    allQ_prg_bind (allQ_prg_mapM _ _ fun j _ => allQ_prg_map _ (allQ_query _ trivial)) fun runs => allQ_prg_pure _
  all_goals
    rcases c with ⟨⟨_, j⟩, ct⟩
    exact allQ_prg_bind (allQ_need _ _) fun _ => allQ_prg_bind (allQ_query _ trivial) fun u =>
      allQ_prg_bind (allQ_query _ trivial) fun _ => allQ_prg_bind (allQ_query _ trivial) fun v => allQ_prg_pure _
theorem tail_first (y : Landing G) (hn : y.n ≤ 1) (go : Broadcast G × (Party G → Vals) → Run G β) (h : Host) :
    (∃ L, next X (Run.prog (Here.takeTail K y >>= go) H) (stepLine h) = .done (.error .fail) L ∧ Still h L) ∨
    ∃ H' L, next X (Run.prog (Here.takeTail K y >>= go) H) (stepLine h) = next X (Run.prog (go (y.r, y.lst)) H') L ∧
      Still h L ∧ Kept y H H' := by
  have s : Still h (stepLine h) := ⟨rfl, rfl, rfl, rfl⟩
  rw [takeTail_eq]
  simp only [LawfulMonad.bind_assoc]
  rw [next_run_bind_ok X (endsR_get (X := X) _ _)]
  have mid (H₁ : Here G) (L : Line) (e : H₁.l = H.l ∧ H₁.seeds = H.seeds ∧ H₁.bare = H.bare ∧ H₁.report = H.report ∧ H₁.past = H.past) :
      ∃ H', next X (Run.prog ((takeMid y.n y.x y.r H₁ fun _ => pure (y.r, y.lst)) >>= go) H) L =
        next X (Run.prog (go (y.r, y.lst)) H') L ∧ Kept y H H' := by
    rw [takeMid_bind]
    obtain ⟨named, d, e'⟩ := mid_gives (X := X) H₁ (n := y.n) (by omega) y.x y.r (fun _ => pure (y.r, y.lst) >>= go) H L
    exact ⟨_, e', by simp only [midHere, e.1], e.2.1, e.2.2.1, e.2.2.2.1, by simp only [midHere, e.2.2.2.2]⟩
  split
  · have k := keyed_ends X K H y.x h (stepLine h) ⟨rfl, rfl, rfl⟩
    by_cases all : ∀ z ∈ y.x.ps, K.ct z.2
    · rw [next_run_bind_ok X (endsR_lift (k.1 all))]
      obtain ⟨H', e, u⟩ := mid (keyedL X H y.x h) (decLine X h (stepLine h) y.x.ps) ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact .inr ⟨H', _, e, ⟨rfl, rfl, rfl, rfl⟩, u⟩
    · obtain ⟨L, e⟩ := k.2 all
      exact .inl ⟨L, next_run_bind_err X (endsR_lift_err e), still_of (calm_keyed y.x) s e.2⟩
  · rw [next_run_bind_ok X (endsR_lift (endsP_pure _ _))]
    obtain ⟨H', e, u⟩ := mid H (stepLine h) ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact .inr ⟨H', _, e, s, u⟩

omit K in
theorem zero_iff (h : Host) :
    zeroL X h = true ↔ Blank (X.source (encode [List.ofFn (h.tape 0), h.hedge, le 8 (h.aim 3).calls])) := by
  unfold zeroL keyL Blank
  generalize X.source _ = s
  have e1 : (s.read 0 64).take 32 = (List.range 32).map fun i => nth s i := by
    simp only [Stream.read, ← List.map_take, List.take_range, Nat.zero_add]; rfl
  have e2 : (s.read 0 64).drop 32 = (List.range 32).map fun i => nth s (32 + i) := by
    rw [Stream.read, show 64 = 32 + 32 from rfl, List.range_add, List.map_append, List.drop_left' (by simp), List.map_map]
    simp only [Nat.zero_add]; rfl
  rw [decide_eq_true_iff, e1, e2]
  simp only [List.eq_replicate_iff, List.length_map, List.length_range, true_and, List.forall_mem_map, List.mem_range]
theorem tail_wide (y : Landing G) (hn : y.n = 22) {ρ} (ht : H.l.task = .keygen ρ) (go : Broadcast G × (Party G → Vals) → Run G β) (h : Host)
    (hs : h.sound = true) :
    (h.Gives ∧ h.Draws X → ∃ H' L, next X (Run.prog (Here.takeTail K y >>= go) H) (stepLine h) =
      next X (Run.prog (go (y.r, y.lst)) H') L ∧ Still (h.aim 3).fresh.2 L ∧ Kept y H H') ∧
    (¬ (h.Gives ∧ h.Draws X) → ∃ L h₁, next X (Run.prog (Here.takeTail K y >>= go) H) (stepLine h) = .done (.error .source) L ∧
      L.host = some h₁ ∧ h₁.sound = false ∧ h₁.files = h.files ∧ h₁.seed = h.seed) := by
  have mk : isMake H.l.task = true := by rw [ht]; rfl
  obtain ⟨n, x, r, lst⟩ := y
  obtain rfl : n = 22 := hn
  rw [takeTail_eq]
  simp only [LawfulMonad.bind_assoc]
  rw [next_run_bind_ok X (endsR_get (X := X) _ _), if_neg (by simp), next_run_bind_ok X (endsR_lift (endsP_pure _ _)), takeMid_bind]
  refine ⟨fun ⟨g, z⟩ => ⟨_, _, (mid_wide_local X H x r _ H (stepLine h) h ⟨rfl, rfl, rfl⟩ mk).1 g
    (Bool.eq_false_iff.2 fun e => z.2 ((zero_iff h).1 e)), ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, fun no => ?_⟩
  unfold takeMid
  simp only [Nat.reduceEqDiff, ↓reduceIte, true_and]
  rw [next_run_bind_ok X (endsR_lift (endsP_pure [] _)), next_run_bind_ok X (endsR_lift (endsP_pure [] _))]
  by_cases g : (h.aim 3).Gives
  · have z : zeroL X h = true := (zero_iff h).2 (by_contra fun b => no ⟨g, g.2.2, b⟩)
    unfold zeroL keyL at z
    refine ⟨⟨[], some (h.aim 3).fresh.2.fail, [.fresh (h.aim 3).fresh.1, .sound (h.aim 3).fresh.2.fail.sound], none, none, false⟩,
      _, ?_, rfl, rfl,
      by simp only [Host.fresh, if_pos g, Host.fail]; rfl, by simp only [Host.fresh, if_pos g, Host.fail]; rfl⟩
    rw [next_run_bind_err X (endsR_lift_err (hCpos X _ _ _ (.error .source) ?hc ?hp))]
    case hc => exact mk
    case hp =>
      refine endsP_bind_ok (endsP_query (ends_fresh (fresh_line _ h ⟨rfl, rfl, rfl⟩))) ?_
      rw [show (h.aim 3).fresh.1 = some (encode [List.ofFn (h.tape 0), h.hedge, le 8 (h.aim 3).calls]) by
        simp only [Host.fresh, if_pos g]; rfl]
      simp only [Option.map_some]
      rw [z]
      refine endsP_bind_ok (endsP_query (ends_filled (filled_line _ (h.aim 3).fresh.2 true ⟨rfl, rfl, rfl⟩))) ?_
      simp only [↓reduceIte, Host.fail, Bool.false_eq_true]
      exact endsP_halt _ _
  · refine ⟨⟨[], some (h.aim 3).fresh.2, [.fresh (h.aim 3).fresh.1], none, none, false⟩, _, ?_, rfl,
      by simp only [Host.fresh, if_neg g],
      by simp only [Host.fresh, if_neg g]; rfl, by simp only [Host.fresh, if_neg g]; rfl⟩
    rw [next_run_bind_err X (endsR_lift_err (hCpos X _ _ _ (.error .source) ?hc ?hp))]
    case hc => exact mk
    case hp =>
      refine endsP_bind_ok (endsP_query (ends_fresh (fresh_line _ h ⟨rfl, rfl, rfl⟩))) ?_
      rw [show (h.aim 3).fresh.1 = none by simp only [Host.fresh, if_neg g]]
      exact endsP_halt _ _

theorem kept_late (y : Landing G) : Kept y H (lateMid y.r H) := ⟨rfl, rfl, rfl, rfl, rfl⟩
end Refine.MoulinMajorityFull.Send
