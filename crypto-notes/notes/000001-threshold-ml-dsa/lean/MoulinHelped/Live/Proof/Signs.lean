import MoulinHelped.Live.Proof.Chain
import MoulinHelped.Live.Proof.Check
import MoulinHelped.Live.Proof.KeyStarts
import MoulinHelped.Live.Proof.OtherDithers
import MoulinHelped.Live.Proof.StartedSession
/-! # The honest network signs

Let an adversary's output meet Done only on paths where each batch that passed its commit point has a session on the
message with its least live attempt. In the middle game, a run that is Done and gives no valid signature has broken
key shares, dithers that are not typical, or a key and matrix that do not fit, or else the check of each batch says
that its attempt fails. The potential bounds the chance of the last case by the n-th power of the chance for one
batch. -/
open MoulinMajority MoulinMajority.Live
open Common.Hop MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.Live
open Classical Function Finset Shared.Games Moulin.Proof Common Shared.Gauss.Tool
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α : Type}

def cutOf (last : α → State G → X Bool) (o : α) (z : World G × State G × Bool) : X Bool :=
  if z.2.2 = true ∨ z.2.1.Split then pure false else last o z.2.1
theorem chain_last (hG : G.Ok) {last : α → State G → X Bool} (outer : Outer last) (g : Oracles) (A : Adversary G α) :
    fixed g ((game last).play A) true ≤ ENNReal.ofReal (samplerFactor G) * fixed g (middleGame A (cutOf last)) true +
      ((G.maxRuns : ℝ≥0∞) / 2 ^ 336 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ))) := by
  obtain ⟨hU, he⟩ := ends G α g last A hG outer
  let pay (o : α) (s : State G × Bool) : ℝ≥0∞ := fixed g (if s.2 = true ∨ s.1.Split then pure false else last o s.1) true
  have mid : worth Task.plan (midMode g) pay (A ()) (GameState.init.2, false) = fixed g (middleGame A (cutOf last)) true :=
    worth_mid_fixed g A fun o s => if s.2 = true ∨ s.1.Split then pure false else last o s.1
  rw [he, ← mid, ← add_assoc]
  refine (earlyOpenings G α (later G g) (paid g last) (A ()) _ hG hU).trans (add_le_add ?_ le_rfl)
  have cut := val_split (step Task.plan (leftMode g)) (fun a z => paid g last a z.2) (fun a z => pay a z.2)
    (fun a z => payOn g State.Split a z.2) (fun o z => ?_) (A ()) (.empty, (GameState.init.2, false))
  · refine cut.trans ((add_le_add (handsSplit_holds G g (fun u => (fun _ => ()) <$> A u) hG) ?_).trans_eq (add_comm ..))
    show worth Task.plan (leftMode g) pay (A ()) (GameState.init.2, false) ≤ _
    refine (wides_plain g _ (A ()) _ hG).trans ((mul_le_mul_right (sums_plain g _ (A ()) _ hG) _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl
  · simp only [paid, payOn, pay]
    by_cases h : z.2.2 = true
    · simp [h]
    · by_cases h' : z.2.1.Split
      · simp only [h, h', if_true, if_false, Bool.false_eq_true]
        exact le_add_right (PMF.coe_le_one _ _)
      · simp [h, h']
def unbroken (E : α → Prop) (o : α) (s : State G) : X Bool := (fun b => decide (E o) && !b) <$> inconsistent () s
theorem fixed_unbroken (g : Oracles) (E : α → Prop) (o : α) (s : State G) :
    fixed g (unbroken E o s) true = if E o ∧ ¬ s.BrokenAt g then 1 else 0 := by
  have b := fixed_broken g () s
  have sum := (fixed g (inconsistent () s)).tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at sum
  rw [unbroken, fixed_map, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases e : E o <;> by_cases h : s.BrokenAt g <;> simp only [h, if_true, if_false] at b <;> simp [e, h]
  · rw [b] at sum
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (sum.trans (add_zero 1).symm)
  · rwa [b, zero_add] at sum
theorem split_broken (hG : G.Ok) (E : α → Prop) (g : Oracles) (A : Adversary G α) : fixed g ((game (outLast E)).play A) true ≤
    1 * fixed g ((game (unbroken E)).play A) true + fixed g ((game inconsistent).play fun u => (fun _ => ()) <$> A u) true + 0 := by
  rw [(ends G α g (outLast E) A hG fun _ _ _ => rfl).2, (ends G α g (unbroken E) A hG fun _ _ _ => rfl).2,
    (ends G Unit g inconsistent _ hG (broken_outer G)).2, one_mul, add_zero, add_comm]
  refine val_split (step Task.plan (mode' Task.plan (later G g) false World.ideal 0)) (fun a z => paid g (outLast E) a z.2) (fun a z => paid g (unbroken E) a z.2) (fun a z => paid g inconsistent a z.2)
    (fun o z => ?_) (A ()) (.empty, (GameState.init.2, false))
  simp only [paid, outLast, fixed_unbroken, fixed_broken, fixed_pure, PMF.pure_apply]
  by_cases h : z.2.2 = true <;> by_cases e : E o <;> by_cases b : z.2.1.BrokenAt g <;> simp [h, e, b]

theorem free_move (x : Move G) : ¬ CoordRuns.Holds ({} : CoordRuns G) x := by
  cases x with | online y => cases y <;> simp [CoordRuns.Holds] | _ => simp [CoordRuns.Holds]
theorem serve_reached (g : Oracles) (p : Prog (Move G) Move.Reply α) : ∀ z, Reached (g := g) z →
    ∀ r ∈ (fixed g (p.serve middleHost z)).support, Reached (g := g) r.2 := by
  induction p with
  | ret a => intro z h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw q k ih => intro z h r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b z h r hr
  | ask x k ih =>
    intro z h r hr
    rw [show (Prog.ask x k).serve middleHost z = middleHost x z >>= fun y => (k y.1).serve middleHost y.2 from rfl, fixed_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih y.1 y.2 (h.tail ⟨x, free_move x, y.1, fixed_midHost g x z ▸ hy⟩) r hr
theorem mapM_support {β γ : Type} (g : Oracles) (f : β → X γ) : ∀ (l : List β), ∀ l' ∈ (fixed g (l.mapM f)).support,
    ∀ x ∈ l, ∃ y ∈ l', y ∈ (fixed g (f x)).support
  | [], _, _, _, hx => nomatch hx
  | b :: l, l', h, x, hx => by
    rw [List.mapM_cons, fixed_bind] at h
    obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    rw [fixed_bind] at h
    obtain ⟨ys, hys, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    cases (PMF.mem_support_pure_iff ..).1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, List.mem_cons_self, hy⟩
    · obtain ⟨y', m, hy'⟩ := mapM_support g f l ys hys x hx
      exact ⟨y', List.mem_cons_of_mem _ m, hy'⟩
theorem outcome_valid (g : Oracles) (w : SessionRecord G) {τ : ℕ} {p wt} (hp : Correct.picksAt g (w.phase τ) τ = some p)
    (hw : (w.phase τ).digits (g (.a w.ready.key.rho)) τ = some wt) (tk : τ ∈ (w.phase τ).taken (Correct.picksAt g (w.phase τ)))
    (acc : Correct.Accepted g (w.ready.key.pk (g (.a w.ready.key.rho))) w.msg
      (Correct.assemble (w.ready.key.pk (g (.a w.ready.key.rho))) wt p ((w.phase τ).z (Correct.picksAt g (w.phase τ)) p))) :
    ∀ l ∈ (fixed g w.outcomes).support, ∃ o ∈ l, o.valid = true ∧ o.phase.key = w.ready.key := by
  obtain ⟨b₀, c₀, t₀, m₀, p₀, s₀, f₀⟩ := w
  cases f₀
  on_goal 1 => set w : SessionRecord G := ⟨b₀, c₀, t₀, m₀, p₀, s₀, false⟩
  on_goal 2 => set w : SessionRecord G := ⟨b₀, c₀, t₀, m₀, p₀, s₀, true⟩
  all_goals
    intro l hl
    let v := w.phase 0; let A := g (.a v.key.rho)
    have e : fixed g (each 32 fun τ : Fin 32 => (v.digits A τ).elim (pure none)
        (pickOffset v.d.task.row hash A (Up.Table.mu g (v.key.pk A) v.msg))) =
        PMF.pure fun τ : Fin 32 => (v.digits A τ).bind (Up.Table.pick g v.d.task.row A (Up.Table.mu g (v.key.pk A) v.msg)) :=
      Up.fixed_each_pure g fun τ => by
        cases v.digits A τ with
        | none => rfl
        | some x => exact Up.fixed_steer g _ A _ x
    have pk : (fun τ => if h : τ < 32 then (fun τ : Fin 32 => (v.digits A τ).bind (Up.Table.pick g v.d.task.row A
        (Up.Table.mu g (v.key.pk A) v.msg))) ⟨τ, h⟩ else none) = Correct.picksAt g (w.phase τ) := funext fun τ => by
      simp only [Correct.picksAt, Ask.ans, dite_eq_ite, A]; rfl
    rw [SessionRecord.outcomes, fixed_bind, show fixed g (call (Ora.a (w.phase 0).key.rho) : X _) = PMF.pure A from rfl, PMF.pure_bind,
      fixed_bind, show fixed g (digest hash ((w.phase 0).key.pk A) (w.phase 0).msg) = PMF.pure (Up.Table.mu g (v.key.pk A) v.msg) from rfl,
      PMF.pure_bind, fixed_bind, e, PMF.pure_bind] at hl
    dsimp only at hl
    rw [fixed_bind] at hl
    obtain ⟨l', hl', hl⟩ := (PMF.mem_support_bind_iff ..).1 hl
    cases (PMF.mem_support_pure_iff ..).1 hl
    have hp' : (if h : τ < 32 then (v.digits A τ).bind (Up.Table.pick g v.d.task.row A (Up.Table.mu g (v.key.pk A) v.msg)) else none) = some p :=
      (congrFun pk τ).trans hp
    rw [← pk] at tk acc
    obtain ⟨y, m, hy⟩ := mapM_support g _ _ l' hl' τ tk
    have hw' : (w.phase 0).digits A τ = some wt := hw
    rw [hp', hw'] at hy
    dsimp only at hy
    rw [fixed_bind] at hy
    obtain ⟨ok, hok, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain rfl : ok = True := (PMF.mem_support_pure_iff ..).1 ((congrArg PMF.support acc).subset hok)
    cases (PMF.mem_support_pure_iff ..).1 hy
    exact ⟨_, List.mem_filterMap.2 ⟨_, m, rfl⟩, by simp, rfl⟩

theorem fixed_listFail {β : Type} (g : Oracles) (bad : β → X Bool) : ∀ l : List β, (∀ b ∈ l, fixed g (bad b) = .pure true) →
    fixed g (listFail bad l) = .pure true
  | [], _ => rfl
  | b :: l, h => by
    rw [listFail, fixed_bind, fixed_listFail g bad l fun b hb => h b (List.mem_cons_of_mem _ hb), PMF.pure_bind]
    exact h b List.mem_cons_self
def Unfit (δ : ℝ≥0∞) (A : Mat) (k : Pair) : Prop := Moulin.Proof.Passes Class.c32.row k ∧ ¬ Fit δ A k
theorem entry_fails (hG : G.Ok) {g : Oracles} {w : World G} {s : State G} (h : Reached (g := g) (w, s, false)) (whole : ¬ s.BrokenAt g)
    (typ : ¬ Atypical (fun _ => Typical) w) {δ : ℝ≥0∞}
    (fit : ¬ ∃ x ∈ s.reports, (G.members x.2.committee).Nonempty ∧ ∃ k, s.Consistent (g (.a x.2.rho)) x.2 k ∧ Unfit δ (g (.a x.2.rho)) k)
    {b : Entry G} {no : ℕ} (hb : batchAt (w, s, false) no = some b) (honest : Disjoint b.t.rounders G.corrupt) {r : SessionRecord G} {τ : ℕ}
    (mem : τ ∈ r.attempts) (told : r.batch.revealed τ ≠ none) (least : ∀ τ' < τ, r.batch.revealed τ' = none) (stands : Stands g (w, s, false) r no τ)
    (none : ∃ l ∈ (fixed g r.outcomes).support, ¬ ∃ o ∈ l, o.valid = true ∧ o.phase.key = r.ready.key) :
    fixed g (b.fails δ r.msg) = .pure true := by
  obtain ⟨b₀, c₀, t₀, m₀, p₀, s₀, f₀⟩ := r
  cases f₀
  on_goal 1 => set r : SessionRecord G := ⟨b₀, c₀, t₀, m₀, p₀, s₀, false⟩
  on_goal 2 => set r : SessionRecord G := ⟨b₀, c₀, t₀, m₀, p₀, s₀, true⟩
  all_goals
    obtain ⟨a, H, pub, rest⟩ := stands
    obtain ⟨ds, W, -⟩ := invM hG logged_carriedM h rfl
    obtain ⟨b', x, hb', bt, bk, br, some', bx, lt, wk, taken⟩ := ready_values hG h whole H mem told pub W fun C hC => ⟨(rest ds W C hC).1, (rest ds W C hC).2.1⟩
    obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
    obtain ⟨D, hD, -, -, hC, okv, -⟩ := Correct.ready_due hG W H
    obtain ⟨aft, S, K, ht⟩ := H.task
    obtain ⟨S', K', ta, -⟩ := Task.batch_of_after (aft.symm.trans ht)
    obtain ⟨ha, -, -, κ, hκ, -⟩ := H.passed
    obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
    have ok : a.transcript.task.Ok := (W.sane.runs c a hc).task.1
    have row : b.t.row = Class.c32.row := bt ▸ (task_facts hG ok).1
    have home : a.transcript.task.committee = r.ready.key.committee := by rw [ta]; rfl
    have first : b.first = some τ := by
      rw [Entry.first, List.find?_range_eq_some]
      refine ⟨(some' τ).trans (Option.isSome_iff_ne_none.2 told), List.mem_range.2 lt, fun j hj => ?_⟩
      rw [some' j, show ({ r.phase τ with no := no } : Correct.Phase G).told j = r.batch.revealed j from rfl, least j hj]; rfl
    have pass : Moulin.Proof.Passes Class.c32.row x.k := by
      have := wk.2.1
      rwa [show (G.params ({ r.phase τ with no := no } : Correct.Phase G).key.committee).row = a.transcript.task.row by rw [Task.row, home]; rfl, ← bt, row] at this
    have proper : b.Proper δ (g (.a r.ready.key.rho)) τ x.k := by
      refine ⟨honest, by_contra fun n => typ ⟨a, ha, by rw [Option.mem_def.1 hκ]; rfl, by rw [ta], bt ▸ honest, roundingPair a.transcript τ, ?_, ?_⟩,
        wk.1, pass, by rw [bk]; exact wk.2.2.1, by_contra fun n => ?_⟩
      · have t32 : a.transcript.task.attempts ≤ 32 := by rw [ta]; exact (Fast.First.batch_tries ok ta).1
        have pos : 0 < a.transcript.task.candidates := by
          have : 4 ≤ a.transcript.task.attempts := by have := ok.2.2.2; rw [ta] at this ⊢; obtain ⟨K, k, u⟩ := K'; exact this.1
          rw [Task.candidates]; omega
        refine (Packed.live_lt (a.transcript.reply 3) τ pos).trans_le ?_
        rw [Task.candidates, Task.audits]; split_ifs <;> omega
      · rwa [br] at n
      · obtain ⟨j, hj⟩ := H.reported
        exact fit ⟨_, hj, home ▸ ok.2.1.mono ok.1, x.k, wk, pass, n⟩
    have bk' : b.key = r.ready.key := bk
    rw [Entry.fails, bk', fixed_bind, show fixed g (call (Ora.a r.ready.key.rho) : X _) =
      PMF.pure (g (.a r.ready.key.rho)) from rfl, PMF.pure_bind, failsAt_some first bx, if_pos proper, fixed_bind, bk',
      show fixed g (digest hash _ r.msg) = PMF.pure (Up.Table.mu g (r.ready.key.pk (g (.a r.ready.key.rho))) r.msg) from rfl, PMF.pure_bind,
      fixed_bind, show fixed g (pickOffset Class.c32.row hash _ _ _) = _ from Up.fixed_steer g .., PMF.pure_bind, fixed_pure]
    refine congrArg PMF.pure ((Bool.not_eq_true' _).mpr (decide_eq_false fun ⟨p, hp, good⟩ => ?_))
    rw [← row] at hp good
    obtain ⟨E, held⟩ := (rest ds W _ hC).2.2 (taken p hp good _ hC)
    obtain ⟨p', wt, hp', hw, tk, acc⟩ := valid_of_values hG h rfl whole held mem pub (x := x) (p := p) ((congrArg (·.bind (·.vals τ)) hb').trans bx) (bt ▸ hp) (bt ▸ good)
    obtain ⟨l, hl, n⟩ := none
    exact n (outcome_valid g r hp' hw tk acc l hl)

variable {Done : Output G → Prop} {m : Bytes} {n M : ℕ} {δ ε η : ℝ≥0∞}
/-- The run is Done and gives no valid signature. -/
def Missed (Done : Output G → Prop) (o : Output G) : Prop := Done o ∧ ¬ Signed (o.1, o.2.2)
def allFail (δ : ℝ≥0∞) (m : Bytes) (n : ℕ) (_ : α) (z : World G × State G × Bool) : X Bool :=
  if z.2.2 = false ∧ n ≤ (entries z).length then listFail (Entry.fails δ m) (entries z) else pure false
def astray (δ : ℝ≥0∞) (_ : α) (z : World G × State G × Bool) : X Bool :=
  if Atypical (fun _ => Typical) z.1 then pure true else badKey (Unfit δ) z
theorem astray_split (A : Adversary G α) (g : Oracles) : fixed g (middleGame A (astray δ)) true ≤
    1 * fixed g (middleGame A fun _ z => pure (decide (Atypical (fun _ => Typical) z.1))) true + fixed g (middleGame A fun _ => badKey (Unfit δ)) true + 0 := by
  simp only [middleGame, fixed_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add, one_mul, add_zero]
  refine mean_mono _ fun r _ => ?_
  rw [astray]
  split_ifs with typ
  · exact le_add_right (le_of_eq (by rw [decide_eq_true typ]))
  · exact le_add_self
theorem mid_split (hG : G.Ok) {A : Adversary G (Output G)} (link : Link A Done m n) (g : Oracles) :
    fixed g (middleGame A (cutOf (unbroken (Missed Done)))) true ≤
      1 * fixed g (middleGame A (allFail δ m n)) true + fixed g (middleGame A (astray δ)) true + 0 := by
  simp only [middleGame, fixed_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add, one_mul, add_zero]
  refine mean_mono _ fun r hr => ?_
  have reached := serve_reached g (A ()) _ Relation.ReflTransGen.refl r hr
  have L := link g r hr
  obtain ⟨o, w, s, l⟩ := r
  rw [cutOf]
  split_ifs with cut
  · rw [fixed_pure, PMF.pure_apply, if_neg nofun]; exact zero_le
  obtain ⟨un, split⟩ := not_or.1 cut
  obtain rfl : l = false := by simpa using un
  rw [fixed_unbroken]
  split_ifs with e
  swap; · exact zero_le
  obtain ⟨⟨done, unsigned⟩, whole⟩ := e
  by_cases typ : Atypical (fun _ => Typical) w
  · refine le_add_left (le_of_eq ?_)
    rw [astray, if_pos typ, fixed_pure, PMF.pure_apply, if_pos rfl]
  by_cases fit : ∃ x ∈ s.reports, (G.members x.2.committee).Nonempty ∧ ∃ k, s.Consistent (g (.a x.2.rho)) x.2 k ∧ Unfit δ (g (.a x.2.rho)) k
  · refine le_add_left (le_of_eq ?_)
    obtain ⟨x, hx, rest⟩ := fit
    rw [astray, if_neg typ, badKey, fixed_bind, fixed_reports, PMF.pure_bind, fixed_pure, PMF.pure_apply,
      if_pos (decide_eq_true ⟨rfl, split, _, List.mem_map_of_mem hx, rest⟩).symm]
  refine le_add_right (le_of_eq ?_)
  obtain ⟨count, outs, each⟩ := L rfl done
  have count' : n ≤ (entries (w, s, false)).length := by
    rw [length_triesOf hG reached rfl]
    refine count.trans_eq (List.countP_congr fun y _ => ?_)
    rcases y.1.1 with _ | ⟨S, key, K⟩ | _ <;> simp [IsBatch]
  rw [allFail, if_pos ⟨rfl, count'⟩, fixed_listFail g _ _ fun b hb => ?_,
    PMF.pure_apply, if_pos rfl]
  obtain ⟨no, hb⟩ := mem_triesOf.1 hb
  obtain ⟨-, isb, y, hy, bt⟩ := batchAt_spec hb
  obtain ⟨honest, r, hr, τ, mem, msg, key, told, least, stands⟩ := each no y.1 y.2 hy (by obtain ⟨S, key, K, e⟩ := isb; rw [← bt, e])
  obtain ⟨l, hl, sub⟩ := outs r hr
  exact msg ▸ entry_fails hG reached whole typ fit hb (bt ▸ honest) mem told least stands
    ⟨l, hl, fun ⟨u, hu, valid, k⟩ => unsigned ⟨u, sub hu, valid, k.trans key⟩⟩
theorem all_fail (hG : G.Ok) (pos : δ ≠ 0) (A : Adversary G α) (moves : Law.Calls (fun _ => true) (A ()) M) :
    lazy Ora.law (middleGame A (allFail δ m n)) (fun _ => none) true ≤ (δ + oldPoints ((1024 + 35) * M + 1 + 2)) ^ n := by
  set u : ℝ≥0∞ := δ + oldPoints ((1024 + 35) * M + 1 + 2) with hu
  by_cases big : 1 ≤ u
  · exact (PMF.coe_le_one _ _).trans (one_le_pow₀ big)
  have e : 1 - (1 - u) = u := ENNReal.sub_sub_cancel ENNReal.one_ne_top (not_le.1 big).le
  have pos : u ≠ 0 := fun z => pos (le_zero_iff.1 (z ▸ hu ▸ le_self_add))
  rw [← e]
  refine live_of_reads hG (reads hG) triesOf_init (Entry.fails δ m) (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero pos)
    (calls_fails δ m) A moves (fun z x T reach un size ξ hξ => e.symm ▸ fails_new hG reach un size hξ) _ fun o z T _ => ?_
  rw [allFail]
  split_ifs
  · exact le_rfl
  · rw [lazy_pure, PMF.pure_apply, if_neg nofun]
theorem unfit_rare (fit : FailsFit δ ε) :
    mean (unif Mat) (fun A => mean keyLaw fun k => ind (Unfit δ A k)) ≤ .ofReal Chain.eMatrix + ε := by
  refine le_trans (mean_mono _ fun A _ => ?_) ((mean_add ..).trans_le (add_le_add ((mean_chance _ _).trans_le Test.matrices) fit))
  refine le_trans (mean_mono _ fun k _ => (ind_mono fun ⟨p, n⟩ => ?_).trans (ind_or_le _ _)) (le_of_eq ((mean_add _ (fun _ => ind (∃ cls, ¬ Chain.Good cls A)) fun k => ind (Moulin.Proof.Passes Class.c32.row k ∧ ¬ FailsAt δ A k)).trans (by rw [mean_const])))
  by_cases good : Chain.Good .c32 A
  · exact .inr ⟨p, fun h => n ⟨good, h⟩⟩
  · exact .inl ⟨_, good⟩
/-- **The honest network signs.** A run is Done and gives no valid signature with chance at most the n-th power of the
chance for one batch, plus the chances of atypical dithers and of an unfit key, times the samplers' factor, plus the
errors of the check and of the key shares. -/
def Signs : Prop := ∀ (G : Setup) (A : Adversary G (Output G)) (Done : Output G → Prop) m (n M r r' : ℕ) (δ ε η : ℝ≥0∞), G.Ok → δ ≠ 0 →
  FailsFit δ ε → Rarely (G := G) (fun _ => Typical) η → Link A Done m n → Law.Calls (fun _ => true) (A ()) M →
  Law.Calls startsRun (A ()) r → Law.Calls opensKey (A ()) r' →
  ENNReal.ofReal ((game (outLast (Missed Done))).chance A) ≤ .ofReal (2 * checkError G + G.maxKeys / 2 ^ 146) + .ofReal (samplerFactor G) *
    ((δ + oldPoints (1059 * M + 3)) ^ n + r * (64 * η) +
      r' * (.ofReal Chain.eMatrix + ε + (1024 * M : ℕ) * .ofReal (1 / 2 ^ 251)))
theorem signs : Signs := fun G A Done m n M r r' δ ε η hG one fit rest link moves starts opens => by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have ch {α : Type} (last : α → State G → X Bool) (A : Adversary G α) :
      ENNReal.ofReal ((game last).chance A) = lazy Ora.law ((game last).play A) (fun _ => none) true := by
    have := chance_on Ora.law (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0)) (fun a z => last a z.2) A
    rw [← play_on] at this
    exact (congrArg ENNReal.ofReal this).trans (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _))
  have zero : lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 := by rw [lazy_pure, PMF.pure_apply, if_neg nofun]
  have f0 : 0 ≤ checkError G := by unfold checkError; positivity
  have a := lazy_le Ora.law _ _ _ 1 0 fun g => split_broken hG (Missed Done) g A
  have b := lazy_le Ora.law _ _ (pure false) _ _ fun g => (chain_last hG (last := unbroken (Missed Done)) (fun _ _ _ => rfl) g A).trans
    (add_le_add le_self_add le_rfl)
  have c := lazy_le Ora.law _ _ _ 1 0 (mid_split (δ := δ) hG link)
  have d := lazy_le Ora.law _ _ _ 1 0 (astray_split (δ := δ) A)
  rw [one_mul, add_zero] at a c d
  rw [zero, add_zero] at b
  have k : lazy Ora.law ((game inconsistent).play fun u => (fun _ => ()) <$> A u) (fun _ => none) true ≤ .ofReal (checkError G + G.maxKeys / 2 ^ 146) :=
    (ch _ _).symm.trans_le (ENNReal.ofReal_le_ofReal (keyConsistent G _ hG))
  have e : (G.maxRuns : ℝ≥0∞) / 2 ^ 336 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) ≤ .ofReal (checkError G) := by
    have h₁ (a b : ℕ) (h : a ≤ b) : (G.maxRuns : ℝ≥0∞) / 2 ^ b ≤ G.maxRuns / 2 ^ a := ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two h) _
    have h₂ : (G.maxRuns : ℝ≥0∞) / 2 ^ 335 + G.maxRuns / 2 ^ 169 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) ≤ .ofReal (checkError G) :=
      (ENNReal.ofReal_toReal (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top])).symm.trans_le (ENNReal.ofReal_le_ofReal (terms_le G.maxRuns))
    exact (add_le_add ((h₁ 335 336 (by omega)).trans le_self_add) le_rfl).trans h₂
  rw [ch, two_mul, add_assoc (checkError G), ENNReal.ofReal_add f0 (by positivity), add_comm, add_assoc]
  refine a.trans ((add_le_add (b.trans (add_le_add ?_ e)) k).trans_eq (add_assoc ..))
  gcongr
  refine c.trans ((add_le_add (all_fail hG one A moves) (d.trans (add_le_add (rest_starts hG rest A starts)
    (records_opens hG (unfit_rare fit) A moves opens)))).trans_eq rfl)
end MoulinHelped.Live
