import MoulinMajority.Sealed.Identify.Proof.SeatBase
/-! # What stays true of a process under all moves -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
section
variable (g : (x : Need G) → x.Ans) (level : List KeyInfo → ℕ → ℕ) (l : Shares G) (cn : Sessions.Coins G) {M : Memory G}
theorem send_calm {O Q : Type} {R : Q → Type} (t late) (a : Run G O O Q R β) (p) (e : a.wait = none) :
    (eval g (Sessions.send t late a p)).2.wait.isSome → (eval g (Sessions.send t late a p)).2.result = a.result := by
  cases p
  case send => unfold Sessions.send; dsimp only; split <;> simp only [eval_bind, eval_pure, implies_true]
  case done => intro u; change a.wait.isSome at u; rw [e] at u; cases u
  all_goals exact fun _ => rfl
theorem step_begin (t) : let M' := (eval g (Sessions.step (V := V) level j l cn M 0 (.inl (.other (.task t))))).2
    M'.phases = M.phases ∧ (M.batch.isSome → M'.batch.isSome) := by
  show (eval g (Sessions.begin t j l M)).2.phases = M.phases ∧ (_ → (eval g (Sessions.begin t j l M)).2.batch.isSome)
  unfold Sessions.begin
  refine iteInduction (motive := fun p => (eval g p : Out G × Memory G).2.phases = M.phases ∧ (M.batch.isSome → (eval g p : Out G × Memory G).2.batch.isSome))
    (fun _ => ?_) fun _ => ⟨rfl, id⟩
  simp only [eval_bind, eval_pure]; exact ⟨trivial, fun _ => rfl⟩
/-- A step of an online phase leaves the batch, and the load but for its pool. -/
theorem step_late (k x) : let M' := (eval g (Sessions.step (V := V) level j l cn M (k + 1) x)).2
    M'.batch = M.batch ∧ (M'.phases 0 = M.phases 0 ∨ ∃ b p q, M.phases 0 = some b ∧ b.result = some p ∧ M'.phases 0 = some { b with result := some q }) := by
  intro M'
  have same : (eval g (Sessions.idle M)).2.batch = M.batch ∧ ((eval g (Sessions.idle M)).2.phases 0 = M.phases 0 ∨
    ∃ b p q, M.phases 0 = some b ∧ b.result = some p ∧ (eval g (Sessions.idle M)).2.phases 0 = some { b with result := some q }) := ⟨rfl, .inl rfl⟩
  unfold M' Sessions.step
  split
  · omega
  · rename_i e _ _
    rcases hb : M.phases 0 with _ | b
    · exact ⟨rfl, .inl hb⟩
    dsimp only [Option.elim]; unfold Sessions.sign
    split
    · rename_i res
      split
      · simp only [eval_bind, eval_pure]
        exact ⟨trivial, .inr ⟨b, _, _, rfl, res, by rw [update_of_ne (Nat.succ_ne_zero _).symm, update_self]⟩⟩
      · exact hb ▸ same
    · exact hb ▸ same
  · split
    · exact same
    split
    · unfold Sessions.replyAfter; rw [eval_bind]
      split
      swap
      · exact same
      simp only [eval_bind, eval_pure]
      exact ⟨trivial, .inl (update_of_ne (Nat.succ_ne_zero _).symm ..)⟩
    · rw [if_neg (Nat.succ_ne_zero _)]; exact same
  · omega
  · exact same
/-- A reply to the load. -/
theorem step_load {b} (hb : M.phases 0 = some b) (r handed tags) : let M' := (eval g (Sessions.step (V := V) level j l cn M 0 (.inr (.reply r handed tags)))).2
    M'.batch = M.batch ∧ (M'.phases 0 = some b ∨ b.wait.isSome ∧ ∃ b', M'.phases 0 = some b' ∧ (b'.wait.isSome → b'.result = b.result)) := by
  intro M'
  rcases ba : M.batch with _ | a
  · have : M' = M := by unfold M' Sessions.step; rw [ba]; rfl
    rw [this]; exact ⟨ba, .inl hb⟩
  have e : M' = (eval g (if r.request.1 ≠ [] then Sessions.idle M else Sessions.replyAfter a.transcript.task M 0 b r handed tags)).2 := by
    unfold M' Sessions.step; rw [ba]; dsimp only; rw [hb]
  rw [e]
  split
  · exact ⟨ba, .inl hb⟩
  unfold Sessions.replyAfter; rw [eval_bind]
  split
  swap
  · exact ⟨ba, .inl hb⟩
  rename_i y hy
  simp only [eval_bind, eval_pure]
  refine ⟨ba, .inr ⟨?_, _, update_self .., ?_⟩⟩
  · unfold Sessions.hear at hy
    split at hy
    · rename_i u _; rw [u]; rfl
    · cases hy
  · rcases y with y | y
    · exact nofun
    · dsimp only [Sum.elim]; rw [eval_proceed]; exact send_calm _ _ _ _ _ rfl
/-- A reply before the commit point. -/
theorem step_early (hp : M.phases 0 = none) {a} (ba : M.batch = some a) (r handed tags) :
    let M' := (eval g (Sessions.step (V := V) level j l cn M 0 (.inr (.reply r handed tags)))).2
    M' = M ∨ M' = { M with batch := some { a with wait := none } } ∨ ∃ k s y, a.wait = some k ∧ a.log.head? = some (s, y) ∧
      let a' : Batch G := { a with
        transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none
        own := ⟨a.own.streams, a.transcript.task.receives a.transcript.past.length a.own.received handed,
          if a.transcript.past.length = 1 ∧ j ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then nth (cn j) else a.own.dither⟩ }
      ((∀ κ, k r (if s.spread then handed false else r.list) ≠ .done κ) ∧ M'.phases = M.phases ∧ M'.batch.isSome ∨
        M'.batch = some a' ∧ ∃ b, M'.phases 0 = some b ∧ (b.wait.isSome → b.result = none)) := by
  intro M'
  have e : M' = (eval g (if r.request.1 ≠ [] then Sessions.idle M else Sessions.replyBefore j l cn M a r handed tags)).2 := by
    unfold M' Sessions.step; rw [ba]; dsimp only; rw [hp]; rfl
  rw [e]
  split
  · exact .inl rfl
  unfold Sessions.replyBefore; dsimp only; rw [eval_bind]
  split
  · exact .inl rfl
  · exact .inr (.inl rfl)
  rename_i p hy
  obtain ⟨k, s, y, hw, hl, rfl⟩ : ∃ k s y, a.wait = some k ∧ a.log.head? = some (s, y) ∧ p = k r (if s.spread then handed false else r.list) := by
    unfold Sessions.hear at hy
    split at hy
    swap; · cases hy
    rename_i k s y u v
    refine ⟨k, s, y, u, v, ?_⟩
    rw [eval_bind, eval_pure] at hy
    have hy := Option.some.inj hy
    generalize (if s.spread = true then handed false else r.list) = l' at hy ⊢
    split at hy
    · cases hy
    · generalize Finset.min (α := Party G) _ = q at hy
      cases q
      · exact (Sum.inr.inj hy).symm
      · cases hy
  split
  · rename_i κ hκ
    unfold Sessions.commit; dsimp only
    split
    · refine .inr (.inr ⟨k, s, y, hw, hl, .inr ?_⟩)
      simp only [eval_bind, eval_pure]
      exact ⟨trivial, _, update_self .., by rw [eval_proceed]; exact send_calm _ _ _ _ _ rfl⟩
    · exact .inl rfl
  · rename_i n
    exact .inr (.inr ⟨k, s, y, hw, hl, .inl ⟨fun κ u => n κ u, by rw [eval_map], by rw [eval_map]; rfl⟩⟩)
end
/-- What an input makes of a process. -/
theorem take_cases (g : (x : Want G) → x.Ans) {l armed x y} {a b : Proc G} (e : eval g (a.take j D l armed x) = some (y, b)) :
    (a.depth = 0 ∨ a.waits) ∧ b = { a with live := false } ∨
    (a.depth = 0 ∧ ∃ n rid th, b = { a with rid := rid, first := th, th := th, memory := (eval n (Sessions.step (V := V) D.level j l 0 a.memory 0 (.inl (.other (.task a.t))))).2 }) ∨
    (a.waits ∧ ∃ n cn r handed tags th lv, b = { a with
      th := th, past := r :: a.past, live := lv, memory := (eval n (Sessions.step (V := V) D.level j l cn a.memory 0 (.inr (.reply r handed tags)))).2 }) ∨
    ∃ n k x ph, b = { a with memory := (eval n (Sessions.step (V := V) D.level j l 0 a.memory (k + 1) x)).2, phase := ph } := by
  unfold Proc.take at e
  split at e
  · cases e
  cases x <;> dsimp only at e
  · split at e
    swap; · cases e
    rename_i d
    unfold Proc.begin at e; rw [eval_bind] at e
    split at e
    · cases e; exact .inl ⟨.inl d, rfl⟩
    · simp only [eval_bind, eval_pure, Proc.inner, eval_via] at e; cases e; exact .inr (.inl ⟨d, _, _, _, rfl⟩)
  · split at e
    swap; · cases e
    rename_i wt
    unfold Proc.reply at e; dsimp only at e; rw [eval_bind] at e
    split at e
    · cases e; exact .inl ⟨.inr wt, rfl⟩
    have tail {P : Prop} (q : Steps G Bool) (f : Bool → Steps G (Option (Word G × Proc G))) (hf : ∀ v, eval g (f v) = some (y, b) → P) :
        eval g (q >>= f) = some (y, b) → P := fun v => hf _ (eval_bind .. ▸ v)
    split at e <;> refine tail _ _ (fun v e => ?_) e <;> split at e
    any_goals (cases e; exact .inl ⟨.inr wt, rfl⟩)
    all_goals
      simp only [eval_bind, Proc.inner, eval_via] at e
      refine .inr (.inr (.inl ⟨wt, ?_⟩))
      split at e
      · simp only [eval_bind, eval_pure] at e; cases e; exact ⟨_, _, _, _, _, _, _, rfl⟩
      · cases e; exact ⟨_, _, _, _, _, _, _, rfl⟩
      · split at e <;> cases e <;> exact ⟨_, _, _, _, _, _, _, rfl⟩
  · split at e
    swap; · cases e
    rename_i wt
    unfold Proc.handed at e; dsimp only at e; rw [eval_bind] at e; cases e; exact .inl ⟨.inr wt.1, rfl⟩
  · split at e
    swap; · cases e
    rename_i wt
    unfold Proc.stop at e; split at e
    · cases e
    · simp only [eval_bind] at e; cases e; exact .inl ⟨.inr wt, rfl⟩
  · split at e
    swap; · cases e
    unfold Proc.sign at e; split at e
    swap; · cases e
    simp only [eval_bind, eval_pure, Proc.inner, eval_via] at e
    split at e <;> cases e
    exact .inr (.inr (.inr ⟨_, _, _, _, rfl⟩))
  · unfold Proc.online at e; split at e
    swap; · cases e
    split at e
    swap; · cases e
    simp only [eval_bind, eval_pure, Proc.inner, eval_via] at e; cases e
    exact .inr (.inr (.inr ⟨_, _, _, _, rfl⟩))
theorem deep_iff {a : Proc G} : a.depth ≠ 0 ↔ a.memory.batch.isSome := by unfold Proc.depth; split <;> simp [*]
theorem step_some (g : (x : Need G) → x.Ans) (level l cn) {M : Memory G} (u : M.batch.isSome) (r handed tags) :
    (eval g (Sessions.step (V := V) level j l cn M 0 (.inr (.reply r handed tags)))).2.batch.isSome := by
  obtain ⟨a, ba⟩ := Option.isSome_iff_exists.1 u
  rcases hp : M.phases 0 with _ | b
  · rcases step_early (V := V) (j := j) g level l cn hp ba r handed tags with e | e | ⟨_, _, _, -, -, ⟨-, -, e⟩ | ⟨e, -⟩⟩
    exacts [by rw [e]; exact u, by rw [e]; rfl, e, by rw [e]; rfl]
  · rw [(step_load (V := V) (j := j) g level l cn hp r handed tags).1]; exact u
section
variable {g : (x : Want G) → x.Ans} {l : Shares G} {armed : List (Request (types G V))} {x : Input G V} {y : Word G} {a b : Proc G}
  (e : eval g (a.take j D l armed x) = some (y, b))
include e
theorem take_deep (d : a.depth ≠ 0) : b.depth ≠ 0 ∧ b.t = a.t ∧ b.rid = a.rid := by
  rcases take_cases g e with ⟨-, rfl⟩ | ⟨u, -⟩ | ⟨-, n, cn, r, hd, tg, th, lv, rfl⟩ | ⟨n, k, x, ph, rfl⟩
  · exact ⟨d, rfl, rfl⟩
  · exact (d u).elim
  · exact ⟨deep_iff.2 (step_some _ _ _ _ (deep_iff.1 d) ..), rfl, rfl⟩
  · exact ⟨deep_iff.2 (by dsimp only; rw [(step_late (V := V) (M := a.memory) (j := j) n D.level l 0 k x).1]; exact deep_iff.1 d), rfl, rfl⟩
theorem take_calm (u : ∀ c ∈ a.memory.phases 0, c.wait.isSome → c.result = none) : ∀ c ∈ b.memory.phases 0, c.wait.isSome → c.result = none := by
  rcases take_cases g e with ⟨-, rfl⟩ | ⟨-, n, rid, th, rfl⟩ | ⟨-, n, cn, r, hd, tg, th, lv, rfl⟩ | ⟨n, k, x, ph, rfl⟩
  · exact u
  · dsimp only; rw [(step_begin (V := V) (j := j) n D.level l 0 a.t).1]; exact u
  · dsimp only
    rcases hp : a.memory.phases 0 with _ | c₀
    · rcases ba : a.memory.batch with _ | a₀
      · rw [show (eval n (Sessions.step (V := V) D.level j l cn a.memory 0 (.inr (.reply r hd tg)))).2 = a.memory by unfold Sessions.step; rw [ba]; rfl, hp]; nofun
      rcases step_early (V := V) (j := j) n D.level l cn hp ba r hd tg with v | v | ⟨_, _, _, -, -, ⟨-, v, -⟩ | ⟨-, c, v, v'⟩⟩
      · rw [v, hp]; nofun
      · rw [v]; dsimp only; rw [hp]; nofun
      · rw [v, hp]; nofun
      · rw [v]; intro c' hc; cases hc; exact v'
    · rcases (step_load (V := V) (j := j) n D.level l cn hp r hd tg).2 with v | ⟨wt, c, v, v'⟩ <;> rw [v] <;> intro c' hc <;> cases hc
      exacts [u _ hp, fun s => (v' s).trans (u _ hp wt)]
  · dsimp only
    rcases (step_late (V := V) (M := a.memory) (j := j) n D.level l 0 k x).2 with v | ⟨c, p, q, hc, res, v⟩ <;> rw [v]
    · exact u
    · intro c' hc' wt; cases hc'; rw [u c hc wt] at res; cases res
theorem take_firm {th} (u : Firm th a) : Firm th b := by
  obtain ⟨live, eth, ba, c, hc, wt⟩ := u
  have nw : ¬ a.waits := by simp [Proc.waits, Option.mem_def.1 hc, wt]
  rcases take_cases g e with ⟨v | v, -⟩ | ⟨v, -⟩ | ⟨v, -⟩ | ⟨n, k, x, ph, rfl⟩
  exacts [(deep_iff.2 ba v).elim, (nw v).elim, (deep_iff.2 ba v).elim, (nw v).elim, by
    obtain ⟨s₁, s₂⟩ := step_late (V := V) (M := a.memory) (j := j) n D.level l 0 k x
    refine ⟨live, eth, s₁ ▸ ba, ?_⟩
    rcases s₂ with v | ⟨c', p, q, hc', -, v⟩
    · exact ⟨c, v.trans hc, wt⟩
    · cases hc'.symm.trans hc; exact ⟨_, v, wt⟩]
theorem take_near {rid salt r₃ o κ} (u : Near t j rid salt r₃ o κ a) : Near t j rid salt r₃ o κ b := by
  obtain ⟨et, er, ne, es, a₀, ba, tk, len, r3, own, st⟩ := u
  rcases take_cases g e with ⟨-, rfl⟩ | ⟨v, -⟩ | ⟨-, n, cn, r, hd, tg, th, lv, rfl⟩ | ⟨n, k, x, ph, rfl⟩
  · exact ⟨et, er, ne, es, a₀, ba, tk, len, r3, own, st⟩
  · exact (deep_iff.2 (by rw [Option.mem_def.1 ba]; rfl) v).elim
  · refine ⟨et, er, nofun, by rw [← es]; obtain ⟨r', p', ep⟩ := List.exists_cons_of_ne_nil ne; simp only [ep, List.getLastD_cons], ?_⟩
    dsimp only
    rcases st with ⟨hp, st⟩ | ⟨hp, st⟩
    · rcases step_early (V := V) (j := j) n D.level l cn hp ba r hd tg with v | v | ⟨k, s, y', hw, hl, v⟩
      · rw [v]; exact ⟨a₀, ba, tk, len, r3, own, .inl ⟨hp, st⟩⟩
      · rw [v]; exact ⟨_, rfl, tk, len, r3, own, .inl ⟨hp, nofun⟩⟩
      obtain ⟨s', y'', hl', sp, af, dn⟩ := st k hw
      cases hl.symm.trans hl'
      rcases v with ⟨no, -⟩ | ⟨v, c, hc, -⟩
      · rw [sp] at no; exact (no κ (dn r)).elim
      refine ⟨_, v, tk, by simp; omega, ?_, ?_, .inr ⟨by rw [hc]; rfl, ?_⟩⟩
      · have rp (k) (hk : k ≤ 7) : (⟨a₀.transcript.task, r :: a₀.transcript.past⟩ : Transcript G).reply k = a₀.transcript.reply k := by
          rw [Transcript.reply, Transcript.reply, List.reverse_cons, List.getD_append _ _ _ _ (by simp; omega)]
        rw [← r3, pinned, pinned, Identify.wordOf, Identify.wordOf, rp 3 (by omega), rp _ (by split_ifs <;> omega)]
      · have keep : a₀.transcript.task.receives a₀.transcript.past.length a₀.own.received hd = a₀.own.received := by
          unfold Task.receives; split_ifs with z z'
          · omega
          · rfl
          · funext b i x
            rw [if_neg]
            rw [Packed.place_high (show 11 ≤ a₀.transcript.past.length + 1 by omega), Packed.place_high (show 11 ≤ a₀.transcript.past.length + 2 by omega)]; omega
        rw [← own, keep, if_neg fun u => by omega]
      · rw [show (⟨a₀.transcript.task, r :: a₀.transcript.past⟩ : Transcript G).gots = a₀.transcript.gots ++ [(r, r.list)] by simp [Transcript.gots],
          PartySteps.after_append, af, PartySteps.after_fly_cons, PartySteps.after_nil, dn]
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hp
      obtain ⟨s₁, s₂⟩ := step_load (V := V) (j := j) n D.level l cn hc r hd tg
      refine ⟨a₀, s₁.trans ba, tk, len, r3, own, .inr ⟨?_, st⟩⟩
      rcases s₂ with v | ⟨-, _, v, -⟩ <;> rw [v] <;> rfl
  · obtain ⟨s₁, s₂⟩ := step_late (V := V) (M := a.memory) (j := j) n D.level l 0 k x
    refine ⟨et, er, ne, es, a₀, s₁.trans ba, tk, len, r3, own, ?_⟩
    dsimp only
    rcases s₂ with v | ⟨c, p, q, hc, -, v⟩ <;> rw [v]
    · exact st
    · exact .inr ⟨rfl, (st.resolve_left fun u => by rw [u.1] at hc; cases hc).2⟩
end
/-- A property of a process that each input keeps is steady. -/
theorem steady_proc {o : Table G} {p : ℕ} {P : Proc G → Prop} (hP : ∀ g l armed x y a b, eval g (Proc.take a j D l armed x) = some (y, b) → P a → P (aged a b)) :
    Steady o fun z : St D => ∃ a, proc z j p = some a ∧ P a := by
  refine ⟨fun x z ⟨a, ha, u⟩ => ?_, fun _ _ b => b⟩
  by_cases n : ∀ run y, x ≠ .step j run (.inr (.give p y))
  · exact ⟨a, does_keeps ha n, u⟩
  obtain e | ⟨i, run, y, rfl, -, e⟩ := does_cases (o := o) x z <;> rw [e]
  · exact ⟨a, ha, u⟩
  push Not at n
  obtain ⟨run', y', n⟩ := n
  cases n
  unfold proc at ha ⊢
  simp only [update_self, stepAt, Desk.step, ha, eval_bind]
  cases e' : eval (wants o j (z.1.state j).1) (a.take j D (z.1.state j).1.1 (z.1.state j).2.armed y') with
  | none => exact ⟨a, ha, u⟩
  | some r => exact ⟨_, update_self .., hP _ _ _ _ r.1 a r.2 e' u⟩
theorem deep_steady {o : Table G} {p} : Steady o (Deep (D := D) j p) := steady_proc fun _ _ _ _ _ _ _ e u => (take_deep e u).1
theorem born_steady {o : Table G} {p} : Steady o (Born (D := D) j p) := by
  refine ⟨fun x z ⟨a, ha, u⟩ => ?_, fun _ _ b => b⟩
  have grow : ∀ v ∈ z.1.log.events, v ∈ (does o x z).2.1.log.events := fun v mv => by
    obtain e | ⟨i, run, y, rfl, -, e⟩ := does_cases (o := o) x z <;> rw [e]
    exacts [mv, .tail _ mv]
  have old := u.imp_right fun u => And.intro u.1 (u.2.imp fun _ u => u.imp fun _ u => u.imp fun _ u => u.imp fun _ u => grow _ u)
  by_cases n : ∀ run y, x ≠ .step j run (.inr (.give p y))
  · exact ⟨a, does_keeps ha n, old⟩
  obtain e | ⟨i, run, y, rfl, -, e⟩ := does_cases (o := o) x z
  · rw [e]; exact ⟨a, ha, u⟩
  push Not at n
  obtain ⟨run', y', n⟩ := n
  cases n
  rw [e] at old ⊢
  unfold proc at ha
  unfold Born proc
  simp only [update_self, stepAt, Desk.step, ha, eval_bind] at old ⊢
  cases e' : eval (wants o j (z.1.state j).1) (a.take j D (z.1.state j).1.1 (z.1.state j).2.armed y') with
  | none => rw [e'] at old; exact ⟨a, ha, old⟩
  | some r =>
    rw [e'] at old
    refine ⟨_, update_self .., ?_⟩
    rcases old with ⟨d, ag⟩ | ⟨d, old⟩
    · by_cases d' : r.2.depth = 0
      · exact .inl ⟨d', if_pos d'⟩
      · refine .inr ⟨d', run, y', r.1, [], ?_⟩
        simp only [eval_pure, if_neg d', ag]; exact .head _
    · obtain ⟨d', e₁, e₂⟩ := take_deep (y := r.1) (b := r.2) e' d
      exact .inr ⟨d', by simpa only [e₁, e₂] using old⟩
theorem calm_steady {o : Table G} : Steady o (Unended (D := D)) := by
  refine ⟨fun x z u j p a ha => ?_, fun _ _ b => b⟩
  obtain e | ⟨i, run, y, rfl, -, e⟩ := does_cases (o := o) x z <;> rw [e] at ha
  · exact u j p a ha
  unfold proc at ha; dsimp only at ha
  by_cases v : j = i
  swap; · rw [update_of_ne v] at ha; exact u j p a ha
  subst v
  rw [update_self] at ha
  dsimp only [stepAt] at ha
  rcases y with y | ⟨q, t, s⟩ | ⟨q, q'⟩ | ⟨q, y⟩
  · cases y <;> exact u j p a ha
  · rw [Desk.step] at ha; split at ha
    · rw [eval_map] at ha
      by_cases c : p = q
      · subst c; simp only [update_self] at ha; cases ha; nofun
      · simp only [update_of_ne c] at ha; exact u j p a ha
    · exact u j p a ha
  · rw [Desk.step, eval_pure] at ha; dsimp only at ha; split at ha
    · by_cases c : p = q'
      · subst c; simp only [update_self] at ha; exact u j q a ha
      · simp only [update_of_ne c] at ha; exact u j p a ha
    · exact u j p a ha
  · rw [Desk.step] at ha; split at ha
    swap; · exact u j p a ha
    rename_i a₀ h₀
    rw [eval_bind] at ha; split at ha
    swap; · exact u j p a ha
    rename_i y' b e'
    by_cases c : p = q
    · subst c; simp only [eval_pure, update_self] at ha; cases ha; exact take_calm (b := b) e' (u j p a₀ h₀)
    · simp only [eval_pure, update_of_ne c] at ha; exact u j p a ha
theorem Steady.and {o : Table G} {P Q : St D → Prop} (u : Steady o P) (v : Steady o Q) : Steady o fun z => P z ∧ Q z :=
  ⟨fun x z a => ⟨u.1 x z a.1, v.1 x z a.2⟩, fun x z a => ⟨u.2 x z a.1, v.2 x z a.2⟩⟩
theorem Steady.all {o : Table G} {ι : Type} {s : ι → Prop} {P : ι → St D → Prop} (u : ∀ i, s i → Steady o (P i)) : Steady o fun z => ∀ i, s i → P i z :=
  ⟨fun x z a i hi => (u i hi).1 x z (a i hi), fun x z a i hi => (u i hi).2 x z (a i hi)⟩
theorem near_steady {o : Table G} {p rid salt r₃ u κ} : Steady o fun z : St D => ∃ a, proc z j p = some a ∧ Near t j rid salt r₃ u κ a :=
  steady_proc fun _ _ _ _ _ _ b e v => take_near (b := b) e v
theorem seat_steady {o : Table G} {p rid salt r₃ u κ th} :
    Steady o fun z : St D => ∃ a, proc z j p = some a ∧ Near t j rid salt r₃ u κ a ∧ Firm th a :=
  steady_proc fun _ _ _ _ _ _ b e v => ⟨take_near (b := b) e v.1, take_firm (b := b) e v.2⟩
theorem firm_steady {o : Table G} {p th} : Steady o fun z : St D => ∃ a, proc z j p = some a ∧ Firm th a :=
  steady_proc fun _ _ _ _ _ _ b e v => take_firm (b := b) e v
theorem placed_steady {L : Split.Trace G} (x : Label G) : Steady w.o fun z : St D => Placed w z L x := by
  rcases x with ⟨⟨t, c, key, got⟩ | ⟨t, c, p, part, ts, msg, got⟩, no, rid, salt⟩
  · have one {z z' : St D} (k : ∀ P : St D → Prop, Steady w.o P → P z → P z') (u : Placed w z L (.load t c key got, no, rid, salt)) :
        Placed w z' L (.load t c key got, no, rid, salt) := fun p hp =>
      let ⟨ok, κ, r, o, a₁, a₂⟩ := u p hp; ⟨ok, κ, r, o, a₁, fun j hj => k _ near_steady (a₂ j hj)⟩
    exact ⟨fun x z => one fun _ s => s.1 x z, fun x z => one fun _ s => s.2 x z⟩
  have one {z z' : St D} (k : ∀ P : St D → Prop, Steady w.o P → P z → P z') (u : Placed w z L (.phase t c p part ts msg got, no, rid, salt)) :
      Placed w z' L (.phase t c p part ts msg got, no, rid, salt) := by
    obtain ⟨⟨S, K, ht⟩, ok, kept, sh, im, κ, th, r, o, a₁, a₂, a₃⟩ := u
    exact ⟨⟨S, K, ht⟩, ok, kept, sh, im, κ, th, r, o, a₁, a₂, fun j hj => ⟨k _ born_steady (a₃ j hj).1, k _ seat_steady (a₃ j hj).2⟩⟩
  exact ⟨fun x z => one fun _ s => s.1 x z, fun x z => one fun _ s => s.2 x z⟩
theorem Placed.mono {L L' : Split.Trace G} {x : Label G} (u : Placed w z L x) (e : L ⊆ L') : Placed w z L' x := by
  rcases x with ⟨_ | ⟨t, c, p, part, ts, msg, got⟩, no, rid, salt⟩
  · exact u
  · obtain ⟨a, b, c, ⟨x, mx, d⟩, f⟩ := u; exact ⟨a, b, c, ⟨x, e mx, d⟩, f⟩
end MoulinMajority.Sealed.Identify.Sure
