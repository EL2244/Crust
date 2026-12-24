import Common.Tools.Mean
import MoulinHelped.Adaptive.Witness.Tie.Online
/-! # The copy after the commit point -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} {α α' β β' H H' O O' Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

/-- Two programs on the oracles make the same calls and the same draws up to a translation, and f translates their results. -/
inductive Like (f : β → β') : X β → X β' → Prop
  | ret (a) : Like f (.ret a) (.ret (f a))
  | draw {γ γ' : Type} (e : γ → γ') (p : PMF γ) {k k'} : (∀ b, Like f (k b) (k' (e b))) → Like f (.draw p k) (.draw (p.map e) k')
  | ask (x) {k k'} : (∀ y, Like f (k y) (k' y)) → Like f (.ask x k) (.ask x k')
namespace Like
variable {f : β → β'} {g : α → α'}
theorem pure {a b} (h : f a = b) : Like f (Pure.pure a) (Pure.pure b) := h ▸ .ret a
theorem refl : ∀ p : X β, Like id p p
  | .ret a => .ret a
  | .draw p k => by simpa only [PMF.map_id] using Like.draw id p (k' := k) fun b => refl (k b)
  | .ask x k => .ask x fun y => refl (k y)
theorem bind {p p'} {k : α → X β} {k' : α' → X β'} (hp : Like g p p') (hk : ∀ a, Like f (k a) (k' (g a))) : Like f (p >>= k) (p' >>= k') := by
  induction hp with
  | ret a => exact hk a
  | draw e p _ ih => exact .draw e p ih
  | ask x _ ih => exact .ask x ih
theorem map {p p'} {k : α → β} {k' : α' → β'} (hp : Like g p p') (hk : ∀ a, f (k a) = k' (g a)) : Like f (k <$> p) (k' <$> p') :=
  hp.bind fun a => pure (hk a)
theorem ite {c c' : Prop} [Decidable c] [Decidable c'] {p p' q q'} (h : c ↔ c') (hp : Like f p p') (hq : Like f q q') :
    Like f (if c then p else q) (if c' then p' else q') := by
  by_cases e : c
  · rwa [if_pos e, if_pos (h.1 e)]
  · rwa [if_neg e, if_neg fun x => e (h.2 x)]
theorem fixed {p p'} (h : Like f p p') (t : (z : Ora) → z.Ans) : fixed t p' = (fixed t p).map f := by
  induction h with
  | ret a => exact (PMF.pure_map _ _).symm
  | draw e p _ ih => simp only [Common.fixed, PMF.bind_map, PMF.map_bind, comp_def, ih]
  | ask x _ ih => exact ih _
theorem lazy {p p'} (h : Like f p p') (ν) : ∀ T, lazy ν p' T = (lazy ν p T).map f := by
  induction h with
  | ret a => exact fun _ => (PMF.pure_map _ _).symm
  | draw e p _ ih => intro T; simp only [Common.lazy, PMF.bind_map, PMF.map_bind, comp_def, ih]
  | ask x _ ih => intro T; simp only [Common.lazy]; cases T x <;> simp only [PMF.map_bind, ih]
end Like

theorem lookup_up {κ κ' : Type} [BEq κ] [LawfulBEq κ] [BEq κ'] [LawfulBEq κ'] {f : κ → κ'} (hf : ∀ {a b}, f a = f b ↔ a = b) (g : β → β') (a : κ) :
    ∀ l : List (κ × β), (l.map fun y => (f y.1, g y.2)).lookup (f a) = (l.lookup a).map g
  | [] => rfl
  | (b, v) :: l => by
    by_cases h : a = b
    · subst h; simp
    · have h' : (f a == f b) = false := by simpa [hf] using h
      have h'' : (a == b) = false := by simpa using h
      simp only [List.map_cons, List.lookup_cons, h', h'', lookup_up hf g a l]
theorem idxOf_up {κ κ' : Type} [BEq κ] [LawfulBEq κ] [BEq κ'] [LawfulBEq κ'] {f : κ → κ'} (hf : ∀ {a b}, f a = f b ↔ a = b) (a : κ) :
    ∀ l : List κ, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    have : (f b == f a) = (b == a) := by rw [Bool.eq_iff_iff]; simp [hf]
    simp only [List.map_cons, List.idxOf_cons, this, idxOf_up hf a l]
theorem like_unif [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) : Like e (sample (unif α)) (sample (unif β)) :=
  unif_map_equiv e ▸ .draw e _ fun b => .ret b

/-! ## Transcripts and runs -/
variable (d : MoulinHelped.Transcript (G.static C))
@[simp] theorem up_task : d.up.task = d.task.up := rfl
@[simp] theorem up_past : d.up.past = d.past.map (·.up) := rfl
theorem up_reply (n) : d.up.reply n = (d.reply n).up := by
  simp only [Transcript.reply, MoulinHelped.Transcript.reply, up_past, ← List.map_reverse, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases d.past.reverse[n - 1]? <;> rfl
theorem up_after : d.up.afterCommit = d.afterCommit.up := by
  simp only [Transcript.afterCommit, MoulinHelped.Transcript.afterCommit, up_task, up_slots, up_reply, up_afterCommit, up_past]
  split_ifs
  · rfl
  · simp only [MoulinHelped.Transcript.up, List.map_reverse, List.map_append, List.map_cons, List.map_take, List.map_drop]
theorem up_sid : d.up.sid = d.sid.map upSid := by
  simp only [Transcript.sid, MoulinHelped.Transcript.sid, up_past, List.getLast?_map, Option.map_map, up_task, up_parties, up_receivers]; rfl
section
variable {h : H → H'} {e : O' → O} {q : Q → Q'} {r : ∀ x, R' (q x) → R x} {f : β → β'} (a : MoulinHelped.Run (G.static C) H O Q R β)
theorem up_send (s b k tags) : (a.up h e q r f).send (s.up e) b.up (fun y l => (k (y.down C) l).up e q r f) (tags.map upTag) =
    ((a.send s b k tags).1.up h e q r f, (a.send s b k tags).2.map upTag) := by
  simp only [Run.send, MoulinHelped.Run.send, apply_ite (List.map upTag)]; rfl
variable [Bad] (hC : G.corrupt = C)
include hC
theorem up_take (tags) {x x' : Party G → Prop} (hx : ∀ j, x' j ↔ x j) (y p) : (a.up h e q r f).take (tags.map upTag) x' y.up p.up =
    (a.take tags x y p).map (Sum.map (·.up) (·.up e q r f)) := by
  obtain rfl : x' = x := funext fun j => propext (hx j)
  obtain ⟨i, d, o, log, wait, res⟩ := a
  rcases wait with _ | k
  · rfl
  rcases log with _ | ⟨⟨s, b⟩, log⟩
  · rfl
  simp only [Run.take, MoulinHelped.Run.take, MoulinHelped.Run.up, hC, Option.map_some, List.map_cons, List.head?_cons, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, List.forall_mem_map, upTag, transcript_up_inj, apply_ite (Sum.map _ _)]
  refine congrArg some (ite_congr rfl (fun _ => rfl) fun _ => ?_)
  have z (o o' : Option (Party G)) (e : o = o') {A B} {u : A} {v} {u' : B} {v'} (F : A → B) (e₁ : F u = u') (e₂ : ∀ j, F (v j) = v' j) :
      o.elim u' v' = F (o'.elim u v) := by subst e e₁; cases o; exacts [rfl, (e₂ _).symm]
  exact z _ _ rfl _ rfl fun _ => rfl
theorem up_leader (t : MoulinHelped.Task (G.static C)) (j) : t.up.IsLeader j ↔ t.IsLeader j := by
  simp only [Task.IsLeader, up_holders, hC]; rfl
theorem up_spender (t : MoulinHelped.Task (G.static C)) (j) : t.up.IsSpender j ↔ t.IsSpender j := by
  simp only [Task.IsSpender, up_signers, hC]; rfl
end

/-! ## The state after the commit point -/
def upAns : (x : MoulinHelped.Ask) → x.Ans → x.up.Ans
  | .matrix _, y | .weights .., y | .spend .., y | .offsets .., y | .store .., y | .report _, y => y
theorem ans_down_up (x : MoulinHelped.Ask) (y) : downAns x (upAns x y) = y := by cases x <;> rfl
theorem up_serve (s : MoulinHelped.State (G.static C)) (a) : ∀ x, Like (fun y => (upAns x y.1, y.2.up)) (s.serve a x) (s.up.serve (upOnline a) x.up)
  | .matrix _ | .weights .. | .spend .. | .offsets .. => (Like.refl _).map fun _ => rfl
  | .store .. => .pure (by simp only [upOnline, MoulinHelped.Run.up, shares_down_up]; rfl)
  | .report _ => .pure rfl
/-- A reply with the state. -/
abbrev upSaid (y : MoulinHelped.Response (G.static C) × MoulinHelped.State (G.static C)) : Response G × State G := (y.1.up, y.2.up)
theorem up_single (x : MoulinHelped.Output) (v : Vals) : Pi.single x.up v = upShares (Pi.single x v) := by
  funext y
  by_cases h : y = x.up
  · subst h; simp [upShares]
  · rw [Pi.single_eq_of_ne h, upShares, Pi.single_eq_of_ne fun e => h (by rw [← e, output_up_down])]
theorem up_update (o : MoulinHelped.OutputShares) (x : MoulinHelped.Output) (v : Vals) : update (upShares o) x.up v = upShares (update o x v) := by
  funext y
  by_cases h : y = x.up
  · subst h; simp [upShares]
  · rw [update_of_ne h, upShares, upShares, update_of_ne fun e => h (by rw [← e, output_up_down])]
theorem up_ready (a : MoulinHelped.OnlineRun (G.static C)) (b) : (upOnline a).ready (b.map (·.up)) = upOnline (a.ready b) := by
  rcases b with _ | p
  · rfl
  · simp only [OnlineRun.ready, MoulinHelped.OnlineRun.ready, upOnline, MoulinHelped.Run.up, Option.map_some, Option.elim_some, up_task, up_depositShare,
      shares_down_up, ← up_update]
    rfl
theorem up_deposit (a : MoulinHelped.OnlineRun (G.static C)) (b) : (upOnline a).deposit (b.map (·.up)) = (a.deposit b).up := by
  simp only [OnlineRun.deposit, MoulinHelped.OnlineRun.deposit, up_ready, Option.isSome_map, apply_ite MoulinHelped.Response.up]
  exact ite_congr (by simp only [upOnline, MoulinHelped.Run.up, up_task, up_signers]) (fun _ => rfl) fun _ => rfl
theorem up_settle [Bad] (c) : ∀ (p : MoulinHelped.PostCommit (G.static C) (Option MoulinHelped.ReadyBatch)) s,
    Like upSaid (MoulinHelped.State.settle MoulinHelped.realHooks c p s) (State.settle realHooks c (upPost (Option.map (·.up)) p) s.up)
  | .fail, _ => .pure rfl
  | .done b, s => .pure (by
      refine Prod.ext ?_ ?_
      · simp only [up_runs, List.getElem?_map]
        cases s.runs[c]?
        exacts [rfl, (up_deposit _ _).symm]
      simp only [MoulinHelped.State.up, State.mk.injEq, and_true]
      refine List.ext_getElem? fun n => ?_
      simp only [List.getElem?_map, List.getElem?_modify]
      split_ifs <;> cases s.runs[n]? <;> first | rfl | exact congrArg some (up_ready _ _).symm)
  | .ask x k, s => by
    simp only [MoulinHelped.State.settle, MoulinHelped.PartySteps.up, State.settle, up_runs, List.getElem?_map]
    cases s.runs[c]? with
    | none => exact .pure rfl
    | some a => exact (up_serve s a x).bind fun y => by simpa only [ans_down_up] using up_settle c (k y.1) y.2
  | .send m k, s => by
    simp only [MoulinHelped.State.settle, MoulinHelped.PartySteps.up, State.settle, up_runs, List.getElem?_map]
    cases e : s.runs[c]? with
    | none => exact .pure rfl
    | some a =>
      refine .pure ?_
      have b : (m.up downShares).body (upOnline a).own.2 = (m.body a.own.2).up := by simp only [upOnline, MoulinHelped.Run.up, MoulinHelped.Outgoing.up, shares_down_up]
      simp only [up_runs, List.getElem?_map, e, Option.map_some, Option.getD_some, b, up_tags]
      rw [upOnline, up_send]
      simp only [upSaid, MoulinHelped.State.up, List.map_set]; rfl
theorem up_settle' [Bad] {c c' p p'} {s : MoulinHelped.State (G.static C)} {s'} (hc : c = c') (hp : upPost (Option.map (·.up)) p = p') (hs : s.up = s') :
    Like upSaid (MoulinHelped.State.settle MoulinHelped.realHooks c p s) (State.settle realHooks c' p' s') := hc ▸ hp ▸ hs ▸ up_settle c p s
theorem up_share (s : MoulinHelped.State (G.static C)) (t j) : s.up.share t.up j = s.share t j := by
  cases t <;> simp only [State.share, MoulinHelped.State.share, MoulinHelped.Task.up, up_stored, List.find?_map, Option.map_map, comp_def, key_up_inj] <;> rfl
variable [Bad] (hC : G.corrupt = C)
include hC
theorem up_enter (e : MoulinHelped.Entry (G.static C)) (s) : Like upSaid (MoulinHelped.State.enter MoulinHelped.realHooks e s) (State.enter realHooks e.up s.up) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  have fin (own : MoulinHelped.OutputShares) (p) {own' p'} (h : upShares own = own') (h' : upPost (Option.map (·.up)) p = p') : Like upSaid
      (MoulinHelped.State.settle MoulinHelped.realHooks s.runs.length p { s with runs := s.runs ++ [⟨j, ⟨t, past⟩, (no, own), [], none, none⟩] })
      (State.settle realHooks s.up.runs.length p' { s.up with runs := s.up.runs ++ [⟨j, MoulinHelped.Transcript.up ⟨t, past⟩, (no, own'), [], none, none⟩] }) := by
    subst h
    exact up_settle' (List.length_map _).symm h' (by simp only [MoulinHelped.State.up, List.map_append]; rfl)
  cases t with
  | keygen ρ =>
    refine ((Like.refl drawWideMask).map (f := fun y => (upShares y.1, upPost (Option.map (·.up)) y.2)) fun w => ?_).bind fun y => fin y.1 y.2 rfl rfl
    refine Prod.ext ?_ (steps_map ((up_keygenFinish _ _ _ _ _).trans ?_) fun _ => rfl)
    · exact congrArg (upShares out + ·) (up_single .wideMask w).symm
    · rw [show MoulinHelped.Entry.up _ = ⟨_, _, _, _, _, _⟩ from rfl, up_reply]; rfl
  | batch S key K =>
    refine fin _ _ ?_ (steps_map ((up_openMaskedKey _ _ _ _ _).trans ?_) fun _ => rfl)
    · rw [← up_update, ← up_share]; rfl
    · rw [show MoulinHelped.Entry.up _ = ⟨_, _, _, _, _, _⟩ from rfl, up_reply]; rfl
  | reshare S key ρ =>
    refine fin _ _ ?_ (steps_map (up_resharing _ _ _ _ _) fun _ => rfl)
    rw [← up_share]; funext x
    by_cases h : j ∈ S <;> cases x <;> simp [upShares, Output.down, MoulinHelped.Entry.up, h]
omit [Bad] hC in
theorem up_last (s : MoulinHelped.State (G.static C)) (a) : s.up.last (upOnline a) = s.last a := by
  have := lookup_up (f := fun y : Party G × MoulinHelped.Transcript (G.static C) => (y.1, y.2.up)) (by simp [Prod.ext_iff]) id
    (a.party, ⟨a.transcript.task, a.transcript.past.tail⟩) s.fast.marks
  simp only [Option.map_id, id, MoulinHelped.Transcript.up, List.map_tail] at this
  exact congrArg (·.getD 0) this
theorem up_underPad (a) (f : MoulinHelped.Outgoing (G.static C) MoulinHelped.OutputShares) (x s) :
    Like (fun y => (y.1, y.2.up)) (MoulinHelped.State.padded a f x s) (State.padded (upOnline a) (f.up downShares) x s.up) := by
  unfold MoulinHelped.State.padded State.padded
  refine Like.ite (by rw [up_last]; rfl) (Like.bind (g := id) ?_ fun v => .pure ?_) (.pure rfl)
  · rw [show s.up.fast.pads.lookup (upOnline a).transcript = _ from lookup_up transcript_up_inj id a.transcript s.fast.pads]
    cases s.fast.pads.lookup a.transcript with
    | some v => exact .pure rfl
    | none =>
      refine Like.map (g := upTable) (@like_unif _ _ (_) (_) (_) (_) ⟨upTable, downTable C, table_down_up, table_up_down⟩) fun π => ?_
      simp only [upOnline, MoulinHelped.Run.up, up_task, up_signers, hC]; rfl
  · simp only [upOnline, MoulinHelped.Run.up, up_task, up_additiveShares, MoulinHelped.Outgoing.up, shares_down_up]; rfl
theorem up_fastSettle (c x) : ∀ (p : MoulinHelped.PostCommit (G.static C) Unit) s,
    Like upSaid (MoulinHelped.State.fastSettle MoulinHelped.realHooks c x p s) (State.fastSettle realHooks c x (upPost id p) s.up)
  | .fail, _ | .done _, _ => .pure rfl
  | .ask z k, s => by
    simp only [MoulinHelped.State.fastSettle, MoulinHelped.PartySteps.up, State.fastSettle, up_runs, List.getElem?_map]
    cases s.runs[c]? with
    | none => exact .pure rfl
    | some a => exact (up_serve s a z).bind fun y => by simpa only [ans_down_up] using up_fastSettle c x (k y.1) y.2
  | .send f k, s => by
    simp only [MoulinHelped.State.fastSettle, MoulinHelped.PartySteps.up, State.fastSettle, up_runs, List.getElem?_map]
    cases s.runs[c]? with
    | none => exact .pure rfl
    | some a => exact (up_underPad hC a f x s).map fun y => by simp only [upSaid, MoulinHelped.State.up, List.map_set]; rfl
theorem up_fastSettle' {c c' x p p'} {s : MoulinHelped.State (G.static C)} {s'} (hc : c = c') (hp : upPost id p = p') (hs : s.up = s') :
    Like upSaid (MoulinHelped.State.fastSettle MoulinHelped.realHooks c x p s) (State.fastSettle realHooks c' x p' s') :=
  hc ▸ hp ▸ hs ▸ up_fastSettle hC c x p s
omit hC in
theorem up_peek (a) (s : MoulinHelped.State (G.static C)) : ∀ p : MoulinHelped.PostCommit (G.static C) Unit,
    Like (·.up) (MoulinHelped.State.peek MoulinHelped.realHooks a s p) (State.peek realHooks (upOnline a) s.up (upPost id p))
  | .fail | .done _ | .send .. => .pure rfl
  | .ask z k => (up_serve s a z).bind fun y => by simpa only [ans_down_up] using up_peek a s (k y.1)
omit [Bad] hC in
theorem up_wait (s : MoulinHelped.State (G.static C)) (c) :
    s.up.fast.waits.lookup c = (s.fast.waits.lookup c).map fun k r l => upPost id (k (r.down C) l) :=
  lookup_up (f := id) .rfl (fun (k : MoulinHelped.Broadcast (G.static C) → _ → MoulinHelped.PostCommit _ Unit) (r : Broadcast G) l => upPost id (k (r.down C) l)) c _
theorem up_online (s : MoulinHelped.State (G.static C)) : ∀ x, Like (fun y => (upReply (.online x) y.1, y.2.up))
    (MoulinHelped.State.answer MoulinHelped.realHooks x s) (State.answer realHooks x.up s.up)
  | .ora z => (Like.refl _).map fun _ => rfl
  | .look => .pure (by
      simp only [upReply, up_tags, up_runs, up_stored, List.map_map, comp_def, upOnline, MoulinHelped.Run.up, List.head?_map]
      congr 4; funext a; cases a.log.head? <;> rfl)
  | .next c r p => by
    simp only [MoulinHelped.State.answer, MoulinHelped.OnlineMove.up, State.answer, up_runs, List.getElem?_map]
    cases s.runs[c]? with
    | none => exact .pure rfl
    | some a =>
      simp only [Option.map_some, up_tags, upOnline, up_take a hC s.tags (x := fun _ => False) fun _ => .rfl]
      rcases a.take s.tags _ r p with _ | x | k
      · exact .pure rfl
      · exact .pure (by simp only [MoulinHelped.State.up, List.map_set]; rfl)
      · exact up_settle' rfl rfl (by simp only [MoulinHelped.State.up, List.map_set]; rfl)
  | .sign c ts m => by
    simp only [MoulinHelped.State.answer, MoulinHelped.OnlineMove.up, State.answer, up_runs, List.getElem?_map]
    rcases s.runs[c]? with _ | ⟨j, d, own, log, wait, _ | _ | pool⟩
    iterate 3 exact .pure rfl
    simp only [Option.map_some, upOnline, MoulinHelped.Run.up, up_task, up_spender hC, up_spent]
    refine Like.ite .rfl ?_ (.pure rfl)
    refine up_settle' (List.length_map _).symm (steps_map (up_signing ..) fun _ => rfl) ?_
    simp only [MoulinHelped.State.up, List.map_set, List.map_append]; rfl
  | .fastSign c ts m x => by
    simp only [MoulinHelped.State.answer, MoulinHelped.OnlineMove.up, State.answer, up_runs, List.getElem?_map]
    rcases s.runs[c]? with _ | ⟨j, d, own, log, wait, _ | _ | pool⟩
    iterate 3 exact .pure rfl
    simp only [Option.map_some, upOnline, MoulinHelped.Run.up, up_task, up_spender hC, up_spent, up_signers]
    refine Like.ite .rfl ?_ (.pure rfl)
    refine up_fastSettle' hC (List.length_map _).symm (up_fastSigning ..) ?_
    simp only [MoulinHelped.State.up, List.map_set, List.map_append]; rfl
  | .fastNext c r x => by
    simp only [MoulinHelped.State.answer, MoulinHelped.OnlineMove.up, State.answer, up_runs, List.getElem?_map, up_wait]
    rcases s.runs[c]? with _ | a <;> rcases s.fast.waits.lookup c with _ | k
    iterate 3 exact .pure rfl
    refine up_fastSettle' hC rfl rfl ?_
    simp only [MoulinHelped.State.up, MoulinHelped.FastState.up, List.map_set, List.filter_map]; rfl
  | .peek c r => by
    simp only [MoulinHelped.State.answer, MoulinHelped.OnlineMove.up, State.answer, up_runs, List.getElem?_map, up_wait]
    rcases s.runs[c]? with _ | a <;> rcases s.fast.waits.lookup c with _ | k
    iterate 3 exact .pure rfl
    exact (up_peek a s _).map fun _ => rfl
end MoulinHelped.Adaptive
