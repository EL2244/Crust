import MoulinMajority.Threshold.Signs
import MoulinMajority.Threshold.Proof.Back
/-! # Each message that the resource holds as sent is an output in the log -/
open MoulinMajority.ByteMove.Tie
noncomputable section
namespace MoulinMajority.Lineage
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals.Core MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Linking.Mch
open MoulinMajority.Approvals (Does Flew)
open Common.Hop (leaves_bind leaves_map)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {o : Oracles} {z z' : GameState G} {s : State G} {K : Party G → Message G → Prop}

def Known (K : Party G → Message G → Prop) (s : State G) : Prop := ∀ a ∈ s.runs, ∀ y ∈ a.log, K a.party y.2
abbrev Also (K : Party G → Message G → Prop) (j : Party G) (y : Response G) : Party G → Message G → Prop := fun i b => K i b ∨ i = j ∧ y = .sent b
theorem Known.also (h : Known K s) (j y) : Known (Also K j y) s := fun a m y u => .inl (h a m y u)
theorem settle_known (wide : Bool → X Vals) {c : ℕ} {p : PostCommit G (Option ReadyBatch)} {a : OnlineRun G} (h : s.runs[c]? = some a) (ok : Known K s) :
    Leaves (fun r => Known (Also K a.party r.1) r.2) (State.settle (hooks wide) c p s) := by
  have A := ok a (List.mem_of_getElem? h)
  induction p generalizing s with
  | done x =>
    intro b m
    change b ∈ s.runs.modify c _ at m
    rw [List.modify_eq_set_getElem?, h] at m
    exact (List.mem_or_eq_of_mem_set m).elim (ok.also _ _ b) fun e => e ▸ fun y u => .inl (A y u)
  | fail => exact ok.also _ _
  | send m k ih =>
    simp only [State.settle, h, Option.elim, pure_bind, Option.getD_some]
    refine fun b u => (List.mem_or_eq_of_mem_set u).elim (ok.also _ _ b) fun e y u => ?_
    subst e
    exact (List.mem_cons.1 u).elim (fun e => .inr ⟨rfl, by rw [e]⟩) fun u => .inl (A y u)
  | ask x k ih =>
    simp only [State.settle, h, Option.elim]
    exact leaves_bind (p := s.serve a x) (serve_leaves s a x) fun r ⟨e₁, _⟩ => ih r.1 (e₁ ▸ h) (fun b m => ok b (e₁ ▸ m))
theorem known_next {e r p y j} (d : Does o (.online (.next e r p)) z y z') (at' : ∀ a ∈ z.2.runs[e]?, a.party = j) (ok : Known K z.2) :
    Known (Also K j y) z'.2 := by
  refine (does_after (U := fun r => Known (Also K j r.1) r.2) d (of_leaves o ?_)).2
  rcases ha : z.2.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact ok.also _ _
  rcases hu : a.take z.2.tags (fun _ => False) r p with _ | u <;> simp only [State.answer, ha, hu]
  · exact ok.also _ _
  have ok₁ : Known K { z.2 with runs := z.2.runs.set e { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } := fun b m =>
    (List.mem_or_eq_of_mem_set m).elim (ok b) fun c => c ▸ ok a (List.mem_of_getElem? ha)
  cases at' a ha
  rcases u with x | q
  · exact ok₁.also _ _
  · exact settle_known _ (a := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ })
      (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) ok₁
theorem known_wave {e ts m y j} (d : Does o (.online (.sign e ts m)) z y z') (at' : ∀ a ∈ z.2.runs[e]?, a.party = j) (ok : Known K z.2) :
    Known (Also K j y) z'.2 := by
  refine (does_after (U := fun r => Known (Also K j r.1) r.2) d (of_leaves o ?_)).2
  rcases ha : z.2.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact ok.also _ _
  rcases hp : a.result with _ | _ | pool <;> simp only [State.answer, ha, hp]
  iterate 2 exact ok.also _ _
  generalize (z.2.attemptsSpent + if a.transcript.task.IsLeader a.party then ts.length else 0) = met
  split_ifs
  swap; · exact ok.also _ _
  cases at' a ha
  refine settle_known (fun _ => drawWideMask) (a := ⟨a.party, ⟨a.transcript.task, { request := (ts, m) } :: a.transcript.past⟩, a.own, [], none, none⟩)
    (by rw [← List.length_set (as := z.2.runs) (i := e)]; exact List.getElem?_concat_length) fun b u => ?_
  rcases List.mem_append.1 u with u | u
  · exact (List.mem_or_eq_of_mem_set u).elim (ok b) fun c => c ▸ ok a (List.mem_of_getElem? ha)
  · rw [List.mem_singleton.1 u]; exact nofun
theorem enter_known (e : Entry G) (s : State G) (ok : Known K s) : Leaves (fun r => Known (Also K e.party r.1) r.2) (State.enter realHooks e s) := by
  unfold State.enter
  have go (r : OutputShares × PostCommit G (Option ReadyBatch)) : Leaves (fun r => Known (Also K e.party r.1) r.2) (State.settle realHooks s.runs.length r.2
      { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, r.1), [], none, none⟩] }) :=
    settle_known (fun _ => drawWideMask) (a := ⟨e.party, e.transcript, (e.runNo, r.1), [], none, none⟩) (by simp)
      fun b m => (List.mem_append.1 m).elim (ok b) fun m => List.mem_singleton.1 m ▸ nofun
  dsimp only
  split
  exacts [leaves_bind (Hop.leaves_true _) fun r _ => go r, go (_, _), go (_, _)]
theorem known_reply {e r p y j} (d : Does o (.reply e r p) z y z') (at' : ∀ a ∈ z.1.runs[e]?, a.party = j) (ok : Known K z.2) :
    Known (Also K j y) z'.2 := by
  obtain ⟨w, s⟩ := z
  refine does_at (U := fun x => Known (Also K j x.1.1) x.2) d ?_
  rcases hh : w.hears e r p with _ | y
  · rw [answer_reply_none _ _ _ hh]; exact at_pure (ok.also _ _)
  obtain ⟨a, ha, ⟨x, rfl, -⟩ | ⟨k, m, b, l, -, -, rfl, -⟩⟩ := Approvals.Core.hears_some hh
  · rw [answer_reply_word _ _ _ ha hh]; exact at_pure (ok.also _ _)
  rw [answer_reply _ _ _ ha hh]
  cases at' a ha
  refine at_then o (P := fun y => y.2 = s) ?_ fun w₁ s₁ u => ?_
  · unfold World.drawn
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact at_pure rfl
    · dsimp only; split_ifs
      exacts [at_pure rfl, at_map (at_map (at_any fun _ => rfl))]
  obtain rfl : s₁ = s := u
  refine at_then o (P := fun y => y.2 = s₁) ?_ fun v s₂ u => ?_
  · split_ifs
    exacts [at_map (at_any fun _ => rfl), at_pure rfl]
  obtain rfl : s₂ = s₁ := u
  generalize k r l = q
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure (ok.also _ _)
  | send m k => exact at_pure (ok.also _ _)
  | done κ =>
    rw [settle_done]
    rcases hI : ({ heard a r p v with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact at_pure (ok.also _ _)
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => y.2 = s₂) ?_ fun w' s' u => ?_
    · unfold World.firstAt; split_ifs
      exacts [at_pure rfl, at_map (at_map (at_pure rfl))]
    · obtain rfl : s' = s₂ := u
      exact at_map (of_leaves o (enter_known (w'.entryAt I { heard a r p v with result := some κ } κ) s' ok))
end MoulinMajority.Lineage

open Common.Threshold MoulinMajority.Approvals MoulinMajority.Lineage
namespace MoulinMajority.Threshold
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority.Linking.Mch
variable {G : Setup} {o : Oracles} {z z' : GameState G} {w : Log (scheme G)} {st : Party G → Machine G}

theorem Said.trans (hG : G.Ok) (J : Inv w st z) (H : Said w z) {i n x r} (T : Trans o i n (st i) z x r z') :
    Said (w.add (.step i n x r.1.1 r.1.2)) z' := by
  have same {x y l} (e : z'.2 = z.2) : Said (w.add (.step i n x y l)) z' := fun a m b u =>
    let ⟨_, _, _, _, v⟩ := H a (e ▸ m) b u; ⟨_, _, _, _, List.mem_cons_of_mem _ v⟩
  have more {x y k l} (h : Known (Also (fun j b => ∃ n x key l, .step j n x (.sent b, key) l ∈ w.events) i y) z'.2) :
      Said (w.add (.step i n x (y, k) l)) z' := fun a m b u => by
    obtain ⟨_, _, _, _, v⟩ | ⟨e, rfl⟩ := h a m b u
    exacts [⟨_, _, _, _, List.mem_cons_of_mem _ v⟩, ⟨n, x, k, l, by rw [e]; exact List.mem_cons_self⟩]
  have seat {n c : ℕ} {d b} (m : (n, .late c d b) ∈ st i) : ∀ a ∈ z.2.runs[c]?, a.party = i := fun a ha => by
    obtain ⟨⟨d', u, -⟩, -⟩ := J.second _ _ _ _ _ m
    have : a.party = i ∧ a.transcript = d' := by simpa [late, Option.mem_def.1 ha] using u
    exact this.1
  cases T with
  | idle => exact same rfl
  | begin t y _ d => exact same (Lineage.step hG o (.start i t) trivial J.core d).2.1.1
  | stop c d y _ e dn => exact same (Lineage.step hG o (.abort c) trivial J.core dn).2.1.2
  | sign S key K msg sid ts n₀ c d y _ mem rid task dn => exact more (known_wave dn (seat mem) H)
  | early c d r p y _ e pl dn =>
    exact more (known_reply dn (fun a ha => congrArg Prod.fst (Option.some.inj ((early_at ha).symm.trans (J.first _ _ _ _ e).1))) H)
  | late c d b r p y _ key rel e pl dn hk hr => exact more (known_next dn (seat (lookup_mem e)) H)
theorem course_said (hG : G.Ok) {c : Config (scheme G)} (h : (model G).Course o G.corrupt c) : Inv c.log c.state c.shared ∧ Said c.log c.shared := by
  induction h with
  | first m => cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨inv_first, nofun⟩
  | @step x c y c' _ m ih =>
    refine ⟨answer_keeps hG o _ _ ih.1 _ m, ?_⟩
    rw [answer_eq, ← Common.Hop.fixed_map] at m
    refine at_map (U := fun r : x.Reply × Config (scheme G) => Said r.2.log r.2.shared) ?_ _ m
    cases x with
    | oracle z => exact at_pure (g := o) (a := ((o z, c.log, c.state), c.shared)) ih.2
    | corrupt i => exact at_pure ih.2
    | ideal who x =>
      rw [front]; split_ifs
      · cases x <;> exact at_pure ih.2
      · exact at_pure ih.2
    | step i n x =>
      rw [front]; split_ifs with u
      swap; · exact at_pure ih.2
      rw [serve_map', via_serve']
      exact at_map ((at_step o i n (c.state i) c.shared x).mono fun r T => ih.2.trans hG ih.1 T)
end MoulinMajority.Threshold
