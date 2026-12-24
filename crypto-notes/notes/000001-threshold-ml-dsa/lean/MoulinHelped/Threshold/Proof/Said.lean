import MoulinHelped.Threshold.Signs
import MoulinHelped.Threshold.Proof.Back
/-! # Each message that the resource holds as sent is an output in the log -/
open MoulinHelped.ByteMove.Tie
open MoulinMajority
noncomputable section
namespace MoulinHelped.Lineage
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals.Core MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Linking.Mch
open MoulinHelped.Approvals (Does Flew)
open MoulinHelped.Threshold (Left)
open Common.Hop (leaves_bind leaves_map)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {o : Oracles} {z z' : GameState G} {s : State G} {K : Party G → Message G → Prop}

def Known (K : Party G → Message G → Prop) (s : State G) : Prop := ∀ a ∈ s.runs, ∀ b, Left a b → K a.party b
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
    refine (List.mem_or_eq_of_mem_set m).elim (ok.also _ _ b) fun e y u => ?_
    subst e
    rcases u with u | ⟨⟨p, hp⟩, u, rfl⟩
    · exact .inl (A y (.inl u))
    rcases x with _ | x
    · cases hp
    exact .inr ⟨rfl, by simp only [h, Option.elim]; exact if_pos ⟨rfl, u⟩⟩
  | fail => exact ok.also _ _
  | send m k ih =>
    simp only [State.settle, h, Option.elim, pure_bind, Option.getD_some]
    refine fun b u => (List.mem_or_eq_of_mem_set u).elim (ok.also _ _ b) fun e y u => ?_
    subst e
    rcases u with ⟨x, u, rfl⟩ | u
    exacts [(List.mem_cons.1 u).elim (fun e => .inr ⟨rfl, by rw [e]⟩) fun u => .inl (A _ (.inl ⟨x, u, rfl⟩)), .inl (A y (.inr u))]
  | ask x k ih =>
    simp only [State.settle, h, Option.elim]
    exact leaves_bind (p := s.serve a x) (serve_leaves s a x) fun r ⟨e₁, _⟩ => ih r.1 (e₁ ▸ h) (fun b m => ok b (e₁ ▸ m))
theorem fast_known {c : ℕ} {x} {p : PostCommit G Unit} {a : OnlineRun G} (h : s.runs[c]? = some a) (ok : Known K s) :
    Leaves (fun r => Known (Also K a.party r.1) r.2) (State.fastSettle realHooks c x p s) := by
  have A := ok a (List.mem_of_getElem? h)
  induction p generalizing s with
  | done => exact ok.also _ _
  | fail => exact ok.also _ _
  | send m k _ =>
    simp only [State.fastSettle, h, Option.elim]
    refine leaves_map' (P := fun r : Vals × State G => r.2.runs = s.runs) ?_ fun ⟨v, s'⟩ e b u => ?_
    · show Leaves _ (State.padded a m x s)
      unfold State.padded; dsimp only; split_ifs
      exacts [leaves_bind (Hop.leaves_true _) fun _ _ => rfl, rfl]
    refine (List.mem_or_eq_of_mem_set u).elim (fun u => ok.also _ _ b (e ▸ u)) fun e y u => ?_
    subst e
    rcases u with ⟨x, u, rfl⟩ | u
    exacts [(List.mem_cons.1 u).elim (fun e => .inr ⟨rfl, by rw [e]⟩) fun u => .inl (A _ (.inl ⟨x, u, rfl⟩)), .inl (A y (.inr u))]
  | ask z k ih =>
    simp only [State.fastSettle, h, Option.elim]
    exact leaves_bind (p := s.serve a z) (serve_leaves s a z) fun r ⟨e₁, _⟩ => ih r.1 (e₁ ▸ h) (fun b m => ok b (e₁ ▸ m))
theorem known_opened {e : ℕ} {a : OnlineRun G} {pool left d} (ok : Known K s) (ha : s.runs[e]? = some a) (hp : a.result = some (some pool)) :
    ∀ b ∈ s.runs.set e { a with result := some (some left) } ++ [⟨a.party, d, a.own, [], none, none⟩], ∀ y, Left b y → K b.party y := fun b u => by
  rcases List.mem_append.1 u with u | u
  · refine (List.mem_or_eq_of_mem_set u).elim (ok b) fun c y v => ?_
    subst c; exact ok a (List.mem_of_getElem? ha) y (v.imp_right fun v => ⟨⟨pool, hp⟩, v.2⟩)
  · rw [List.mem_singleton.1 u]; rintro _ (⟨_, u, -⟩ | ⟨⟨_, u⟩, -⟩) <;> cases u
theorem known_brief {e ts m x y j} (d : Does o (.online (.fastSign e ts m x)) z y z') (at' : ∀ a ∈ z.2.runs[e]?, a.party = j) (ok : Known K z.2) :
    Known (Also K j y) z'.2 := by
  refine (does_after (U := fun r => Known (Also K j r.1) r.2) d (of_leaves o ?_)).2
  rcases ha : z.2.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact ok.also _ _
  rcases hp : a.result with _ | _ | pool <;> simp only [State.answer, ha, hp]
  iterate 2 exact ok.also _ _
  generalize (z.2.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs
  swap; · exact ok.also _ _
  cases at' a ha
  exact fast_known (a := ⟨a.party, ⟨a.transcript.task, { request := (ts, m), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩)
    (by rw [← List.length_set (as := z.2.runs) (i := e)]; exact List.getElem?_concat_length) (known_opened ok ha hp)
theorem known_onward {e r x y j} (d : Does o (.online (.fastNext e r x)) z y z') (at' : ∀ a ∈ z.2.runs[e]?, a.party = j) (ok : Known K z.2) :
    Known (Also K j y) z'.2 := by
  refine (does_after (U := fun r => Known (Also K j r.1) r.2) d (of_leaves o ?_)).2
  rcases ha : z.2.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact ok.also _ _
  rcases hk : z.2.fast.waits.lookup e with _ | k <;> simp only [State.answer, ha, hk]
  · exact ok.also _ _
  cases at' a ha
  exact fast_known (a := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ })
    (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) fun b m =>
      (List.mem_or_eq_of_mem_set m).elim (ok b) fun c => c ▸ ok a (List.mem_of_getElem? ha)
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
  generalize (z.2.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs
  swap; · exact ok.also _ _
  cases at' a ha
  exact settle_known (fun _ => drawWideMask) (a := ⟨a.party, ⟨a.transcript.task, { request := (ts, m) } :: a.transcript.past⟩, a.own, [], none, none⟩)
    (by rw [← List.length_set (as := z.2.runs) (i := e)]; exact List.getElem?_concat_length) (known_opened ok ha hp)
theorem enter_known (e : Entry G) (s : State G) (ok : Known K s) : Leaves (fun r => Known (Also K e.party r.1) r.2) (State.enter realHooks e s) := by
  unfold State.enter
  have go (r : OutputShares × PostCommit G (Option ReadyBatch)) : Leaves (fun r => Known (Also K e.party r.1) r.2) (State.settle realHooks s.runs.length r.2
      { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, r.1), [], none, none⟩] }) :=
    settle_known (fun _ => drawWideMask) (a := ⟨e.party, e.transcript, (e.runNo, r.1), [], none, none⟩) (by simp)
      fun b m => (List.mem_append.1 m).elim (ok b) fun m => by rw [List.mem_singleton.1 m]; rintro _ (⟨_, u, -⟩ | ⟨⟨_, u⟩, -⟩) <;> cases u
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
end MoulinHelped.Lineage

open Common.Threshold MoulinHelped.Approvals MoulinHelped.Lineage
namespace MoulinHelped.Threshold
open Classical Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch
variable {G : Setup} {o : Oracles} {z z' : GameState G} {w : Log (scheme G)} {st : Party G → Machine G}

/-- A record of a short session names a run of its own party. -/
def Seated (st : Party G → Machine G) (z : GameState G) : Prop := ∀ i n c, (n, .short c) ∈ st i → ∃ d, (late z)[c]? = some (i, d)
/-- What a step of a short session does, in more detail than `Trans`. -/
def Brief (o : Oracles) (n : ℕ) (m : Machine G) (z : GameState G) (x : Command (types G) ⊕ In G) (r : Result G) (z' : GameState G) : Prop :=
  (∀ v e, x = .inr (.pad v) → r.2 = (n, .short e) :: m → e = (late z).length) ∧
  ∀ b v, x = .inr (.onward b v) → z' = z ∨ ∃ c, (n, .short c) ∈ m ∧ Does o (.online (.fastNext c b v)) z r.1.1.1 z'
attribute [local irreducible] res in
theorem at_brief (i : Party G) (n : ℕ) (m : Machine G) (z : GameState G) (x) :
    At o (fun r => Brief o n m z x r.1 r.2) ((step i m n x).serve (res (some i)) z) := by
  rcases x with x | ⟨r, p⟩ | _ | v | ⟨r, v⟩
  iterate 3 exact at_any fun _ => ⟨nofun, nofun⟩
  · show At o _ ((padded m n v).serve _ z)
    unfold padded
    split
    · refine at_look o (at_do o fun y z' u => at_pure ⟨fun _ e _ k => ?_, nofun⟩)
      dsimp only at k; split_ifs at k <;> cases k
      exact steps_length z
    · exact at_pure ⟨fun _ e _ k => absurd (congrArg List.length k) (by simp), nofun⟩
  · show At o _ ((if r.request.1 = [] then onward m n r v else idle m).serve _ z)
    split_ifs with w
    swap; · exact at_pure ⟨nofun, fun _ _ _ => .inl rfl⟩
    unfold onward
    split
    · rename_i c e
      exact at_do o fun y z' u => at_pure ⟨nofun, fun _ _ k => by cases k; exact .inr ⟨c, lookup_mem e, u⟩⟩
    · exact at_pure ⟨nofun, fun _ _ _ => .inl rfl⟩
theorem late_stays {x y} (mv : Moved x z y z') {c : ℕ} {j d} (u : (late z)[c]? = some (j, d)) : ∃ d', (late z')[c]? = some (j, d') := by
  have held (e : late z' = late z) : ∃ d', (late z')[c]? = some (j, d') := ⟨d, e ▸ u⟩
  have grown {b} (e : late z' = late z ++ [b]) : ∃ d', (late z')[c]? = some (j, d') := ⟨d, e ▸ get_append u⟩
  have moved {e : ℕ} {j₀ d₀ d₁} (a : (late z)[e]? = some (j₀, d₀)) (s : late z' = (late z).set e (j₀, d₁)) : ∃ d', (late z')[c]? = some (j, d') := by
    by_cases q : e = c
    · subst q; cases a.symm.trans u; exact ⟨_, by rw [s, List.getElem?_set_self (get_lt a)]⟩
    · exact ⟨d, by rw [s, List.getElem?_set_ne q, u]⟩
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)
  on_goal 11 => exact (show z' = z from mv) ▸ ⟨d, u⟩
  · exact held (late_same mv.1)
  · rcases mv with v | ⟨_, _, -, -, v | ⟨-, -, v, -⟩⟩
    exacts [held (late_same v.2.2), held (late_same v.1), grown v]
  · exact held (late_same mv.2)
  · exact held (congrArg late mv)
  · exact held (congrArg late mv)
  · exact mv.2.elim (fun v => held (congrArg late v.2)) fun ⟨_, _, a, e, _⟩ => moved a e
  · exact mv.2.2.elim (fun v => held (congrArg late v.2)) fun ⟨_, _, _, _, _, e, _⟩ => grown e
  · exact held (congrArg late mv)
  · exact mv.2.2.elim (fun v => held (congrArg late v.2)) fun ⟨_, _, _, _, _, e, _⟩ => grown e
  · exact mv.2.2.elim (fun v => held (congrArg late v.2)) fun ⟨_, _, a, _, e, _⟩ => moved a e
theorem Seated.trans (hG : G.Ok) (J : Inv w st z) (H : Seated st z) {i n x r} (T : Trans o i n (st i) z x r z') (B : Brief o n (st i) z x r z') :
    Seated (update st i r.2) z' := by
  have next {x y} {m' : Machine G} (mv : Moved x z y z') (new : ∀ k c, (k, .short c) ∈ m' → (k, .short c) ∈ st i ∨ ∃ d, (late z')[c]? = some (i, d)) :
      Seated (update st i m') z' := fun j k c u => by
    by_cases e : j = i
    · subst e; rw [update_self] at u
      exact (new _ _ u).elim (fun u => let ⟨_, v⟩ := H _ _ _ u; late_stays mv v) id
    · rw [update_of_ne e] at u; exact let ⟨_, v⟩ := H _ _ _ u; late_stays mv v
  have old {a : Run G} (ne : ∀ c, a ≠ .short c) (k c) (u : (k, .short c) ∈ (n, a) :: st i) : (k, .short c) ∈ st i ∨ ∃ d, (late z')[c]? = some (i, d) :=
    .inl ((List.mem_cons.1 u).resolve_left fun v => ne c (congrArg Prod.snd v).symm)
  cases T with
  | idle => exact next (x := .look) (y := ([], 0)) rfl fun _ _ => .inl
  | opening => exact next (x := .look) (y := ([], 0)) rfl (old nofun)
  | begin t y _ d =>
    refine next (Lineage.step hG o (.start i t) trivial J.core d).2.1 ?_
    dsimp only; split_ifs; exacts [old nofun, fun _ _ => .inl]
  | wave _ msg sid ts n₀ c d y _ mem rid who dn =>
    refine next (Lineage.step hG o (.online (.sign c ts msg)) trivial J.core dn).2.1 ?_
    dsimp only; split_ifs; exacts [old nofun, fun _ _ => .inl]
  | stop c d y _ e dn => exact next (Lineage.step hG o (.abort c) trivial J.core dn).2.1 (old nofun)
  | early c d r p y _ e pl dn => exact next (Lineage.step hG o (.reply c r p) pl J.core dn).2.1 (old fun _ => by split_ifs <;> nofun)
  | late c d b r p y _ key rel e pl dn => exact next (Lineage.step hG o (.online (.next c r p)) pl J.core dn).2.1 fun _ _ => .inl
  | onward c r v y _ rel pl dn => exact next (Lineage.step hG o (.online (.fastNext c r v)) pl J.core dn).2.1 fun _ _ => .inl
  | brief c d ts msg v y _ e lk dn =>
    have mv := (Lineage.step hG o (.online (.fastSign c ts msg v)) trivial J.core dn).2.1
    refine next mv ?_
    by_cases f : sent y
    swap; · simp only [if_neg f]; exact old nofun
    have := B.1 v e rfl (by simp only [if_pos f])
    subst this
    simp only [if_pos f]
    refine fun k c' u => (List.mem_cons.1 u).symm.imp_right fun u => ?_
    cases u
    obtain ⟨-, j, d₀, a₀, -, e₁, -⟩ := mv.2.2.resolve_left fun u => u.1 (sent_iff.1 f)
    obtain ⟨⟨d₂, a₂, -⟩, -⟩ := J.opening _ _ _ _ _ _ (lookup_mem lk)
    cases a₀.symm.trans a₂
    exact ⟨_, by rw [e₁]; exact List.getElem?_concat_length⟩
theorem Said.trans (hG : G.Ok) (J : Inv w st z) (H : Said w z) (S : Seated st z) {i n x r} (T : Trans o i n (st i) z x r z')
    (B : Brief o n (st i) z x r z') : Said (w.add (.step i n x r.1.1 r.1.2)) z' := by
  have same {x y l} (e : z'.2 = z.2) : Said (w.add (.step i n x y l)) z' := fun a m b u =>
    let ⟨_, _, _, _, v⟩ := H a (e ▸ m) b u; ⟨_, _, _, _, List.mem_cons_of_mem _ v⟩
  have more {x y k l} (h : Known (Also (fun j b => ∃ n x key l, .step j n x (.sent b, key) l ∈ w.events) i y) z'.2) :
      Said (w.add (.step i n x (y, k) l)) z' := fun a m b u => by
    obtain ⟨_, _, _, _, v⟩ | ⟨e, rfl⟩ := h a m b u
    exacts [⟨_, _, _, _, List.mem_cons_of_mem _ v⟩, ⟨n, x, k, l, by rw [e]; exact List.mem_cons_self⟩]
  have at' {c : ℕ} {d} (u : (late z)[c]? = some (i, d)) : ∀ a ∈ z.2.runs[c]?, a.party = i := fun a ha =>
    (by simpa [late, Option.mem_def.1 ha] using u : a.party = i ∧ a.transcript = d).1
  have seat {n c : ℕ} {d b} (m : (n, .late c d b) ∈ st i) : ∀ a ∈ z.2.runs[c]?, a.party = i :=
    let ⟨⟨_, u, _⟩, _⟩ := J.second _ _ _ _ _ m; at' u
  cases T with
  | idle => exact same rfl
  | begin t y _ d => exact same (Lineage.step hG o (.start i t) trivial J.core d).2.1.1
  | stop c d y _ e dn => exact same (Lineage.step hG o (.abort c) trivial J.core dn).2.1.2
  | wave _ msg sid ts n₀ c d y _ mem rid who dn => exact more (known_wave dn (seat mem) H)
  | opening => exact same rfl
  | brief c d ts msg v y _ e lk dn =>
    obtain ⟨⟨_, u, -⟩, -⟩ := J.opening _ _ _ _ _ _ (lookup_mem lk)
    exact more (known_brief dn (at' u) H)
  | onward c r v y _ rel pl dn hr =>
    obtain e | ⟨c', mem, dn'⟩ := B.2 r v rfl
    · exact same (congrArg Prod.snd e)
    obtain ⟨_, u⟩ := S _ _ _ mem
    exact more (known_onward (e := c') (r := r) (x := v) dn' (at' u) H)
  | early c d r p y _ e pl dn =>
    exact more (known_reply dn (fun a ha => congrArg Prod.fst (Option.some.inj ((early_at ha).symm.trans (J.first _ _ _ _ e).1))) H)
  | late c d b r p y _ key rel e pl dn hk hr => exact more (known_next dn (seat (lookup_mem e)) H)
theorem course_said (hG : G.Ok) {c : Config (scheme G)} (h : (model G).Course o G.corrupt c) :
    Inv c.log c.state c.shared ∧ Said c.log c.shared ∧ Seated c.state c.shared := by
  induction h with
  | first m => cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨inv_first, nofun, nofun⟩
  | @step x c y c' _ m ih =>
    refine ⟨answer_keeps hG o _ _ ih.1 _ m, ?_⟩
    rw [answer_eq, ← Common.Hop.fixed_map] at m
    refine at_map (U := fun r : x.Reply × Config (scheme G) => Said r.2.log r.2.shared ∧ Seated r.2.state r.2.shared) ?_ _ m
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
      exact at_map fun r u => have T := at_step o i n (c.state i) c.shared x r u; have B := at_brief i n (c.state i) c.shared x r u
        ⟨ih.2.1.trans hG ih.1 ih.2.2 T B, ih.2.2.trans hG ih.1 T B⟩
end MoulinHelped.Threshold
