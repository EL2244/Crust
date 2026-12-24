import Graupel.Proof.Delivery.QuietBase
import Graupel.Resets.Witness.CountSpec
import Graupel.Witness.Reuse.Claims
import Graupel.Witness.Reuse.Twin
/-! # Graupel under copies: moves of the game, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Resets.Copy
open Classical Finset Function Common Graupel.Control Graupel.Resets.Counts
open Graupel.Reuse (Few)
open Graupel.Luck.Quiet (Only)
open Graupel.Proof.Text (serve_kept serve_along map_twice map_then then_map)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {α β : Type}
  {w w' : World E}

/-! ## The game as a program on the oracles -/
variable (F C) in
/-- The answers to the moves. -/
def answer : (x : Move) → World E → Prog Oracle Oracle.Ans (x.Reply × World E)
  | .oracle z, w => (·, w) <$> call z
  | .start x, w => if x.party ∈ C then pure (.refused, w) else
      (fun y => (y.1, if y.1 = .refused then w else { w with procs := w.procs ++ [⟨x, y.2, []⟩] })) <$>
        (begin (w.dealt x.party) x).via (primitives F (w.dealt x.party).secrets.keys)
  | .copy p, w => pure (w.procs[p]?.elim (.refused, w) fun q => (.done, { w with procs := w.procs ++ [q] }))
  | .feed p r x, w => match w.procs[p]? with
    | some q => if Takes (q.past.map (·.run)) r x then
        (fun y => (y.1, { w with procs := w.procs.set p (q.after r x y) })) <$>
          (step q.state r x).via (primitives F q.state.secrets.keys)
      else pure (.refused, w)
    | none => pure (.refused, w)
theorem hosting_eq (x : Move) (w : World E) : hosting C call (fun p x u => (·, u) <$> primitives F p.keys x) x (w, ()) =
    (fun r => (r.1, r.2, ())) <$> answer F C x w := by
  rcases x with z | x | p | ⟨p, r, x⟩
  · rfl
  · simp only [hosting, answer]
    split_ifs
    · rfl
    · rw [serve_kept (fun _ => rfl), map_twice, map_twice]
  · simp only [hosting, answer]
    cases w.procs[p]? <;> rfl
  · simp only [hosting, answer]
    cases w.procs[p]? with
    | none => rfl
    | some q =>
      dsimp only
      split_ifs
      · rw [serve_kept (fun _ => rfl), map_twice, map_twice]
      · rfl
variable (F C) in
/-- The verdict as a proposition. -/
def wins (keep : World E → Prop) (k : Count) (f : Bytes × Sig) (w : World E) : Prog Oracle Oracle.Ans Prop :=
  (fun ok => ok ∧ ¬ w.Signed F C k f.1 ∧ keep w) <$> accepts (fun x => call (Oracle.H x)) 55 w.table.pk f.1 f.2
theorem chance_eq (keep k) (A : Adversary E) : (gameWith F T N C keep k).chance A = (Env.random Oracle.dist).Pr
    (deal F T N >>= fun d => (A (d.1, fun i => if i ∈ C then some (d.2 i) else none)).serve (answer F C) ⟨d.1, d.2, []⟩ >>=
      fun r => wins F C keep k r.1 r.2) := by
  rw [gameWith, (Hop.fixes ..).2.1, Env.Pr, Out.law_random, ← Live.decided, ← lazy_map]
  refine congrArg (fun p => (lazy Oracle.dist p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, opening, Common.via_self, map_then, then_map]
  refine bind_congr fun d => ?_
  rw [serve_along (fun w => (w, ())) hosting_eq, map_then]
  exact bind_congr fun r => by rw [wins, map_twice]; congr; funext; congr
theorem same : Same := fun _ _ _ _ _ _ => rfl
variable (E T N) in
/-- The first state of the game. -/
def first (D : Dealt) : World E := ⟨D.table, D.state E T N, []⟩
variable (F C g) in
def Acts (p : Player α) (w : World E) (P : α × World E → Prop) : Prop := Sure g (p.serve (answer F C) w) P
theorem sure_played {keep k} {A : Adversary E} {P : Prop → Prop} (h : ∀ (D : Dealt) y, (∃ s, Opens D.table.pk s) →
      Acts F C g (A (D.table, y)) (first E T N D) fun r => Sure g (wins F C keep k r.1 r.2) P) :
    Sure g (deal F T N >>= fun d => (A (d.1, fun i => if i ∈ C then some (d.2 i) else none)).serve (answer F C) ⟨d.1, d.2, []⟩ >>=
      fun r => wins F C keep k r.1 r.2) P :=
  sure_bind.2 (sure_deal.mono (by rintro _ ⟨D, rfl, o⟩; exact sure_bind.2 (h D _ o)))
theorem Acts.bind {p : Player α} {f : α → Player β} {P P'} (h : Acts F C g p w P) (h' : ∀ r, P r → Acts F C g (f r.1) r.2 P') :
    Acts F C g (p >>= f) w P' := sure_serve_bind.2 (Sure.mono h h')
theorem Acts.map {p : Player α} {f : α → β} {P : β × World E → Prop} (h : Acts F C g p w fun r => P (f r.1, r.2)) :
    Acts F C g (f <$> p) w P := h.bind fun _ u => u
theorem serve_asks (p : Prog Oracle Oracle.Ans α) (w : World E) :
    (p.via fun z => call (Move.oracle z)).serve (answer F C) w = (·, w) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)

/-! ## Single moves -/
theorem acts_call {x : Move} {P} (h : Sure g (answer F C x w) P) : Acts F C g (call x) w P := by
  rw [Acts, Common.serve_call]; exact h
theorem answer_feed {p r x q} (e : w.procs[p]? = some q) (ok : Takes (q.past.map (·.run)) r x) :
    answer F C (.feed p r x) w = (fun y => (y.1, { w with procs := w.procs.set p (q.after r x y) })) <$>
      (step q.state r x).via (primitives F q.state.secrets.keys) := by
  simp only [answer, e]; exact if_pos ok
theorem answer_copy {p q} (e : w.procs[p]? = some q) :
    answer F C (.copy p) w = pure (.done, { w with procs := w.procs ++ [q] }) := by
  simp only [answer, e]; rfl
theorem acts_feed {p r x q} {Q : Output × State E → Prop} (e : w.procs[p]? = some q) (ok : Takes (q.past.map (·.run)) r x)
    (h : Sure (answers F g q.state.secrets.keys) (step q.state r x) Q) : Acts F C g (call (Move.feed p r x)) w fun z =>
      ∃ y, Q y ∧ z = (y.1, { w with procs := w.procs.set p (q.after r x y) }) :=
  acts_call (by rw [answer_feed e ok]; exact sure_map.2 ((sure_code h).mono fun y u => ⟨y, u, rfl⟩))
theorem acts_copy {p q} (e : w.procs[p]? = some q) :
    Acts F C g (call (Move.copy p)) w fun z => z.2 = { w with procs := w.procs ++ [q] } :=
  acts_call (by rw [answer_copy e]; exact rfl)
/-- What a move may do to the state. -/
inductive Next (w : World E) : Move → World E → Prop
  | same x : Next w x w
  | start x s : Next w (.start x) { w with procs := w.procs ++ [⟨x, s, []⟩] }
  | copy p q : w.procs[p]? = some q → Next w (.copy p) { w with procs := w.procs ++ [q] }
  | feed p r x q y : w.procs[p]? = some q → Next w (.feed p r x) { w with procs := w.procs.set p (q.after r x y) }
theorem sure_next (x : Move) (w : World E) : Sure g (answer F C x w) fun z => Next w x z.2 := by
  rcases x with z | x | p | ⟨p, r, x⟩
  · exact .same _
  · simp only [answer]
    split_ifs
    · exact .same _
    refine sure_map.2 (sure_all _ fun y => ?_)
    dsimp only
    split_ifs
    exacts [.same _, .start ..]
  · simp only [answer]
    cases e : w.procs[p]?
    exacts [.same _, .copy _ _ e]
  · simp only [answer]
    cases e : w.procs[p]? with
    | none => exact .same _
    | some q =>
      dsimp only
      split_ifs
      exacts [sure_map.2 (sure_all _ fun y => .feed _ _ _ _ y e), .same _]
/-- A property that the moves of a class keep. -/
theorem acts_only {K : Move → Prop} {Inv : World E → Prop} (keep : ∀ x w w', K x → Inv w → Next w x w' → Inv w')
    {p : Player α} (h : Only K p) (i : Inv w) : Acts F C g p w fun r => Inv r.2 := by
  induction p generalizing w with
  | ret a => exact i
  | draw q k ih => exact fun b _ => ih b (h b) i
  | ask x k ih => exact Sure.bind (sure_next x w) fun r n => ih r.1 (h.2 r.1) (keep x w r.2 h.1 i n)
theorem only_all (p : Player α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem after_start (q : Process E) (r x y) : (q.after r x y).start = q.start := by unfold Process.after; split_ifs <;> rfl
theorem after_past (q : Process E) (r x y) :
    (q.after r x y).past = q.past ∨ (q.after r x y).past = ⟨r, q.state.run r, x, y.1⟩ :: q.past := by
  unfold Process.after; split_ifs; exacts [.inl rfl, .inr rfl]
theorem after_eq {q : Process E} {r x} {y : Output × State E} (h : y.1 ≠ .refused) :
    q.after r x y = ⟨q.start, y.2, ⟨r, q.state.run r, x, y.1⟩ :: q.past⟩ := if_neg h
theorem after_state {q : Process E} {r x} {y : Output × State E} (h : y.1 = .refused → y.2 = q.state) :
    (q.after r x y).state = y.2 := by
  unfold Process.after; split_ifs with e; exacts [(h e).symm, rfl]
/-- Each process after a move is new, or it continues an earlier one by one step at most. -/
theorem Next.old {x} (n : Next w x w') {p'} (m : p' ∈ w'.procs) : (∃ s, x = .start s ∧ p'.start = s ∧ p'.past = []) ∨
    ∃ p ∈ w.procs, p'.start = p.start ∧ (p'.past = p.past ∨ ∃ i e, x = .feed i e.run e.input ∧ p'.past = e :: p.past) := by
  cases n with
  | same => exact .inr ⟨_, m, rfl, .inl rfl⟩
  | start x s =>
    exact (List.mem_append.1 m).elim (fun m => .inr ⟨_, m, rfl, .inl rfl⟩) fun m =>
      .inl ⟨x, rfl, by rw [List.mem_singleton.1 m], by rw [List.mem_singleton.1 m]⟩
  | copy p q e =>
    exact .inr ((List.mem_append.1 m).elim (fun m => ⟨_, m, rfl, .inl rfl⟩) fun m =>
      ⟨q, List.mem_of_getElem? e, by rw [List.mem_singleton.1 m], .inl (by rw [List.mem_singleton.1 m])⟩)
  | feed p r x q y e =>
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact .inr ⟨_, m, rfl, .inl rfl⟩
    · exact .inr ⟨q, List.mem_of_getElem? e, after_start .., (after_past q r x y).imp id fun u => ⟨p, _, rfl, u⟩⟩
/-- A process of the start x has taken the steps of l first. -/
def Has (w : World E) (x : Start) (l : List (Event E)) : Prop := ∃ p ∈ w.procs, p.start = x ∧ l <:+ p.past
theorem Has.next {x s l} (h : Has w s l) (n : Next w x w') : Has w' s l := by
  obtain ⟨p, m, e, u⟩ := h
  cases n with
  | same => exact ⟨p, m, e, u⟩
  | start | copy => exact ⟨p, List.mem_append_left _ m, e, u⟩
  | feed i r x q y e' =>
    obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem m
    by_cases same : i = k
    · subst same
      obtain rfl : w.procs[i] = q := by simpa [List.getElem?_eq_getElem lt] using e'
      refine ⟨_, List.mem_set lt _, (after_start ..).trans e, ?_⟩
      rcases after_past w.procs[i] r x y with v | v <;> rw [v]
      exacts [u, u.trans (List.suffix_cons ..)]
    · exact ⟨_, List.mem_of_getElem? ((List.getElem?_set_ne same).trans (List.getElem?_eq_getElem lt)), e, u⟩
/-- Two processes of one start that went on from the same steps in different ways break the chain. -/
theorem Has.fork {s l} {e e' : Event E} (h : Has w s (e :: l)) (h' : Has w s (e' :: l))
    (ne : (e.run, e.input) ≠ (e'.run, e'.input)) : ¬ w.Chain s := fun c => by
  obtain ⟨p, m, u, v⟩ := h
  obtain ⟨p', m', u', v'⟩ := h'
  have one {a b z : List (ℕ × Input)} (x : a <:+ z) (y : b <:+ z) (n : a.length = b.length) : a = b :=
    (List.suffix_of_suffix_length_le x y n.le).eq_of_length n
  have a := v.map fun e => (e.run, e.input)
  have b := v'.map fun e => (e.run, e.input)
  rcases c p m p' m' u u' with x | x
  exacts [ne (List.cons.inj (one (a.trans x) b rfl)).1, ne (List.cons.inj (one a (b.trans x) rfl)).1]

/-! ## The caps -/
/-- At most n processes, each with at most n steps. -/
def Small (n : ℕ) (w : World E) : Prop := w.procs.length ≤ n ∧ ∀ p ∈ w.procs, p.past.length ≤ n
theorem acts_small {p : Player α} {m n} (h : Few p m) (i : Small n w) : Acts F C g p w fun r => Small (n + m) r.2 := by
  induction p generalizing w m n with
  | ret a => exact ⟨i.1.trans le_self_add, fun p u => (i.2 p u).trans le_self_add⟩
  | draw q k ih => exact fun b u => ih b (h b u) i
  | ask x k ih =>
    have one : 1 ≤ m := h.1
    refine Sure.bind (sure_next x w) fun r u => Sure.mono (ih r.1 (h.2 r.1) (n := n + 1) ⟨?_, fun p m => ?_⟩) fun _ v =>
      (show n + 1 + (m - 1) = n + m by omega) ▸ v
    · have := i.1
      generalize r.2 = v at u
      cases u <;> simp <;> omega
    · rcases u.old m with ⟨_, -, -, e⟩ | ⟨q, m, -, e | ⟨_, _, -, e⟩⟩ <;> rw [e]
      exacts [Nat.zero_le _, (i.2 q m).trans le_self_add, Nat.succ_le_succ (i.2 q m)]
theorem Small.capped (h : Small (2 ^ 17) w) : Capped w := by
  let all := (w.procs.map (·.past)).flatten
  have len : all.length ≤ 2 ^ 34 := by
    rw [List.length_flatten]
    refine (List.sum_le_card_nsmul _ (2 ^ 17) fun n m => ?_).trans ?_
    · simp only [List.map_map, List.mem_map] at m
      obtain ⟨p, m, rfl⟩ := m
      exact h.2 p m
    · have := h.1
      simp only [List.length_map, smul_eq_mul]
      omega
  have mem {p e} (m : p ∈ w.procs) (u : e ∈ p.past) : e ∈ all.toFinset :=
    List.mem_toFinset.2 (List.mem_flatten.2 ⟨_, List.mem_map_of_mem m, u⟩)
  have card : #all.toFinset ≤ 2 ^ 34 := (List.toFinset_card_le _).trans len
  constructor
  · refine (sum_le_card_nsmul _ _ (8 * 2 ^ 34) fun x _ => Nat.mul_le_mul (Fin.is_lt _) (max_le (by norm_num) ?_)).trans ?_
    · let f : Event E → ByParty Digest := fun e => match e.input with | .coinCommitments L => L | _ => fun _ => none
      refine (Set.ncard_le_ncard (t := ↑(all.toFinset.image f)) ?_).trans ?_
      · rintro L ⟨p, m, -, e, u, v, -⟩
        exact mem_coe.2 (mem_image.2 ⟨e, mem m u, by simp only [f, v]⟩)
      · rw [Set.ncard_coe_finset]; exact card_image_le.trans card
    · have := (List.toFinset_card_le (w.procs.map (·.start))).trans ((List.length_map _).trans_le h.1)
      rw [smul_eq_mul]
      omega
  · let f : Event E × Attempt → Digest × Attempt := fun y => (match y.1.input with | .sign _ rid .. => rid | _ => 0, y.2)
    refine (Set.ncard_le_ncard (t := ↑((all.toFinset ×ˢ univ).image f)) ?_).trans ?_
    · rintro ⟨rid, a⟩ ⟨p, m, e, u, _, _, _, v, -⟩
      exact mem_coe.2 (mem_image.2 ⟨(e, a), mem_product.2 ⟨mem m u, mem_univ _⟩, by simp only [f, v]⟩)
    · rw [Set.ncard_coe_finset]
      refine card_image_le.trans ?_
      rw [card_product, card_univ, Fintype.card_fin]
      omega
theorem acts_capped {p : Player α} (h : Few p (2 ^ 17)) (D : Dealt) : Acts F C g p (first E T N D) fun r => Capped r.2 :=
  Sure.mono (acts_small h (n := 0) ⟨le_rfl, nofun⟩) fun _ u => Small.capped (by simpa using u)

/-! ## Messages that were never requested -/
/-- No process took a request for the message. -/
def Unasked (msg : Bytes) (w : World E) : Prop := ∀ p ∈ w.procs, ∀ e ∈ p.past, ∀ S rid I, e.input ≠ .sign S rid I msg
theorem Unasked.next {msg x} (h : Unasked msg w) (n : Next w x w') (k : ∀ p r S rid I, x ≠ .feed p r (.sign S rid I msg)) :
    Unasked msg w' := fun p m e u S rid I v => by
  rcases n.old m with ⟨_, -, -, z⟩ | ⟨q, m, -, z | ⟨_, _, x, z⟩⟩ <;> rw [z] at u
  · cases u
  · exact h q m e u S rid I v
  · rcases List.mem_cons.1 u with rfl | u
    exacts [k _ _ _ _ _ (v ▸ x), h q m e u S rid I v]
theorem reached_opened {p : Process E} {q y r d k} (h : p.Reached F q y r d k) : p.Opened q y r := by
  cases k; exacts [h, h.1, h.1.1]
theorem Unasked.unsigned {msg k} (h : Unasked msg w) : ¬ w.Signed F C k msg := by
  rintro ⟨q, y, rfl, ⟨j, m⟩, all⟩
  obtain ⟨p, u, -, r, v⟩ := all j m
  obtain ⟨e, a, -, b, -⟩ := reached_opened v
  exact h p u e a _ _ _ b
end Graupel.Resets.Copy
