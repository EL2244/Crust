import Graupel.Flat.Witness.Run.Steps
import Graupel.Proof.Top.LiveTop
/-! # Flat Graupel: the dealer, single moves and rounds of the game with any steps, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Flat.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Control (Sure May sure_map sure_bind sure_all sure_ask sure_pure sure_call sure_skip sure_serve_bind chance_zero)
open Graupel.Proof.Text (map_then then_assoc serve_kept)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α β : Type} {g : (z : Oracle) → z.Ans}
  {st : State E → ℕ → Input → Code E (Output × State E)}

/-! ## The dealer -/
theorem sure_deal : Sure g (deal F T N) fun d => ∃ D : Deal, d = (D.table, D.state F T N, D.κ) ∧ D.Fair T :=
  fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ _ hz _ _ => ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, hs, hz⟩
variable (F g) in
/-- The three matrices of the table are the answers of the oracles. -/
def Deal.Reads (D : Deal) : Prop := D.table.A = g (.inl (.inr (.expandA D.table.ρ))) ∧
  D.table.wMatrix = g (.inl (.inr (.wMatrix (F.name D.table.toPublished)))) ∧ D.table.zMatrix = g (.inl (.inr (.zMatrix D.table.seed)))
theorem sure_reads : Sure g (deal F T N) fun d => ∃ D : Deal, d = (D.table, D.state F T N, D.κ) ∧ D.Fair T ∧ D.Reads F g :=
  fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ _ hz _ _ => ⟨⟨_, _, _, _⟩, rfl, ⟨rfl, rfl, hs, hz⟩, rfl, rfl, rfl⟩
variable (F T N) in
abbrev Conf := Config (scheme F T N)
variable (F T N C) in
def Deal.start (D : Deal) : Conf F T N := ⟨⟨D.table, C.toList.map .corrupt⟩, D.state F T N, D.κ⟩

/-! ## Moves -/
variable (g st) in
/-- Each result of the program meets P, when g answers the oracles and the parties run st. -/
def Plays (p : Player F T N α) (w : Conf F T N) (P : α × Conf F T N → Prop) : Prop :=
  Sure g (p.serve (answerWith F T N st) w) P
theorem Plays.mono {p : Player F T N α} {w P P'} (h : Plays g st p w P) (l : ∀ r, P r → P' r) : Plays g st p w P' := Sure.mono h l
theorem Plays.and {p : Player F T N α} {w P P'} (h : Plays g st p w P) (h' : Plays g st p w P') :
    Plays g st p w fun r => P r ∧ P' r := Sure.and h h'
theorem Plays.bind {p : Player F T N α} {f : α → Player F T N β} {w P P'} (h : Plays g st p w P)
    (h' : ∀ r, P r → Plays g st (f r.1) r.2 P') : Plays g st (p >>= f) w P' := sure_serve_bind.2 (Sure.mono h h')
theorem Plays.map {p : Player F T N α} {f : α → β} {w} {P : β × Conf F T N → Prop} (h : Plays g st p w fun r => P (f r.1, r.2)) :
    Plays g st (f <$> p) w P := h.bind fun _ u => u
theorem plays_asks {p : Prog Oracle Oracle.Ans α} {P} (h : Sure g p P) (w : Conf F T N) :
    Plays g st (asks F T N p) w fun y => P y.1 ∧ y.2 = w := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
/-- The answers to a program that calls oracles alone. -/
def replies (g : (z : Oracle) → z.Ans) : (x : Move (scheme F T N)) → x.Reply
  | .oracle z => g z | .step .. => none | .corrupt _ => none | .ideal .. => none
/-- The program calls oracles alone. -/
def Alone : Player F T N α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Alone (k b)
  | .ask x k => x.isOracle ∧ ∀ r, Alone (k r)
theorem Alone.bind {p : Player F T N α} {f : α → Player F T N β} (h : Alone p) (h' : ∀ a, Alone (f a)) : Alone (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem alone_each {n : ℕ} {f : Fin n → Player F T N α} (h : ∀ i, Alone (f i)) : Alone (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem alone_shake (y) : Alone (shake F T N y) := ⟨rfl, fun _ => trivial⟩
theorem plays_alone {p : Player F T N α} {P} (a : Alone p) (h : Sure (replies g) p P) (w : Conf F T N) :
    Plays g st p w fun y => P y.1 ∧ y.2 = w := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (a b) (h b m)
  | ask x k ih =>
    cases x with
    | oracle z => exact ih _ (a.2 _) h
    | _ => cases a.1
theorem sure_code {p : Code E α} {keys P} (h : Sure (answers F g keys) p P) : Sure g (p.via (primitives F keys)) P :=
  h.via (by rintro (_ | _ | _) <;> exact rfl)
theorem answer_step {w : Conf F T N} {i run x x'} {Q : Output × State E → Prop}
    (ok : ¬ w.log.Corrupt i ∧ (model F T N).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t))
    (hx : input (w.state i).secrets x = some x') (h : Sure (answers F g (w.state i).secrets.keys) (st (w.state i) run x') Q) :
    Sure g (answerWith F T N st (.step i run x) w) fun r => ∃ o, Q (o, r.2.state i) ∧ r.1 = some (o, notes o) ∧
      r.2.log = w.log.add (.step i run x o (notes o)) ∧ r.2.shared = w.shared ∧ ∀ j, j ≠ i → r.2.state j = w.state j := by
  rw [answerWith, if_pos ok]
  dsimp only
  rw [hx]
  exact sure_map.2 ((sure_code h).mono fun y u => ⟨y.1, (congrArg (fun s => Q (y.1, s)) (update_self i y.2 w.state)).mpr u, rfl, rfl, rfl,
    fun _ ne => update_of_ne ne ..⟩)
theorem answer_log (w : Conf F T N) (i run x) : Sure g (answerWith F T N st (.step i run x) w) fun r =>
    (r.2.log = w.log ∨ ∃ o n, r.2.log = w.log.add (.step i run x o n)) ∧ r.2.shared = w.shared ∧
      ∀ j, j ≠ i → r.2.state j = w.state j := by
  rw [answerWith]
  split_ifs
  exacts [sure_map.2 (sure_all _ fun _ => ⟨.inr ⟨_, _, rfl⟩, rfl, fun _ ne => update_of_ne ne ..⟩), ⟨.inl rfl, rfl, fun _ _ => rfl⟩]

/-! ## The game from the dealer on -/
variable (st) in
/-- A goal after a run from the dealer's output. -/
def gameWith (win : Goal (scheme F T N) α) (C : Finset Party) (A : Threshold.Adversary (scheme F T N) α) :
    Prog Oracle Oracle.Ans Prop := deal F T N >>= fun d =>
  (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve (answerWith F T N st) ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ >>=
    fun r => win r.1 r.2
theorem chanceWith_eq (win : Goal (scheme F T N) α) (A) :
    chanceWith F T N st win C A = (Env.random Oracle.dist).Pr (gameWith st win C A) := rfl
theorem sure_game {win : Goal (scheme F T N) α} {A : Threshold.Adversary (scheme F T N) α} {P : Prop → Prop}
    (h : ∀ (D : Deal) y, D.Fair T → Plays g st (A (D.table, y)) (D.start F T N C) fun r => Sure g (win r.1 r.2) P) :
    Sure g (gameWith st win C A) P := sure_bind.2 (sure_deal.mono (by rintro _ ⟨D, rfl, o⟩; exact sure_bind.2 (h D _ o)))
theorem law_full (g : (z : Oracle) → z.Ans) (z : Oracle) : g z ∈ z.dist.support := by
  rcases z with ((((_ | _) | _) | (_ | _ | _)) | (_ | _ | _ | _ | _)) | _ <;> exact PMF.mem_support_uniformOfFintype _
instance (z : Oracle) : Countable z.Ans := by
  rcases z with ((((_ | _) | _) | (_ | _ | _)) | (_ | _ | _ | _ | _)) | _ <;> infer_instance

/-! ## With the steps of the scheme the game is the real one -/
theorem answer_real (x : Move (scheme F T N)) (s : Conf F T N) :
    fixed g (answerWith F T N ownStep x s) = fixed g ((model F T N).answer x s) := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · rfl
  · simp only [answerWith, Model.answer]
    split_ifs
    swap; rfl
    have link {β : Type} (p : Prog Oracle Oracle.Ans β) (bad) :
        (onOracles p).serve ((scheme F T N).link bad i) s.shared = (·, s.shared) <$> p := by
      rw [onOracles, Proof.Text.serve_via, serve_kept (r := call) fun _ => rfl, via_self]
    refine Eq.trans ?_ (PMF.pure_bind () _).symm
    refine congrArg (fixed g) ?_
    show _ = (onOracles _).serve _ _ >>= _
    erw [link, map_then]
    rw [show (fun a b : types.Id => propDecidable (a = b)) = instDecidableEqFin 128 from Subsingleton.elim ..]
    cases input (s.state i : State E).secrets x
    · rfl
    · simp only [Option.elim]
      erw [map_then]
      rfl
  · rfl
  · rfl
theorem serve_real (p : Player F T N α) (w : Conf F T N) :
    fixed g (p.serve (answerWith F T N ownStep) w) = fixed g (p.serve (model F T N).answer w) := by
  induction p generalizing w with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b w)
  | ask x k ih =>
    refine (fixed_bind ..).trans (Eq.trans ?_ (fixed_bind ..).symm)
    rw [answer_real]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem random_eq {p p' : Prog Oracle Oracle.Ans Prop} (h : ∀ g, fixed g p = fixed g p') :
    (Env.random Oracle.dist).Pr p = (Env.random Oracle.dist).Pr p' := by
  have le {p p' : Prog Oracle Oracle.Ans Prop} (h : ∀ g, fixed g p = fixed g p') :
      (Env.random Oracle.dist).Pr p ≤ (Env.random Oracle.dist).Pr p' := by
    have := Live.random_le Oracle.dist (p := p) (p' := p') (p'' := pure False) fun g => (congrArg (· True) (h g)).trans_le le_self_add
    rwa [chance_zero (p := pure False) _ fun _ => id, add_zero] at this
  exact le_antisymm (le h) (le fun g => (h g).symm)
theorem sameGame : SameGame := fun _ F T N _ win C A => random_eq fun g => by
  simp only [Model.game, Model.play, then_assoc, fixed_bind]
  refine congrArg _ (funext fun d => congrArg (PMF.bind · _) ((serve_real ..).trans ?_))
  congr!
theorem chance_eq (win : Goal (scheme F T N) α) (A) :
    chance F T N win C A = (Env.random Oracle.dist).Pr (gameWith ownStep win C A) := (sameGame ..).symm

/-! ## The caps -/
theorem allows_short {w : Log (scheme F T N)} (h : w.events.length < 2 ^ 40) (i run x) : (model F T N).allows w i run x := by
  have few (w : Log (scheme F T N)) : blocks F T N _ w ≤ w.events.length * 8 := by
    refine (List.sum_le_card_nsmul _ 8 fun n m => ?_).trans (by simp)
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 m
    split
    · exact Fin.is_lt _
    · omega
  have few' : (prepared F T N _ w).ncard ≤ w.events.length * 56 := by
    let f : Event (scheme F T N) × Attempt → Name := fun y => (match y.1 with
      | .step _ _ _ (Output.bodies rid _) _ => rid | _ => 0, y.2)
    refine (Set.ncard_le_ncard (t := ↑((w.events.toFinset ×ˢ univ).image f)) ?_).trans ?_
    · rintro ⟨rid, a⟩ ⟨i, run, x, y, n, e, -⟩
      exact mem_coe.2 (mem_image.2 ⟨(_, a), mem_product.2 ⟨List.mem_toFinset.2 e, mem_univ _⟩, rfl⟩)
    · rw [Set.ncard_coe_finset]
      exact card_image_le.trans (by simpa using List.toFinset_card_le _)
  have := few (w.add (.step i run x Output.refused []))
  simp only [Log.add, List.length_cons] at this
  exact ⟨this.trans (by omega), fun _ _ => (Nat.add_le_add_right few' _).trans (by omega)⟩

/-! ## Rounds -/
/-- The log has at most n events, the corrupt parties are those of C, and each run was started as cmd allows. -/
structure Shape (D : Deal) (C : Finset Party) (n : ℕ) (cmd : Party → ℕ → Command types → Prop) (w : Conf F T N) : Prop where
  (pub : w.log.pub = D.table) (shared : w.shared = D.κ) (short : w.log.events.length ≤ n) (corrupt : ∀ i, w.log.Corrupt i ↔ i ∈ C)
  (started : ∀ i run c, w.log.Started i run c → cmd i run c)
/-- No party has noted a release. -/
def Silent (w : Log (scheme F T N)) : Prop := ∀ i run y, ¬ w.Noted i run (.release y)
variable {D : Deal} {n run : ℕ} {cmd cmd' : Party → ℕ → Command types → Prop} {x : Party → Command types ⊕ Input}
theorem Shape.more {w : Conf F T N} {n'} (h : Shape D C n cmd w) (l : n ≤ n') (u : ∀ i r c, cmd i r c → cmd' i r c) :
    Shape D C n' cmd' w := ⟨h.pub, h.shared, h.short.trans l, h.corrupt, fun _ _ _ s => u _ _ _ (h.started _ _ _ s)⟩
theorem started_add {w : Log (scheme F T N)} {i j x run' c o m} (h : (w.add (.step j run x o m)).Started i run' c) :
    w.Started i run' c ∨ i = j ∧ run' = run ∧ x = .inl c := by
  obtain ⟨o', m', e⟩ := h
  rcases List.mem_cons.1 e with e | e
  · cases e; exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨o', m', e⟩
theorem corrupt_add {w : Log (scheme F T N)} {i j x o m} : (w.add (.step j run x o m)).Corrupt i ↔ w.Corrupt i := by
  simp [Log.Corrupt, Log.add]
theorem shape_start (D : Deal) : Shape D C 128 (fun _ _ _ => False) (D.start F T N C) :=
  ⟨rfl, rfl, by simpa [Deal.start] using card_le_univ C, fun i => by simp [Log.Corrupt, Deal.start],
    fun _ _ _ ⟨_, _, e⟩ => by simp [Deal.start] at e⟩
theorem silent_start (D : Deal) : Silent (D.start F T N C).log := fun _ _ _ ⟨_, _, _, e, _⟩ => by simp [Deal.start] at e
theorem round_shape (l : List Party) {w : Conf F T N} (h : Shape D C n cmd w) (u : ∀ j ∈ l, ∀ c, x j = .inl c → cmd j run c) :
    Plays g st (rounds F T N run x l) w fun r => Shape D C (n + l.length) cmd r.2 := by
  induction l generalizing w n with
  | nil => exact h
  | cons j l ih =>
    refine Sure.bind (answer_log w j run (x j)) fun r e => Plays.map (Sure.mono (ih (n := n + 1) ?_ fun i m => u i (.tail _ m))
      fun _ s => s.more (by simp; omega) fun _ _ _ => id)
    rcases e with ⟨e | ⟨o, m, e⟩, e', -⟩
    · exact ⟨e ▸ h.pub, e' ▸ h.shared, e ▸ h.short.trans (Nat.le_succ _), e ▸ h.corrupt, e ▸ h.started⟩
    · exact ⟨e ▸ h.pub, e' ▸ h.shared, e ▸ Nat.succ_le_succ h.short, e ▸ fun i => corrupt_add.trans (h.corrupt i), e ▸ fun _ _ c s =>
        (started_add s).elim (h.started _ _ _) fun v => v.1 ▸ v.2.1 ▸ u j (.head _) c v.2.2⟩
/-- A party outside the list keeps its state and adds no event. -/
theorem round_out (l : List Party) (w : Conf F T N) : Plays g st (rounds F T N run x l) w fun r =>
    (∀ j ∉ l, r.1 j = none ∧ r.2.state j = w.state j) ∧ w.log.events ⊆ r.2.log.events ∧
      ∀ e ∈ r.2.log.events, e ∈ w.log.events ∨ ∃ j ∈ l, ∃ o n, e = .step j run (x j) o n := by
  induction l generalizing w with
  | nil => exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => id, fun _ => .inl⟩
  | cons j l ih =>
    refine Sure.bind (answer_log w j run (x j)) fun r ⟨e, _, same⟩ => Plays.map (Sure.mono (ih r.2) fun v ⟨a, b, c⟩ =>
      ⟨fun i m => ?_, fun y m => b ?_, fun y m => (c y m).elim (fun m => ?_) fun ⟨i, u, e⟩ => .inr ⟨i, .tail _ u, e⟩⟩)
    · have ne : i ≠ j := fun e => m (e ▸ .head _)
      have u := a i fun u => m (.tail _ u)
      exact ⟨(update_of_ne ne ..).trans u.1, u.2.trans (same i ne)⟩
    · rcases e with e | ⟨o, n, e⟩ <;> rw [e]
      exacts [m, .tail _ m]
    · rcases e with e | ⟨o, n, e⟩ <;> rw [e] at m
      exacts [.inl m, (List.mem_cons.1 m).elim (fun e => .inr ⟨j, .head _, o, n, e⟩) .inl]
theorem round_steps (l : List Party) (nd : l.Nodup) {w : Conf F T N} (clean : ∀ j ∈ l, ¬ w.log.Corrupt j)
    (fresh : ∀ j ∈ l, (x j).isLeft → ∀ c, ¬ w.log.Started j run c) (small : w.log.events.length + l.length ≤ 2 ^ 40)
    {Q : Party → Output × State E → Prop} (h : ∀ j ∈ l, ∃ x', input (w.state j).secrets (x j) = some x' ∧
      Sure (answers F g (w.state j).secrets.keys) (st (w.state j) run x') (Q j)) :
    Plays g st (rounds F T N run x l) w fun r =>
      (∀ j ∈ l, ∃ o, r.1 j = some o ∧ Q j (o, r.2.state j) ∧ .step j run (x j) o (notes o) ∈ r.2.log.events) ∧
      ∀ e ∈ r.2.log.events, e ∈ w.log.events ∨ ∃ j ∈ l, ∃ o, r.1 j = some o ∧ e = .step j run (x j) o (notes o) := by
  induction l generalizing w with
  | nil => exact ⟨nofun, fun _ => .inl⟩
  | cons j l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨x', hx, hs⟩ := h j (.head _)
    have other {i} (m : i ∈ l) : i ≠ j := fun e => out (e ▸ m)
    refine Sure.bind (answer_step ⟨clean j (.head _), allows_short (by simp at small; omega) .., fresh j (.head _)⟩ hx hs) ?_
    rintro ⟨y, w'⟩ ⟨o, q, rfl, log, -, same⟩
    dsimp only at q log same
    refine Plays.map (Sure.mono ((ih (w := w') nd (fun i m => log ▸ corrupt_add.not.2 (clean i (.tail _ m)))
      (fun i m u c s => (started_add (log ▸ s)).elim (fresh i (.tail _ m) u c) fun e => other m e.1)
      (by simp [log, Log.add] at small ⊢; omega) fun i m => same i (other m) ▸ h i (.tail _ m)).and (round_out l w')) ?_)
    rintro r ⟨⟨a, d⟩, b, c, -⟩
    rw [log] at c d
    refine ⟨fun i m => ?_, fun e m => (d e m).elim (fun m => (List.mem_cons.1 m).elim (fun e => ?_) .inl) fun ⟨i, m, o, u, e⟩ =>
      .inr ⟨i, .tail _ m, o, (update_of_ne (other m) ..).trans u, e⟩⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨o, update_self .., (b i out).2 ▸ q, c (.head _)⟩
      · obtain ⟨o, e, u⟩ := a i m
        exact ⟨o, (update_of_ne (other m) ..).trans e, u⟩
    · exact .inr ⟨j, .head _, o, update_self .., e⟩
variable {S : Finset Party} {w : Conf F T N}
/-- What a round with the parties of S leaves. -/
structure Went (S : Finset Party) (run : ℕ) (x : Party → Command types ⊕ Input) (Q : Party → Output × State E → Prop)
    (w : Conf F T N) (r : ByParty Output × Conf F T N) : Prop where
  yes : ∀ j ∈ S, ∃ o, r.1 j = some o ∧ Q j (o, r.2.state j) ∧ .step j run (x j) o (notes o) ∈ r.2.log.events
  no : ∀ j ∉ S, r.1 j = none ∧ r.2.state j = w.state j
  grows : w.log.events ⊆ r.2.log.events
  new : ∀ e ∈ r.2.log.events, e ∈ w.log.events ∨ ∃ j ∈ S, ∃ o, r.1 j = some o ∧ e = .step j run (x j) o (notes o)
theorem round_all (h : Shape D C n cmd w) (small : n ≤ 2 ^ 30) (good : ∀ j ∈ S, j ∉ C)
    (fresh : ∀ j ∈ S, (x j).isLeft → ∀ c, ¬ cmd j run c) (more : ∀ i r c, cmd i r c → cmd' i r c)
    (u : ∀ j ∈ S, ∀ c, x j = .inl c → cmd' j run c) {Q : Party → Output × State E → Prop}
    (spec : ∀ j ∈ S, ∃ x', input (w.state j).secrets (x j) = some x' ∧
      Sure (answers F g (w.state j).secrets.keys) (st (w.state j) run x') (Q j)) :
    Plays g st (rounds F T N run x S.toList) w fun r => Shape D C (n + 128) cmd' r.2 ∧ Went S run x Q w r := by
  have len : S.toList.length ≤ 128 := by simpa using card_le_univ S
  refine (((round_shape S.toList (h.more le_rfl more) fun j m => u j (mem_toList.1 m)).and
    (round_steps S.toList S.nodup_toList (fun j m c => good j (mem_toList.1 m) ((h.corrupt j).1 c))
      (fun j m l c s => fresh j (mem_toList.1 m) l c (h.started _ _ _ s)) (by have := h.short; omega)
      fun j m => spec j (mem_toList.1 m))).and (round_out _ w)).mono ?_
  rintro r ⟨⟨a, b, e⟩, c, d, -⟩
  exact ⟨a.more (by omega) fun _ _ _ => id, fun j m => b j (mem_toList.2 m), fun j m => c j (mt mem_toList.1 m), d,
    fun y m => (e y m).imp_right fun ⟨j, m, u⟩ => ⟨j, mem_toList.1 m, u⟩⟩
theorem round_message {y : Party → Input} (h : Shape D C n cmd w) (small : n ≤ 2 ^ 30) (good : ∀ j ∈ S, j ∉ C)
    {Q : Party → Output × State E → Prop} (spec : ∀ j ∈ S, ∃ x', input (w.state j).secrets (.inr (y j)) = some x' ∧
      Sure (answers F g (w.state j).secrets.keys) (st (w.state j) run x') (Q j)) :
    Plays g st (rounds F T N run (fun j => .inr (y j)) S.toList) w fun r =>
      Shape D C (n + 128) cmd r.2 ∧ Went S run (fun j => .inr (y j)) Q w r :=
  round_all h small good (fun _ _ u => by cases u) (fun _ _ _ => id) (fun _ _ _ u => by cases u) spec
theorem Went.eq {o : Party → Output} {s : Party → State E} {r} (h : Went S run x (fun j y => y = (o j, s j)) w r) {j} (m : j ∈ S) :
    r.1 j = some (o j) ∧ r.2.state j = s j ∧ .step j run (x j) (o j) (notes (o j)) ∈ r.2.log.events := by
  obtain ⟨_, e, q, u⟩ := h.yes j m
  obtain ⟨rfl, q'⟩ := Prod.mk.inj q
  exact ⟨e, q', u⟩
theorem Went.silent {Q r} (h : Went S run x Q w r) (mute : ∀ j ∈ S, ∀ o, r.1 j = some o → notes o = []) (s : Silent w.log) :
    Silent r.2.log := fun i n y ⟨a, b, c, m, u⟩ => by
  rcases h.new _ m with m | ⟨j, mj, o, e, v⟩
  · exact s i n y ⟨a, b, c, m, u⟩
  · cases v; rw [mute _ mj _ e] at u; cases u
theorem on_of {L : ByParty β} (yes : ∀ j ∈ S, (L j).isSome) (no : ∀ j ∉ S, L j = none) : On (· ∈ S) L := fun j =>
  ⟨fun s => by_contra fun m => by simp [no j m] at s, yes j⟩
end Graupel.Flat.Witness
