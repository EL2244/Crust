import Graupel.Proof.BindSlot
import Graupel.Proof.HeadPoly
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Proof.TwoWholeWidePlan
import Graupel.Witness.Reuse.Spec
import Graupel.Witness.RunGame
/-! # Graupel: moves and rounds of the game with a given step, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Reuse
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {st : State E → ℕ → Input → Code E (Output × State E)}
  {C : Finset Party} {α β : Type} {g : (z : Oracle) → z.Ans}

/-! ## The real game -/
theorem countBlocks_step (w : Log (scheme F T N)) : countBlocks F T N step w = blocks F T N w := by
  unfold countBlocks blocks
  congr 2
  funext e
  rcases e with ⟨i, run, (c | y), out, n⟩ | i
  · rcases c with _ | _ | _ | _ | (a | a) <;> rfl
  · rfl
  · rfl
theorem modelOf_step : modelOf F T N step = model F T N := by
  unfold modelOf model
  congr 1
  funext w i run x
  exact congrArg (fun b => b ≤ 2 ^ 64 ∧ _) (countBlocks_step (w.add (Event.step i run x Output.refused [])))
/-- With step, the game is the real one. -/
theorem forgeOf_step (A : Threshold.Adversary (schemeOf F T N step) (Forgery types)) : forgeOf F T N step C A = forge F T N .opened C A := by
  unfold forgeOf forge; rw [modelOf_step]; rfl

/-! ## Moves -/
variable (F T N st) in
abbrev ConfOf := Config (schemeOf F T N st)
def PlaysOf (g : (z : Oracle) → z.Ans) (p : PlayerOf F T N st α) (w : ConfOf F T N st) (P : α × ConfOf F T N st → Prop) : Prop :=
  Sure g (p.serve (modelOf F T N st).answer w) P
variable (F C st) in
def startOf (D : Dealt) : ConfOf F T N st := ⟨⟨D.table, C.toList.map .corrupt⟩, D.state E T N, ()⟩
theorem sure_gameOf {win : Goal (schemeOf F T N st) α} {A : Threshold.Adversary (schemeOf F T N st) α} {P : Prop → Prop}
    (h : ∀ (D : Dealt) y, (∃ s, Opens D.table.pk s) → PlaysOf g (A (D.table, y)) (startOf F st C D) fun r => Sure g (win r.1 r.2) P) :
    Sure g ((modelOf F T N st).game C win A) P :=
  sure_bind.2 (sure_bind.2 (sure_map.2 (sure_deal.mono (by rintro _ ⟨D, rfl, o⟩; exact h D _ o))))
theorem PlaysOf.bind {p : PlayerOf F T N st α} {f : α → PlayerOf F T N st β} {w P P'} (h : PlaysOf g p w P)
    (h' : ∀ r, P r → PlaysOf g (f r.1) r.2 P') : PlaysOf g (p >>= f) w P' := sure_serve_bind.2 (Sure.mono h h')
theorem PlaysOf.map {p : PlayerOf F T N st α} {f : α → β} {w} {P : β × ConfOf F T N st → Prop}
    (h : PlaysOf g p w fun r => P (f r.1, r.2)) : PlaysOf g (f <$> p) w P := h.bind fun _ u => u
theorem playsOf_asks {p : Prog Oracle Oracle.Ans α} {P} (h : Sure g p P) (w : ConfOf F T N st) :
    PlaysOf g (asksOf F T N st p) w fun y => P y.1 ∧ y.2 = w := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih => exact ih _ h
theorem answer_stepOf {w : ConfOf F T N st} {i run x x'} {Q : Output × State E → Prop}
    (ok : ¬ w.log.Corrupt i ∧ (modelOf F T N st).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t))
    (hx : input (w.state i).secrets x = some x')
    (h : Sure (answers F g (w.state i).secrets.keys) (st (w.state i) run x') Q) :
    Sure g ((modelOf F T N st).answer (.step i run x) w) fun r => ∃ o, Q (o, r.2.state i) ∧ r.1 = some (o, notes o) ∧
      r.2.log = w.log.add (.step i run x o (notes o)) ∧ ∀ j, j ≠ i → r.2.state j = w.state j := by
  rw [Model.answer, if_pos ok]
  refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y => ∃ o s, Q (o, s) ∧
    y = ((o, notes o), s)) (by rintro (_ | e); exacts [rfl, e.elim]) (Sure.via (g := g) (fun _ => sure_call.2 rfl) ?_)) ?_
  · rw [hx]; exact sure_map.2 ((sure_code h).mono fun y u => ⟨y.1, y.2, u, rfl⟩)
  · rintro ⟨_, _⟩ ⟨⟨o, s, u, rfl⟩, rfl⟩
    exact ⟨o, (congrArg (fun s => Q (o, s)) (dif_pos rfl)).mpr u, rfl, rfl, fun _ ne => dif_neg ne⟩
theorem answer_logOf (w : ConfOf F T N st) (i run x) : Sure g ((modelOf F T N st).answer (.step i run x) w) fun r =>
    r.2.log = w.log ∨ ∃ o n, r.2.log = w.log.add (.step i run x o n) := by
  rw [Model.answer]
  split_ifs
  exacts [sure_skip fun _ => sure_skip fun _ => .inr ⟨_, _, rfl⟩, .inl rfl]

/-! ## The caps -/
theorem allows_shortOf {w : Log (schemeOf F T N st)} (h : w.events.length < 2 ^ 40) (i run x) : (modelOf F T N st).allows w i run x := by
  have few (w : Log (schemeOf F T N st)) : countBlocks F T N st w ≤ w.events.length * 8 ∧
      (attemptSet F T N st w).ncard ≤ w.events.length * 56 := by
    constructor
    · refine (List.sum_le_card_nsmul _ 8 fun n m => ?_).trans (by simp)
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 m
      split
      · exact Fin.is_lt _
      · omega
    · let f : Event (schemeOf F T N st) × Attempt → Digest × Attempt := fun y => (match y.1 with
        | .step _ _ (.inl (.sign ⟨_, _, _, .inr b⟩)) .. => b.1 | _ => 0, y.2)
      refine (Set.ncard_le_ncard (t := ↑((w.events.toFinset ×ˢ univ).image f)) ?_).trans ?_
      · rintro ⟨rid, a⟩ ⟨i, run, ⟨h, s, m, _⟩, I, ⟨o, n, e⟩, rfl, -⟩
        exact mem_coe.2 (mem_image.2 ⟨(_, a), mem_product.2 ⟨List.mem_toFinset.2 e, mem_univ _⟩, rfl⟩)
      · rw [Set.ncard_coe_finset]
        exact card_image_le.trans (by simpa using List.toFinset_card_le _)
  have := few (w.add (.step i run x Output.refused []))
  simp only [Log.add, List.length_cons] at this
  exact ⟨this.1.trans (by omega), this.2.trans (by omega)⟩

/-! ## Rounds -/
/-- As Shape: the log has at most n events, the corrupt parties are those of C, and each run was started as cmd allows. -/
structure ShapeOf (pub : Table) (C : Finset Party) (n : ℕ) (cmd : Party → ℕ → Command types → Prop)
    (w : Log (schemeOf F T N st)) : Prop where
  (pub : w.pub = pub) (short : w.events.length ≤ n) (corrupt : ∀ i, w.Corrupt i ↔ i ∈ C)
  (started : ∀ i run c, w.Started i run c → cmd i run c)
variable {pub : Table} {n run : ℕ} {cmd cmd' : Party → ℕ → Command types → Prop} {x : Command types ⊕ Input}
theorem ShapeOf.more {w : Log (schemeOf F T N st)} {n' cmd'} (h : ShapeOf pub C n cmd w) (l : n ≤ n')
    (u : ∀ i r c, cmd i r c → cmd' i r c) : ShapeOf pub C n' cmd' w :=
  ⟨h.pub, h.short.trans l, h.corrupt, fun _ _ _ s => u _ _ _ (h.started _ _ _ s)⟩
theorem started_addOf {w : Log (schemeOf F T N st)} {i j run' c o m} (h : (w.add (.step j run x o m)).Started i run' c) :
    w.Started i run' c ∨ i = j ∧ run' = run ∧ x = .inl c := by
  obtain ⟨o', m', e⟩ := h
  rcases List.mem_cons.1 e with e | e
  · cases e; exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨o', m', e⟩
theorem corrupt_addOf {w : Log (schemeOf F T N st)} {i j o m} : (w.add (.step j run x o m)).Corrupt i ↔ w.Corrupt i := by
  simp [Log.Corrupt, Log.add]
theorem ShapeOf.add {w : Log (schemeOf F T N st)} (h : ShapeOf pub C n cmd w) {j o m} (u : ∀ c, x = .inl c → cmd j run c) :
    ShapeOf pub C (n + 1) cmd (w.add (.step j run x o m)) :=
  ⟨h.pub, Nat.succ_le_succ h.short, fun i => corrupt_addOf.trans (h.corrupt i), fun _ _ c s =>
    (started_addOf s).elim (h.started _ _ _) fun e => e.1 ▸ e.2.1 ▸ u c e.2.2⟩
theorem shape_startOf (D : Dealt) : ShapeOf D.table C 128 (fun _ _ _ => False) (startOf F st C D : ConfOf F T N st).log :=
  ⟨rfl, by simpa [startOf] using card_le_univ C, fun i => by simp [Log.Corrupt, startOf],
    fun _ _ _ ⟨_, _, e⟩ => by simp [startOf] at e⟩
theorem round_shapeOf (l : List Party) {w : ConfOf F T N st} (h : ShapeOf pub C n cmd w.log)
    (u : ∀ j ∈ l, ∀ c, x = .inl c → cmd j run c) :
    PlaysOf g (roundOf F T N st run x l) w fun r => ShapeOf pub C (n + l.length) cmd r.2.log := by
  induction l generalizing w n with
  | nil => exact h
  | cons j l ih =>
    refine Sure.bind (answer_logOf w j run x) fun r e => PlaysOf.map (Sure.mono (ih (n := n + 1) ?_ fun i m => u i (.tail _ m))
      fun _ s => s.more (by simp; omega) fun _ _ _ => id)
    rcases e with e | ⟨o, m, e⟩ <;> rw [e]
    exacts [h.more (by omega) fun _ _ _ => id, h.add (u j (.head _))]
theorem round_stepsOf (l : List Party) (nd : l.Nodup) {w : ConfOf F T N st} (clean : ∀ j ∈ l, ¬ w.log.Corrupt j)
    (fresh : x.isLeft → ∀ j ∈ l, ∀ c, ¬ w.log.Started j run c) (small : w.log.events.length + l.length ≤ 2 ^ 40)
    {Q : Party → Output × State E → Prop} (h : ∀ j ∈ l, ∃ x', input (w.state j).secrets x = some x' ∧
      Sure (answers F g (w.state j).secrets.keys) (st (w.state j) run x') (Q j)) :
    PlaysOf g (roundOf F T N st run x l) w fun r =>
      (∀ j ∈ l, ∃ o, r.1 j = some o ∧ Q j (o, r.2.state j) ∧ .step j run x o (notes o) ∈ r.2.log.events) ∧
      (∀ j ∉ l, r.1 j = none ∧ r.2.state j = w.state j) ∧ w.log.events ⊆ r.2.log.events := by
  induction l generalizing w with
  | nil => exact ⟨nofun, fun _ _ => ⟨rfl, rfl⟩, fun _ => id⟩
  | cons j l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨x', hx, hs⟩ := h j (.head _)
    have other {i} (m : i ∈ l) : i ≠ j := fun e => out (e ▸ m)
    refine Sure.bind (answer_stepOf ⟨clean j (.head _), allows_shortOf (by simp at small; omega) .., fun u => fresh u j (.head _)⟩ hx hs) ?_
    rintro ⟨y, w'⟩ ⟨o, q, rfl, log, same⟩
    dsimp only at q log same
    refine PlaysOf.map (Sure.mono (ih (w := w') nd (fun i m => log ▸ corrupt_addOf.not.2 (clean i (.tail _ m)))
      (fun u i m c s => (started_addOf (log ▸ s)).elim (fresh u i (.tail _ m) c) fun e => other m e.1)
      (by simp [log, Log.add] at small ⊢; omega) fun i m => same i (other m) ▸ h i (.tail _ m)) ?_)
    rintro r ⟨a, b, c⟩
    rw [log] at c
    refine ⟨fun i m => ?_, fun i m => ?_, fun e m => c (.tail _ m)⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨o, update_self .., (b i out).2 ▸ q, c (.head _)⟩
      · obtain ⟨o, e, u⟩ := a i m
        exact ⟨o, (update_of_ne (other m) ..).trans e, u⟩
    · have ne : i ≠ j := fun e => m (e ▸ .head _)
      have u := b i fun u => m (.tail _ u)
      exact ⟨(update_of_ne ne ..).trans u.1, u.2.trans (same i ne)⟩
theorem round_allOf {S : Finset Party} {w : ConfOf F T N st} (h : ShapeOf pub C n cmd w.log) (small : n ≤ 2 ^ 30)
    (good : ∀ j ∈ S, j ∉ C) (fresh : x.isLeft → ∀ j c, ¬ cmd j run c) (more : ∀ i r c, cmd i r c → cmd' i r c)
    (u : ∀ j ∈ S, ∀ c, x = .inl c → cmd' j run c) {Q : Party → Output × State E → Prop}
    (spec : ∀ j ∈ S, ∃ x', input (w.state j).secrets x = some x' ∧ Sure (answers F g (w.state j).secrets.keys) (st (w.state j) run x') (Q j)) :
    PlaysOf g (roundOf F T N st run x S.toList) w fun r => ShapeOf pub C (n + 128) cmd' r.2.log ∧
      (∀ j ∈ S, ∃ o, r.1 j = some o ∧ Q j (o, r.2.state j) ∧ .step j run x o (notes o) ∈ r.2.log.events) ∧
      (∀ j ∉ S, r.1 j = none ∧ r.2.state j = w.state j) ∧ w.log.events ⊆ r.2.log.events := by
  have len : S.toList.length ≤ 128 := by simpa using card_le_univ S
  refine Sure.mono (Sure.and (round_shapeOf S.toList (h.more le_rfl more) fun j m => u j (mem_toList.1 m))
    (round_stepsOf S.toList S.nodup_toList (fun j m c => good j (mem_toList.1 m) ((h.corrupt j).1 c))
      (fun l j _ c s => fresh l j c (h.started _ _ _ s)) (by have := h.short; omega) fun j m => spec j (mem_toList.1 m))) ?_
  rintro r ⟨a, b, c, d⟩
  exact ⟨a.more (by omega) fun _ _ _ => id, fun j m => b j (mem_toList.2 m), fun j m => c j (mt mem_toList.1 m), d⟩
theorem round_messageOf {S : Finset Party} {w : ConfOf F T N st} {y : Input} (h : ShapeOf pub C n cmd w.log) (small : n ≤ 2 ^ 30)
    (good : ∀ j ∈ S, j ∉ C) {Q : Party → Output × State E → Prop}
    (spec : ∀ j ∈ S, ∃ x', input (w.state j).secrets (.inr y) = some x' ∧
      Sure (answers F g (w.state j).secrets.keys) (st (w.state j) run x') (Q j)) :
    PlaysOf g (roundOf F T N st run (.inr y) S.toList) w fun r => ShapeOf pub C (n + 128) cmd r.2.log ∧
      (∀ j ∈ S, ∃ o, r.1 j = some o ∧ Q j (o, r.2.state j) ∧ .step j run (.inr y) o (notes o) ∈ r.2.log.events) ∧
      (∀ j ∉ S, r.1 j = none ∧ r.2.state j = w.state j) ∧ w.log.events ⊆ r.2.log.events :=
  round_allOf (x := .inr y) h small good (fun u => by cases u) (fun _ _ _ => id) (fun _ _ _ u => by cases u) spec

/-! ## Any move -/
/-- What a move to party i gives, whether the game refuses it, the party's code refuses the input, or the step runs. -/
theorem answer_anyOf (w : ConfOf F T N st) (i run x) {Q : Option Output → State E → Prop} (no : Q none (w.state i))
    (refused : input (w.state i).secrets x = none → Q (some .refused) (w.state i))
    (h : ∀ x', input (w.state i).secrets x = some x' →
      Sure (answers F g (w.state i).secrets.keys) (st (w.state i) run x') fun y => Q (some y.1) y.2) :
    Sure g ((modelOf F T N st).answer (.step i run x) w) fun r => Q (r.1.map (·.1)) (r.2.state i) ∧
      ∀ j, j ≠ i → r.2.state j = w.state j := by
  unfold Model.answer
  dsimp only
  split_ifs with ok
  · refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y =>
      ∃ o s, Q (some o) s ∧ y = ((o, notes o), s)) (by rintro (_ | e); exacts [rfl, e.elim]) (Sure.via (g := g)
      (fun _ => sure_call.2 rfl) ?_)) ?_
    · cases e : input (w.state i).secrets x with
      | none => exact ⟨.refused, _, refused e, rfl⟩
      | some x' => exact sure_map.2 ((sure_code (h x' e)).mono fun y u => ⟨y.1, y.2, u, rfl⟩)
    · rintro ⟨_, _⟩ ⟨⟨o, s, u, rfl⟩, rfl⟩
      exact ⟨(congrArg (Q (some o)) (dif_pos rfl)).mpr u, fun _ ne => dif_neg ne⟩
  · exact ⟨no, fun _ _ => rfl⟩
/-- A property of the parties' states that each step keeps, and what the parties reply while it holds. -/
theorem round_keepsOf {Inv : Party → State E → Prop} {Out : Party → Option Output → Prop} (l : List Party) (w : ConfOf F T N st)
    (keep : ∀ j s x', Inv j s → input s.secrets x = some x' →
      Sure (answers F g s.secrets.keys) (st s run x') fun y => Inv j y.2 ∧ Out j (some y.1))
    (no : ∀ j, Out j none) (refused : ∀ j, Out j (some .refused)) :
    PlaysOf g (roundOf F T N st run x l) w fun r => (∀ j, Inv j (w.state j) → Inv j (r.2.state j)) ∧
      ∀ j ∈ l, Inv j (w.state j) → Out j (r.1 j) := by
  induction l generalizing w with
  | nil => exact ⟨fun _ u => u, nofun⟩
  | cons i l ih =>
    refine Sure.bind (answer_anyOf (Q := fun o s => Inv i (w.state i) → Inv i s ∧ Out i o) w i run x (fun _ => ⟨‹_›, no i⟩)
      (fun _ u => ⟨u, refused i⟩) fun x' e => ?_) ?_
    · by_cases u : Inv i (w.state i)
      · exact (keep i _ x' u e).mono fun _ v _ => v
      · exact sure_all _ fun _ v => (u v).elim
    rintro ⟨y, w'⟩ ⟨hi, same⟩
    refine PlaysOf.map (Sure.mono (ih w') ?_)
    rintro ⟨z, v⟩ ⟨a, b⟩
    refine ⟨fun j u => a j ?_, fun j m u => ?_⟩
    · by_cases e : j = i
      · subst e; exact (hi u).1
      · rw [same j e]; exact u
    · dsimp only
      by_cases e : j = i
      · subst e
        rw [update_self]; exact (hi u).2
      · rcases List.mem_cons.1 m with rfl | m
        · exact (e rfl).elim
        · rw [update_of_ne e]; exact b j m (by rw [same j e]; exact u)
end Graupel.Reuse
