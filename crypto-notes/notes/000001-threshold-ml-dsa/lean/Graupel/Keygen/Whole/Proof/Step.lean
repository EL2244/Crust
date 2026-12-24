import Graupel.Keygen.Whole.Proof.Plan
/-! # Key generation: the results of one step under the random oracles -/
noncomputable section
namespace Graupel.Keygen.Whole.Order
open Classical Finset Function Common Common.Threshold
open Checks (Bits Weights Shown)
open Moulin (Fp)

/-! ## Tables -/
/-- The table t' holds all answers of the table t. -/
def Grows (t t' : Answers) : Prop := ∀ z a, t z = some a → t' z = some a
theorem Grows.refl (t : Answers) : Grows t t := fun _ _ h => h
theorem Grows.trans {t t' t'' : Answers} (h : Grows t t') (h' : Grows t' t'') : Grows t t'' := fun z a e => h' z a (h z a e)
theorem ro_keeps {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {t : Tab V} {r} (hr : r ∈ (ro ν z t).support) :
    (∀ y a, t y = some a → r.2 y = some a) ∧ r.2 z = some r.1 := by
  obtain ⟨e, h⟩ := mem_ro ν hr
  refine ⟨fun y a ha => ?_, by rw [e, update_self]⟩
  rw [e]; by_cases hy : y = z
  · subst hy; rw [update_self, h a ha]
  · rwa [update_of_ne hy]
theorem grows_ro {z : Oracle ⊕ Stream} {t : Answers} {r} (hr : r ∈ (ro dist z t).support) :
    Grows t r.2 ∧ r.2 z = some r.1 := ro_keeps dist hr
/-- Each program only adds answers to the table. -/
theorem grows_law {α : Type} (p : Code α) (t : Answers) : ∀ r ∈ (lawWith (ro dist) p t).support, Grows t r.2 :=
  lawWith_inv (h := ro dist) (Inv := Grows t) (fun _ _ h _ hr => h.trans (grows_ro hr).1) p (Grows.refl t)
theorem reads_mono {α : Type} {t t' : Answers} (h : Grows t t') {p : Code α} {a : α} : Reads t p a → Reads t' p a := by
  induction p with
  | ret b => exact id
  | draw l k ih => exact id
  | ask z k ih => exact fun ⟨u, e, hu⟩ => ⟨u, h z u e, ih u hu⟩
theorem reads_unique {α : Type} {t : Answers} {p : Code α} {a b : α} : Reads t p a → Reads t p b → a = b := by
  induction p with
  | ret c => exact fun e e' => Eq.trans (Eq.symm e) e'
  | draw l k ih => exact False.elim
  | ask z k ih => rintro ⟨u, e, hu⟩ ⟨u', e', hu'⟩; obtain rfl := Option.some.inj (e.symm.trans e'); exact ih u hu hu'
theorem next_mono {t t' : Answers} (h : Grows t t') {ι : ℕ} {v v' : View} : Next t ι v v' → Next t' ι v v' :=
  fun ⟨r, p, e, hp⟩ => ⟨r, p, e, reads_mono h hp⟩
/-- The program makes no draw. -/
def Plain {α : Type} : Code α → Prop | .ret _ => True | .draw .. => False | .ask _ k => ∀ u, Plain (k u)
theorem reads_of_mem {α : Type} {p : Code α} (hp : Plain p) {t : Answers} {r : α × Answers}
    (hr : r ∈ (lawWith (ro dist) p t).support) : Reads r.2 p r.1 := by
  induction p generalizing t with
  | ret b => rw [mem_lawWith_pure.1 hr]; rfl
  | draw l k ih => exact hp.elim
  | ask z k ih =>
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ⟨y.1, grows_law _ _ r hb _ _ (grows_ro hy).2, ih y.1 (hp _) hb⟩
/-- A program that reads its answers from the table returns that value and leaves the table alone. -/
theorem law_of_reads {α : Type} {p : Code α} {t : Answers} {a : α} (h : Reads t p a) :
    lawWith (ro dist) p t = .pure (a, t) := by
  induction p with
  | ret b => rw [show b = a from h]; rfl
  | draw l k ih => exact h.elim
  | ask z k ih =>
    obtain ⟨u, e, hu⟩ := h
    show (ro dist z t).bind _ = _
    rw [ro_some dist e, PMF.pure_bind]; exact ih u hu

/-! ## Replies -/
/-- The reply x to round ι moves the view from v to the last argument, with the answers of the table t. -/
inductive Takes (t : Answers) (v : View) : ℕ → Reply → View → Prop
  | begin : Takes t v 22 .begin v
  | opened (came ω y A a a') (hA : t (.inl (.expandA (ω.bytes 10))) = some A) (ha : t (.inl (.halvesSk (ω.bytes 12))) = some a)
      (ha' : t (.inl (.halvesOk (ω.bytes 12))) = some a') : Takes t v 23 (.opened came ω y) { v with
        came, coin := update v.coin 0 ω, table := ⟨⟨ω.bytes 10, 0, ω.bytes 12, 0, 0⟩, A, a, a'⟩
        forms := fun | .bit b => came (.bit b) | _ => 0 }
  | sums (y τ x) : Takes t v 24 (.sums y τ x) { v with table := { v.table with
        bodiesSk := (phi v.opened v.table v.gamma 0 + y).1, bodiesOk := (phi v.opened v.table v.gamma 0 + y).2
        t := image v.table.A (pairOf v.opened) + τ } }
  | projection (ω b) (h : t (.inr (.projection ω)) = some b) :
      Takes t v 25 (.coin ω) { v with coin := update v.coin 1 ω, bits := b }
  | lengths (shown second third) : Takes t v 26 (.lengths shown second third) { v with
      shown := fun b => shown b + if b = 54 then Projection.image v.bits (tie v.gamma (autoOf v.opened)) 0 else 0
      forms := fun | .second r => second r | .third r => third r | f => v.forms f }
  | claims (ω w) (h : t (.inr (.claims ω)) = some w) :
      Takes t v 27 (.coin ω) { v with coin := update v.coin 2 ω, weights := w }
  | digits (J) : Takes t v 28 (.digits J) { v with forms := fun | .digit d => J d | f => v.forms f }
  | lists (ω y φ) (h : t (.inr (.forms ω)) = some φ) :
      Takes t v 29 (.lists ω y) { v with coin := update v.coin 3 ω, lists := y, factors := φ }
  | commits (c) : Takes t v 30 (.commits c) { v with commits := c }
  | store (handle keys) : Takes t v 31 (.store handle keys) v
theorem take_plain {v : View} {ι : ℕ} {x : Reply} {p : Code View} (h : v.take ι x = some p) : Plain p := by
  unfold View.take at h
  split at h <;> cases h <;> first | trivial | exact fun _ => trivial | exact fun _ _ _ => trivial
theorem take_range {v : View} {ι : ℕ} {x : Reply} {p : Code View} (h : v.take ι x = some p) : 22 ≤ ι ∧ ι ≤ 31 := by
  unfold View.take at h
  split at h <;> first | omega | cases h
theorem takes_of_reads {t : Answers} {v v' : View} {ι : ℕ} {x : Reply} {p : Code View} (h : v.take ι x = some p)
    (hp : Reads t p v') : Takes t v ι x v' := by
  unfold View.take at h
  split at h <;> cases h
  · cases hp; exact .begin
  · obtain ⟨A, hA, a, ha, a', ha', rfl⟩ := hp; exact .opened _ _ _ A a a' hA ha ha'
  · cases hp; exact .sums ..
  · obtain ⟨b, h, rfl⟩ := hp; exact .projection _ b h
  · cases hp; exact .lengths ..
  · obtain ⟨b, h, rfl⟩ := hp; exact .claims _ b h
  · cases hp; exact .digits _
  · obtain ⟨b, h, rfl⟩ := hp; exact .lists _ _ b h
  · cases hp; exact .commits _
  · cases hp; exact .store ..
theorem Takes.reads {t : Answers} {v v' : View} {ι : ℕ} {x : Reply} (h : Takes t v ι x v') :
    ∃ p, v.take ι x = some p ∧ Reads t p v' := by
  cases h with
  | opened came ω y A a a' hA ha ha' => exact ⟨_, rfl, A, hA, a, ha, a', ha', rfl⟩
  | projection ω b h => exact ⟨_, rfl, b, h, rfl⟩
  | claims ω b h => exact ⟨_, rfl, b, h, rfl⟩
  | lists ω y b h => exact ⟨_, rfl, b, h, rfl⟩
  | _ => exact ⟨_, rfl, rfl⟩
theorem next_iff {t : Answers} {ι : ℕ} {v v' : View} : Next t ι v v' ↔ ∃ x, Takes t v ι x v' :=
  ⟨fun ⟨x, _, h, hp⟩ => ⟨x, takes_of_reads h hp⟩, fun ⟨x, h⟩ => let ⟨p, e, hp⟩ := h.reads; ⟨x, p, e, hp⟩⟩
theorem Takes.next {t : Answers} {v v' : View} {ι : ℕ} {x : Reply} (h : Takes t v ι x v') : Next t ι v v' := next_iff.2 ⟨x, h⟩
theorem Takes.range {t : Answers} {v v' : View} {ι : ℕ} {x : Reply} (h : Takes t v ι x v') : 22 ≤ ι ∧ ι ≤ 31 :=
  let ⟨_, e, _⟩ := h.reads; take_range e
theorem Takes.mono {t t' : Answers} (g : Grows t t') {v v' : View} {ι : ℕ} {x : Reply} (h : Takes t v ι x v') :
    Takes t' v ι x v' := let ⟨_, e, hp⟩ := h.reads; takes_of_reads e (reads_mono g hp)

/-! ## The fields after a note and after a message -/
section
variable (T N : ℕ) (C : Finset Party) (s : Run) (i : Party) (x : Reply) (ι : ℕ) (v : View) (u : Padded)
@[simp] theorem note_draws : (s.note i x).draws = s.draws := by cases x <;> rfl
@[simp] theorem note_streams : (s.note i x).streams = s.streams := by cases x <;> rfl
@[simp] theorem note_keys : (s.note i x).keys = s.keys := by cases x <;> rfl
@[simp] theorem note_held : (s.note i x).held = s.held := by cases x <;> rfl
@[simp] theorem note_round : (s.note i x).round = s.round := by cases x <;> rfl
@[simp] theorem note_sent : (s.note i x).sent = s.sent := by cases x <;> rfl
@[simp] theorem note_pads : (s.note i x).pads = s.pads := by cases x <;> rfl
@[simp] theorem note_share : (s.note i x).share T = s.share T := by cases x <;> rfl
@[simp] theorem send_draws : (s.send T N C i ι v u).2.draws = s.draws := rfl
@[simp] theorem send_streams : (s.send T N C i ι v u).2.streams = s.streams := rfl
@[simp] theorem send_keys : (s.send T N C i ι v u).2.keys = s.keys := rfl
@[simp] theorem send_held : (s.send T N C i ι v u).2.held = s.held := rfl
@[simp] theorem send_round : (s.send T N C i ι v u).2.round = update s.round i ι := rfl
@[simp] theorem send_sent : (s.send T N C i ι v u).2.sent = update s.sent i (update (s.sent i) ι (some v)) := rfl
@[simp] theorem send_named : (s.send T N C i ι v u).2.named = s.named := rfl
@[simp] theorem send_extra : (s.send T N C i ι v u).2.extra = s.extra := rfl
@[simp] theorem send_stored : (s.send T N C i ι v u).2.stored = s.stored := rfl
@[simp] theorem send_share : (s.send T N C i ι v u).2.share T = s.share T := rfl
@[simp] theorem send_points : (s.send T N C i ι v u).2.points T N C = s.points T N C := rfl
/-- The padded part of the message that party i sends in round ι on the view v. -/
def padded : Padded :=
  if ∀ j ∈ honest N C, (update s.sent i (update (s.sent i) ι (some v)) j ι).map (·.padName ι) = some (v.padName ι) then
    ∑ j ∈ honest N C, s.share T j v ι - ∑ j ∈ (honest N C).erase i, s.pads j ι else u
theorem send_pads : (s.send T N C i ι v u).2.pads = update s.pads i (update (s.pads i) ι (padded T N C s i ι v u)) := rfl
theorem send_padded : (s.send T N C i ι v u).1.padded = padded T N C s i ι v u := by
  have h : ∀ (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] (m₁ m₂ m₃ m₄ : Message) (y : Padded), m₁.padded = y →
      m₂.padded = y → m₃.padded = y → m₄.padded = y → (if a then m₁ else if b then m₂ else if c then m₃ else m₄).padded = y := by
    intros; split_ifs <;> assumption
  unfold Run.send; dsimp only
  refine h _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> (dsimp only; rfl)
end
/-- The parts of a reply that go to one party come in the rounds 23, 24 and 31 alone. -/
theorem Takes.named {t : Answers} {v v' : View} {ι : ℕ} {x : Reply} (h : Takes t v ι x v') (hι : ι ≠ 23) (s : Run) (i : Party) :
    (s.note i x).named = s.named := by cases h <;> first | rfl | omega
theorem Takes.extra {t : Answers} {v v' : View} {ι : ℕ} {x : Reply} (h : Takes t v ι x v') (hι : ι ≠ 24) (s : Run) (i : Party) :
    (s.note i x).extra = s.extra := by cases h <;> first | rfl | omega
theorem Takes.stored {t : Answers} {v v' : View} {ι : ℕ} {x : Reply} (h : Takes t v ι x v') (hι : ι ≠ 31) (s : Run) (i : Party) :
    (s.note i x).stored = s.stored := by cases h <;> first | rfl | omega
theorem Takes.last {t : Answers} {v v' : View} {x : Reply} (h : Takes t v 31 x v') :
    v' = v ∧ ∃ handle keys, x = .store handle keys := by cases h; exact ⟨rfl, _, _, rfl⟩

/-! ## One step -/
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop}
/-- The rest of a step, once the reply has moved the view to v'. -/
def after (T N : ℕ) (C : Finset Party) (loads : Table → Prop) (s : Run) (i : Party) (x : Reply) (v' : View) :
    Code (Option (Message ⊕ Secrets) × Run) :=
  if ¬ s.Passes T N C loads i (s.view i) v' (s.round i) then pure (none, { s with round := update s.round i 0 }) else
  if s.round i = 31 then
    pure (some (.inr ((s.note i x).secrets T N C i v')), { s.note i x with round := update (s.note i x).round i 32 }) else
  (fun u => (some (.inl ((s.note i x).send T N C i (s.round i + 1) v' u).1), ((s.note i x).send T N C i (s.round i + 1) v' u).2)) <$>
    sample (unif Padded)
theorem step_none {s : Run} {i : Party} {x : Reply} (h : (s.view i).take (s.round i) x = none) :
    s.step T N C loads i x = pure (none, s) := by
  unfold Run.step; simp only [h]
theorem step_some {s : Run} {i : Party} {x : Reply} {p : Code View} (h : (s.view i).take (s.round i) x = some p) :
    s.step T N C loads i x = p >>= after T N C loads s i x := by
  unfold Run.step; simp only [h]; rfl
/-- The results of a step of party i on the reply x, where t' is the table after the step. -/
inductive Stepped (T N : ℕ) (C : Finset Party) (loads : Table → Prop) (s : Run) (i : Party) (x : Reply) (t' : Answers) :
    Option (Message ⊕ Secrets) × Run → Prop
  | ignored (h : (s.view i).take (s.round i) x = none) : Stepped T N C loads s i x t' (none, s)
  | failed (v') (h : Takes t' (s.view i) (s.round i) x v') (hp : ¬ s.Passes T N C loads i (s.view i) v' (s.round i)) :
      Stepped T N C loads s i x t' (none, { s with round := update s.round i 0 })
  | stored (handle keys) (hx : x = .store handle keys) (hι : s.round i = 31)
      (hp : s.Passes T N C loads i (s.view i) (s.view i) 31) :
      Stepped T N C loads s i x t' (some (.inr ((s.note i x).secrets T N C i (s.view i))),
        { s with round := update s.round i 32, stored := some (s.stored.getD (handle, keys)) })
  | sent (v' u) (h : Takes t' (s.view i) (s.round i) x v') (hι : s.round i ≠ 31)
      (hp : s.Passes T N C loads i (s.view i) v' (s.round i)) :
      Stepped T N C loads s i x t' (some (.inl ((s.note i x).send T N C i (s.round i + 1) v' u).1),
        ((s.note i x).send T N C i (s.round i + 1) v' u).2)
/-- Each result of a step has one of the four forms, and the table grows. An ignored reply leaves the table alone. -/
theorem stepped {s : Run} {i : Party} {x : Reply} {t : Answers} {r : (Option (Message ⊕ Secrets) × Run) × Answers}
    (hr : r ∈ (lawWith (ro dist) (s.step T N C loads i x) t).support) :
    Stepped T N C loads s i x r.2 r.1 ∧ Grows t r.2 ∧ ((s.view i).take (s.round i) x = none → r.2 = t) := by
  refine ⟨?_, grows_law _ _ r hr, fun h => by rw [step_none h, mem_lawWith_pure] at hr; rw [hr]⟩
  rcases h : (s.view i).take (s.round i) x with _ | p
  · rw [step_none h, mem_lawWith_pure] at hr; rw [hr]; exact .ignored h
  rw [step_some h, mem_lawWith_seq] at hr
  obtain ⟨y, hy, hr⟩ := hr
  have ht := takes_of_reads h (reads_of_mem (take_plain h) hy)
  unfold after at hr
  split_ifs at hr with hp hι
  · rw [mem_lawWith_pure] at hr; subst hr
    rw [hι] at ht hp
    obtain ⟨e, handle, keys, rfl⟩ := ht.last
    rw [e] at hp ⊢
    exact .stored handle keys rfl hι hp
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    rw [(mem_lawWith_sample.1 hz).2]
    exact .sent _ _ ht hι hp
  · rw [mem_lawWith_pure] at hr; subst hr; exact .failed _ ht hp
/-- A step leaves the draws, the streams, the stored keys and the shares alone. -/
theorem Stepped.fixed {s : Run} {i : Party} {x : Reply} {t' : Answers} {y : Option (Message ⊕ Secrets) × Run}
    (h : Stepped T N C loads s i x t' y) :
    y.2.draws = s.draws ∧ y.2.streams = s.streams ∧ y.2.keys = s.keys ∧ y.2.held = s.held := by
  cases h <;> simp

/-! ## The other answers -/
variable {E : Evaluator} {F : Primitives E}
/-- A move of signing leaves the state of key generation alone. -/
theorem answer_move {m : Move (scheme F T N)} {u : Run × Config (scheme F T N) × List Graupel.Release.Entry} {t : Answers} {r}
    (hr : r ∈ (lawWith (ro dist) ((host T N C loads F).answer (.inl m) u) t).support) : r.1.2.1 = u.1 ∧ Grows t r.2 := by
  refine ⟨?_, grows_law _ _ r hr⟩
  obtain ⟨s, g, l⟩ := u
  simp only [host] at hr
  split_ifs at hr
  · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
  · rw [mem_lawWith_pure.1 hr]
/-- A call of a stream leaves all states alone. -/
theorem answer_stream {z : Stream} {u : Run × Config (scheme F T N) × List Graupel.Release.Entry} {t : Answers} {r}
    (hr : r ∈ (lawWith (ro dist) ((host T N C loads F).answer (.inr (.inl z)) u) t).support) :
    r.1.2 = u ∧ Grows t r.2 ∧ r.2 (.inr z) = some r.1.1 := by
  refine ⟨?_, grows_law _ _ r hr, ?_⟩
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    rw [lawWith_call] at hy; exact (grows_ro hy).2

/-! ## One answer of a run on fixed draws -/
variable {w : Held} {lift : Party → RQ}
theorem fixed_name (σ : Names) (n s g) : fixed T N C loads F w lift (.inr σ) (n, s, g) =
    pure ((), if n.isSome then (n, s, g) else (some σ, { s with round := fun _ => 22 }, g)) := rfl
theorem fixed_move (m : Move (scheme F T N)) (n u) : fixed T N C loads F w lift (.inl (.inl m)) (n, u) =
    (fun r => (r.1, n, r.2)) <$> (host T N C loads F).answer (.inl m) u := rfl
theorem fixed_stream (z : Stream) (n u) : fixed T N C loads F w lift (.inl (.inr (.inl z))) (n, u) =
    (fun r => (r.1, n, r.2)) <$> (host T N C loads F).answer (.inr (.inl z)) u := rfl
theorem fixed_step (i : Party) (x : Reply) (n s g l) : fixed T N C loads F w lift (.inl (.inr (.inr (i, x)))) (n, s, g, l) =
    if i ∉ honest N C then pure (none, n, s, g, l) else
      (fun y => (y.1.bind Sum.getLeft?, n, { y.2 with held := 0 },
        (y.1.bind Sum.getRight?).elim g fun p => ⟨{ g.log with pub := p.table },
          update g.state i ⟨{ p with share := p.share + lift i }, fun _ => .idle, fun _ => none⟩, ()⟩, l)) <$>
        (s.holding N C n w).step T N C loads i x := rfl
theorem holding_step {n : Option Names} {s : Run} {i : Party} {x : Reply} {t' : Answers} {y : Option (Message ⊕ Secrets) × Run}
    (h : Stepped T N C loads (s.holding N C n w) i x t' y) : ({ y.2 with held := 0 } : Run).holding N C n w = y.2 := by
  have e : handed N C (n.getD 0) w = y.2.held := h.fixed.2.2.2.symm
  unfold Run.holding; rw [e]
/-- How one answer moves the named shares n and the state s of key generation, where t' is the table after it. -/
inductive Moved (T N : ℕ) (C : Finset Party) (loads : Table → Prop) (w : Held) (n : Option Names) (s : Run) (t' : Answers) :
    Option Names → Run → Prop
  | still : Moved T N C loads w n s t' n s
  | named (σ) (h : n = none) : Moved T N C loads w n s t' (some σ) { s with round := fun _ => 22 }
  | step (i x y) (hi : i ∈ honest N C) (h : Stepped T N C loads (s.holding N C n w) i x t' y) :
      Moved T N C loads w n s t' n { y.2 with held := 0 }
theorem moved {x : Call T N F ⊕ Names} {u : Stage T N F} {t : Answers} {r}
    (hr : r ∈ (lawWith (ro dist) (fixed T N C loads F w lift x u) t).support) :
    Moved T N C loads w u.1 u.2.1 r.2 r.1.2.1 r.1.2.2.1 ∧ Grows t r.2 := by
  refine ⟨?_, grows_law _ _ r hr⟩
  obtain ⟨n, s, g, l⟩ := u
  rcases x with (m | z | ⟨i, x⟩) | σ
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 (fixed_move m n _ ▸ hr)
    dsimp only; rw [(answer_move hy).1]; exact .still
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 (fixed_stream z n _ ▸ hr)
    dsimp only; rw [(answer_stream hy).1]; exact .still
  · rw [fixed_step] at hr
    split_ifs at hr with hi
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      exact .step i x y.1 hi (stepped hy).1
    · rw [mem_lawWith_pure.1 hr]; exact .still
  · rw [fixed_name] at hr
    rw [mem_lawWith_pure.1 hr]
    cases n with
    | none => exact .named σ rfl
    | some _ => exact .still
end Graupel.Keygen.Whole.Order
