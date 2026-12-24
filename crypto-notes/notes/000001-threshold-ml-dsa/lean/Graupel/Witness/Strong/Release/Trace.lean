import Graupel.Witness.Release.Inside
import Graupel.Witness.Strong.More
import Graupel.Witness.Strong.Release.Spec
/-! # Graupel: each mark of the record stands for steps in the log -/
noncomputable section
namespace Graupel.Control.Trace
open Classical Finset Function Common Common.Threshold
open Graupel.LastMessage (Stays)
open Graupel.Proof.Sign (Yields)
open Graupel.Mirror (lists put_run stays_then stays_over stays_hash stays_digest pickVal yields_step yields_stays Made step_made
  input_sign input_start)
open Graupel.Control.More (Good listed)
open Graupel.Release (entries)
open Graupel.Release.Marks (Mark marked hashAt)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {α : Type}

/-! ## One step -/
variable (g) in
structure Tread (s : State E) (r : ℕ) (x : Input) (y : Output × State E) : Prop where
  opened : ∀ t rid v m b kept, y.2.run r = .opened t rid v m b kept → s.run r = y.2.run r ∨ ∃ I msg k k',
    x = .sign t.signers rid I msg ∧ y.1 = .openers v k k' ∧ m = digestOf g s.secrets.table.pk msg
  told : ∀ t rid v live, y.2.run r = .told t rid v live → s.run r = y.2.run r ∨ ∃ v₁ m b kept o z,
    s.run r = .opened t rid v₁ m b kept ∧ x = .openers o ∧ y.1 = .valueShares z ∧
    ∀ a k, live a = some k → pickVal g s.secrets.table.A m t.signers rid b o a = some (some k.2)
  third : ∀ z, y.1 = .responseShares z → s.run r ≠ .idle ∧ y.2.run r = .idle
variable {s : State E} {r : ℕ} {x : Input}
theorem Tread.refuse : Tread g s r x (.refused, s) := ⟨fun _ _ _ _ _ _ _ => .inl rfl, fun _ _ _ _ _ => .inl rfl, nofun⟩
theorem Tread.quiet {o : Output} {s' : State E} {u : Run E} (e : s'.run r = u) (a : ¬ More.Late u := by exact id)
    (c : ∀ z, o ≠ .responseShares z := by nofun) : Tread g s r x (o, s') :=
  ⟨fun _ _ _ _ _ _ z => (a (e.symm.trans z ▸ trivial)).elim, fun _ _ _ _ z => (a (e.symm.trans z ▸ trivial)).elim,
    fun z w => (c z w).elim⟩
theorem step_ran (s : State E) (r : ℕ) (x : Input) (l : Seen E) :
    Stays (Mirror.answers F g) lists (fun y _ => Tread g s r x y) (step s r x) l := by
  unfold step
  dsimp only
  split
  case h_1 =>
    split_ifs
    exacts [stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => Tread.quiet put_run, Tread.refuse]
  case h_2 => split_ifs <;> exact Tread.quiet put_run
  case h_3 =>
    split_ifs
    swap; · exact Tread.quiet put_run
    refine stays_then fun y _ _ => ?_
    cases y
    · exact Tread.quiet put_run
    refine stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ => stays_then fun _ _ _ =>
      stays_then fun _ _ _ => ?_
    split_ifs
    exacts [stays_then fun _ _ _ => Tread.quiet put_run, Tread.quiet put_run]
  case h_4 =>
    split
    · split_ifs
      exacts [stays_over fun _ _ _ => Tread.quiet put_run, Tread.quiet put_run]
    · exact Tread.refuse
  case h_5 =>
    split
    · split_ifs with u
      swap; · exact Tread.refuse
      refine stays_digest (stays_hash (stays_then fun y l' sub => ⟨fun _ _ _ _ _ _ z => .inr ?_,
        fun _ _ _ _ z => (nomatch put_run.symm.trans z), nofun⟩))
      cases put_run.symm.trans z
      exact ⟨_, _, _, _, by rw [u.1], rfl, rfl⟩
    · exact Tread.refuse
  case h_6 t rid view μ b kept o e =>
    split_ifs
    rotate_left
    · exact Tread.quiet put_run
    · exact Tread.refuse
    refine ((Yields.each (ev := (Stays (Mirror.answers F g) lists (fun y _ => Tread g s r (.openers o) y) · l))
      (w := fun a => (kept a).map fun _ => pickVal g s.secrets.table.A μ t.signers rid b o a) fun a => ?_) _).mpr ?_
    · cases kept a
      exacts [.pure _, (yields_step (yields_stays _ l) _ _ _ _ _ _ _).map _]
    split_ifs
    · exact Tread.quiet put_run
    refine stays_hash (stays_over fun _ _ _ => ⟨fun _ _ _ _ _ _ z => (nomatch put_run.symm.trans z), fun _ _ _ _ z => .inr ?_, nofun⟩)
    cases put_run.symm.trans z
    refine ⟨_, _, _, _, _, _, e, rfl, rfl, fun a k q => ?_⟩
    rcases h : kept a with _ | v <;> simp only [h] at q
    · cases q
    generalize pickVal g s.secrets.table.A μ t.signers rid b o a = p at q ⊢
    rcases p with _ | _ | p <;> cases q
    rfl
  case h_7 e =>
    split_ifs
    rotate_left
    · exact Tread.quiet put_run
    · exact Tread.refuse
    exact stays_then fun _ _ _ => stays_over fun _ _ _ => ⟨fun _ _ _ _ _ _ z => (nomatch put_run.symm.trans z),
      fun _ _ _ _ z => (nomatch put_run.symm.trans z), fun _ _ => ⟨e.trans_ne nofun, put_run⟩⟩
  case h_8 => exact Tread.refuse

/-! ## The log -/
variable (g) in
/-- In run r, party i took the request q on the batch rid, answered step W2, and picked p a for each attempt with P. -/
def Picked (w : Log (scheme F T N)) (i : Party) (r : ℕ) (P : Attempt → Pick → Prop) : Prop := ∃ (q : Request types), ∃ rid I o b z,
  w.Started i r (.sign q) ∧ q.aux = .inr (rid, I) ∧ bodiesOf F T N w i rid = some b ∧
  Event.step (S := scheme F T N) i r (.inr (Input.openers o)) (Output.valueShares z) [] ∈ w.events ∧
  ∀ a p, P a p → pickVal g w.pub.A (digestOf g w.pub.pk q.msg) q.signers rid b o a = some (some p)
variable (g) in
structure Traced (c : Conf F T N) (k : List Mark) : Prop where
  table : ∀ i, (State.secrets (c.state i)).table = c.log.pub
  opened : ∀ i r t rid v m b kept, State.run (c.state i) r = .opened t rid v m b kept → ∃ (q : Request types), ∃ I,
    c.log.Started i r (.sign q) ∧ q.aux = .inr (rid, I) ∧ q.signers = t.signers ∧ m = digestOf g c.log.pub.pk q.msg
  told : ∀ i r t rid v live, State.run (c.state i) r = .told t rid v live → Picked g c.log i r fun a p => ∃ y, live a = some (y, p)
  third : ∀ i r x z n, Event.step (S := scheme F T N) i r x (Output.responseShares z) n ∈ c.log.events →
    State.run (c.state i) r = .idle ∧ (∃ t, c.log.Started i r t) ∧
      ∀ x' z' n', Event.step (S := scheme F T N) i r x' (Output.responseShares z') n' ∈ c.log.events → x' = x
  marks : ∀ m ∈ k, ∃ p v' z n, m.2 = some p.1 ∧ Picked g c.log m.1.1 m.1.2.1 (fun a p' => a = m.1.2.2.1.attempt ∧ p' = p) ∧
    Event.step (S := scheme F T N) m.1.1 m.1.2.1 (.inr (Input.values v')) (Output.responseShares z) n ∈ c.log.events ∧
    (v' m.1.2.2.1.attempt).isSome
variable {c : Conf F T N} {k : List Mark}
theorem input_openers {p} {x : Command types ⊕ Input} {o} (e : input p x = some (.openers o)) : x = .inr (.openers o) := by
  rcases x with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x
  case inl.sign.inr => simp only [input] at e; split_ifs at e; cases e
  case inr => cases x <;> cases e; rfl
  all_goals cases e
theorem Traced.after (h : Traced g c k) (filed : Filed c) {i : Party} {r x x' l'} {y : Output × State E} {st : Party → State E}
    (me : st i = y.2) (off : ∀ j, j ≠ i → st j = c.state j) (ok : x.isLeft → ∀ t, ¬ c.log.Started i r t)
    (e : input (State.secrets (c.state i)) x = some x' ∨ y = (.refused, c.state i)) (kept : y.2.secrets = State.secrets (c.state i))
    (keep : ∀ r', r' ≠ r → y.2.run r' = State.run (c.state i) r') (made : Made F g (c.state i) r x' y l')
    (ran : Tread g (c.state i) r x' y) : Traced g ⟨c.log.add (.step i r x y.1 (notes y.1)), st, ()⟩
      (marked F T N c (entries F T N c (.step i r x) (some (y.1, notes y.1))) ++ k) := by
  have stable := (filed.after me off ok e keep made).2
  generalize hc : (⟨c.log.add (.step i r x y.1 (notes y.1)), st, ()⟩ : Conf F T N) = c' at stable
  have ev : c'.log.events = .step i r x y.1 (notes y.1) :: c.log.events := hc ▸ rfl
  have pub : c'.log.pub = c.log.pub := hc ▸ rfl
  have state : c'.state = st := hc ▸ rfl
  have run (j r') : State.run (st j) r' = State.run (c.state j) r' ∨ j = i ∧ r' = r ∧ State.run (st j) r' = y.2.run r := by
    by_cases z : j = i
    · subst z; rw [me]
      by_cases z' : r' = r
      exacts [.inr ⟨rfl, z', by rw [z']⟩, .inl (keep _ z')]
    · exact .inl (by rw [off j z])
  have grow {j r' t} (u : c.log.Started j r' t) : c'.log.Started j r' t := let ⟨o, n, m⟩ := u; ⟨o, n, ev ▸ .tail _ m⟩
  have older {j r' P} (u : Picked g c.log j r' P) : Picked g c'.log j r' P :=
    let ⟨q, rid, I, o, b, z, a₁, a₂, a₃, a₄, a₅⟩ := u
    ⟨q, rid, I, o, b, z, grow a₁, a₂, stable _ _ _ a₃, ev ▸ .tail _ a₄, pub ▸ a₅⟩
  have fed (u : y.1 ≠ .refused) : input (State.secrets (c.state i)) x = some x' := e.resolve_right fun z => u (z ▸ rfl)
  have rest (u : State.run (c.state i) r = .idle) (v : ∃ t, c.log.Started i r t) : y = (.refused, c.state i) := by
    obtain z | z := made.idle u
    · exact z
    obtain e | e := e
    · obtain ⟨t, rfl⟩ := input_start e z
      obtain ⟨t', v⟩ := v
      exact (ok rfl t' v).elim
    · exact e
  rw [← state] at run me off
  refine ⟨fun j => ?_, fun j r' t rid v m b kept' u => ?_, fun j r' t rid v live u => ?_, fun j r' x₀ z n m => ?_, fun m u => ?_⟩
  · rw [pub, ← h.table j]
    by_cases z : j = i
    · subst z; rw [me, kept]
    · rw [off j z]
  · have old (w : State.run (c.state j) r' = .opened t rid v m b kept') : ∃ (q : Request types), ∃ I, c'.log.Started j r' (.sign q) ∧
        q.aux = .inr (rid, I) ∧ q.signers = t.signers ∧ m = digestOf g c'.log.pub.pk q.msg :=
      let ⟨q, I, a, b⟩ := h.opened _ _ _ _ _ _ _ _ w; ⟨q, I, grow a, pub ▸ b⟩
    obtain w | ⟨rfl, rfl, w⟩ := run j r'
    · exact old (w.symm.trans u)
    obtain z | ⟨I, msg, _, _, rfl, out, rfl⟩ := ran.opened _ _ _ _ _ _ (w.symm.trans u)
    · exact old (z.trans (w.symm.trans u))
    · have sign := input_sign (fed (out.trans_ne nofun))
      have m : .step j r' x y.1 (notes y.1) ∈ c'.log.events := ev ▸ .head _
      rw [sign] at m
      exact ⟨_, I, ⟨_, _, m⟩, rfl, rfl, by rw [pub, ← h.table j]⟩
  · obtain w | ⟨rfl, rfl, w⟩ := run j r'
    · exact older (h.told _ _ _ _ _ _ (w.symm.trans u))
    obtain z | ⟨v₁, m, b, kept', o, z, was, rfl, out, picks⟩ := ran.told _ _ _ _ (w.symm.trans u)
    · exact older (h.told _ _ _ _ _ _ (z.trans (w.symm.trans u)))
    obtain ⟨q, I, a₁, a₂, a₃, rfl⟩ := h.opened _ _ _ _ _ _ _ _ was
    refine ⟨q, rid, I, o, b, z, grow a₁, a₂, stable _ _ _ (filed.opened _ _ _ _ _ _ _ _ was), ?_, fun a p ⟨_, d⟩ => ?_⟩
    · rw [ev, input_openers (fed (out.trans_ne nofun)), out]; exact .head _
    · have := picks a _ d
      rw [h.table j] at this
      rw [pub, a₃]
      exact this
  · have once {x₁ z₁ n₁} (u : Event.step (S := scheme F T N) i r x₁ (Output.responseShares z₁) n₁ ∈ c.log.events) {z₂} :
        y.1 ≠ .responseShares z₂ := fun out => (ran.third _ out).1 (h.third _ _ _ _ _ u).1
    rcases List.mem_cons.1 (ev ▸ m) with w | w
    · obtain ⟨rfl, rfl, rfl, out, -⟩ := Event.step.inj w
      obtain ⟨a, b⟩ := ran.third _ out.symm
      refine ⟨me ▸ b, (filed.started _ _ a).imp fun _ => grow, fun x₁ z₁ n₁ m₁ => ?_⟩
      rcases List.mem_cons.1 (ev ▸ m₁) with w₁ | w₁
      exacts [(Event.step.inj w₁).2.2.1, (once w₁ out.symm).elim]
    · obtain ⟨a, b, d⟩ := h.third _ _ _ _ _ w
      refine ⟨?_, b.imp fun _ => grow, fun x₁ z₁ n₁ m₁ => ?_⟩
      · obtain u | ⟨rfl, rfl, u⟩ := run j r' <;> rw [u]
        · exact a
        · rw [rest a b]; exact a
      · rcases List.mem_cons.1 (ev ▸ m₁) with w₁ | w₁
        · obtain ⟨rfl, rfl, -, out, -⟩ := Event.step.inj w₁
          exact (once w out.symm).elim
        · exact d _ _ _ w₁
  rcases List.mem_append.1 u with u | u
  swap
  · obtain ⟨p, v', z, n, a₁, a₂, a₃, a₄⟩ := h.marks m u
    exact ⟨p, v', z, n, a₁, older a₂, ev ▸ .tail _ a₃, a₄⟩
  obtain ⟨d, u₀, rfl⟩ := List.mem_map.1 u
  obtain ⟨z, out⟩ : ∃ z, y.1 = .responseShares z := by
    unfold entries at u₀
    split at u₀
    · next q => exact ⟨_, congrArg Prod.fst (Option.some.inj q)⟩
    · cases u₀
  obtain ⟨_, _, vs, t, rid, view, live, a, y', v, same, told, value, -, rfl⟩ := Inside.mem_entries' u₀
  cases same
  obtain ⟨q, rid', I, o, b, z', a₁, a₂, a₃, a₄, a₅⟩ := older (h.told _ _ _ _ _ _ told)
  have now : .step i r (.inr (Input.values vs)) y.1 (notes y.1) ∈ c'.log.events := ev ▸ .head _
  rw [out] at now
  refine ⟨y'.2, vs, z, _, ?_, ⟨q, rid', I, o, b, z', a₁, a₂, a₃, a₄, fun _ _ ⟨u, v⟩ => u ▸ v ▸ a₅ a _ ⟨_, value.1⟩⟩,
    now, Option.isSome_of_mem value.2⟩
  show hashAt (c.state i) r a = _
  simp only [hashAt, told, value.1, Option.map_some]
/-- All invariants, for some list of hashed inputs. -/
def Whole (g : (z : Oracle) → z.Ans) (s : Conf F T N × List Mark) : Prop := (∃ l, Good (s.1, l)) ∧ Traced g s.1 s.2
theorem sure_of {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {P : α → Prop}
    (h : ∀ a ∈ (fixed g p).support, P a) : Sure g p P := by
  induction p with
  | ret a => exact h a ((PMF.mem_support_pure_iff _ _).2 rfl)
  | draw q k ih => exact fun b u => ih b fun a m => h a ((PMF.mem_support_bind_iff ..).2 ⟨b, u, m⟩)
  | ask z k ih => exact ih _ h
theorem good_move {l} (h : Good (c, l)) (x) : Sure g ((model F T N).answer x c) fun r => ∃ l', Good (r.2, l') := by
  have onto : (fun r => (r.1, r.2.1, ())) <$> hosting F T N call (listed F) x (c, l) =
      hosting F T N call (Graupel.Out.direct F) x (c, ()) := by
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    · exact Proof.Text.map_twice ..
    · rw [Graupel.Out.hosting_step, Graupel.Out.hosting_step]
      split_ifs
      · rw [← Graupel.Out.serve_onto (H := listed F (c.state i : State E).secrets) (fun _ => ()) (fun _ _ => Proof.Text.map_twice ..) _ l,
          Proof.Text.map_twice]
        exact Proof.Text.map_twice ..
      · rfl
    · rfl
    · exact x.elim
  refine sure_of fun r m => ?_
  have : (r.1, r.2, ()) ∈ (fixed g (hosting F T N call (Graupel.Out.direct F) x (c, ()))).support :=
    Graupel.Out.answer_eq F T N g x c ▸ (PMF.mem_support_map_iff ..).2 ⟨r, m, rfl⟩
  rw [← onto, Hop.fixed_map, PMF.mem_support_map_iff] at this
  obtain ⟨r', m', e⟩ := this
  exact ⟨r'.2.2, (Prod.mk.inj (Prod.mk.inj e).2).1 ▸ More.sure_fixed (h.move x) r' m'⟩
theorem Whole.move {s : Conf F T N × List Mark} (h : Whole g s) (x) :
    Sure g (Release.Marks.answer F T N (entries F T N) x s) fun r => Whole g r.2 := by
  obtain ⟨c, k⟩ := s
  obtain ⟨⟨l, good⟩, h⟩ := h
  refine sure_map.2 ((good_move good x).and ?_)
  cases x with
  | oracle z => exact h
  | corrupt i => exact sure_pure.2 (by rw [if_neg fun c => c.1]; exact h)
  | ideal _ x => exact x.elim
  | step i run x =>
    by_cases ok : ¬ c.log.Corrupt i ∧ (model F T N).allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
    swap
    · rw [Model.answer, if_neg ok]
      rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> exact h
    cases e : input (State.secrets (c.state i)) x with
    | some x' =>
      refine (answer_step ok e ((sure_stays (step_made (F := F) g (c.state i) run x' [])).and
        ((sure_stays (Mirror.step_did (F := F) g (c.state i) run x' [])).and (sure_stays (step_ran (c.state i) run x' []))))).mono ?_
      rintro ⟨y, ⟨log, st, ⟨⟩⟩⟩ ⟨o, ⟨⟨_, a⟩, ⟨_, b⟩, _, d⟩, rfl, rfl, same⟩
      exact h.after good.2.1 (y := (o, st i)) rfl same ok.2.2 (.inl e) b.secrets b.others a d
    | none =>
      rw [Model.answer, if_pos ok]
      refine sure_skip fun _ => ?_
      simp only [scheme, e]
      exact h.after good.2.1 (l' := []) (x' := .values fun _ => none) (y := (.refused, c.state i)) (dif_pos rfl)
        (fun _ z => dif_neg z) ok.2.2 (.inr rfl) rfl (fun _ _ => rfl) .refuse .refuse
theorem Whole.serve (p : Player F T N α) : ∀ s, Whole g s →
    Sure g (p.serve (Release.Marks.answer F T N (entries F T N)) s) fun r => Whole g r.2 := by
  induction p with
  | ret a => exact fun _ => id
  | draw _ k ih => exact fun s u b _ => ih b s u
  | ask x k ih => exact fun s u => (u.move x).bind fun r e => ih _ _ e
theorem Whole.start (D : Dealt) : Whole g ((D.start F C : Conf F T N), []) := by
  have no {i r x o n} : .step i r x o n ∉ (D.start F C : Conf F T N).log.events := by simp [Dealt.start]
  exact ⟨⟨[], ⟨fun _ => ⟨fun _ => trivial, fun _ => trivial⟩, fun _ _ _ _ _ m => (no m).elim,
      fun _ _ _ _ _ _ _ m => (no m).elim, fun _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, m⟩ => (no m).elim, fun _ _ u => u.elim,
      fun _ _ _ _ _ m => (no m).elim, fun _ _ _ _ _ m => (no m).elim⟩, filed_start D,
    fun _ => ⟨rfl, nofun, nofun, nofun, nofun⟩, fun _ _ _ _ ⟨_, _, m⟩ => (no m).elim, fun _ _ _ ⟨_, _, _, m, _⟩ => (no m).elim⟩,
    fun _ => rfl, nofun, nofun, fun _ _ _ _ _ m => (no m).elim, nofun⟩
theorem sure_whole (A : Threshold.Adversary (scheme F T N) α) : Sure g (Release.Marks.play F T N C A) fun r => Whole g r.2 :=
  sure_bind.2 (sure_map.2 (sure_deal.mono (by rintro _ ⟨D, rfl, -⟩; exact Whole.serve _ _ (.start D))))
end Graupel.Control.Trace
