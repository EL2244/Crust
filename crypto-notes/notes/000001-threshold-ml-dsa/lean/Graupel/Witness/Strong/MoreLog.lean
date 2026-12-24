import Graupel.Witness.Strong.Log
import Graupel.Witness.Strong.MoreStep
/-! # Graupel: what the log and the hashed inputs show of each signing run -/
noncomputable section
namespace Graupel.Control.More
open Classical Finset Function Common Common.Threshold
open Graupel.Mirror (Made Did input_start input_sign)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {g : (z : Oracle) → z.Ans}

/-- In run r, party i opened its commitments for the request q on the view v. -/
def Opened (w : Log (scheme F T N)) (i : Party) (r : ℕ) (q : Request types) (v : Digest) : Prop :=
  ∃ k k' n, Event.step (S := scheme F T N) i r (.inl (.sign q)) (Output.openers v k k') n ∈ w.events
/-- Run r of party i was opened on a request that holds all attempts with P. -/
def Within (w : Log (scheme F T N)) (i : Party) (r : ℕ) (P : Attempt → Prop) : Prop :=
  ∃ q v rid I, Opened w i r q v ∧ q.aux = .inr (rid, I) ∧ ∀ a, P a → a ∈ I
structure Tied (c : Conf F T N) (l : Seen E) : Prop where
  hashed : ∀ i, Hashed F (c.state i) l
  clean : ∀ i r x o n, Event.step (S := scheme F T N) i r x o n ∈ c.log.events → ¬ c.log.Corrupt i ∧ n = notes o
  first : ∀ i r x v k k' n, Event.step (S := scheme F T N) i r x (Output.openers v k k') n ∈ c.log.events →
    ∃ (q : Request types) (t : Task), ∃ rid I b μ, x = .inl (.sign q) ∧ q.aux = .inr (rid, I) ∧ q.signers = t.signers ∧
      Binds F l rid t ∧ bodiesOf F T N c.log i rid = some b ∧ .bodies rid b ∈ l ∧
      .request (F.hash (.bodies rid b)) I μ ∈ l ∧ v = F.hash (.request (F.hash (.bodies rid b)) I μ) ∧
      ∀ a ∈ I, State.Spent (c.state i) rid a
  alone : ∀ i r r' q q' v v' rid I I' a, Opened c.log i r q v → Opened c.log i r' q' v' → q.aux = .inr (rid, I) →
    q'.aux = .inr (rid, I') → a ∈ I → a ∈ I' → r = r'
  late : ∀ i r, Late (State.run (c.state i) r) → Within c.log i r (Holds (State.run (c.state i) r))
  second : ∀ i r x z n, Event.step (S := scheme F T N) i r x (Output.valueShares z) n ∈ c.log.events →
    (∃ q v, Opened c.log i r q v) ∧ Past (State.run (c.state i) r) ∧
      ∀ x' z' n', Event.step (S := scheme F T N) i r x' (Output.valueShares z') n' ∈ c.log.events → x' = x
  third : ∀ i r v' z n, Event.step (S := scheme F T N) i r (.inr (Input.values v')) (Output.responseShares z) n ∈ c.log.events →
    Within c.log i r fun a => (v' a).isSome
variable {c : Conf F T N} {l l' : Seen E}
theorem Tied.after (h : Tied c l) (filed : Filed c) {i : Party} {r x x' μ} {y : Output × State E} {st : Party → State E}
    (me : st i = y.2) (off : ∀ j, j ≠ i → st j = c.state j) (sub : l ⊆ l') (good : ¬ c.log.Corrupt i)
    (ok : x.isLeft → ∀ t, ¬ c.log.Started i r t)
    (e : input (State.secrets (c.state i)) x = some x' ∨ y = (.refused, c.state i))
    (made : Made F g (c.state i) r x' y l') (did : Did F μ (c.state i) r x' y l') (went : Went F (c.state i) r x' y l') :
    Tied ⟨c.log.add (.step i r x y.1 (notes y.1)), st, ()⟩ l' := by
  have stable := (filed.after me off ok e did.others made).2
  generalize hc : (⟨c.log.add (.step i r x y.1 (notes y.1)), st, ()⟩ : Conf F T N) = c' at stable
  have ev : c'.log.events = .step i r x y.1 (notes y.1) :: c.log.events := hc ▸ rfl
  have state : c'.state = st := hc ▸ rfl
  have bad j : c'.log.Corrupt j ↔ c.log.Corrupt j := hc ▸ corrupt_add
  have run (j r') : State.run (st j) r' = State.run (c.state j) r' ∨ j = i ∧ r' = r ∧ State.run (st j) r' = y.2.run r := by
    by_cases z : j = i
    · subst z; rw [me]
      by_cases z' : r' = r
      exacts [.inr ⟨rfl, z', by rw [z']⟩, .inl (did.others _ z')]
    · exact .inl (by rw [off j z])
  have keep (j rid a) (u : State.Spent (c.state j) rid a) : State.Spent (st j) rid a := by
    by_cases z : j = i
    · subst z; rw [me]; exact did.spent _ _ u
    · rwa [off j z]
  have old {j r' q v} (u : Opened c.log j r' q v) : Opened c'.log j r' q v :=
    let ⟨k, k', n, m⟩ := u; ⟨k, k', n, ev ▸ .tail _ m⟩
  have older {j r' P P'} (u : Within c.log j r' P) (v : ∀ a, P' a → P a) : Within c'.log j r' P' :=
    let ⟨q, w, rid, I, a, b, d⟩ := u; ⟨q, w, rid, I, old a, b, fun a z => d a (v a z)⟩
  have fed (u : y.1 ≠ .refused) : input (State.secrets (c.state i)) x = some x' := e.resolve_right fun z => u (z ▸ rfl)
  have new {q : Request types} {rid I v k k'} (a : x = .inl (.sign q)) (b : y.1 = .openers v k k') (d : q.aux = .inr (rid, I)) :
      ∀ a ∈ I, ¬ State.Spent (c.state i) rid a ∧ y.2.Spent rid a := by
    obtain ⟨_, _, _, _, rfl, z⟩ := did.taken _ _ _ b
    cases a.symm.trans (input_sign (fed (b.trans_ne nofun)))
    cases d
    exact z
  have spent {j r' q v rid I} (u : Opened c.log j r' q v) (d : q.aux = .inr (rid, I)) : ∀ a ∈ I, State.Spent (c.state j) rid a := by
    obtain ⟨_, _, _, m⟩ := u
    obtain ⟨_, _, _, _, _, _, z, d', -, -, -, -, -, -, w⟩ := h.first _ _ _ _ _ _ _ m
    cases z; cases d.symm.trans d'
    exact w
  rw [← state] at run keep me off
  refine ⟨fun j => ?_, fun j r' x₀ o n m => ?_, fun j r' x₀ v k k' n m => ?_, fun j r₁ r₂ q q' v v' rid I I' a u u' d d' m m' => ?_,
    fun j r' u => ?_, fun j r' x₀ z n m => ?_, fun j r' v' z n m => ?_⟩
  · by_cases z : j = i
    · subst z; rw [me]; exact went.hashed
    · rw [off j z]; exact (h.hashed j).more sub
  · rcases List.mem_cons.1 (ev ▸ m) with z | z
    · cases z; exact ⟨(bad i).not.2 good, rfl⟩
    · exact (h.clean _ _ _ _ _ z).imp_left (bad j).not.2
  · rcases List.mem_cons.1 (ev ▸ m) with z | z
    · obtain ⟨rfl, rfl, rfl, out, -⟩ := Event.step.inj z
      obtain ⟨t, rid, I, msg, v₀, b, kept, μ', rfl, a, m', w⟩ := went.first _ _ _ out.symm
      obtain ⟨bound, m₀, rfl⟩ : BatchHashed F l rid (some (.ready ..)) := a ▸ (h.hashed j).2 rid
      have sign := input_sign (fed (out.symm.trans_ne nofun))
      exact ⟨_, t, rid, I, b, μ', sign, rfl, rfl, bound.more sub, stable _ _ _ (filed.ready _ _ _ _ _ _ a), sub m₀, m', w,
        fun a z => me ▸ (new sign out.symm rfl a z).2⟩
    · obtain ⟨q, t, rid, I, b, μ', a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := h.first _ _ _ _ _ _ _ z
      exact ⟨q, t, rid, I, b, μ', a₁, a₂, a₃, a₄.more sub, stable _ _ _ a₅, sub a₆, sub a₇, a₈, fun a z => keep _ _ _ (a₉ a z)⟩
  · obtain ⟨_, _, _, u⟩ := u
    obtain ⟨_, _, _, u'⟩ := u'
    rcases List.mem_cons.1 (ev ▸ u) with z | z <;> rcases List.mem_cons.1 (ev ▸ u') with z' | z'
    · exact (Event.step.inj z).2.1.trans (Event.step.inj z').2.1.symm
    · obtain ⟨rfl, -, a', b', -⟩ := Event.step.inj z
      exact ((new a'.symm b'.symm d a m).1 (spent ⟨_, _, _, z'⟩ d' a m')).elim
    · obtain ⟨rfl, -, a', b', -⟩ := Event.step.inj z'
      exact ((new a'.symm b'.symm d' a m').1 (spent ⟨_, _, _, z⟩ d a m)).elim
    · exact h.alone _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, z⟩ ⟨_, _, _, z'⟩ d d' m m'
  · obtain w | ⟨rfl, rfl, w⟩ := run j r' <;> rw [w] at u ⊢
    · exact older (h.late _ _ u) fun _ => id
    obtain ⟨a, b⟩ | ⟨S, rid, I, msg, v, k, k', rfl, out, b⟩ := went.late u
    · exact older (h.late _ _ a) b
    · have m : .step j r' x y.1 (notes y.1) ∈ c'.log.events := ev ▸ .head _
      rw [input_sign (fed (out.trans_ne nofun)), out] at m
      exact ⟨_, v, rid, I, ⟨k, k', _, m⟩, rfl, b⟩
  · have once {x₁ z₁ n₁} (u : Event.step (S := scheme F T N) i r x₁ (Output.valueShares z₁) n₁ ∈ c.log.events) {z₂} :
        y.1 ≠ .valueShares z₂ := fun out => (went.second _ out).2.1 (h.second _ _ _ _ _ u).2.1
    rcases List.mem_cons.1 (ev ▸ m) with w | w
    · obtain ⟨rfl, rfl, rfl, out, -⟩ := Event.step.inj w
      obtain ⟨a, -, b⟩ := went.second _ out.symm
      obtain ⟨q, v, _, _, d, -⟩ := h.late _ _ a
      refine ⟨⟨q, v, old d⟩, me ▸ b, fun x₁ z₁ n₁ m₁ => ?_⟩
      rcases List.mem_cons.1 (ev ▸ m₁) with w₁ | w₁
      exacts [(Event.step.inj w₁).2.2.1, (once w₁ out.symm).elim]
    · obtain ⟨⟨q, v, a⟩, b, d⟩ := h.second _ _ _ _ _ w
      refine ⟨⟨q, v, old a⟩, ?_, fun x₁ z₁ n₁ m₁ => ?_⟩
      · obtain u | ⟨rfl, rfl, u⟩ := run j r' <;> rw [u]
        · exact b
        by_cases idle : State.run (c.state j) r' = .idle
        · obtain z | z := made.idle idle
          · rw [z]; exact b
          obtain e | e := e
          · obtain ⟨t, rfl⟩ := input_start e z
            obtain ⟨_, _, _, a⟩ := a
            exact (ok rfl _ ⟨_, _, a⟩).elim
          · rw [e]; exact b
        · refine went.past ?_ b
          generalize State.run (c.state j) r' = ρ at b idle
          cases ρ <;> trivial
      · rcases List.mem_cons.1 (ev ▸ m₁) with w₁ | w₁
        · obtain ⟨rfl, rfl, -, out, -⟩ := Event.step.inj w₁
          exact (once w out.symm).elim
        · exact d _ _ _ w₁
  · rcases List.mem_cons.1 (ev ▸ m) with w | w
    · obtain ⟨rfl, rfl, rfl, out, -⟩ := Event.step.inj w
      obtain ⟨a, _, rfl, b⟩ := went.third _ out.symm
      cases fed (out.symm.trans_ne nofun)
      exact older (h.late _ _ a) b
    · exact older (h.third _ _ _ _ _ w) fun _ => id
end Graupel.Control.More
