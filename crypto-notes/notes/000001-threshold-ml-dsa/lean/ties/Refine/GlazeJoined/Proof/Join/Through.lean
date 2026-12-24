import Refine.GlazeJoined.Statement.PoolModel
import Refine.MoulinUnaided.Proof.Bytes
import Refine.MoulinUnaided.Proof.Cut
/-! # What a member went through when its pool ends -/
noncomputable section
namespace Refine.GlazeJoined.Pooled.Join
open Classical Common _root_.Moulin
open Refine.MoulinUnaided.Wire hiding Form Request Abort
variable {ε ω : Type} {H : Glaze.Hash} {O : Calls} {E : Engine ε ω} {run : Run ω} {p q : Party (Pooling ε ω)}

theorem bound {α β : Type} {a : Except Abort α} {f : α → Except Abort β} {b} (h : a >>= f = .ok b) : ∃ y, a = .ok y ∧ f y = .ok b := by
  cases a with
  | error _ => cases h
  | ok y => exact ⟨y, rfl, h⟩
theorem mapped {α β : Type} {a : Except Abort α} {f : α → β} {b} (h : f <$> a = .ok b) : ∃ y, a = .ok y ∧ b = f y := by
  cases a <;> cases h; exact ⟨_, rfl, rfl⟩
theorem goes {α β : Type} {a : Go α} {f : α → Go β} {b} (h : (a >>= f).run = some (.ok b)) : ∃ y, a.run = some (.ok y) ∧ (f y).run = some (.ok b) := by
  rcases e : a.run with _ | _ | y
  · obtain rfl : a = ExceptT.mk none := e; cases h
  · obtain rfl : a = ExceptT.mk (some (.error _)) := e; cases h
  · obtain rfl : a = ExceptT.mk (some (.ok y)) := e; exact ⟨y, rfl, h⟩
theorem sure {α : Type} {a : Except Abort α} {b} (h : (liftM a : Go α).run = some (.ok b)) : a = .ok b := Option.some.inj h
theorem ends {α : Type} {a : Option α} {b} (h : (liftM a : Go α).run = some (.ok b)) : a = some b := by
  cases a <;> cases h; rfl
theorem ran {α : Type} {a : Go α} {b} (h : a.run.getD (.error .Draw) = .ok b) : a.run = some (.ok b) := by
  rcases e : a.run with _ | y <;> rw [e] at h <;> cases h; rfl
/-- The steps send these lists, get replies that are at least as long, and end in b. -/
inductive Goes {β : Type} : Steps β → List (List Fp × List Fp) → β → Prop
  | done (b) : Goes (.done (.ok b)) [] b
  | round {x next y t b} : x.length ≤ y.length → Goes (next y) t b → Goes (.round x next) ((x, y) :: t) b
/-- The reply has the form of the round, and lists the party's own entries. -/
structure Came (p : Party (Pooling ε ω)) (l : Landed) : Prop where
  form : ∃ y, land p.waiting.fields p.ch.parties p.ch.place y = some l
  own : ∀ i f, p.waiting.fields[i]? = some f → f.Lists → p.ch.place ∈ p.ch.parties.places f.src → f.ReadBy p.ch.parties p.ch.place →
    l.entry i p.ch.place = p.waiting.data.getD i []
theorem received {y l z} (hl : land p.waiting.fields p.ch.parties p.ch.place y = some l) (e : p.ch.receive O p.waiting y = .ok z) :
    Came p l ∧ z = (l, p.ch.absorb O l) := by
  simp only [Chan.receive, hl] at e
  obtain ⟨_, c, e⟩ := bound e
  obtain ⟨_, -, e⟩ := bound e
  cases e
  exact ⟨⟨⟨y, hl⟩, by_contra fun n => by rw [MoulinUnaided.Wire.check, if_neg n] at c; cases c⟩, rfl⟩
/-- A step keeps the channel. It opens a round, but for the one after the last round of the final check. -/
theorem stepped {s : Pooling ε ω} {ch l n ch' s'} (e : (s.step H O E run ch l).run = some (.ok (n, ch', s'))) : ch' = ch ∧
    ((∃ r, n = .round r) ∧ (∀ w, s.phase ≠ .final 4 w) ∨ ∃ w, s.phase = .final 4 w ∧ n = .done ∧ s' = { s with phase := .done ch.sid ch.dg }) := by
  have fin {s : Pooling ε ω} {r w} (e : s.final O E ch l r w = .ok (n, ch', s')) : ch' = ch ∧ ∃ r, n = .round r := by
    obtain ⟨_, -, e⟩ := bound e; cases e; exact ⟨rfl, _, rfl⟩
  have go {s : Pooling ε ω} {S} (e : (s.proceed H O ch S).run = some (.ok (n, ch', s'))) : ch' = ch ∧ ∃ r, n = .round r := by
    cases S with
    | done b => obtain ⟨_, -, e⟩ := goes e; obtain ⟨_, -, e⟩ := goes e; cases e; exact ⟨rfl, _, rfl⟩
    | round x next => cases e; exact ⟨rfl, _, rfl⟩
  unfold Pooling.step at e
  split at e <;> rename_i c
  iterate 3
    replace e := sure e
    dsimp only at e
    split at e <;> obtain ⟨_, -, e⟩ := bound e <;> (try obtain ⟨_, -, e⟩ := bound e) <;> cases e <;> exact ⟨rfl, .inl ⟨⟨_, rfl⟩, by simp [c]⟩⟩
  · obtain ⟨_, -, e⟩ := goes e; exact ⟨(go e).1, .inl ⟨(go e).2, by simp [c]⟩⟩
  · exact ⟨(go e).1, .inl ⟨(go e).2, by simp [c]⟩⟩
  · obtain ⟨_, -, e⟩ := bound (sure e); cases e; exact ⟨rfl, .inl ⟨⟨_, rfl⟩, by simp [c]⟩⟩
  · obtain ⟨_, -, e⟩ := goes e; cases e; exact ⟨rfl, .inl ⟨⟨_, rfl⟩, by simp [c]⟩⟩
  · obtain ⟨_, -, e⟩ := goes e; exact ⟨(fin (sure e)).1, .inl ⟨(fin (sure e)).2, by simp [c]⟩⟩
  · replace e := sure e
    split_ifs at e with four
    · cases e; exact ⟨rfl, .inr ⟨_, four ▸ c, rfl, rfl⟩⟩
    · exact ⟨(fin e).1, .inl ⟨(fin e).2, by simp [c, four]⟩⟩
  · cases e
theorem turn {p' y l} (h : (Party.round O (pooling H O E run) (some p) y).2 = some p')
    (hl : land p.waiting.fields p.ch.parties p.ch.place y = some l) : Came p l ∧ (∀ w, p.state.phase ≠ .final 4 w) ∧
      ∃ r s, (p.state.step H O E run (p.ch.absorb O l) l).run = some (.ok (.round r, p.ch.absorb O l, s)) ∧ p' = ⟨(p.ch.absorb O l).sent, s, r⟩ := by
  simp only [Party.round] at h
  split at h <;> try (cases h; done)
  all_goals
    rename_i e
    obtain ⟨z, e1, e2⟩ := bound e
    obtain ⟨c, rfl⟩ := received hl e1
    replace e2 := ran e2
    obtain ⟨rfl, ⟨⟨_, n⟩, no⟩ | ⟨_, -, n, -⟩⟩ := stepped e2 <;> cases n
  cases h
  exact ⟨c, no, _, _, e2, rfl⟩
theorem ended {y l x} (h : (Party.round O (pooling H O E run) (some q) y).1 = .ok (.done x))
    (hl : land q.waiting.fields q.ch.parties q.ch.place y = some l) : ∃ w, q.state.phase = .final 4 w ∧ ∀ m,
      q.state.own = some m → x = { m.pool with last := (q.ch.absorb O l).dg } := by
  simp only [Party.round] at h
  split at h <;> try first | cases h | split_ifs at h <;> cases h
  rename_i e
  obtain ⟨z, e1, e2⟩ := bound e
  obtain ⟨-, rfl⟩ := received hl e1
  obtain ⟨rfl, ⟨⟨_, n⟩, -⟩ | ⟨w, c, -, rfl⟩⟩ := stepped (ran e2)
  · cases n
  refine ⟨w, c, fun m o => ?_⟩
  simp only [pooling, o] at h
  cases h; rfl
variable {w₄ : ω}
theorem adv {t} (h : Through O (pooling H O E run) p t q) (hq : q.state.phase = .final 4 w₄) (hp : ∀ w, p.state.phase ≠ .final 4 w) :
    ∃ l t' r s, t = (p, l) :: t' ∧ Came p l ∧ (p.state.step H O E run (p.ch.absorb O l) l).run = some (.ok (.round r, p.ch.absorb O l, s)) ∧
      Through O (pooling H O E run) ⟨(p.ch.absorb O l).sent, s, r⟩ t' q := by
  cases h with
  | done => exact (hp _ hq).elim
  | reply h hl rest => obtain ⟨c, -, r, s, e, rfl⟩ := turn h hl; exact ⟨_, _, r, s, rfl, c, e, rest⟩
theorem stay {t w} (h : Through O (pooling H O E run) p t q) (hp : p.state.phase = .final 4 w) : t = [] ∧ q = p := by
  cases h with
  | done => exact ⟨rfl, rfl⟩
  | reply h hl _ => exact ((turn h hl).2.1 _ hp).elim
/-- The channel c is that of the session whose first reply gave c₁. -/
structure On (c₁ c : Chan) : Prop where
  (parties : c.parties = c₁.parties) (place : c.place = c₁.place) (party : c.party = true) (sid : c.sid = c₁.sid) (task : c.task = none)
theorem On.next {c₁ c : Chan} (h : On c₁ c) (l) : On c₁ (c.absorb O l) ∧ On c₁ (c.absorb O l).sent := by
  obtain ⟨a, b, c, d, e⟩ := h
  simp only [Chan.absorb, e, Chan.sent]
  exact ⟨⟨a, b, c, d, rfl⟩, a, b, c, d, rfl⟩
theorem absorb_next (c : Chan) (l) : (c.absorb O l).next = c.next := by
  unfold Chan.absorb; cases c.task <;> rfl
theorem values_len {n fs ps j y l} (old : ¬ ps.IsNew j) (h : land (.values n :: fs) ps j y = some l) : (l.values P 0).length = n := by
  have read : (Field.values n).ReadBy ps j := .inl old
  unfold land at h
  extract_lets rd front c at h
  split at h <;> cases h
  rename_i hc
  have := hc.2.1
  have le : len ((Field.values n).common ps) ≤ c := by simp only [c, front, List.flatMap_cons, rd, if_pos read, len_append]; omega
  simp only [front, List.flatMap_cons, List.append_assoc, fits_append, rd, if_pos read] at this
  simp only [Landed.values, List.map_cons, MoulinUnaided.Wire.cut, List.getD_cons_zero, rd, if_pos read]
  rw [List.take_take, min_eq_left le] at this
  exact (inverts.2.2.1 n _ this.1).1
theorem own_len {f : Field} {fs ps j y l n} (e : f.own ps j = [.mod P n]) (h : land (f :: fs) ps j y = some l) :
    (readMod P (l.own.getD 0 [])).length = n := by
  unfold land at h
  extract_lets read front c at h
  split at h <;> cases h
  rename_i c
  have := c.2.2
  rw [List.flatMap_cons, fits_append, e] at this
  simp only [List.map_cons, MoulinUnaided.Wire.cut, List.getD_cons_zero, e]
  exact (inverts.2.2.1 n _ this.1).1
/-- The rounds of the program, up to List. -/
theorem walks {c₁ : Chan} {μ} (old : ¬ c₁.parties.IsNew c₁.place) (hq : q.state.phase = .final 4 w₄) (S : Steps (Left ω)) :
    ∀ (s : Pooling ε ω) ch r s' t, On c₁ ch → s.own = some μ → (s.proceed H O ch S).run = some (.ok (.round r, ch, s')) →
      Through O (pooling H O E run) ⟨ch.sent, s', r⟩ t q → ∃ prog rest tr out m₁, ∃ p : Party (Pooling ε ω), t = prog ++ rest ∧ Goes S tr out ∧
        (∀ z ∈ tr, z.2.length = z.1.length) ∧
        List.Forall₂ (fun y v => ∃ ch : Chan, y.1.ch = ch.sent ∧ y.1.waiting = Prep.opening O ch v) prog (tr.map (·.1)) ∧
        prog.map (·.2.values P 0) = tr.map (·.2) ∧ Through O (pooling H O E run) p rest q ∧ On c₁ p.ch ∧
        μ.listing H s.ask c₁.sid out.e out.mu = some m₁ ∧ p.waiting = withFirst [listed s.ask.entry] [m₁.entry] ∧
        p.state = { s with own := some m₁, phase := .list out } := by
  induction S with
  | done b =>
    intro s ch r s' t on own e th
    obtain ⟨out, eb, e'⟩ := goes e
    clear e
    obtain rfl := sure eb
    obtain ⟨o, eo, e⟩ := goes e'
    replace eo := ends eo
    rw [own, Option.mapM_some, on.sid] at eo
    obtain ⟨m₁, em, rfl⟩ := Option.map_eq_some_iff.1 eo
    cases e
    exact ⟨[], t, [], out, m₁, _, rfl, .done _, nofun, .nil, rfl, th, ⟨on.1, on.2, on.3, on.4, on.5⟩, em, rfl, rfl⟩
  | round v next ih =>
    intro s ch r s' t on own e th
    cases e
    obtain ⟨l', t', r, s', rfl, came, e, th⟩ := adv th hq nofun
    have on' : On c₁ ch.sent := ⟨on.1, on.2, on.3, on.4, on.5⟩
    obtain ⟨prog, rest, tr, out, m₁, p, rfl, go, same, f, g, th, h1, h2⟩ := ih _ _ _ _ _ _ (on'.next l').1 own e th
    obtain ⟨y, hy⟩ := came.form
    have len := values_len (by rw [on'.1, on'.2]; exact old) hy
    exact ⟨_ :: prog, rest, (v, _) :: tr, out, m₁, p, rfl, .round len.ge go, List.forall_mem_cons.2 ⟨len, same⟩,
      .cons ⟨ch, rfl, rfl⟩ f, congrArg (_ :: ·) g, th, h1, h2⟩

end Refine.GlazeJoined.Pooled.Join
