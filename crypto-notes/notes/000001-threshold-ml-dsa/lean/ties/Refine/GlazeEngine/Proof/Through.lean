import Refine.GlazeEngine.Statement.Model
import Refine.MoulinUnaided.Proof.Bytes
import Refine.MoulinUnaided.Proof.Cut
/-! # What a member went through when its pool ends -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Common _root_.Moulin
open Refine.MoulinUnaided.Wire hiding Form Request
variable {ε ω : Type} {H : Glaze.Hash} {O : Calls} {E : Engine ε ω} {run : Run ω} {p q : Party (Pooling ε ω)}

theorem bound {α β : Type} {a : Except Abort α} {f : α → Except Abort β} {b} (h : a >>= f = .ok b) : ∃ y, a = .ok y ∧ f y = .ok b := by
  cases a with
  | error _ => cases h
  | ok y => exact ⟨y, rfl, h⟩
theorem mapped {α β : Type} {a : Except Abort α} {f : α → β} {b} (h : f <$> a = .ok b) : ∃ y, a = .ok y ∧ b = f y := by
  cases a <;> cases h; exact ⟨_, rfl, rfl⟩
/-- The steps send these lists, get these replies of the same lengths, and end in b. -/
inductive Goes {β : Type} : Steps β → List (List Fp × List Fp) → β → Prop
  | done (b) : Goes (.done (.ok b)) [] b
  | round {x next y t b} : y.length = x.length → Goes (next y) t b → Goes (.round x next) ((x, y) :: t) b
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
  exact ⟨⟨⟨y, hl⟩, by_contra fun n => by rw [check, if_neg n] at c; cases c⟩, rfl⟩
/-- A step keeps the channel. It opens a round, but for the one after the last round of the final check. -/
theorem stepped {s : Pooling ε ω} {ch l n ch' s'} (e : s.step O E run ch l = .ok (n, ch', s')) : ch' = ch ∧
    ((∃ r, n = .round r) ∧ (∀ k w, s.phase ≠ .final 4 k w) ∨
      ∃ k w, s.phase = .final 4 k w ∧ n = .done ∧ s' = { s with phase := .done k ch.sid ch.dg }) := by
  have fin {s : Pooling ε ω} {r k w} (e : s.final O E ch l r k w = .ok (n, ch', s')) : ch' = ch ∧ ∃ r, n = .round r := by
    obtain ⟨_, -, e⟩ := bound e; cases e; exact ⟨rfl, _, rfl⟩
  have go {s : Pooling ε ω} {S} (e : s.proceed O E ch l S = .ok (n, ch', s')) : ch' = ch ∧ ∃ r, n = .round r := by
    cases S with
    | done b => obtain ⟨_, -, e⟩ := bound e; exact fin e
    | round x next => cases e; exact ⟨rfl, _, rfl⟩
  unfold Pooling.step at e
  split at e <;> rename_i c
  iterate 3
    dsimp only at e
    split at e <;> obtain ⟨_, -, e⟩ := bound e <;> (try obtain ⟨_, -, e⟩ := bound e) <;> cases e <;> exact ⟨rfl, .inl ⟨⟨_, rfl⟩, by simp [c]⟩⟩
  · obtain ⟨_, -, e⟩ := bound e; exact ⟨(go e).1, .inl ⟨(go e).2, by simp [c]⟩⟩
  · exact ⟨(go e).1, .inl ⟨(go e).2, by simp [c]⟩⟩
  · split_ifs at e with four
    · cases e; exact ⟨rfl, .inr ⟨_, _, four ▸ c, rfl, rfl⟩⟩
    · exact ⟨(fin e).1, .inl ⟨(fin e).2, by simp [c, four]⟩⟩
  · cases e
theorem turn {p' y l} (h : (Party.round O (pooling H O E run) (some p) y).2 = some p')
    (hl : land p.waiting.fields p.ch.parties p.ch.place y = some l) : Came p l ∧ (∀ k w, p.state.phase ≠ .final 4 k w) ∧
      ∃ r s, p.state.step O E run (p.ch.absorb O l) l = .ok (.round r, p.ch.absorb O l, s) ∧ p' = ⟨(p.ch.absorb O l).sent, s, r⟩ := by
  simp only [Party.round] at h
  split at h <;> try (cases h; done)
  all_goals
    rename_i e
    obtain ⟨z, e1, e2⟩ := bound e
    obtain ⟨c, rfl⟩ := received hl e1
    obtain ⟨rfl, ⟨⟨_, n⟩, no⟩ | ⟨_, _, -, n, -⟩⟩ := stepped e2 <;> cases n
  cases h
  exact ⟨c, no, _, _, e2, rfl⟩
theorem ended {y l x} (h : (Party.round O (pooling H O E run) (some q) y).1 = .ok (.done x))
    (hl : land q.waiting.fields q.ch.parties q.ch.place y = some l) : ∃ k w, q.state.phase = .final 4 k w ∧ ∀ i pairs,
      q.state.own = some (i, pairs) → x = (padded H q.state.ask i pairs k (q.ch.absorb O l).sid (q.ch.absorb O l).dg, q.state.given) := by
  simp only [Party.round] at h
  split at h <;> try first | cases h | split_ifs at h <;> cases h
  rename_i e
  obtain ⟨z, e1, e2⟩ := bound e
  obtain ⟨-, rfl⟩ := received hl e1
  obtain ⟨rfl, ⟨⟨_, n⟩, -⟩ | ⟨k, w, c, -, rfl⟩⟩ := stepped e2
  · cases n
  refine ⟨k, w, c, fun i pairs o => ?_⟩
  simp only [pooling, o] at h
  cases h; rfl
variable {k₄ : Kept} {w₄ : ω}
theorem adv {t} (h : Through O (pooling H O E run) p t q) (hq : q.state.phase = .final 4 k₄ w₄) (hp : ∀ k w, p.state.phase ≠ .final 4 k w) :
    ∃ l t' r s, t = (p, l) :: t' ∧ Came p l ∧ p.state.step O E run (p.ch.absorb O l) l = .ok (.round r, p.ch.absorb O l, s) ∧
      Through O (pooling H O E run) ⟨(p.ch.absorb O l).sent, s, r⟩ t' q := by
  cases h with
  | done => exact (hp _ _ hq).elim
  | reply h hl rest => obtain ⟨c, -, r, s, e, rfl⟩ := turn h hl; exact ⟨_, _, r, s, rfl, c, e, rest⟩
theorem stay {t k w} (h : Through O (pooling H O E run) p t q) (hp : p.state.phase = .final 4 k w) : t = [] ∧ q = p := by
  cases h with
  | done => exact ⟨rfl, rfl⟩
  | reply h hl _ => exact ((turn h hl).2.1 _ _ hp).elim
/-- The channel c is that of the session whose first reply gave c₁. -/
structure On (c₁ c : Chan) : Prop where
  (parties : c.parties = c₁.parties) (place : c.place = c₁.place) (party : c.party = true) (sid : c.sid = c₁.sid) (task : c.task = none)
theorem On.next {c₁ c : Chan} (h : On c₁ c) (l) : On c₁ (c.absorb O l) ∧ On c₁ (c.absorb O l).sent := by
  obtain ⟨a, b, c, d, e⟩ := h
  simp only [Chan.absorb, e, Chan.sent]
  exact ⟨⟨a, b, c, d, rfl⟩, a, b, c, d, rfl⟩
theorem absorb_next (c : Chan) (l) : (c.absorb O l).next = c.next := by
  unfold Chan.absorb; cases c.task <;> rfl
theorem values_len {n ps j y l} (old : ¬ ps.IsNew j) (h : land [.values n] ps j y = some l) : (l.values P 0).length = n := by
  have read : (Field.values n).ReadBy ps j := .inl old
  simp only [land, List.flatMap_cons, List.flatMap_nil, List.append_nil, if_pos read, if_neg old, List.map_cons, List.map_nil] at h
  split_ifs at h with c
  cases h
  exact (inverts.2.2.1 n _ c.2.1).1
theorem own_len {f : Field} {fs ps j y l n} (e : f.own ps j = [.mod P n]) (h : land (f :: fs) ps j y = some l) :
    (readMod P (l.own.getD 0 [])).length = n := by
  unfold land at h
  extract_lets read front c at h
  split at h <;> cases h
  rename_i c
  have := c.2.2
  rw [List.flatMap_cons, fits_append, e] at this
  simp only [List.map_cons, cut, List.getD_cons_zero, e]
  exact (inverts.2.2.1 n _ this.1).1
/-- The rounds of the program, up to the first round of the final check. -/
theorem walks {c₁ : Chan} (old : ¬ c₁.parties.IsNew c₁.place) (hq : q.state.phase = .final 4 k₄ w₄) (S : Steps (Kept × ω)) :
    ∀ (s : Pooling ε ω) ch l r s' t, On c₁ ch → s.proceed O E ch l S = .ok (.round r, ch, s') →
      Through O (pooling H O E run) ⟨ch.sent, s', r⟩ t q → ∃ prog rest tr out, ∃ p : Party (Pooling ε ω), t = prog ++ rest ∧ Goes S tr out ∧
        List.Forall₂ (fun y v => ∃ ch : Chan, y.1.ch = ch.sent ∧ y.1.waiting = Prep.opening O ch v) prog (tr.map (·.1)) ∧
        prog.map (·.2.values P 0) = tr.map (·.2) ∧ Through O (pooling H O E run) p rest q ∧ On c₁ p.ch ∧
        p.state = { s with phase := .final 0 out.1 out.2 } := by
  induction S with
  | done b =>
    intro s ch l r s' t on e th
    obtain ⟨out, rfl, e⟩ := bound e
    obtain ⟨k, w⟩ := out
    have e : s.final O E ch l 0 k w = _ := e
    simp only [Pooling.final, Prep.finalCheck, on.party] at e
    cases e
    exact ⟨[], t, [], (k, w), _, rfl, .done _, .nil, rfl, th, ⟨on.1, on.2, on.3, on.4, on.5⟩, rfl⟩
  | round v next ih =>
    intro s ch l r s' t on e th
    cases e
    obtain ⟨l', t', r, s', rfl, came, e, th⟩ := adv th hq nofun
    have on' : On c₁ ch.sent := ⟨on.1, on.2, on.3, on.4, on.5⟩
    obtain ⟨prog, rest, tr, out, p, rfl, go, f, g, th, h1, h2⟩ := ih _ _ _ _ _ _ _ (on'.next l').1 e th
    obtain ⟨y, hy⟩ := came.form
    exact ⟨_ :: prog, rest, (v, _) :: tr, out, p, rfl, .round (values_len (by rw [on'.1, on'.2]; exact old) hy) go,
      .cons ⟨ch, rfl, rfl⟩ f, congrArg (_ :: ·) g, th, h1, h2⟩

/-- The steps of the engine and of the program in such a run, for any engine. -/
theorem trace {tr} (party : p.ch.party) (old : ¬ p.ch.parties.IsNew p.ch.place) (start : p.state.phase = .nonces)
    (th : Through O (pooling H O E run) p tr q) (hq : q.state.phase = .final 4 k₄ w₄) :
    ∃ w up key mul prog two com three res, tr = [w, up, key, mul] ++ prog ++ [two, com, three, res] ∧
    ∃ t₁ t₂ t₃ f₁ f₂ f₃ f₆ pad e₃ e₄ e₅ e₆ b₃ sh b₆ b₈ y₁ y₂ trp, ∃ (s s' : Prep ε) (ch : Chan),
      let m := p.ch.parties.signers.length
      let u := E.upload p.ch.crs p.ch.parties.signers p.ch.place f₁; let k := E.jointKey u.1 up.2 1 f₂ pad
      let sat (y : Party (Pooling ε ω) × Landed) fs d := Came y.1 y.2 ∧ y.1.waiting = withFirst fs d ∧
        y.1.ch.parties = p.ch.parties ∧ y.1.ch.place = p.ch.place
      (∀ z ∈ [(f₁, w), (f₂, up), (f₃, key), (f₆, two)], up.1.state.coins.stream O .early "engine" z.2.1.ch.next [] = .ok z.1) ∧
      (toss O up.1.ch.sid up.2 0 0 key.2 0 1 = .ok t₁ ∧ toss O up.1.ch.sid up.2 0 1 two.2 0 2 = .ok t₂ ∧
        toss O up.1.ch.sid up.2 0 2 three.2 0 3 = .ok t₃) ∧
      (E.multiply k.1 key.2 1 t₁ f₃ = .ok (e₃, b₃, sh) ∧ E.projected e₃ mul.2 0 = .ok e₄ ∧ E.commit e₄ t₂ w₄ f₆ = .ok (e₅, b₆) ∧
        E.respond e₅ com.2 0 t₃ = .ok (e₆, b₈) ∧ E.check e₆ res.2 0 = .ok ()) ∧
      (sat up ([commitments 3 .signers .signers] ++ E.fields .upload m) (y₁ :: u.2.1) ∧
        sat key ([tossing' 1 .signers .signers] ++ E.fields .jointKey m) (y₂ :: k.2) ∧ sat mul ([] ++ E.fields .multiply m) b₃ ∧
        sat com (E.fields .commit m) b₆ ∧ sat res (E.fields .respond m) b₈) ∧
      (s.products = sh ∧ s.takeProducts E ch mul.2 0 = .ok s' ∧ ch.party ∧ ch.parties = p.ch.parties ∧ ch.place = p.ch.place) ∧
      Goes (run (some (u.2.2, s'.products, decide (p.ch.place = 0))) (mul.2.values P 0)) trp (k₄, w₄) ∧
      List.Forall₂ (fun y v => ∃ ch : Chan, y.1.ch = ch.sent ∧ y.1.waiting = Prep.opening O ch v) prog (trp.map (·.1)) ∧
      prog.map (·.2.values P 0) = trp.map (·.2) ∧ q.state.ask = p.state.ask ∧ q.state.own = p.state.own ∧
      q.state.given = (some (u.2.2, s'.products, decide (p.ch.place = 0)), mul.2.values P 0) ∧
      q.waiting.fields = [echo "final" [] .all .signers] ∧ ∀ l, (q.ch.absorb O l).sid = up.1.ch.sid := by
  obtain ⟨l₀, _, r, s, rfl, -, e, th⟩ := adv th hq (by rw [start]; nofun)
  generalize hc : p.ch.absorb O l₀ = c₁ at e th
  have at₁ : c₁.parties = p.ch.parties ∧ c₁.place = p.ch.place ∧ c₁.party = true ∧ c₁.task = none ∧ c₁.crs = p.ch.crs := by
    rw [← hc]
    unfold Chan.absorb
    cases e : p.ch.task <;> exact ⟨rfl, rfl, party, by simp [e], rfl⟩
  obtain ⟨a1, a2, a3, a4, a6⟩ := at₁
  have a7 : c₁.next = p.ch.next := hc ▸ absorb_next ..
  have on₁ : On c₁ c₁.sent := ⟨rfl, rfl, a3, rfl, a4⟩
  simp only [Pooling.step, start, a3, if_true] at e
  obtain ⟨c, -, e⟩ := bound e
  obtain ⟨_, e₀, e⟩ := bound e
  obtain ⟨⟨p₁, d₁⟩, e₁, rfl⟩ := mapped e₀
  cases e
  obtain ⟨⟨y₁, rnds⟩, -, e₁⟩ := bound e₁
  obtain ⟨f₁, h₁, e₁⟩ := bound e₁
  cases e₁
  -- the upload
  obtain ⟨l₁, _, r, s, rfl, came₁, e, th⟩ := adv th hq nofun
  obtain ⟨n₁, on₂⟩ := on₁.next (O := O) l₁
  simp only [Pooling.step, n₁.party, if_true] at e th
  obtain ⟨⟨p₂, d₂⟩, e₂, e⟩ := bound e
  cases e
  obtain ⟨_, d, e₂⟩ := bound e₂
  cases d
  obtain ⟨f₂, k₂, e₂⟩ := bound e₂
  cases e₂
  -- the key
  obtain ⟨l₂, _, r, s, rfl, came₂, e, th⟩ := adv th hq nofun
  obtain ⟨n₂, on₃⟩ := on₂.next (O := O) l₂
  simp only [Pooling.step, n₂.party, if_true] at e th
  obtain ⟨⟨p₃, d₃⟩, e₃, e⟩ := bound e
  cases e
  obtain ⟨t₁, h₂, e₃⟩ := bound e₃
  obtain ⟨_, d, e₃⟩ := bound e₃
  cases d
  obtain ⟨f₃, k₃, e₃⟩ := bound e₃
  obtain ⟨⟨g₃, b₃, sh⟩, m₃, e₃⟩ := bound e₃
  cases e₃
  -- the products
  obtain ⟨l₃, _, r, s, rfl, came₃, e, th⟩ := adv th hq nofun
  obtain ⟨n₃, -⟩ := on₃.next (O := O) l₃
  simp only [Pooling.step, n₃.party, if_true] at e th
  obtain ⟨s', took, e⟩ := bound e
  have took' := took
  rw [Prep.takeProducts, if_pos n₃.party] at took'
  obtain ⟨_, d, took'⟩ := bound took'
  cases d
  obtain ⟨g₄, m₄, took'⟩ := bound took'
  have es := (Except.ok.inj took').symm
  obtain ⟨prog, rest, trp, out, p₅, rfl, go, sent, got, th, on₅, st₅⟩ := walks (by rw [a1, a2]; exact old) hq _ _ _ _ _ _ _ n₃ e th
  -- the final check
  obtain ⟨l₅, _, r, s, rfl, -, e, th⟩ := adv th hq (by rw [st₅]; nofun)
  obtain ⟨n₅, on₆⟩ := on₅.next (O := O) l₅
  simp only [Pooling.step, st₅, es, Pooling.final, Prep.finalCheck, if_false, n₅.party, if_true, Nat.reduceAdd, Nat.reduceEqDiff] at e th
  obtain ⟨_, e₅, e⟩ := bound e
  obtain ⟨t₂, h₅, e₅⟩ := bound e₅
  obtain ⟨_, d, e₅⟩ := bound e₅
  cases d
  obtain ⟨f₆, k₆, e₅⟩ := bound e₅
  obtain ⟨⟨g₅, b₆⟩, m₅, e₅⟩ := bound e₅
  cases e₅; cases e
  obtain ⟨l₆, _, r, s, rfl, came₆, e, th⟩ := adv th hq nofun
  obtain ⟨n₆, on₇⟩ := on₆.next (O := O) l₆
  simp only [Pooling.step, Pooling.final, Prep.finalCheck, if_false, n₆.party, if_true, Nat.reduceAdd, Nat.reduceEqDiff, not_true] at e th
  cases e
  obtain ⟨l₇, _, r, s, rfl, -, e, th⟩ := adv th hq nofun
  obtain ⟨n₇, on₈⟩ := on₇.next (O := O) l₇
  simp only [Pooling.step, Pooling.final, Prep.finalCheck, if_false, n₇.party, if_true, Nat.reduceAdd, Nat.reduceEqDiff, not_true] at e th
  obtain ⟨_, e₇, e⟩ := bound e
  obtain ⟨t₃, h₇, e₇⟩ := bound e₇
  obtain ⟨_, d, e₇⟩ := bound e₇
  cases d
  obtain ⟨_, d, e₇⟩ := bound e₇
  cases d
  obtain ⟨⟨g₆, b₈⟩, m₆, e₇⟩ := bound e₇
  cases e₇; cases e
  obtain ⟨l₈, _, r, s, rfl, came₈, e, th⟩ := adv th hq nofun
  obtain ⟨n₈, on₉⟩ := on₈.next (O := O) l₈
  simp only [Pooling.step, Pooling.final, Prep.finalCheck, if_false, n₈.party, if_true, Nat.reduceAdd, Nat.reduceEqDiff, not_true] at e th
  obtain ⟨_, e₈, e⟩ := bound e
  obtain ⟨_, d, e₈⟩ := bound e₈
  cases d
  obtain ⟨_, m₈, e₈⟩ := bound e₈
  cases e₈; cases e
  obtain ⟨rfl, rfl⟩ := stay th rfl
  cases hq
  rw [Prep.draws, a7] at h₁
  rw [Prep.draws, absorb_next] at k₂ k₃ k₆
  rw [← a1, ← a2, ← a6]
  have go := go
  rw [n₃.place, es] at go
  exact ⟨_, _, _, _, prog, _, _, _, _, rfl, t₁, t₂, t₃, f₁, f₂, f₃, f₆, _, g₃, g₄, g₅, g₆, _, sh, _, _, y₁, _, trp, _, s', _,
    by simp only [List.forall_mem_cons]; exact ⟨h₁, k₂, k₃, k₆, fun _ h => (List.not_mem_nil h).elim⟩,
    ⟨n₂.sid ▸ h₂, n₅.sid ▸ h₅, n₇.sid ▸ h₇⟩,
    ⟨m₃, m₄, m₅, m₆, m₈⟩, ⟨⟨came₁, rfl, rfl, rfl⟩,
      ⟨came₂, congrArg (fun c : Parties => withFirst (_ ++ E.fields _ c.signers.length) _) n₁.parties, on₂.1, on₂.2⟩,
      ⟨came₃, congrArg (fun c : Parties => withFirst (_ ++ E.fields _ c.signers.length) _) n₂.parties, on₃.1, on₃.2⟩,
      ⟨came₆, congrArg (fun c : Parties => withFirst (E.fields _ c.signers.length) _) n₅.parties, on₆.1, on₆.2⟩,
      ⟨came₈, congrArg (fun c : Parties => withFirst (E.fields _ c.signers.length) _) n₇.parties, on₈.1, on₈.2⟩⟩,
    ⟨rfl, took, n₃.party, n₃.1, n₃.2⟩, es ▸ go, sent, got, rfl, rfl, by rw [es, ← n₃.place], rfl, fun l => (on₉.next l).1.sid⟩
end Refine.GlazeEngine
