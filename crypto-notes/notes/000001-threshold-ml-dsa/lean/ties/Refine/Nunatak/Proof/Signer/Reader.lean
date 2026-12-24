import Refine.Nunatak.Proof.Signer.Mid
/-! # The checks of readBody, apart from its reading -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer} {own : Bytes}

section Rules
variable {α β : Type} {y z : Bytes}
theorem bind_ok {r : Reader α} {f : α → Reader β} {v} :
    (r >>= f) y = .ok (v, z) ↔ ∃ a w, r y = .ok (a, w) ∧ f a w = .ok (v, z) := by
  show (r y >>= fun p => f p.1 p.2) = _ ↔ _
  cases r y with
  | error e => exact ⟨fun h => (nomatch h), fun ⟨_, _, e, _⟩ => (nomatch e)⟩
  | ok p =>
    exact ⟨fun h => ⟨p.1, p.2, rfl, h⟩, fun ⟨a, w, e, h⟩ => by cases e; exact h⟩
theorem pure_ok {a v : α} : (pure a : Reader α) y = .ok (v, z) ↔ a = v ∧ y = z :=
  ⟨fun h => (by cases h; exact ⟨rfl, rfl⟩), fun ⟨a, b⟩ => by cases a; cases b; rfl⟩
theorem map_ok {f : α → β} {r : Reader α} {v} : (f <$> r) y = .ok (v, z) ↔ ∃ a, r y = .ok (a, z) ∧ f a = v := by
  rw [← bind_pure_comp, bind_ok]
  exact ⟨fun ⟨a, w, e, h⟩ => ⟨a, (pure_ok.1 h).2 ▸ e, (pure_ok.1 h).1⟩, fun ⟨a, e, h⟩ => ⟨a, z, e, pure_ok.2 ⟨h, rfl⟩⟩⟩
theorem refuse_ok {c e u} : refuse c e y = .ok (u, z) ↔ ¬ c ∧ y = z := by
  unfold refuse
  split
  · rename_i h; exact ⟨fun x => (nomatch x), fun x => (x.1 h).elim⟩
  · rename_i h; exact ⟨fun x => ⟨h, (pure_ok.1 x).2⟩, fun x => pure_ok.2 ⟨rfl, x.2⟩⟩
theorem get_ok {v} : (get : Reader Bytes) y = .ok (v, z) ↔ y = v ∧ y = z :=
  ⟨fun h => (by cases h; exact ⟨rfl, rfl⟩), fun ⟨a, b⟩ => by cases a; cases b; rfl⟩
theorem run'_ok {r : Reader α} {v} : r.run' y = .ok v ↔ ∃ z, r y = .ok (v, z) := by
  show ((fun p : α × Bytes => p.1) <$> r y) = _ ↔ _
  cases r y with
  | error e => exact ⟨fun h => (nomatch h), fun ⟨_, e⟩ => (nomatch e)⟩
  | ok p => exact ⟨fun h => ⟨p.2, by cases h; rfl⟩, fun ⟨z, h⟩ => by cases h; rfl⟩
/-- r reads as r' does, and then asks C of the value. -/
def Guards (r r' : Reader α) (C : α → Prop) : Prop := ∀ y v z, r y = .ok (v, z) ↔ r' y = .ok (v, z) ∧ C v
theorem optional_ok {r : Reader α} {o} : optional r y = .ok (o, z) ↔ ∃ b w, flagged y = .ok (b, w) ∧
    (if b then some <$> r else pure none : Reader (Option α)) w = .ok (o, z) := bind_ok
theorem Guards.branch {r r' : Reader α} {C} (h : Guards r r' C) (b : Bool) :
    Guards (if b then some <$> r else pure none) (if b then some <$> r' else pure none) fun o => ∀ a ∈ o, C a := by
  intro y o z
  cases b
  · exact ⟨fun e => ⟨e, by rw [← (pure_ok.1 e).1]; simp⟩, fun e => e.1⟩
  · simp only [if_true, map_ok, h _ _ _]
    exact ⟨fun ⟨a, ⟨e, c⟩, s⟩ => ⟨⟨a, e, s⟩, by subst s; simpa using c⟩,
      fun ⟨⟨a, e, s⟩, c⟩ => ⟨a, ⟨e, c a s.symm⟩, s⟩⟩
theorem Guards.optional {r r' : Reader α} {C} (h : Guards r r' C) : Guards (optional r) (optional r') fun o => ∀ a ∈ o, C a := by
  intro y o z
  simp only [optional_ok, h.branch _ _ _ _]
  exact ⟨fun ⟨b, w, e, f, c⟩ => ⟨⟨b, w, e, f⟩, c⟩, fun ⟨⟨b, w, e, f⟩, c⟩ => ⟨b, w, e, f, c⟩⟩
theorem branch_bind (b : Bool) (r r' : Reader α) (k : α → Reader β) :
    (if b then r >>= k else r' >>= k) = (if b then r else r') >>= k := by cases b <;> rfl
theorem branch_isSome {r : Reader α} {b : Bool} {o} (h : (if b then some <$> r else pure none : Reader (Option α)) y = .ok (o, z)) :
    o.isSome = b := by
  cases b
  · rw [← (pure_ok.1 h).1]; rfl
  · obtain ⟨a, -, rfl⟩ := map_ok.1 h; rfl
theorem guards_mapM {r r' : ℕ → Reader α} {D : ℕ → Prop} (h : ∀ i, Guards (r i) (r' i) fun _ => D i) (l : List ℕ) :
    Guards (l.mapM r) (l.mapM r') fun _ => ∀ i ∈ l, D i := by
  induction l with
  | nil => exact fun y v z => by simp
  | cons i l ih =>
    intro y v z
    simp only [List.mapM_cons, bind_ok, h i _ _ _, ih _ _ _, List.forall_mem_cons]
    exact ⟨fun ⟨a, w, ⟨e, d⟩, b, u, ⟨f, g⟩, k⟩ => ⟨⟨a, w, e, b, u, f, k⟩, d, g⟩,
      fun ⟨⟨a, w, e, b, u, f, k⟩, d, g⟩ => ⟨a, w, ⟨e, d⟩, b, u, ⟨f, g⟩, k⟩⟩
theorem mapM_length {r : ℕ → Reader α} {l : List ℕ} {v} (h : l.mapM r y = .ok (v, z)) : v.length = l.length := by
  induction l generalizing y v with
  | nil => rw [← (pure_ok.1 h).1]; rfl
  | cons i l ih =>
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨a, w, -, b, u, f, rfl, rfl⟩ := h
    simp [ih f]
end Rules

/-- The reader of bodyAt. -/
def rawBody (p : Plan) (a : At) : Reader (Body gfField) := do
  let first ← optional do pure (← element, ← element, ← element)
  let count ← cut 1
  let halves ← (List.range (number count)).mapM fun i => halfFrom p (a.halves + i) <$> cut (8 * halfWords p (a.halves + i))
  let coin ← optional do pure (← element, ← element)
  let level ← optional (levelAt (a.count a.levels) <$> cut (32 * a.count a.levels))
  let fin ← optional (b32At <$> cut 32)
  pure ⟨first, halves, coin, level, fin⟩
theorem bodyAt_iff {p a y b} : bodyAt p a y = some b ↔ rawBody p a y = .ok (b, []) := by
  show (match rawBody p a y with | .ok (b, []) => some b | _ => none) = some b ↔ _
  split
  · rename_i e; rw [e]; exact ⟨fun h => (by cases h; rfl), fun h => by cases h; rfl⟩
  · rename_i e; exact ⟨fun h => (nomatch h), fun h => (e _ h).elim⟩
variable (S I P st) in
/-- The checks of readBody on the body that it reads. -/
structure Checked (b : Body gfField) : Prop where
  flag : b.first.isSome = decide (st.theirs = [])
  first : ∀ x ∈ b.first, x.1 = (val S.ans (I.firstPart P st)).1 ∧
    if I.me = 0 then Check.test (val S.ans (I.firstPart P st)).2 x.2 else Check.test x.2 (val S.ans (I.firstPart P st)).2
  halves : ∀ i < b.halves.length, theirsN st + i < I.total
  coin : ∀ x ∈ b.coin, ((coinsIn st).length < 5 ∧ I.total ≤ max (mineN st) (theirsN st + b.halves.length) ∧
    (coinsIn st).length ≤ levelsOut st) ∧
    x.2 = ((I.seedD I.sid).coinKeys I.me).1 * x.1 + ((I.seedD I.sid).coinKeys I.me).2 (.ofNat 5 (coinsIn st).length)
  level : ∀ v ∈ b.level, ((levelsIn st).length < 5 ∧ (levelsIn st).length < coinsOut st) ∧
    ((levelsIn st).length = 4 → val S.ans (I.otherPasses P st (levelsIn st ++ [v])))
  fin : ∀ t ∈ b.fin, ¬ Ended st.theirs ∧ t = S.ans (.mac (I.seedC I.sid).exchangeMac (.fin I.other
    ((I.transcript (val S.ans (I.digests P)) st.mine st.theirs).1,
      (I.transcript (val S.ans (I.digests P)) st.mine st.theirs).2 ++ [{ b with fin := none }])))
  some : ¬ Bare b
theorem guards_first : Guards (readFirst S I P st) (do pure (← element, ← element, ← element)) fun x =>
    x.1 = (val S.ans (I.firstPart P st)).1 ∧
    if I.me = 0 then Check.test (val S.ans (I.firstPart P st)).2 x.2 else Check.test x.2 (val S.ans (I.firstPart P st)).2 := by
  intro y v z
  simp only [readFirst, bind_ok, pure_ok, refuse_ok, not_or, not_not]
  constructor
  · rintro ⟨a, _, e, b, _, f, c, _, g, _, _, ⟨k, rfl⟩, rfl, rfl⟩
    exact ⟨⟨a, _, e, b, _, f, c, _, g, rfl, rfl⟩, k⟩
  · rintro ⟨⟨a, _, e, b, _, f, c, _, g, rfl, rfl⟩, k⟩
    exact ⟨a, _, e, b, _, f, c, _, g, (), _, ⟨k, rfl⟩, rfl, rfl⟩
theorem guards_half (o : ℕ) : Guards (readHalf I o) (halfFrom I.rq.plan o <$> cut (8 * halfWords I.rq.plan o))
    fun _ => o < I.total := by
  intro y v z
  simp only [readHalf, bind_ok, refuse_ok, not_le]
  constructor
  · rintro ⟨_, _, ⟨k, rfl⟩, e⟩
    exact ⟨e, k⟩
  · rintro ⟨e, k⟩
    exact ⟨(), _, ⟨k, rfl⟩, e⟩
theorem guards_coin (n : ℕ) : Guards (readCoin I st n) (do pure (← element, ← element)) fun x =>
    ((coinsIn st).length < 5 ∧ I.total ≤ n ∧ (coinsIn st).length ≤ levelsOut st) ∧
    x.2 = ((I.seedD I.sid).coinKeys I.me).1 * x.1 + ((I.seedD I.sid).coinKeys I.me).2 (.ofNat 5 (coinsIn st).length) := by
  intro y v z
  simp only [readCoin, bind_ok, pure_ok, refuse_ok, not_or, not_not, not_le, not_lt]
  constructor
  · rintro ⟨_, _, ⟨k, rfl⟩, a, _, e, b, _, f, _, _, ⟨t, rfl⟩, rfl, rfl⟩
    exact ⟨⟨a, _, e, b, _, f, rfl, rfl⟩, k, t⟩
  · rintro ⟨⟨a, _, e, b, _, f, rfl, rfl⟩, k, t⟩
    exact ⟨(), _, ⟨k, rfl⟩, a, _, e, b, _, f, (), _, ⟨t, rfl⟩, rfl, rfl⟩
theorem guards_level : Guards (readLevel S I P st)
    (levelAt (levelCount I.rq.plan (levelsIn st).length) <$> cut (32 * levelCount I.rq.plan (levelsIn st).length)) fun v =>
    ((levelsIn st).length < 5 ∧ (levelsIn st).length < coinsOut st) ∧
    ((levelsIn st).length = 4 → val S.ans (I.otherPasses P st (levelsIn st ++ [v]))) := by
  intro y v z
  simp only [readLevel, bind_ok, pure_ok, refuse_ok, not_or, not_and, not_not, not_le]
  constructor
  · rintro ⟨_, _, ⟨k, rfl⟩, a, _, e, _, _, ⟨t, rfl⟩, rfl, rfl⟩
    exact ⟨e, k, t⟩
  · rintro ⟨e, k, t⟩
    exact ⟨(), _, ⟨k, rfl⟩, v, _, e, (), _, ⟨t, rfl⟩, rfl, rfl⟩
theorem guards_end (b) : Guards (readEnd S I P st b) (b32At <$> cut 32) fun t => ¬ Ended st.theirs ∧
    t = S.ans (.mac (I.seedC I.sid).exchangeMac (.fin I.other ((I.transcript (val S.ans (I.digests P)) st.mine st.theirs).1,
      (I.transcript (val S.ans (I.digests P)) st.mine st.theirs).2 ++ [b]))) := by
  intro y v z
  simp only [readEnd, bind_ok, pure_ok, refuse_ok, not_or, not_not]
  constructor
  · rintro ⟨a, _, e, _, _, ⟨t, rfl⟩, rfl, rfl⟩
    exact ⟨e, t⟩
  · rintro ⟨e, t⟩
    exact ⟨v, _, e, (), _, ⟨t, rfl⟩, rfl, rfl⟩
/-- **readBody reads the body that the bytes name, if it passes the checks.** -/
theorem readBody_iff {y b} : (readBody S I P st).run' y = .ok b ↔
    bodyAt I.rq.plan (atTheirs I st) y = some b ∧ Checked S I P st b := by
  rw [run'_ok, bodyAt_iff]
  simp only [readBody, rawBody, atTheirs, branch_bind, bind_ok, pure_ok, refuse_ok, get_ok, optional_ok (r := do pure (← element, ← element, ← element)),
    guards_first.branch _ _ _ _, guards_mapM (fun i => guards_half (theirsN st + i)) _ _ _ _, (guards_coin _).optional _ _ _,
    guards_level.optional _ _ _, (guards_end _).optional _ _ _, not_or, not_not, List.mem_range]
  constructor
  · rintro ⟨_, has, _, e₀, _, _, ⟨fl, rfl⟩, first, _, ⟨e₁, c₁⟩, cnt, _, e₂, halves, _, ⟨e₃, c₃⟩, coin, _, ⟨e₄, c₄⟩, level, _,
      ⟨e₅, c₅⟩, fin, _, ⟨e₆, c₆⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨⟨rfl, bare⟩, rfl⟩, rfl, rfl⟩
    have l := (mapM_length e₃).trans List.length_range
    exact ⟨⟨first, _, ⟨has, _, e₀, e₁⟩, cnt, _, e₂, halves, _, e₃, coin, _, e₄, level, _, e₅, fin, _, e₆, rfl, rfl⟩,
      (branch_isSome e₁).trans fl, c₁, l ▸ c₃, l ▸ c₄, c₅, c₆, bare⟩
  · rintro ⟨⟨first, _, ⟨has, _, e₀, e₁⟩, cnt, _, e₂, halves, _, e₃, coin, _, e₄, level, _, e₅, fin, _, e₆, rfl, rfl⟩, c⟩
    have l := (mapM_length e₃).trans List.length_range
    exact ⟨_, has, _, e₀, (), _, ⟨(branch_isSome e₁).symm.trans c.flag, rfl⟩, first, _, ⟨e₁, c.first⟩, cnt, _, e₂, halves, _,
      ⟨e₃, l ▸ c.halves⟩, coin, _, ⟨e₄, l ▸ c.coin⟩, level, _, ⟨e₅, c.level⟩, fin, _, ⟨e₆, c.fin⟩, _, _, ⟨rfl, rfl⟩, (), _,
      ⟨⟨rfl, c.some⟩, rfl⟩, rfl, rfl⟩

end Refine.Nunatak.Engine.Exchange
