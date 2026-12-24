import LargeTables.Proof.Engine.Tests.Moves

/-! The invariant Kept holds along Reach. -/
noncomputable section
namespace LargeTables.Engine.Tests
open Finset Function Classical Common LargeTables.Setting Peeks
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {s s' : Pub G} {τ τ' : Log G}

/-- The runs of s' continue those of s. -/
structure Grows (s s' : Pub G) : Prop where
  past : ∀ rid l p, s.past rid l = some p → ∃ p', s'.past rid l = some p' ∧ p.Le p'
  listed : ∀ rid l k a, s.listed rid l k = some a → s'.listed rid l k = some a
theorem le_self (F : Facts C X s τ) {rid l p} (h : s.past rid l = some p) : p.Le p :=
  let ⟨_, _, _, _, ok, _⟩ := past_ok F h; ⟨le_rfl, ok.shape.1⟩
theorem Move.grows (F : Facts C X s τ) (h : Move C s τ s' τ') : Grows s s' := by
  cases h with
  | still t a b => exact ⟨fun rid l p h => ⟨p, a ▸ h, le_self F h⟩, fun _ _ _ _ h => b ▸ h⟩
  | born i p S m none _ a b =>
    refine ⟨fun rid l q h => ⟨q, ?_, le_self F h⟩, b⟩
    rw [a, if_neg, h]
    rintro ⟨rfl, rfl⟩; simp [none] at h
  | next i p p' e b t own _ _ _ le _ a c =>
    refine ⟨fun rid l q h => ?_, c⟩
    rw [a]
    split_ifs with x
    · obtain ⟨rfl, rfl⟩ := x; cases own.symm.trans h; exact ⟨_, rfl, le⟩
    · exact ⟨q, h, le_self F h⟩
theorem Move.sub (h : Move C s τ s' τ') {e} (he : e ∈ τ) : e ∈ τ' := by cases h <;> simp [he]
theorem le_digest {p p' : Past G} (h : p.Le p') {i} (hi : i ≤ pubs p.L.prog p.L.taken) : p'.digest i = p.digest i := by
  rw [h.2]; exact (upto_digest p' (h.prog ▸ hi)).symm
theorem Grows.others (F : Facts C X s τ) (h : Grows s s') {S S' : Snap G} {rid l q q' k i} (e : S.runs = s.past rid) (e' : S'.runs = s'.past rid)
    (hq : ∃ p, s.past rid l = some p ∧ p.L.prog = q.L.prog) (hi : i ≤ pubs q.L.prog k) (d : q'.digest i = q.digest i) (o : S.Others C l q k i) :
    S'.Others C l q' k i := fun l' hl ne => by
  obtain ⟨p, a, b, c⟩ := o l' hl ne
  rw [e, Option.mem_def] at a
  obtain ⟨p', a', le⟩ := h.past rid l' p a
  obtain ⟨p₀, h₀, e₀⟩ := hq
  have := pubs_mono p.L.prog b
  exact ⟨p', e' ▸ a', b.trans le.1, by rw [le_digest le (by rw [← F.one rid l l' p₀ p h₀ a, e₀] at *; omega), c, d]⟩
theorem Grows.unforged (F : Facts C X s τ) (h : Grows s s') {rid j p q} (hp : s.past rid j = some p) (e₁ : q.L.prog = p.L.prog) (e₂ : q.L.rid = rid) :
    (∀ sum y o, ¬ s.Forges C j q (.form sum y o) → ¬ s'.Forges C j q (.form sum y o)) ∧
    ∀ sum y, ¬ s.Forges C j q (.last sum y) → ¬ s'.Forges C j q (.last sum y) :=
  ⟨fun _ _ _ u => not_not.2 ⟨h.others F (congrArg s.past e₂) (congrArg s'.past e₂) ⟨p, hp, e₁.symm⟩ (pubs_one _).ge rfl (not_not.1 u).1,
      fun l a b => h.listed _ _ _ _ ((not_not.1 u).2 l a b)⟩,
    fun _ _ u => not_not.2 ⟨h.others F (congrArg s.past e₂) (congrArg s'.past e₂) ⟨p, hp, e₁.symm⟩ (pubs_three _).ge rfl (not_not.1 u).1,
      fun l a b => h.listed _ _ _ _ ((not_not.1 u).2 l a b)⟩⟩

/-- Kept, with Tight for the state itself. -/
structure Kept' (C : Finset G.H) (z : Pub G) (τ : Log G) : Prop extends Kept C z τ where
  now : ∀ rid (S : Snap G), S.runs = z.past rid → Tight C S
/-- A run of s' is new, or a run of s, or the run that took a reply. -/
theorem Move.back (h : Move C s τ s' τ') {rid l q} (hq : s'.past rid l = some q) : q.L.taken = 0 ∨ s.past rid l = some q ∨
    ∃ p e, ∃ b : Prop, s.past rid l = some p ∧ Due p.L l e ∧ b ∧ ¬ s.Forges C l p e ∧ p.Le q ∧ q.L.taken = p.L.taken + 1 ∧
      ⟨.test l p (s.snap p) e, b⟩ ∈ τ' ∧ (∀ l' ≠ l, s'.past rid l' = s.past rid l') ∧
      (q.L.taken ≠ q.L.levels + 4 → ∃ m, ⟨.send l q (s'.snap q), m⟩ ∈ τ') := by
  cases h with
  | still t a => exact .inr (.inl (a ▸ hq))
  | born i p S m _ z a =>
    rw [a] at hq
    split_ifs at hq
    · cases hq; exact .inl z
    · exact .inr (.inl hq)
  | next i p p' e b t own due hb uf le tk a c _ snd =>
    have hq' := hq
    rw [a] at hq
    split_ifs at hq with x
    · obtain ⟨rfl, rfl⟩ := x
      cases hq
      exact .inr (.inr ⟨p, e, b, own, due, hb, uf, le, tk, by simp, fun l' ne => by rw [a, if_neg fun x => ne x.1],
        fun n => let ⟨m, e⟩ := snd n; ⟨m, by simp [e]⟩⟩)
    · exact .inr (.inl hq)
theorem due_cases {L : G.Live} {j e} (h : Due L j e) : (L.taken = L.levels → ∃ a, e = .echo a) ∧ (L.taken = L.levels + 1 → ∃ a y o, e = .form a y o) ∧
    (L.taken = L.levels + 3 → ∃ a y, e = .last a y) := by
  have : L.levels = L.prog.depth + 1 + L.prog.height := rfl
  cases e <;> simp only [Due] at h <;> refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
    first | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩ | exact ⟨_, _, _, rfl⟩ | omega

theorem kept_step (F : Facts C X s τ) (F' : Facts C X s' τ') (good : s'.Good) (h : Move C s τ s' τ') (K : Kept' C s τ) : Kept' C s' τ' := by
  have gr := h.grows F
  have now : ∀ rid (S : Snap G), S.runs = s'.past rid → Tight C S := fun rid S e l q hq => by
    have hq' : s'.past rid l = some q := e ▸ hq
    have lv : q.L.levels = q.L.prog.depth + 1 + q.L.prog.height := rfl
    rcases h.back hq' with z | old | ⟨p, r, b, old, due, -, uf, le, tk, -⟩
    · exact ⟨by omega, by omega, by omega⟩
    · have T := K.now rid ⟨S.known, s.past rid, True⟩ rfl l q old
      exact ⟨fun c => gr.others F rfl e ⟨q, old, rfl⟩ (pubs_levels _).ge rfl (T.1 c), fun c => gr.others F rfl e ⟨q, old, rfl⟩ (pubs_one _).ge rfl (T.2.1 c),
        fun c => gr.others F rfl e ⟨q, old, rfl⟩ (pubs_three _).ge rfl (T.2.2 c)⟩
    · have T := K.now rid ⟨S.known, s.past rid, True⟩ rfl l p old
      obtain ⟨_, _, -, -, -, pr⟩ := past_ok F old
      have up {k i} (hk : k ≤ p.L.taken) (hi : i ≤ pubs p.L.prog k) (o : (⟨S.known, s.past rid, True⟩ : Snap G).Others C l p k i) : S.Others C l q k i :=
        gr.others F rfl e ⟨p, old, rfl⟩ hi (le_digest le (hi.trans (pubs_mono _ hk))) o
      have sn {k i} (o : (s.snap p).Others C l p k i) : (⟨S.known, s.past rid, True⟩ : Snap G).Others C l p k i := pr ▸ o
      rw [← le.levels, ← le.prog]
      refine ⟨fun c => up (by omega) (pubs_levels _).ge ?_, fun c => up (by omega) (pubs_one _).ge ?_, fun c => up (by omega) (pubs_three _).ge ?_⟩
      · by_cases x : p.L.taken = p.L.levels
        · obtain ⟨a, rfl⟩ := (due_cases due).1 x; exact sn (not_not.1 uf)
        · exact T.1 (by omega)
      · by_cases x : p.L.taken = p.L.levels + 1
        · obtain ⟨a, y, o, rfl⟩ := (due_cases due).2.1 x; exact sn (not_not.1 uf).1
        · exact T.2.1 (by omega)
      · by_cases x : p.L.taken = p.L.levels + 3
        · obtain ⟨a, y, rfl⟩ := (due_cases due).2.2 x; exact sn (not_not.1 uf).1
        · exact T.2.2 (by omega)
  refine ⟨⟨fun e he => ?_, fun rid j q hq c => ?_, fun rid j q hq c => ?_, fun rid j q hq c => ?_⟩, now⟩
  · cases h with
    | still t _ _ a =>
      rcases List.mem_append.1 he with he | he
      exacts [K.tight e he, let ⟨rid, x⟩ := a e he; K.now rid _ x]
    | born i p S m _ _ _ _ a =>
      rcases List.mem_append.1 he with he | he
      exacts [K.tight e he, by rw [List.mem_singleton.1 he]; exact now _ _ a]
    | next i p p' r b t _ _ _ _ _ _ _ _ a =>
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with (he | he) | he
      exacts [K.tight e he, by rw [he]; exact K.now _ _ rfl, now _ _ (a e he)]
  · have old {p : Past G} (hp : s.past rid j = some p) (le : p.Le q) (c : p.L.levels + 1 < p.L.taken) : ∃ S sum y o, ∃ b : Prop, b ∧
        ⟨.test j (q.upto (q.L.levels + 1)) S (.form sum y o), b⟩ ∈ τ' ∧ ¬ s'.Forges C j (q.upto (q.L.levels + 1)) (.form sum y o) := by
      obtain ⟨S, a, y, o, b, hb, he, uf⟩ := K.form rid j p hp c
      obtain ⟨_, _, -, -, -, pr⟩ := past_ok F hp
      rw [← le.levels, le.upto c.le]
      exact ⟨S, a, y, o, b, hb, h.sub he, (gr.unforged (q := p.upto _) F hp rfl pr).1 _ _ _ uf⟩
    rcases h.back hq with z | hp | ⟨p, r, b, hp, due, hb, uf, le, tk, he, -⟩
    · omega
    · exact old hp (le_self F hp) c
    · by_cases x : p.L.taken = p.L.levels + 1
      · obtain ⟨a, y, o, rfl⟩ := (due_cases due).2.1 x
        obtain ⟨_, _, -, -, -, pr⟩ := past_ok F hp
        rw [← le.levels, ← x, ← le.2]
        exact ⟨_, a, y, o, b, hb, he, (gr.unforged F hp rfl pr).1 _ _ _ uf⟩
      · exact old hp le (by have := le.levels; omega)
  · have old {p : Past G} (hp : s.past rid j = some p) (le : p.Le q) (c : p.L.levels + 3 < p.L.taken) : ∃ S sum y, ∃ b : Prop, b ∧
        ⟨.test j (q.upto (q.L.levels + 3)) S (.last sum y), b⟩ ∈ τ' ∧ Due (q.upto (q.L.levels + 3)).L j (.last sum y) ∧
        ¬ s'.Forges C j (q.upto (q.L.levels + 3)) (.last sum y) := by
      obtain ⟨S, a, y, b, hb, he, due, uf⟩ := K.last rid j p hp c
      obtain ⟨_, _, -, -, -, pr⟩ := past_ok F hp
      rw [← le.levels, le.upto c.le]
      exact ⟨S, a, y, b, hb, h.sub he, due, (gr.unforged (q := p.upto _) F hp rfl pr).2 _ _ uf⟩
    rcases h.back hq with z | hp | ⟨p, r, b, hp, due, hb, uf, le, tk, he, -⟩
    · omega
    · exact old hp (le_self F hp) c
    · by_cases x : p.L.taken = p.L.levels + 3
      · obtain ⟨a, y, rfl⟩ := (due_cases due).2.2 x
        obtain ⟨_, _, -, -, -, pr⟩ := past_ok F hp
        rw [← le.levels, ← x, ← le.2]
        exact ⟨_, a, y, b, hb, he, due, (gr.unforged F hp rfl pr).2 _ _ uf⟩
      · exact old hp le (by have := le.levels; omega)
  · have old {l} {p : Past G} (hp : s.past rid l = some p) (c : p.L.levels + 3 ≤ p.L.taken) :
        ∃ l q S m, ⟨.send l q S, m⟩ ∈ τ' ∧ q.L.rid = rid ∧ FirstLast (.send l q S) :=
      let ⟨l, q, S, m, he, a⟩ := K.lead rid l p hp c; ⟨l, q, S, m, h.sub he, a⟩
    rcases h.back hq with z | hp | ⟨p, r, b, hp, due, hb, uf, le, tk, he, same, snd⟩
    · omega
    · exact old hp c
    · have lv := le.levels
      by_cases x : ∃ l p', s.past rid l = some p' ∧ p'.L.levels + 3 ≤ p'.L.taken
      · obtain ⟨l, p', a, b⟩ := x; exact old a b
      have t : q.L.taken = q.L.levels + 3 := by by_contra n; exact x ⟨j, p, hp, by omega⟩
      obtain ⟨m, hm⟩ := snd (by omega)
      obtain ⟨_, _, -, -, -, qr⟩ := past_ok F' hq
      refine ⟨j, q, _, m, hm, qr, good, t, fun l ne p' hp' => ?_⟩
      have a : s.past rid l = some p' := by rw [← same l ne, ← qr]; exact hp'
      by_contra n
      exact x ⟨l, p', a, by have := F.one rid j l p p' hp a; simp only [Live.levels, ← this] at *; omega⟩

theorem stepKept (hF : StepFacts) : StepKept := by
  intro G C C' X η g z τ reach good
  suffices Kept' C z τ from this.toKept
  induction reach with
  | start => exact ⟨⟨by simp, by simp [Pub.past], by simp [Pub.past], by simp [Pub.past]⟩, fun rid S e l q hq => by simp [e, Pub.past] at hq⟩
  | step c w p ih =>
    have st := step_of_path p
    have g₀ := st.grows.good good
    have F := hF G C C' X η g _ _ w g₀.1
    have F' := hF G C C' X η g _ _ (.step c w p) good.1
    exact kept_step F F' good (move w F F' good st) (ih g₀)

end LargeTables.Engine.Tests
