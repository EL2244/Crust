import Refine.GlazeLasting.Proof.Rules.Calm
import Refine.GlazeJoined.Proof.Rules.Adds
/-! # The rules of one step of a signer -/
noncomputable section
namespace Refine.GlazeLasting.Sign.Rules
open Rust Classical
open glaze_lasting.error (Abort)
open Common (Bytes)
open Glaze (Hash)
open GlazeJoined (Setting Key)

variable {H : Hash} {S : Pool.Fns} {O : Relation.Fns} {C : Check.Fns} {Γ : Setting} {κ : Key} {s s' : Signer O.Part} {l l' : Loaded} {r : Except Abort Out}
theorem stored_cases {e f} (h : s.stored l e f = some (r, s', l')) : ((∃ x, r = .error x) ∧ (s' = s ∨ s'.pool = none)) ∨
    ∃ p ∈ s.pool, l.admits p.run.load p.run.ask.set = .ok () ∧ f p = some (r, s', l') := by
  unfold Signer.stored at h
  split at h
  · cases h; exact .inl ⟨⟨_, rfl⟩, .inl rfl⟩
  · rename_i p hp
    split at h
    · rename_i a; exact .inr ⟨p, hp, a, h⟩
    · cases h; exact .inl ⟨⟨_, rfl⟩, .inr rfl⟩
    · cases h; exact .inl ⟨⟨_, rfl⟩, .inl rfl⟩
theorem admitted_cases {f} (h : s.admitted l f = some (r, s', l')) : ((∃ x, r = .error x) ∧ (s' = s ∨ s'.pool = none)) ∨
    ∃ p ∈ s.pool, l.admits p.run.load p.run.ask.set = .ok () ∧ p.waiting = none ∧ f p = some (r, s', l') := by
  rcases stored_cases h with h | ⟨p, hp, a, h⟩
  · exact .inl h
  · split at h
    · cases h; exact .inl ⟨⟨_, rfl⟩, .inl rfl⟩
    · rename_i w; exact .inr ⟨p, hp, a, by simpa using w, h⟩
theorem onBlock_cases {x f} (h : s.onBlock l x f = some (r, s', l')) : ((∃ x, r = .error x) ∧ (s' = s ∨ s'.pool = none)) ∨
    ∃ p ∈ s.pool, l.admits p.run.load p.run.ask.set = .ok () ∧ p.waiting = none ∧ x = .ok () ∧
      ∃ y q, f p = some (y, q) ∧ r = y.map .send ∧ s'.pool = some q := by
  rcases admitted_cases h with h | ⟨p, hp, a, w, h⟩
  · exact .inl h
  · cases x with
    | error e => cases h; exact .inl ⟨⟨_, rfl⟩, .inl rfl⟩
    | ok u =>
      obtain ⟨⟨y, q⟩, e, h⟩ := Option.map_eq_some_iff.1 h
      cases h; exact .inr ⟨p, hp, a, w, rfl, y, q, e, rfl, rfl⟩
theorem test_cases {p q : Pool O.Part} {b m y} (h : p.test C l b m = some (y, q, l')) : q.state = p.state.set b .spent ∧ q.called = p.called ∧
    ∀ w, y = .ok w → ∃ w t z, q.waiting = some (.answer b w t z) := by
  obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.1 h
  rcases x with e | ⟨w, q', l₁⟩
  · cases h; exact ⟨rfl, rfl, nofun⟩
  · cases h
    split at hx
    · simp only [bind_ok, pure_ok, Prod.mk.injEq] at hx
      obtain ⟨_, -, _, -, _, -, -, rfl, -⟩ := hx
      exact ⟨rfl, rfl, fun _ _ => ⟨_, _, _, rfl⟩⟩
    · exact (throw_ok.1 hx).elim
theorem answer_cases {m} (h : s.answer C l m = some (r, s', l')) : ((∃ x, r = .error x) ∧ (s' = s ∨ s'.pool = none)) ∨
    ∃ p ∈ s.pool, l.admits p.run.load p.run.ask.set = .ok () ∧ p.waiting = none ∧ ∃ b, p.block m = .ok b ∧ p.state[b]!.rank = 6 ∧ ∃ w q, r = .ok (.write w) ∧
      s'.pool = some q ∧ q.state = p.state.set b .spent ∧ q.called = p.called ∧ ∃ w t z, q.waiting = some (.answer b w t z) := by
  rcases admitted_cases h with h | ⟨p, hp, a, w, h⟩
  · exact .inl h
  split at h
  · cases h; exact .inl ⟨⟨_, rfl⟩, .inl rfl⟩
  · rename_i b hb
    obtain ⟨⟨y, q, l₁⟩, e, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨st, c, wait⟩ := test_cases e
    rcases y with x | x <;> cases h
    · exact .inl ⟨⟨_, rfl⟩, .inr rfl⟩
    · simp only [test_ok] at hb
      obtain ⟨b', hb, ht⟩ := hb
      split at ht
      · rename_i e'
        obtain rfl : b' = b := by simpa [pure, Except.pure] using ht
        exact .inr ⟨p, hp, a, w, _, hb, by rw [e']; rfl, x, q, rfl, rfl, st, c, wait x rfl⟩
      · cases ht
theorem round_cases {y} (h : s.round S κ l y = some (r, s', l')) : ((∃ x, r = .error x) ∧ (s' = s ∨ s'.pool = none)) ∨
    ∃ p ∈ s.pool, l.admits p.run.load p.run.ask.set = .ok () ∧ p.waiting = none ∧ ∃ q ∈ s'.pool, q.state = p.state ∧ q.called = p.called ∧
      ∀ w, r = .ok (.write w) → q.waiting.isSome := by
  rcases admitted_cases h with h | ⟨p, hp, a, w, h⟩
  · exact .inl h
  split at h
  · cases h; exact .inl ⟨⟨_, rfl⟩, .inl rfl⟩
  · obtain ⟨x, -, h⟩ := Option.map_eq_some_iff.1 h
    rcases x with e | ⟨next, ρ, l₁⟩
    · cases h; exact .inl ⟨⟨_, rfl⟩, .inr rfl⟩
    · cases next <;> cases h <;> exact .inr ⟨p, hp, a, w, _, rfl, rfl, rfl, fun _ e => by first | rfl | cases e⟩
theorem resume_cases (h : s.resume H S C Γ κ l = some (r, s', l')) : ((∃ x, r = .error x) ∧ (s' = s ∨ s'.pool = none)) ∨
    ∃ p ∈ s.pool, l.admits p.run.load p.run.ask.set = .ok () ∧ ∃ q ∈ s'.pool, q.state = p.state ∧ q.called = p.called ∧ q.waiting = none ∧
      (∀ w, r ≠ .ok (.write w)) ∧ ∀ b w t y, p.waiting = some (.answer b w t y) → (∃ σ ∈ p.run.session, C.accept σ l t = .ok ()) ∧
        ∃ z, (Pool.respond H Γ κ { p with waiting := none } b w y).run = some z ∧ r = z.map .send := by
  rcases stored_cases h with h | ⟨p, hp, a, h⟩
  · exact .inl h
  dsimp only at h
  split at h
  · cases h; exact .inl ⟨⟨_, rfl⟩, .inl rfl⟩
  · rename_i e
    obtain ⟨x, -, h⟩ := Option.map_eq_some_iff.1 h
    rcases x with x | ⟨m, ρ⟩ <;> cases h
    · exact .inl ⟨⟨_, rfl⟩, .inr rfl⟩
    · exact .inr ⟨p, hp, a, _, rfl, rfl, rfl, rfl, nofun, fun _ _ _ _ e' => by rw [e] at e'; cases e'⟩
  · rename_i b w t y e
    split at h
    · rename_i acc
      obtain ⟨z, hz, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      refine .inr ⟨p, hp, a, _, rfl, rfl, rfl, rfl, fun _ e => (by cases z <;> cases e), fun _ _ _ _ e' => ?_⟩
      rw [e] at e'; cases e'
      obtain ⟨σ, h1, h2⟩ := test_ok.1 acc
      exact ⟨⟨σ, orElse_ok.1 h1, h2⟩, z, hz, rfl⟩
    · cases h; exact .inl ⟨⟨_, rfl⟩, .inr rfl⟩

theorem set_rank {P : Type} {x : List (Phase P)} {b y} (h : x[b]!.rank ≤ Phase.rank y) (c : ℕ) : x[c]!.rank ≤ (x.set b y)[c]!.rank := by
  by_cases e : b = c
  · subst e
    by_cases lt : b < x.length
    · simpa [lt] using h
    · rw [List.set_eq_of_length_le (by omega)]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne e]
theorem set_true {x : List Bool} {g c : ℕ} (h : x[c]? = some true) : (x.set g true)[c]? = some true := by
  rw [List.getElem?_set]; split
  · next e => subst e; rw [if_pos (List.getElem?_eq_some_iff.1 h).1]
  · exact h
theorem rank_le {P : Type} (x : Phase P) : x.rank ≤ 7 := by cases x <;> simp [Phase.rank]

/-- What Forward says of two pools. -/
def Ahead (Γ : Setting) (c : Call) (r : Except Abort Out) (p p' : Pool O.Part) : Prop :=
  (∀ b : ℕ, p.state[b]!.rank ≤ p'.state[b]!.rank) ∧ (∀ g : ℕ, p.called[g]? = some true → p'.called[g]? = some true) ∧
  ∀ i m x, c.needs = some (i, m) → r = .ok x → ∃ b, p.block m = .ok b ∧ p.state[b]!.rank = i ∧ i < p'.state[b]!.rank ∧
    (i = 3 → ∃ y ∈ readCall Γ m, p.called[y.group]? = some false ∧ p'.called[y.group]? = some true)
theorem refused {c} (h : (∃ x, r = .error x) ∧ (s' = s ∨ s'.pool = none)) : ∀ p' ∈ s'.pool, ∃ p ∈ s.pool, Ahead Γ c r p p' := by
  obtain ⟨⟨x, rfl⟩, rfl | e⟩ := h
  · exact fun p hp => ⟨p, hp, fun _ => le_rfl, fun _ h => h, nofun⟩
  · intro p hp; rw [e] at hp; cases hp
theorem same {c} {p q : Pool O.Part} (n : c.needs = none) (a : q.state = p.state) (b : q.called = p.called) : Ahead Γ c r p q :=
  ⟨fun _ => a ▸ le_rfl, fun _ h => b ▸ h, fun _ _ _ e => by rw [n] at e; cases e⟩
theorem moved {c i m b x} {p q : Pool O.Part} (n : c.needs = some (i, m)) (hb : p.block m = .ok b) (e : p.state[b]!.rank = i) (lt : i < Phase.rank x)
    (st : q.state = p.state.set b x)
    (cl : if i = 3 then ∃ y ∈ readCall Γ m, p.called[y.group]? = some false ∧ q.called = p.called.set y.group true else q.called = p.called) :
    Ahead Γ c r p q := by
  refine ⟨fun d => st ▸ set_rank (by omega) d, fun g h => ?_, fun i' m' _ n' _ => ?_⟩
  · split at cl
    · obtain ⟨y, -, -, e⟩ := cl; exact e ▸ set_true h
    · exact cl ▸ h
  · rw [n] at n'; cases n'
    refine ⟨b, hb, e, by simpa [st, block_lt hb] using lt, fun h => ?_⟩
    rw [if_pos h] at cl
    obtain ⟨y, hy, f, e⟩ := cl
    exact ⟨y, hy, f, by rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 f).1]⟩
theorem block_ahead {c i m x f} (n : c.needs = some (i, m)) (did : ∀ p y q, f p = some (y, q) → Did Γ i m p y q) (h : s.onBlock l x f = some (r, s', l')) :
    ∀ p' ∈ s'.pool, ∃ p ∈ s.pool, Ahead Γ c r p p' := by
  rcases onBlock_cases h with h | ⟨p, hp, -, -, -, y, q, e, rfl, hq⟩
  · exact refused h
  intro p' hp'; rw [hq] at hp'; cases hp'
  rcases did p y q e with ⟨⟨x, rfl⟩, rfl⟩ | ⟨b, x, hb, e, lt, st, cl⟩
  · exact ⟨_, hp, fun _ => le_rfl, fun _ h => h, nofun⟩
  · exact ⟨p, hp, moved n hb e lt st cl⟩

theorem ahead [glaze_lasting.Ext] {c} (h : s.step H S C Γ κ l c = some (r, s', l')) (start : ∀ a t n u, c = .start a t n u → ∃ e, r = .error e) :
    ∀ p' ∈ s'.pool, ∃ p ∈ s.pool, Ahead Γ c r p p' := by
  cases c <;> simp only [Signer.step] at h
  case start a t n u =>
    obtain ⟨e, rfl⟩ := start _ _ _ _ rfl
    split at h <;> cases h
    exact refused ⟨⟨_, rfl⟩, .inl rfl⟩
  case round y =>
    rcases round_cases h with h | ⟨p, hp, -, -, q, hq, a, b, -⟩
    · exact refused h
    · intro p' hp'; obtain rfl := Option.some.inj (Eq.trans (Eq.symm hq) hp'); exact ⟨p, hp, same rfl a b⟩
  case resume =>
    rcases resume_cases h with h | ⟨p, hp, -, q, hq, a, b, -⟩
    · exact refused h
    · intro p' hp'; obtain rfl := Option.some.inj (Eq.trans (Eq.symm hq) hp'); exact ⟨p, hp, same rfl a b⟩
  case «end» => cases h; intro p hp; cases hp
  case retire b =>
    split at h
    · rename_i p hp
      split at h <;> cases h
      · intro p' hp'; cases hp'
        exact ⟨p, hp, fun d => set_rank (y := .spent) (rank_le _) d, fun _ h => h, nofun⟩
      · exact refused ⟨⟨_, rfl⟩, .inl rfl⟩
    · cases h; exact refused ⟨⟨_, rfl⟩, .inl rfl⟩
  case commit => exact block_ahead rfl (fun _ _ _ => commit_did) h
  case reveal => exact block_ahead rfl (fun _ _ _ => reveal_did) h
  case score => exact block_ahead rfl (fun _ _ _ => score_did) h
  case prove => exact block_ahead rfl (fun _ _ _ => prove_did) h
  case weigh => exact block_ahead rfl (fun _ _ _ => weigh_did) h
  case fix => exact block_ahead rfl (fun _ _ _ => fix_did) h
  case call => exact block_ahead rfl (fun _ _ _ => call_did) h
  case «open» => exact block_ahead rfl (fun _ _ _ => open_did) h
  case answer m =>
    rcases answer_cases h with h | ⟨p, hp, -, -, b, hb, e, w, q, rfl, hq, st, cl, -⟩
    · exact refused h
    · intro p' hp'; rw [hq] at hp'; cases hp'
      exact ⟨p, hp, moved (x := .spent) rfl hb e (by simp [Phase.rank]) st cl⟩

/-- A step of a block that passes, on the pools before and after it. -/
theorem passed {x f v} {p p' : Pool O.Part} (h : s.onBlock l x f = some (.ok v, s', l')) (hp : p ∈ s.pool) (hp' : p' ∈ s'.pool) :
    ∃ out, f p = some (.ok out, p') := by
  rcases onBlock_cases h with ⟨⟨_, z⟩, -⟩ | ⟨p₁, hp₁, -, -, -, y, q, e, z, hq⟩
  · cases z
  obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp) hp₁)
  obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp') hq)
  cases y <;> cases z
  exact ⟨_, e⟩
theorem answered {m x} (h : s.answer C l m = some (.ok x, s', l')) : ∃ p ∈ s.pool, ∃ b w k, p.block m = .ok b ∧ p.state[b]! = .weighed w k ∧
    let n := (p.run.size - 1) * Check.size p.run.ask.plan.lanes
    ∃ σ ∈ p.run.session, ∃ t write σ', (C.test σ l k ((m.drop 12).take n)).run = some (.ok ((t, write, l'), σ')) ∧ x = .write write ∧
      ∃ p' ∈ s'.pool, p'.waiting = some (.answer b w t (m.drop (12 + n))) ∧ p'.state[b]! = .spent := by
  rcases admitted_cases h with ⟨⟨_, h⟩, -⟩ | ⟨p, hp, -, -, h⟩
  · cases h
  split at h
  · cases h
  rename_i b hb
  obtain ⟨⟨y, q, l₁⟩, e, h⟩ := Option.map_eq_some_iff.1 h
  rcases y with y | y <;> cases h
  obtain ⟨b', hb', ht⟩ := test_ok.1 hb
  obtain rfl : b' = b := by split at ht <;> cases ht; rfl
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
  rcases x with _ | ⟨w', q', l₂⟩ <;> cases e
  split at hx
  swap
  · exact (throw_ok.1 hx).elim
  rename_i w k e'
  simp only [bind_ok, pure_ok, sure_ok, orElse_ok, Prod.mk.injEq] at hx
  obtain ⟨_, -, σ, hσ, ⟨⟨t, write, l₃⟩, σ'⟩, ht, rfl, rfl, rfl⟩ := hx
  exact ⟨p, hp, b', w, k, hb', e', σ, hσ, t, write, σ', ht, rfl, _, rfl, rfl, by simp [Pool.put, block_lt hb']⟩
/-- But for a start, a block keeps its phase, is spent, or is the block of the request. -/
theorem framed [glaze_lasting.Ext] {c} (h : s.step H S C Γ κ l c = some (r, s', l'))
    (start : ∀ a t n u, c = .start a t n u → ∃ e, r = .error e) : ∀ p' ∈ s'.pool, ∃ p ∈ s.pool, ∀ b : ℕ,
      p'.state[b]! = p.state[b]! ∨ p'.state[b]! = .spent ∨ ∃ i m, c.needs = some (i, m) ∧ p.block m = .ok b := by
  have keep {r : Except Abort Out} {s' : Signer O.Part} (x : (∃ x, r = .error x) ∧ (s' = s ∨ s'.pool = none)) : ∀ p' ∈ s'.pool, ∃ p ∈ s.pool, ∀ b : ℕ,
      p'.state[b]! = p.state[b]! ∨ p'.state[b]! = .spent ∨ ∃ i m, c.needs = some (i, m) ∧ p.block m = .ok b := by
    rcases x.2 with rfl | e
    · exact fun p hp => ⟨p, hp, fun _ => .inl rfl⟩
    · intro p hp; rw [e] at hp; cases hp
  have other {P : Type} {x : List (Phase P)} {b d : ℕ} {y} (e : b ≠ d) : (x.set b y)[d]! = x[d]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne e]
  have block {i m x f} (n : c.needs = some (i, m)) (did : ∀ p y q, f p = some (y, q) → Did Γ i m p y q) (h : s.onBlock l x f = some (r, s', l')) :
      ∀ p' ∈ s'.pool, ∃ p ∈ s.pool, ∀ b : ℕ, p'.state[b]! = p.state[b]! ∨ p'.state[b]! = .spent ∨ ∃ i m, c.needs = some (i, m) ∧ p.block m = .ok b := by
    rcases onBlock_cases h with h | ⟨p, hp, -, -, -, y, q, e, -, hq⟩
    · exact keep h
    intro p' hp'; rw [hq] at hp'; cases hp'
    rcases did p y q e with ⟨-, rfl⟩ | ⟨b, x, hb, -, -, st, -⟩
    · exact ⟨_, hp, fun _ => .inl rfl⟩
    · exact ⟨p, hp, fun d => if e : b = d then .inr (.inr ⟨i, m, n, e ▸ hb⟩) else .inl (st ▸ other e)⟩
  cases c <;> simp only [Signer.step] at h
  case start a t n u =>
    obtain ⟨e, rfl⟩ := start _ _ _ _ rfl
    split at h <;> cases h
    exact fun p hp => ⟨p, hp, fun _ => .inl rfl⟩
  case round y =>
    rcases round_cases h with h | ⟨p, hp, -, -, q, hq, a, -⟩
    · exact keep h
    · intro p' hp'; obtain rfl := Option.some.inj (Eq.trans (Eq.symm hq) hp'); exact ⟨p, hp, fun _ => .inl (a ▸ rfl)⟩
  case resume =>
    rcases resume_cases h with h | ⟨p, hp, -, q, hq, a, -⟩
    · exact keep h
    · intro p' hp'; obtain rfl := Option.some.inj (Eq.trans (Eq.symm hq) hp'); exact ⟨p, hp, fun _ => .inl (a ▸ rfl)⟩
  case «end» => cases h; intro p hp; cases hp
  case retire b =>
    split at h
    · rename_i p hp
      split at h <;> cases h
      · rename_i a
        intro p' hp'; cases hp'
        exact ⟨p, hp, fun d => if e : b = d then .inr (.inl (e ▸ at_put a.1)) else .inl (other e)⟩
      · exact fun p hp => ⟨p, hp, fun _ => .inl rfl⟩
    · cases h; exact fun p hp => ⟨p, hp, fun _ => .inl rfl⟩
  case commit => exact block rfl (fun _ _ _ => commit_did) h
  case reveal => exact block rfl (fun _ _ _ => reveal_did) h
  case score => exact block rfl (fun _ _ _ => score_did) h
  case prove => exact block rfl (fun _ _ _ => prove_did) h
  case weigh => exact block rfl (fun _ _ _ => weigh_did) h
  case fix => exact block rfl (fun _ _ _ => fix_did) h
  case call => exact block rfl (fun _ _ _ => call_did) h
  case «open» => exact block rfl (fun _ _ _ => open_did) h
  case answer m =>
    rcases answer_cases h with h | ⟨p, hp, -, -, b, hb, -, w, q, -, hq, st, -⟩
    · exact keep h
    · intro p' hp'; rw [hq] at hp'; cases hp'
      exact ⟨p, hp, fun d => if e : b = d then .inr (.inr ⟨6, m, rfl, e ▸ hb⟩) else .inl (st ▸ other e)⟩
/-- A refusal keeps or spends each block. -/
theorem refusal_frames [glaze_lasting.Ext] {c e i m} (n : Call.needs c = some (i, m))
    (h : s.step H S C Γ κ l c = some (.error e, s', l')) : ∀ p' ∈ s'.pool, ∃ p ∈ s.pool, ∀ b : ℕ, p'.state[b]! = p.state[b]! ∨ p'.state[b]! = .spent := by
  have sp {x : List (Phase O.Part)} {b : ℕ} (d : ℕ) : (x.set b .spent)[d]! = x[d]! ∨ (x.set b .spent)[d]! = .spent := by
    by_cases e : b = d
    · subst e
      by_cases lt : b < x.length
      · exact .inr (at_put lt)
      · rw [List.set_eq_of_length_le (by omega)]; exact .inl rfl
    · exact .inl (by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne e])
  have keep {s' : Signer O.Part} (x : s' = s ∨ s'.pool = none) : ∀ p' ∈ s'.pool, ∃ p ∈ s.pool, ∀ b : ℕ, p'.state[b]! = p.state[b]! ∨ p'.state[b]! = .spent := by
    rcases x with rfl | e
    · exact fun p hp => ⟨p, hp, fun _ => .inl rfl⟩
    · intro p hp; rw [e] at hp; cases hp
  have block {x f} (did : ∀ p e q, f p = some (.error e, q) → q = p ∨ ∃ b, q.state = p.state.set b .spent) (h : s.onBlock l x f = some (.error e, s', l')) :
      ∀ p' ∈ s'.pool, ∃ p ∈ s.pool, ∀ b : ℕ, p'.state[b]! = p.state[b]! ∨ p'.state[b]! = .spent := by
    rcases onBlock_cases h with h | ⟨p, hp, -, -, -, y, q, e, r, hq⟩
    · exact keep h.2
    intro p' hp'; rw [hq] at hp'; cases hp'
    rcases y with y | y
    swap; · cases r
    rcases did p y q e with rfl | ⟨b, st⟩
    · exact ⟨_, hp, fun _ => .inl rfl⟩
    · exact ⟨p, hp, fun d => st ▸ sp d⟩
  cases c <;> simp only [Call.needs, reduceCtorEq] at n <;> simp only [Signer.step] at h
  case commit => exact block (fun _ _ _ h => .inl (keep_error h)) h
  case reveal => exact block (fun _ _ _ h => .inl (keep_error h)) h
  case answer =>
    rcases answer_cases h with h | ⟨_, -, -, -, _, -, -, _, _, e, -⟩
    · exact keep h.2
    · cases e
  case prove =>
    refine block (fun _ _ _ h => ?_) h
    rcases after_cases h with ⟨_, -, z⟩ | ⟨⟨b, t, q₀⟩, ht, h⟩
    · exact .inl z
    · obtain ⟨-, -, st, -⟩ := take_ok ht
      obtain rfl := keep_error h
      exact .inr ⟨_, st⟩
  case fix =>
    refine block (fun _ _ _ h => ?_) h
    rcases after_cases h with ⟨_, -, z⟩ | ⟨⟨b, t, q₀⟩, ht, h⟩
    · exact .inl z
    · obtain ⟨-, -, st, -⟩ := take_ok ht
      obtain rfl := keep_error h
      exact .inr ⟨_, st⟩
  all_goals
    refine block (fun _ _ _ h => ?_) h
    rcases after_cases h with ⟨_, -, z⟩ | ⟨a, -, h⟩
    · exact .inl z
    · obtain rfl := keep_error h
      exact .inr ⟨a.1, rfl⟩
theorem forward : Forward := by
  intro _ H S C O Γ κ s l c r s' l' h start p' hp'
  obtain ⟨p, hp, a1, a2, a3⟩ := ahead h start p' hp'
  obtain ⟨p₀, hp₀, a0⟩ := framed h start p' hp'
  obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp) hp₀)
  refine ⟨p, hp, fun b => ?_, a1, a2, fun i m x n e => ?_⟩
  · rcases a0 b with z | z | ⟨i, m, n, hb⟩
    · exact .inl z
    · exact .inr (.inl z)
    rcases r with e | x
    · obtain ⟨p₀, hp₀, z⟩ := refusal_frames n h p' hp'
      obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp) hp₀)
      exact (z b).imp id .inl
    · exact .inr (.inr ⟨i, m, n, hb, x, rfl⟩)
  obtain ⟨b, hb, a4⟩ := a3 i m x n e
  refine ⟨b, hb, ?_, a4⟩
  subst e
  cases c <;> simp only [Call.needs, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at n <;> obtain ⟨rfl, rfl⟩ := n <;> simp only [Signer.step] at h
  case answer =>
    obtain ⟨p₁, hp₁, d, w, k, hd, e, _, -, _, _, _, -, -, q, hq, -, sp⟩ := answered h
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp) hp₁)
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp') hq)
    obtain rfl := Except.ok.inj (hb.symm.trans hd)
    rw [e, sp]; trivial
  all_goals obtain ⟨_, e⟩ := passed h hp hp'
  exacts [commit_moves e hb, reveal_moves e hb, score_moves e hb, prove_moves e hb, weigh_moves e hb, fix_moves e hb, (call_moves e hb).1, open_moves e hb]

theorem stored_store {e f} (h : s.stored l e f = some (r, s', l')) : l' = l ∨ ∃ p, f p = some (r, s', l') := by
  unfold Signer.stored at h
  split at h
  · cases h; exact .inl rfl
  · split at h
    · exact .inr ⟨_, h⟩
    all_goals cases h; exact .inl rfl
theorem admitted_store {f} (h : s.admitted l f = some (r, s', l')) : l' = l ∨ ∃ p, f p = some (r, s', l') := by
  rcases stored_store h with h | ⟨p, h⟩
  · exact .inl h
  · split at h
    · cases h; exact .inl rfl
    · exact .inr ⟨p, h⟩
/-- The store changes only at a round or an Answer that passes. -/
theorem store_stays [glaze_lasting.Ext] {c} (h : s.step H S C Γ κ l c = some (r, s', l')) :
    l' = l ∨ (∃ m x, c = .answer m ∧ r = .ok x) ∨ ∃ y x, c = .round y ∧ r = .ok x := by
  have block {x f} (h : s.onBlock l x f = some (r, s', l')) : l' = l := by
    rcases admitted_store h with h | ⟨p, h⟩
    · exact h
    · split at h
      · cases h; rfl
      · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; rfl
  cases c <;> simp only [Signer.step] at h
  case start => split at h <;> cases h <;> exact .inl rfl
  case round =>
    rcases admitted_store h with h | ⟨p, h⟩
    · exact .inl h
    split at h
    · cases h; exact .inl rfl
    obtain ⟨x, -, h⟩ := Option.map_eq_some_iff.1 h
    rcases x with _ | ⟨next, _, _⟩
    · cases h; exact .inl rfl
    · cases next <;> cases h <;> exact .inr (.inr ⟨_, _, rfl, rfl⟩)
  case resume =>
    rcases stored_store h with h | ⟨p, h⟩
    · exact .inl h
    dsimp only at h
    split at h
    · cases h; exact .inl rfl
    · obtain ⟨x, -, h⟩ := Option.map_eq_some_iff.1 h
      rcases x with _ | ⟨_, _⟩ <;> cases h <;> exact .inl rfl
    · split at h
      · obtain ⟨x, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact .inl rfl
      · cases h; exact .inl rfl
  case «end» => cases h; exact .inl rfl
  case retire =>
    split at h
    · split at h <;> cases h <;> exact .inl rfl
    · cases h; exact .inl rfl
  case answer =>
    rcases admitted_store h with h | ⟨p, h⟩
    · exact .inl h
    split at h
    · cases h; exact .inl rfl
    obtain ⟨⟨y, q, l₁⟩, e, h⟩ := Option.map_eq_some_iff.1 h
    rcases y with y | y <;> cases h
    · obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 e
      rcases x with _ | ⟨_, _, _⟩ <;> cases e; exact .inl rfl
    · exact .inr (.inl ⟨_, _, rfl, rfl⟩)
  all_goals exact .inl (block h)

theorem block_guard {x f v} (h : s.onBlock l x f = some (.ok v, s', l')) :
    (∃ p ∈ s.pool, l.admits p.run.load p.run.ask.set = .ok () ∧ p.waiting = none) ∧ x = .ok () ∧ ∀ w, v ≠ .write w := by
  rcases onBlock_cases h with ⟨⟨_, h⟩, -⟩ | ⟨p, hp, a, w, e, y, q, -, r, -⟩
  · cases h
  · exact ⟨⟨p, hp, a, w⟩, e, fun _ z => by cases y <;> cases r; cases z⟩
theorem guarded : Guarded := by
  intro _ H S C O Γ κ s l c r s' l' h
  refine ⟨fun a b => (store_stays h).elim id fun z => z.elim (fun ⟨m, _, e, _⟩ => absurd e (a m)) fun ⟨y, _, e, _⟩ => absurd e (b y), fun x hx => ?_⟩
  subst hx
  refine ⟨fun st => ?_, fun n => ?_, fun _ _ _ _ e => ?_, fun _ _ _ _ e => ?_, fun _ _ => ⟨fun e => ?_, fun e => ?_⟩, fun w e => ?_, fun y e => ?_⟩
  · cases c <;> simp only [Call.Stored, Call.needs, Option.isSome_none, Bool.false_eq_true, reduceCtorEq, exists_false, or_self] at st <;>
      simp only [Signer.step] at h
    case round =>
      rcases round_cases h with ⟨⟨_, h⟩, -⟩ | ⟨p, hp, a, w, -⟩
      · cases h
      · exact ⟨p, hp, a, fun _ => w⟩
    case resume =>
      rcases resume_cases h with ⟨⟨_, h⟩, -⟩ | ⟨p, hp, a, -⟩
      · cases h
      · exact ⟨p, hp, a, fun n => (n rfl).elim⟩
    case answer =>
      rcases answer_cases h with ⟨⟨_, h⟩, -⟩ | ⟨p, hp, a, w, -⟩
      · cases h
      · exact ⟨p, hp, a, fun _ => w⟩
    all_goals exact let ⟨⟨p, hp, a, w⟩, _⟩ := block_guard h; ⟨p, hp, a, fun _ => w⟩
  · cases c <;> simp only [Call.needs, Option.isSome_none, Bool.false_eq_true] at n <;> simp only [Signer.step] at h
    case answer =>
      rcases answer_cases h with ⟨⟨_, h⟩, -⟩ | ⟨_, -, -, -, _, -, -, _, q, -, e, -⟩
      · cases h
      · rw [e]; rfl
    all_goals
      rcases onBlock_cases h with ⟨⟨_, h⟩, -⟩ | ⟨_, -, -, -, -, _, q, -, -, e⟩
      · cases h
      · rw [e]; rfl
  · subst e
    simp only [Signer.step] at h
    split at h <;> cases h
    rename_i e
    simp only [Pool.start, test_ok] at e
    obtain ⟨_, -, _, -, _, -, _, -, _, a, -⟩ := e
    exact a
  iterate 3
    subst e; simp only [Signer.step] at h; exact need_ok.1 (block_guard h).2.1
  · subst e
    cases c <;> simp only [Signer.step] at h
    case start => split at h <;> cases h
    case round =>
      rcases round_cases h with ⟨⟨_, h⟩, -⟩ | ⟨p, hp, a, w, q, hq, -, -, z⟩
      · cases h
      · exact ⟨q, hq, z _ rfl⟩
    case resume =>
      rcases resume_cases h with ⟨⟨_, h⟩, -⟩ | ⟨p, hp, a, q, hq, -, -, -, z, -⟩
      · cases h
      · exact (z _ rfl).elim
    case «end» => cases h
    case retire =>
      split at h
      · split at h <;> cases h
      · cases h
    case answer =>
      rcases answer_cases h with ⟨⟨_, h⟩, -⟩ | ⟨p, hp, a, w, b, -, -, -, q, -, hq, -, -, _, _, _, z⟩
      · cases h
      · exact ⟨q, hq, by rw [z]; rfl⟩
    all_goals exact ((block_guard h).2.2 _ rfl).elim
  · subst e
    simp only [Signer.step] at h
    rcases admitted_cases h with ⟨⟨_, h⟩, -⟩ | ⟨p, hp, -, -, h⟩
    · cases h
    split at h
    · cases h
    obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.1 h
    rcases x with _ | ⟨next, ρ, l₁⟩
    · cases h
    cases next <;> cases h <;> exact ⟨p, hp, _, _, hx, by simp⟩

theorem spent : Spent := by
  intro _ H S C O Γ κ s l c r s' l' h e he
  subst he
  refine ⟨(store_stays h).elim id fun z => z.elim (fun ⟨_, _, _, x⟩ => by cases x) (fun ⟨_, _, _, x⟩ => by cases x), fun p hp => ⟨fun st mk => ?_, fun ad => ⟨?_, fun w => ⟨?_, ?_⟩⟩⟩⟩
  all_goals have hp : s.pool = some p := hp
  · cases c <;> simp only [Call.Stored, Call.needs, Option.isSome_none, Bool.false_eq_true, reduceCtorEq, exists_false, or_self] at st <;>
      simp only [Signer.step, Signer.round, Signer.resume, Signer.answer, Signer.onBlock, Signer.admitted, Signer.stored, hp, mk] at h <;> cases h <;> rfl
  · rintro rfl x
    simp only [Signer.step, Signer.resume, Signer.stored, hp, ad] at h
    rcases x with x | ⟨b, w, t, y, x, n⟩ <;> simp only [x] at h
    · obtain ⟨z, -, h⟩ := Option.map_eq_some_iff.1 h
      rcases z with _ | ⟨_, _⟩ <;> cases h; rfl
    · split at h
      · rename_i a
        obtain ⟨σ, h1, h2⟩ := test_ok.1 a
        exact absurd h2 (n σ (orElse_ok.1 h1))
      · cases h; rfl
  · rintro ⟨y, rfl⟩ n
    simp only [Signer.step, Signer.round, Signer.admitted, Signer.stored, hp, ad, w, n, Option.isSome_none, Bool.false_eq_true, if_false] at h
    obtain ⟨z, -, h⟩ := Option.map_eq_some_iff.1 h
    rcases z with _ | ⟨next, _, _⟩
    · cases h; rfl
    · cases next <;> cases h
  intro i m b n hb t
  have block {f} (h : s.onBlock l (.ok ()) f = some (.error e, s', l')) : ∃ q ∈ s'.pool, f p = some (.error e, q) := by
    simp only [Signer.onBlock, Signer.admitted, Signer.stored, hp, ad, w, Option.isSome_none, Bool.false_eq_true, if_false] at h
    obtain ⟨⟨y, q⟩, a, h⟩ := Option.map_eq_some_iff.1 h
    cases y <;> cases h
    exact ⟨q, rfl, a⟩
  cases c <;> simp only [Call.needs, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at n <;> obtain ⟨rfl, rfl⟩ := n <;> simp only [Signer.step] at h
  case commit | reveal => exact t.elim
  case score => exact let ⟨q, hq, a⟩ := block h; ⟨q, hq, score_spends hb a t, nofun⟩
  case prove =>
    rw [show need _ _ = .ok () from need_ok.2 t.1] at h
    exact let ⟨q, hq, a⟩ := block h; let ⟨_, y⟩ := t.2; ⟨q, hq, (taken_spends hb y a).1, fun _ => (taken_spends hb y a).2⟩
  case fix =>
    rw [show need _ _ = .ok () from need_ok.2 t.1] at h
    exact let ⟨q, hq, a⟩ := block h; let ⟨_, y⟩ := t.2; ⟨q, hq, (taken_spends hb y a).1, fun _ => (taken_spends hb y a).2⟩
  case weigh => exact let ⟨q, hq, a⟩ := block h; ⟨q, hq, weigh_spends hb a t, nofun⟩
  case call => exact let ⟨q, hq, a⟩ := block h; ⟨q, hq, call_spends hb a t, nofun⟩
  case «open» => exact let ⟨q, hq, a⟩ := block h; ⟨q, hq, open_spends hb a t, nofun⟩
  case answer =>
    obtain ⟨_, _, t⟩ := t
    simp only [Signer.answer, Signer.admitted, Signer.stored, hp, ad, w, Option.isSome_none, Bool.false_eq_true, if_false, hb, t, bind, Except.bind] at h
    obtain ⟨⟨y, q, l₁⟩, -, h⟩ := Option.map_eq_some_iff.1 h
    cases y <;> cases h; rfl

theorem gated : Gated := by
  intro _ H S C O Γ κ s l c r s' l' h
  refine ⟨fun m x e hx => ?_, fun m x e hx => ?_, fun p' hp' b w t y wait => ?_, fun p hp b w t y z e wait hz => ?_⟩
  · subst e hx
    simp only [Signer.step] at h
    rcases onBlock_cases h with ⟨⟨_, z⟩, -⟩ | ⟨p, hp, -, -, -, y, q, e, z, -⟩
    · cases z
    cases y <;> cases z
    rcases call_did (Γ := Γ) e with ⟨⟨_, z⟩, -⟩ | ⟨b, _, hb, -⟩
    · cases z
    exact let ⟨x, a⟩ := (call_moves e hb).2; ⟨p, hp, b, x, hb, a⟩
  · subst e hx
    obtain ⟨p, hp, b, w, k, a1, a2, σ, a3, t, write, σ', a4, a5, q, hq, a6, -⟩ := answered (show s.answer C l m = _ from h)
    exact ⟨p, hp, b, w, k, a1, a2, σ, a3, t, write, σ', a4, a5, q, hq, a6⟩
  · have refused (x : (∃ x, r = .error x) ∧ (s' = s ∨ s'.pool = none)) : (∃ m x, c = .answer m ∧ r = .ok x) ∨ (s' = s ∧ ∃ e, r = .error e) :=
      x.2.elim (fun e => .inr ⟨e, x.1⟩) fun e => by rw [e] at hp'; cases hp'
    have block {x f} (h : s.onBlock l x f = some (r, s', l')) (calm : ∀ p y q, f p = some (y, q) → Calm p q) :
        (∃ m x, c = .answer m ∧ r = .ok x) ∨ (s' = s ∧ ∃ e, r = .error e) := by
      rcases onBlock_cases h with x | ⟨p, -, -, n, -, y, q, e, -, hq⟩
      · exact refused x
      · rw [hq] at hp'; cases hp'
        rw [(calm p y _ e).1, n] at wait; cases wait
    cases c <;> simp only [Signer.step] at h
    case start => split at h <;> cases h <;> first | exact .inr ⟨rfl, _, rfl⟩ | (cases hp'; cases wait)
    case round =>
      rcases admitted_cases h with x | ⟨p, -, -, -, h⟩
      · exact refused x
      split at h
      · cases h; exact .inr ⟨rfl, _, rfl⟩
      obtain ⟨x, -, h⟩ := Option.map_eq_some_iff.1 h
      rcases x with e | ⟨next, ρ, l₁⟩
      · cases h; cases hp'
      · cases next <;> cases h <;> cases hp' <;> cases wait
    case resume =>
      rcases resume_cases h with x | ⟨p, -, -, q, hq, -, -, n, -⟩
      · exact refused x
      · obtain rfl := Option.some.inj (Eq.trans (Eq.symm hq) hp'); rw [n] at wait; cases wait
    case «end» => cases h; cases hp'
    case retire =>
      split at h
      · split at h <;> cases h
        · rename_i a; cases hp'
          exact absurd (Option.isNone_iff_eq_none.1 a.2.2 ▸ wait :) nofun
        · exact .inr ⟨rfl, _, rfl⟩
      · cases h; exact .inr ⟨rfl, _, rfl⟩
    case commit => exact block h fun _ _ _ => commit_calm
    case reveal => exact block h fun _ _ _ => reveal_calm
    case score => exact block h fun _ _ _ => score_calm
    case prove => exact block h fun _ _ _ => prove_calm
    case weigh => exact block h fun _ _ _ => weigh_calm
    case fix => exact block h fun _ _ _ => fix_calm
    case call => exact block h fun _ _ _ => call_calm
    case «open» => exact block h fun _ _ _ => open_calm
    case answer =>
      rcases answer_cases h with x | ⟨_, -, -, -, _, -, -, _, _, e, -⟩
      · exact refused x
      · exact .inl ⟨_, _, rfl, e⟩
  · subst e hz
    rcases resume_cases h with ⟨⟨_, h⟩, -⟩ | ⟨p₁, hp₁, -, q, hq, -, -, n, -, g⟩
    · cases h
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp) hp₁)
    obtain ⟨acc, v, hv, e⟩ := g b w t y wait
    cases v <;> cases e
    simp only [Pool.respond, bind_ok, sure_ok, orElse_ok, pure_ok] at hv
    obtain ⟨replies, hr, _, each, rfl⟩ := hv
    refine ⟨acc, ⟨q, hq, n⟩, ⟨replies, hr, fun x hx => ?_⟩, rfl⟩
    have := each_ok each x hx
    simp only [bind_ok, draw_ok, sure_ok, need_ok] at this
    obtain ⟨v, h1, rfl⟩ := this
    exact h1

theorem rules : Rules := ⟨forward, guarded, spent, gated, GlazeJoined.Masks.adds⟩

end Refine.GlazeLasting.Sign.Rules
