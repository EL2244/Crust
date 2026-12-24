import Block.Requests.Joined.Proof.Plan
/-! # Each step of an honest party runs in lockstep, under two hosts -/
noncomputable section
namespace Block.Listed
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open Block.Joined
open IdealSigner (Oracle)
set_option linter.unusedSectionVars false
variable [p : Params] {α β α' β' : Type}

abbrev Link (σ : Type) := (ℕ → Prop) → ℕ → (y : (Oracle ⊕ Ask) ⊕ Act rounds Val F) → σ →
  Prog Oracle Oracle.Answer (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds) y × σ)
/-- Two hosts of a party's calls, and the relation between their states. -/
structure Left where (σ : Type) (link link' : Link σ) (S : Frame → σ → σ → Prop)
def Both (Y : Left) (X : Frame) (i : ℕ) (P : α → β → Prop) (p : Party α) (p' : Party β) : Prop := ∀ z z', Y.S X z z' →
  Lock (fun r r' => P r.1 r'.1 ∧ Y.S X r.2 r'.2) (p.serve (Y.link (· ∈ X.C) i) z) (p'.serve (Y.link' (· ∈ X.C) i) z')
class Laws (Y : Left) : Prop where
  oracle : ∀ bad i x z, Y.link bad i (.inl (.inl x)) z = .ask x fun r => .ret (r, z)
  oracle' : ∀ bad i x z, Y.link' bad i (.inl (.inl x)) z = .ask x fun r => .ret (r, z)
  send : ∀ {X i}, i ∉ X.C → ∀ {a : rounds.At} {x : Val}, x .dw = 0 → Both Y X i (fun _ _ => True) (act (.send a x)) (act (.send a x))
  other : ∀ {X i}, i ∉ X.C → ∀ {x : Act rounds Val F}, (∀ a v, x ≠ .send a v) → Both Y X i Eq (act x) (act x)
  fetch : ∀ {X i}, i ∉ X.C → ∀ {m m' : Machine}, MRel X i m m' → ∀ sid t new, Both Y X i
    (fun o o' => o = none ∧ o' = none ∨ ∃ m₁ m₁', o = some m₁ ∧ o' = some m₁' ∧ MRel X i m₁ m₁' ∧ X.task sid = some t ∧
      (if new then Receives t i else i ∈ t.S) ∧ m₁.stored = m.stored) (m.fetch sid t new) (m'.fetch sid t new)
  enter : ∀ {X i}, i ∉ X.C → ∀ sid, Both Y X i Eq (Machine.enter sid) (Machine.enter sid)
/-- The hosts also take the first message of a block, which differs on void attempts. -/
def Full (Y : Left) : Prop := ∀ {X i}, i ∉ X.C → ∀ {a : rounds.At} {x x' : Val}, x' = clear (X.live a.1.sid) x →
  (X.task a.1.sid = none → x .dw = 0) → Both Y X i (fun _ _ => True) (act (.send a x)) (act (.send a x'))

namespace Both
variable {Y : Left} {X : Frame} {i : ℕ} {P : α → β → Prop} {P' : α' → β' → Prop}
theorem pure {a b} (h : P a b) : Both Y X i P (Pure.pure a) (Pure.pure b) := fun _ _ s => .ret ⟨h, s⟩
theorem bind {p p' k k'} (h : Both Y X i P p p') (hk : ∀ a b, P a b → Both Y X i P' (k a) (k' b)) :
    Both Y X i P' (p >>= k) (p' >>= k') := fun z z' s => by
  rw [serve_seq, serve_seq]; exact (h z z' s).bind fun r r' e => hk _ _ e.1 _ _ e.2
theorem same {p : Party α} {k : α → Party α'} {k' : α → Party β'} (h : Both Y X i Eq p p)
    (hk : ∀ a, Both Y X i P' (k a) (k' a)) : Both Y X i P' (p >>= k) (p >>= k') := h.bind fun a _ e => e ▸ hk a
variable [Laws Y]
theorem oracles {p : Party α} (h : p.Calls past 0) : Both Y X i Eq p p := by
  induction p with
  | ret a => exact pure rfl
  | draw d k ih => exact fun z z' s => .draw d fun c => ih c (h c) z z' s
  | ask x k ih =>
    rcases x with (x | x) | x
    · intro z z' s
      show Lock _ (Prog.bind (Y.link _ i (.inl (.inl x)) z) _) (Prog.bind (Y.link' _ i (.inl (.inl x)) z') _)
      rw [Laws.oracle, Laws.oracle']; exact .ask x fun c => ih c (h.2 c) z z' s
    · exact absurd h.1 (by simp [past])
    · exact absurd h.1 (by simp [past])
theorem ora (x : Oracle) : Both Y X i Eq (ora x) (ora x) := oracles ⟨le_rfl, fun _ => trivial⟩
theorem other (hi : i ∉ X.C) {x : Act rounds Val F} (hx : ∀ a v, x ≠ .send a v) : Both Y X i Eq (act x) (act x) := Laws.other hi hx
theorem fetch (hi : i ∉ X.C) {m m' : Machine} (h : MRel X i m m') (sid t new) : Both Y X i
    (fun o o' => o = none ∧ o' = none ∨ ∃ m₁ m₁', o = some m₁ ∧ o' = some m₁' ∧ MRel X i m₁ m₁' ∧ X.task sid = some t ∧
      (if new then Receives t i else i ∈ t.S) ∧ m₁.stored = m.stored) (m.fetch sid t new) (m'.fetch sid t new) := Laws.fetch hi h sid t new
theorem enter (hi : i ∉ X.C) (sid) : Both Y X i Eq (Machine.enter sid) (Machine.enter sid) := Laws.enter hi sid
end Both
section
variable {Q : Left} [Laws Q] {X : Frame} {i n : ℕ} {m m' : Machine}
/-- The same output and notes, and related machines. -/
abbrev Step (Q : Left) (X : Frame) (i : ℕ) (p p' : Machine.Result) : Prop :=
  Both Q X i (fun r r' => r'.1 = r.1 ∧ MRel X i r.2 r'.2) p p'
theorem quiet (h : MRel X i m m') : Step Q X i m.quiet m'.quiet := .pure ⟨rfl, h⟩
theorem step_given (h : MRel X i m m') {x : Party Prop} (hx : Both Q X i Eq x x) {k k'} (hk : Step Q X i k k') :
    Step Q X i (m.given x k) (m'.given x k') := hx.same fun c => by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]; exact hk
  · rw [if_neg hc, if_neg hc]; exact (quiet h)
theorem Step.ite {c : Prop} [Decidable c] {p p' k k'} (hp : Step Q X i p p') (hk : Step Q X i k k') :
    Step Q X i (if c then p else k) (if c then p' else k') := by split_ifs; exacts [hp, hk]
variable (hi : i ∉ X.C) (h : MRel X i m m')
include hi
theorem Step.sent {a x x' k k'} (e : x' = x) (hx : x .dw = 0) (hk : Step Q X i k k') :
    Step Q X i (act (.send a x) >>= fun _ => k) (act (.send a x') >>= fun _ => k') :=
  by subst e; exact (Laws.send hi hx).bind fun _ _ _ => hk
theorem Step.vowed {a δ δ' k k'} (e : δ' = δ) (hk : Step Q X i k k') :
    Step Q X i (act (.commit a δ) >>= fun _ => k) (act (.commit a δ') >>= fun _ => k') :=
  e ▸ (Both.other hi fun _ _ e => by cases e).same fun _ => hk
theorem Both.release (a) : Both Q X i Eq (act (.release a)) (act (.release a)) := .other hi fun _ _ e => by cases e
theorem Both.passes (a) : Both Q X i Eq (act (.passes a)) (act (.passes a)) := .other hi fun _ _ e => by cases e
theorem Both.follow (a) : Both Q X i Eq (act (.follow a)) (act (.follow a)) := .other hi fun _ _ e => by cases e
include h

theorem step_keying {sid t} (e : X.task sid = some t) (hS : i ∈ t.S) (L) : Step Q X i (m.keying i n sid t L) (m'.keying i n sid t L) := by
  have g : m'.got sid false = trim t (X.live sid) (Receives t i) (m.got sid false) := by rw [h.got, Frame.cut, e]; rfl
  have next := h.set n (r := some (.keying sid t L)) fun _ c => Option.some.inj c ▸ ⟨e, hS⟩
  unfold Machine.keying
  dsimp only
  generalize hg : (delta% Task.gen t) = gen
  split <;> subst hg
  · exact Step.sent hi (by rw [g, h.sh]; exact trim_first ..) (first_dw ..) (quiet next)
  · exact Step.sent hi (by rw [g, trim_seed]) (of_dw (by decide) _) (quiet next)
  · exact Step.vowed hi (by rw [g]; exact trim_seedCheck ..) (quiet next)
  · exact step_given h (.release hi _) (quiet next)
  · refine step_given h (.passes hi _) ((Both.ora _).same fun w => (Both.ora _).same fun A =>
      Step.sent hi (congrArg (· + _) (by rw [g]; exact trim_opened ..)) ?_ (.pure ⟨?_, next⟩))
    · rw [Pi.add_apply, KeyingShare.opened, of_dw (by decide), zero_add]
      by_cases f : t.first i = true
      · rw [if_pos f]; exact of_dw (by decide) _
      · rw [if_neg f]; rfl
    · cases t with
      | keygen c => rw [h.dealt e ⟨c, rfl, hS⟩]
      | _ => simp only [Bool.false_eq_true, if_false]
  · exact (Both.ora _).same fun w => (Both.ora _).same fun A => Step.vowed hi (by rw [g]; exact trim_openedCheck ..) (quiet next)
  · split
    · exact step_given h (.passes hi _) ((Both.ora _).same fun w => Step.ite (.pure ⟨rfl, h.store n e ⟨_, rfl, hS⟩ _⟩) (quiet h))
    · exact step_given h (.passes hi _) (quiet (h.set n (r := none) nofun))
  · exact (quiet h)
theorem step_join {sid t hd} {listed : Bool} (e : listed → X.task sid = some t ∧ Receives t i) (L) :
    Step Q X i (m.join n sid t hd listed L) (m'.join n sid t hd listed L) := by
  unfold Machine.join
  split
  · refine step_given h (.passes hi _) ((Both.fetch hi h sid t true).bind ?_)
    rintro _ _ (⟨rfl, rfl⟩ | ⟨m₁, m₁', rfl, rfl, h₁, e₁, r, -⟩)
    · exact (quiet h)
    · refine (Both.ora _).same fun w => .pure ⟨by rw [h₁.dealt e₁ r], h₁.set n fun _ c => Option.some.inj c ▸ fun _ => ⟨e₁, r⟩⟩
  · exact step_given h (.passes hi _) ((Both.ora _).same fun w => Step.ite (.pure ⟨rfl, h.store n (e (by simp_all)).1 (e (by simp_all)).2 _⟩) (quiet h))
  · exact (quiet h)
theorem step_batch {sid t old hd} (e : X.task sid ≠ none) (L) (full : L = [] → Full Q) :
    Step Q X i (m.batch i n sid t old hd L) (m'.batch i n sid t old hd L) := by
  have next := h.set n (r := some (.batch sid t old hd L)) fun _ c => Option.some.inj c ▸ e
  unfold Machine.batch
  split
  · exact (Both.ora _).same fun A => (full rfl hi (by rw [h.got, h.sh]; exact cut_first e ..) fun c => absurd c e).bind
      fun _ _ _ => (quiet next)
  · exact Step.vowed hi (by rw [h.got, cut_check]) (quiet next)
  · exact step_given h (.release hi _) (quiet next)
  · exact step_given h (.passes hi _) (quiet (h.load ..))
  · exact (quiet h)
theorem step_online {sid a} (e : X.live sid a) (msg c L) :
    Step Q X i (m.online i n sid a msg c L) (m'.online i n sid a msg c L) := by
  have next (c) := h.set n (r := some (.online sid a msg c L)) fun _ c => Option.some.inj c ▸ e
  have stop := h.set n (r := none) nofun
  have att (f A) : (m'.got sid false).attempt f A a = (m.got sid false).attempt f A a := by rw [h.got, cut_attempt e]
  unfold Machine.online
  rw [show m'.loaded = m.loaded by rw [h.eq]]
  cases m.loaded sid with
  | none => exact (quiet h)
  | some b =>
    refine (Both.ora _).same fun A => ?_
    dsimp only
    rw [att, h.sq, show (m'.got sid false).pads.2 = (m.got sid false).pads.2 by rw [h.got, cut_pads]]
    split
    · exact (Both.follow hi _).same fun _ => Step.sent hi rfl (of_dw (by decide) _) (.pure ⟨rfl, next none⟩)
    · refine (Both.oracles (calls_digest (fun _ => rfl) ..)).same fun mu =>
        (Both.oracles (calls_openV (fun _ => rfl) ..)).same fun r => ?_
      split
      exacts [Step.sent hi rfl (of_dw (by decide) _) (quiet (next _)), (quiet stop)]
    · exact Step.sent hi rfl (of_dw (by decide) _) (quiet (next _))
    · exact Step.sent hi rfl (of_dw (by decide) _) (quiet stop)
    · exact (quiet h)
omit hi in
theorem step_gather (key msg pub W Z) : Step Q X i (m.gather n key msg pub W Z) (m'.gather n key msg pub W Z) := by
  refine (Both.ora _).same fun A => (Both.oracles (calls_digest (fun _ => rfl) ..)).same fun mu =>
    (Both.oracles (calls_pick (fun _ => rfl) ..)).same fun r => ?_
  split
  · exact (Both.oracles (calls_assemble (fun _ => rfl) ..)).same fun σ => .pure ⟨rfl, h.set n nofun⟩
  · exact (quiet h)
end
variable {X : Frame} {i n : ℕ} {m m' : Machine}
section
variable {Y : Left} [Laws Y] (hi : i ∉ X.C) (h : MRel X i m m')
include hi h
theorem step_start (c : Command τ) (ho : ∀ hd S msg sid a, c = .sign ⟨hd, S, msg, .attempt sid a⟩ → X.live sid a)
    (full : ∀ sid old S k, c = .other (.batch sid old S k) → Full Y) :
    Step Y X i (m.start i n c) (m'.start i n c) := by
  have keyed (sid t) {k k' : Option Machine → Machine.Result} (e : k none = m.quiet ∧ ∀ y, k (some y) = y.keying i n sid t [])
      (e' : k' none = m'.quiet ∧ ∀ y, k' (some y) = y.keying i n sid t []) :
      Step Y X i (m.fetch sid t false >>= k) (m'.fetch sid t false >>= k') := (Both.fetch hi h sid t false).bind (by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨m₁, m₁', rfl, rfl, h₁, e₁, r, -⟩)
    · rw [e.1, e'.1]; exact (quiet h)
    · rw [e.2, e'.2]; exact step_keying hi h₁ e₁ r _)
  unfold Machine.start
  rw [show m'.stored = m.stored by rw [h.eq], show m'.loaded = m.loaded by rw [h.eq], show m'.spent = m.spent by rw [h.eq]]
  split
  · exact keyed _ _ ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩
  · exact quiet (h.set n (by rintro _ ⟨⟩; exact fun c => by cases c))
  · exact Step.ite (keyed _ _ ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩) (quiet h)
  · exact Step.ite ((Both.enter hi _).same fun _ => .pure ⟨rfl, h⟩) (quiet h)
  · cases m.stored _ with
    | none => exact (quiet h)
    | some x =>
      refine (Both.fetch hi h _ _ false).bind ?_
      rintro _ _ (⟨rfl, rfl⟩ | ⟨m₁, m₁', rfl, rfl, h₁, e₁, -⟩)
      exacts [(quiet h), step_batch hi h₁ (by rw [e₁]; nofun) _ fun _ => full _ _ _ _ rfl]
  · refine Step.ite ?_ (quiet h)
    have s (y) := h.spend y
    simp only [show m'.stored = m.stored by rw [h.eq], show m'.loaded = m.loaded by rw [h.eq], show m'.spent = m.spent by rw [h.eq]] at s
    exact step_online hi (s _) (ho _ _ _ _ _ rfl) _ _ _
  · exact quiet (h.set n (by rintro _ ⟨⟩; trivial))
  · exact (quiet h)
theorem step_step (x : Command τ ⊕ In) (ho : ∀ hd S msg sid a, x = .inl (.sign ⟨hd, S, msg, .attempt sid a⟩) → X.live sid a)
    (full : ∀ sid old S k, x = .inl (.other (.batch sid old S k)) → Full Y) :
    Step Y X i (m.step i n x) (m'.step i n x) := by
  cases x with
  | inl c => exact step_start hi h c (fun _ _ _ _ _ e => ho _ _ _ _ _ (congrArg _ e)) fun _ _ _ _ e => full _ _ _ _ (congrArg _ e)
  | inr x =>
    unfold Machine.step
    dsimp only
    rw [show m'.runs = m.runs by rw [h.eq]]
    split <;> rename_i e
    · exact step_keying hi h (h.runs _ _ e).1 (h.runs _ _ e).2 _
    · exact step_join hi h (fun c => h.runs _ _ e c) _
    · exact step_batch hi h (h.runs _ _ e) _ nofun
    · exact step_online hi h (h.runs _ _ e) _ _ _
    · exact step_gather h _ _ _ _ _
    · exact (quiet h)
end

end Block.Listed
