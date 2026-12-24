import ExactSeeds.SlotBatch.Proof.Joined.RelabelTools
import ExactSeeds.Robust.Proof.SumsReads
import ExactSeeds.Robust.Proof.RulesStep
/-! # A run or an audit reads masks and blinds under the labels of its attempts only -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Label
open Classical Finset Function Common Engine
open Shares (Rg)
open SlotBatch.Joined.Proof.Label
open Robust.Proof (step_tail step_tail_release spot)
open Robust.Proof.Setup.Congr (Near Sees)

variable {Γ : Profile} {G : Engine Γ} {t₀ : Vec 6 Fq} {u : G.Sight} {a g n : ℕ} {c : Rg} {k : Check} {x : G.Test}

/-- The position is that of an attempt of the run, or the view is one of an audit. -/
def Inside (u : G.Sight) (a : ℕ) : Prop := ∀ r l, u.task = .run r l → a < r.attempts.length

theorem step_run {r l} (q : u.task = .run r l) : u.step t₀ = r.step (u.hints t₀) u.view := by
  unfold Sight.step; rw [q]
theorem spot_in (h : spot (u.step t₀) = some (a, g)) : Inside u a := fun r l q => by
  rw [step_run q] at h
  obtain ⟨_, _, _, _, _, _, -, -, b, -⟩ := step_tail h
  exact b
theorem one_in (h : u.mode = .one) : Inside u 0 := fun r l q => by
  simp only [Sight.mode, q] at h
  split_ifs at h with i
  omega
theorem clock_in (h : u.clock t₀ = some (a, n)) : Inside u a := by
  unfold Sight.clock at h
  split at h
  · split_ifs at h with o
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact one_in o
  · rename_i b g s
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact spot_in (g := g) (by rw [s]; rfl)
  · cases h
theorem active_in (h : u.Active a) : Inside u a := fun r l q => by
  obtain ⟨r', l', q', b, -⟩ := h
  obtain ⟨rfl, -⟩ := Task.run.inj (q.symm.trans q')
  exact b
theorem holds_in : ∀ {c : Rg} {y}, u.Holds t₀ a (.plain c y) → Inside u a
  | .two, .top .., p => active_in p.2
  | .two, .mark _, p | .short, .fetch .., p | .short, .shift _, p => active_in p.1
  | .long, .low _, ⟨g, s⟩ => spot_in (g := g) (by rw [s]; rfl)
  | .long, .band _, ⟨g, _, s, _⟩ => spot_in (g := g) (by rw [s]; rfl)
  | .long, .release _, p => fun r l q => by
    obtain ⟨g, _, _, _, _, _, _, -, -, b, -⟩ := step_tail_release ((step_run q).symm.trans p)
    exact b
theorem level_clock (q : u.level t₀ c = some (a, n)) : ∃ i, u.clock t₀ = some (a, i) := by
  unfold Sight.level at q
  rcases k : u.clock t₀ with _ | ⟨b, i⟩
  · simp [k] at q
  · simp only [k, Option.bind_some] at q
    split_ifs at q with f
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj q)
    exact ⟨i, rfl⟩
theorem clock_folding (q : u.clock t₀ = some (a, n)) : u.folding t₀ = u.test .first a := by simp [Sight.folding, q]
theorem check_in (q : u.check t₀ = some x) : ∃ k a, x = u.test k a ∧ Inside u a := by
  unfold Sight.check at q
  split at q
  · rename_i k a g i
    exact ⟨k, a, (Option.some.inj q).symm, spot_in (g := g) (by rw [i]; rfl)⟩
  · split_ifs at q with i
    exact ⟨.early, 0, (Option.some.inj q).symm, one_in i.2⟩
  · cases q
theorem test_seen (l : Inside u a) (i : Fin 5) : ∃ b, Inside u b ∧ (u.test k a).seen i = u.seen b := by
  unfold Sight.test
  split
  · exact ⟨a, l, rfl⟩
  · rename_i q
    exact ⟨i, fun _ _ e => (by rw [q] at e; cases e), rfl⟩
theorem places_holds : ∀ {e : G.Elem c} {w}, w ∈ u.places t₀ e → u.Holds t₀ w.1 (.plain c w.2)
  | .packed _, _, q | .summed _, _, q => (mem_filter.1 (mem_filter.1 q).1).2.1
  | .bare _, _, q => by
    simp only [Sight.places] at q
    split_ifs at q
    exacts [(mem_filter.1 q).2.1, absurd q (notMem_empty _)]
  | .level .., _, q | .opened _, _, q => absurd q (notMem_empty _)

/-- Two stores agree on wires and words, and on masks and blinds under the labels of the attempts of the view. -/
structure Same (u : G.Sight) (h h' : G.Store) : Prop where
  wire : h.wire = h'.wire
  word : h.word = h'.word
  tally : h.tally = h'.tally
  mask : ∀ a, Inside u a → h.mask (u.seen a).tag = h'.mask (u.seen a).tag
  blind : ∀ a, Inside u a → ∀ i, h.blind ((u.seen a).tag, i) = h'.blind ((u.seen a).tag, i)

namespace Same
variable {A : Mat} {h h' : G.Store} (s : Same u h h') {j : G.H}
include s
theorem near (l : Inside u a) : Near (u.seen a) True h h' := ⟨s.mask a l, fun _ _ _ => by rw [s.wire]⟩
theorem test (l : Inside u a) : Sees (u.test k a) c h h' :=
  ⟨let ⟨b, i, e⟩ := test_seen (k := k) l 0; e ▸ s.mask b i, fun n _ _ =>
    let ⟨b, i, e⟩ := test_seen (k := k) l n; e ▸ ⟨s.mask b i, fun _ _ _ => by rw [s.wire]⟩⟩
theorem term : ∀ e : G.Elem c, u.Sends t₀ e → u.term A t₀ j h e = u.term A t₀ j h' e
  | .packed _, _ | .summed _, _ | .bare _, _ => sum_congr rfl fun w o => by
    simp only [(s.near (holds_in (places_holds o))).part fun _ => trivial]
  | .level .., ⟨a, q⟩ => by
    obtain ⟨_, i⟩ := level_clock q.2.1
    have o : Sees (u.test .first a) c h h' := s.test (clock_in i)
    rw [← clock_folding i] at o
    simp only [Sight.term, o.atNode, o.mask]
  | .opened _, ⟨a, q⟩ => by
    have o : Sees (u.test .first a) c h h' := s.test (clock_in q.2.1)
    rw [← clock_folding q.2.1] at o
    simp only [Sight.term, o.folded]
theorem message : u.message A t₀ j h = u.message A t₀ j h' := by
  funext c e
  simp only [Sight.message]
  split_ifs with o
  · unfold Sight.cover
    rw [s.term e o, s.word]
  · rfl
theorem entry (o : u.check t₀ = some x) : u.entry A x j h = u.entry A x j h' := by
  obtain ⟨k, a, rfl, l⟩ := check_in o
  have t (c) : (u.test k a).tested A h u.last c = (u.test k a).tested A h' u.last c := (s.test l).tested _
  obtain ⟨b, l', e⟩ := test_seen (k := k) l 0
  funext c
  simp only [Sight.entry, t, e, s.blind b l', s.tally]
end Same

/-! ## The order of acts -/

section Front
variable {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out) (pk : Online.Key) {S S' : G.Side ρ Q R τ}
  {T : G.Tag → Prop} {m : G.Mem ρ} {i : G.H}
/-- The labels of the attempts of the view have the property. -/
def Tagged (T : G.Tag → Prop) (u : G.Sight) : Prop := ∀ a, Inside u a → T (u.seen a).tag
/-- So do those of all open tasks and refused attempts. -/
structure Open (T : G.Tag → Prop) (tasks : Bool → List (Option G.Sight)) (ended : List (Refusal Γ × G.Dg × G.Seen)) : Prop where
  tasks : ∀ au u, some u ∈ tasks au → Tagged T u
  ended : ∀ z ∈ ended, T z.2.2.tag
/-- Two sides have the same rules and steps of tallies, and compute the same on views with the property. -/
structure Alike (T : G.Tag → Prop) (t₀ : Vec 6 Fq) (S S' : G.Side ρ Q R τ) : Prop where
  rules : S.rules = S'.rules
  reveals : S.reveals = S'.reveals
  passes : S.passes = S'.passes
  sends : ∀ m i u y x, Tagged T u → S.sends m i u y x = S'.sends m i u y x
  commits : ∀ m i u y x, Tagged T u → u.check t₀ = some y → S.commits m i u y x = S'.commits m i u y x
/-- The ask is one of party `i` on runs, audits or items, and a new run starts on a view with the property. -/
def Plain (T : G.Tag → Prop) (m : G.Mem ρ) (i : G.H) : G.Ask ρ → Prop
  | .start j r l => j = i ∧ ∀ g, Tagged T (m.first r l g)
  | .audit j _ | .reply j .. | .plain (.closeRun j _) | .plain (.restart j) => j = i
  | .plain (.approve ..) | .plain (.closeAttempt ..) | .plain (.drop ..) => True
  | _ => False

theorem Tagged.next (o : Tagged T u) (e ch y) : Tagged T (u.next t₀ e ch y) := o
theorem tagged_audit {y ys} (o : ∀ z ∈ y :: ys, T z.2.2.tag) (g : G.Dg × G.Coins) : Tagged T (auditing t₀ y ys g) := fun a _ => by
  show T ((y :: ys).getD a y).2.2.tag
  rcases q : (y :: ys)[a]? with _ | z <;> rw [List.getD_eq_getElem?_getD, q]
  exacts [o y List.mem_cons_self, o z (List.mem_of_getElem? q)]
theorem mapM_mem {α β : Type} {k : α → Option β} {l : List α} {l' : List β} (e : l.mapM k = some l') :
    ∀ y ∈ l', ∃ x, k x = some y := by
  induction l generalizing l' with
  | nil => obtain rfl : [] = l' := Option.some.inj e; nofun
  | cons x l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, hb, bs, hbs, rfl⟩ := e
    intro y m
    rcases List.mem_cons.1 m with rfl | m
    exacts [⟨x, hb⟩, ih hbs y m]
theorem Open.audit (o : Open T (m.tasks · i) (m.ended i)) {l : List Name} {y ys}
    (q : (l.mapM fun a => (m.ended i).find? (·.1.name = a)) = some (y :: ys)) (g : G.Dg × G.Coins) : Tagged T (auditing t₀ y ys g) :=
  tagged_audit (fun z e => let ⟨_, p⟩ := mapM_mem q z e; o.ended z (List.mem_of_find?_eq_some p)) g

theorem speaks_congr (c : Alike T pk.2 S S') (o : Tagged T u) (m i n last root x) :
    speaks pk S m i n u last root x = speaks pk S' m i n u last root x := by
  have e (x : τ) : (u.check pk.2).elim (pure (none, x)) (S.commits m i u · x) = (u.check pk.2).elim (pure (none, x)) (S'.commits m i u · x) := by
    rcases q : u.check pk.2 with _ | y
    exacts [rfl, c.commits m i u y x o q]
  simp only [speaks, closes, c.rules, c.reveals, c.sends _ _ _ _ _ o, e]
theorem takes_congr (c : Alike T pk.2 S S') (o : Tagged T u) (m i n e root x) :
    takes oracle hash pk S m i n u e root x = takes oracle hash pk S' m i n u e root x := by
  simp only [takes, closes, c.rules, speaks_congr pk c (o.next _ _ _)]
theorem front_congr (c : Alike T pk.2 S S') (o : Open T (m.tasks · i) (m.ended i)) {x : G.Ask ρ}
    (p : Plain T m i x) (y : τ) : front up oracle hash pk S (.inr x) (m, y) = front up oracle hash pk S' (.inr x) (m, y) := by
  cases x with
  | plain x => simp only [front, c.rules]
  | start j r l =>
    obtain ⟨rfl, p⟩ := p
    simp only [front, c.rules, speaks_congr pk c (p _)]
  | audit j l =>
    obtain rfl : j = i := p
    simp only [front]
    split
    · rename_i q
      simp only [c.rules, speaks_congr pk c (o.audit q _)]
    · rfl
  | reply j au n e root list =>
    obtain rfl : j = i := p
    simp only [front]
    split
    · rename_i u q
      simp only [closes, c.rules, c.passes, takes_congr oracle hash pk c (o.tasks au u (List.mem_of_getElem? q))]
    · rfl
  | _ => exact p.elim
end Front
end ExactSeeds.Robust.Join.Proof.Label
