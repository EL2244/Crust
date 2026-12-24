import Refine.MoulinMajority.Proof.Coordinator.Log
import MoulinMajority.Proof.Packed.CallPlan
open Common MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
/-! # The rounds that have passed, one by one -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables) (key : KeyInfo) (z : ℕ → Bytes) (t : MoulinMajority.Task G) (i : Party G) (parts : List Bytes)

abbrev Staged (G : Setup) := Link G × (Party G → ByteBlame.Parts G) × ByteBlame.View G × Broadcast G
/-- The steps of party j after the replies of the rounds h. -/
def stepsAfter (t : MoulinMajority.Task G) (j : Party G) (h : ByteBlame.RoundLog G) : PreCommit G (PrepResult G) := (t.plan.party t j).after (heardOf (h.map (·.2.2.2)))
/-- The link of the coordinator after n replies. -/
structure Linked (l : Link G) (n : ℕ) : Prop where
  (task : l.task = t) (parts : l.parts = parts) (count : l.n = n) (attempts : l.attempts = 0) (last : l.last = {}) (party : l.party = i)
/-- Round n of h, with messages of the due forms and the reply that the coordinator forms from them. -/
structure Flew (h : ByteBlame.RoundLog G) (n : ℕ) (e : Staged G) : Prop extends Linked t i parts e.1 n where
  parted : ∀ j ∈ t.partyList, Parted e.1 j (e.2.1 j)
  view : ∃ r, e.2.2.1 = viewOn e.1 (h.take n) e.2.1 (wordAt X key e.1 (h.take n) r (z n) e.2.1)
  heard : e.2.2.2 = (tookAt X e.1 e.2.2.1).2.1
  flies : ∃ s k, stepsAfter t i (h.take n) = .send s k
/-- The reply of round n has left, and l is the link after it. -/
structure Passed (h : ByteBlame.RoundLog G) (n : ℕ) (e : Staged G) (l : Link G) : Prop where
  link : l = (tookAt X e.1 e.2.2.1).1
  served : n = 2 → Served (X.gOf "audit" [l.sid, (tookAt X e.1 e.2.2.1).2.2.word]) t.audits t.candidates 0
  seeds : n = 3 → falseSeeds X e.1 (h.take 3) e.2.1 = []
structure Chron (h : ByteBlame.RoundLog G) : Prop where
  each : ∀ n e, h[n]? = some e → Flew X key z t i parts h n e
  next : ∀ n e e', h[n]? = some e → h[n + 1]? = some e' → Passed X t h n e e'.1
  first : ∀ e, h[0]? = some e → e.1 = (Here.begin i t parts).l
variable {X key z t i parts}

theorem after_nil {β : Type} (p : PreCommit G β) : p.after [] = p := by cases p <;> rfl
theorem after_snoc {β : Type} {s k} (g : MoulinMajority.Got G) : ∀ {γ : List (MoulinMajority.Got G)} {p : PreCommit G β}, p.after γ = .send s k →
    p.after (γ ++ [g]) = k g.1 g.2
  | [], p, e => by rw [after_nil] at e; subst e; exact after_nil _
  | a :: γ, p, e => by cases p <;> first | exact after_snoc g (γ := γ) e | cases e
theorem stepsAfter_snoc {j : Party G} {h : ByteBlame.RoundLog G} {s k} (e : stepsAfter t j h = .send s k) (y : Staged G) :
    stepsAfter t j (h ++ [y]) = k y.2.2.2 y.2.2.2.list := by
  rw [stepsAfter, List.map_append, heardOf, List.map_append]; exact after_snoc _ e
theorem Linked.took {l : Link G} {n : ℕ} (h : Linked t i parts l n) (v : ByteBlame.View G) : Linked t i parts (tookAt X l v).1 (n + 1) :=
  ⟨h.task, h.parts, congrArg (· + 1) h.count, h.attempts, h.last, h.party⟩
/-- What a chain of rounds holds at its end. -/
structure Ends (X : Tables) (key : KeyInfo) (z : ℕ → Bytes) (t : MoulinMajority.Task G) (i : Party G) (parts : List Bytes) (h : ByteBlame.RoundLog G) (k : EarlyRest G)
    (l : Link G) : Prop where
  chron : Chron X key z t i parts h
  link : Linked t i parts l h.length
  flies : ∃ s, stepsAfter t i h = .send s k
  start : h = [] → l = (Here.begin i t parts).l
  last : ∀ e, h[h.length - 1]? = some e → Passed X t h (h.length - 1) e l
theorem Ends.snoc {h k l} (c : Ends X key z t i parts h k l) {m : Party G → ByteBlame.Parts G} (hm : ∀ j ∈ t.partyList, Parted l j (m j)) (r : Broadcast G) :
    let v := viewOn l h m (wordAt X key l h r (z l.n) m); Chron X key z t i parts (h ++ [(l, m, v, (tookAt X l v).2.1)]) := by
  intro v
  have old {n e} (u : (h ++ [(l, m, v, (tookAt X l v).2.1)])[n]? = some e) (lt : n < h.length) : h[n]? = some e := by
    rwa [List.getElem?_append_left lt] at u
  have new {n e} (u : (h ++ [(l, m, v, (tookAt X l v).2.1)])[n]? = some e) (ge : ¬ n < h.length) :
      n = h.length ∧ e = (l, m, v, (tookAt X l v).2.1) := by
    have := (List.getElem?_eq_some_iff.1 u).1
    obtain rfl : n = h.length := by simp at this; omega
    exact ⟨rfl, by simpa using u.symm⟩
  have tk {n} (le : n ≤ h.length) : (h ++ [(l, m, v, (tookAt X l v).2.1)]).take n = h.take n := List.take_append_of_le_length le
  refine ⟨fun n e u => ?_, fun n e e' u u' => ?_, fun e u => ?_⟩
  · by_cases lt : n < h.length
    · have a := c.chron.each n e (old u lt)
      exact ⟨a.toLinked, a.parted, tk lt.le ▸ a.view, a.heard, tk lt.le ▸ a.flies⟩
    · obtain ⟨rfl, rfl⟩ := new u lt
      exact ⟨c.link, hm, ⟨r, by rw [tk le_rfl, List.take_length, ← c.link.count]⟩, rfl, by rw [tk le_rfl, List.take_length]; exact c.flies.imp fun _ a => ⟨_, a⟩⟩
  · have lt : n < h.length := by have := (List.getElem?_eq_some_iff.1 u').1; simp at this; omega
    have p : Passed X t h n e e'.1 := by
      by_cases lt' : n + 1 < h.length
      · exact c.chron.next n e e' (old u lt) (old u' lt')
      · obtain ⟨a, rfl⟩ := new u' lt'
        obtain rfl : n = h.length - 1 := by omega
        exact c.last e (old u lt)
    exact ⟨p.link, p.served, fun a => tk (show 3 ≤ h.length by omega) ▸ p.seeds a⟩
  · by_cases lt : 0 < h.length
    · exact c.chron.first e (old u lt)
    · obtain ⟨a, rfl⟩ := new u lt
      exact c.start (List.length_eq_zero_iff.1 a.symm)
theorem Chain.ends {h k l r} (c : Chain X key z t i parts h k l r) : Ends X key z t i parts h k l := by
  induction c with
  | start => exact ⟨⟨fun _ _ u => by simp at u, fun _ _ _ u => by simp at u, fun _ u => by simp at u⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, (after_nil _).trans (member_eq ..)⟩, fun _ => rfl, fun _ u => by simp at u⟩
  | @next h k l r m v l' h' r' a s k' _ hm e sv fl ih =>
    rw [earlyRound_eq, roundOn] at e
    split_ifs at e with c1 c2 c3
    cases e
    obtain ⟨s₀, f₀⟩ := ih.flies
    refine ⟨ih.snoc hm r, by simpa using ih.link.took _, ⟨s, (stepsAfter_snoc f₀ _).trans fl⟩, by simp, fun e u => ?_⟩
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.getElem?_concat_length, Option.some.injEq] at u ⊢
    subst u
    refine ⟨rfl, fun a => sv (ih.link.count.trans a), fun a => ?_⟩
    rw [List.take_append_of_le_length a.ge, ← a, List.take_length]
    exact not_not.1 fun b => c2 ⟨ih.link.count.trans a, b⟩
/-- After a failure the rounds stand one by one, and the link names the session and the string of the dithers. -/
theorem Failed.chron {l h} (f : Failed X key z t i parts l h) : Chron X key z t i parts h ∧ 3 ≤ h.length ∧ h.length ≤ Road.lockAt t ∧ l.task = t ∧
    ∀ e, h[h.length - 1]? = some e → l.sid = e.1.sid ∧ l.ditherSalt = e.1.ditherSalt := by
  obtain ⟨h₀, k, l₀, r, m, c, hm, two, lt, rfl, hl⟩ := f
  have E := c.ends; have n := E.link.count
  refine ⟨E.snoc hm r, by simp; omega, by simp [Road.lockAt]; split_ifs at lt ⊢ <;> omega, ?_, fun e u => ?_⟩
  · rcases hl with rfl | rfl <;> exact E.link.task
  · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.getElem?_concat_length, Option.some.injEq] at u
    subst u
    rcases hl with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp [tookAt, show l₀.n ≠ 0 by omega, show l₀.n + 1 ≠ 2 by omega]
end Refine.Moulin.Coordinator
