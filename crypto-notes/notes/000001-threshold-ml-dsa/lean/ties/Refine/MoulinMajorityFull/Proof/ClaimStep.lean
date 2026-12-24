import Refine.MoulinMajorityFull.Proof.ClaimFollow
/-! # A program that refines another keeps step with the same game

Refines P Q says that P does what Q does, call by call, wherever Q returns and the call has the sizes that the game on
code gives it. keeps_of_refines carries Keeps from Q to P, for verdicts that do not read the processes. -/
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games
open Aeneas.Std (Result)
variable {G : Setup} {α : Type}

/-- The sizes that the game on code gives a call: files below 2^64 bytes, numbers below 2^64, strings below 2^60 bytes,
and a count of the source below 2^64. -/
def Public.Sized (x : Public) (box : Box) : Prop :=
  Fit box.disk ∧ (∀ n ∈ x.nums, n < 2 ^ 64) ∧ (∀ b ∈ x.strings, b.length < 2 ^ 60) ∧ box.count < 2 ^ 64
def Refines (P Q : Program G) (good : Tables → Prop) : Prop := ∀ g, good g → ∃ R : P.σ g → Q.σ g → Prop,
  (∀ seed hedge roster c box q, Fit box.disk → box.count < 2 ^ 64 → Q.start g seed hedge roster c box = .ok q →
    ∃ p, P.start g seed hedge roster c box = .ok p ∧ (p = none ↔ q = none) ∧ ∀ a b, p = some a → q = some b → R a b) ∧
  (∀ x box p q, R p q → x.Sized box → ∀ z q', Q.call g x box q = .ok (z, q') → ∃ p', P.call g x box p = .ok (z, p') ∧ R p' q') ∧
  ∀ p q, R p q → P.disk g p = Q.disk g q

structure World.Same {P Q : Program G} {g : Tables} (w : World P g) (v : World Q g) : Prop where
  (pk : w.pk = v.pk) (seeds : w.seeds = v.seeds) (committees : w.committees = v.committees) (calls : w.calls = v.calls)
  (made : w.made = v.made) (disk : w.disk = v.disk) (started : w.started = v.started) (log : w.log = v.log)
  (broke : w.broke = v.broke)
structure World.Lifts {P Q : Program G} {g : Tables} (R : P.σ g → Q.σ g → Prop) (w : World P g) (v : World Q g) : Prop
    extends World.Same w v where
  (proc : ∀ h, (w.proc h = none ↔ v.proc h = none) ∧ ∀ p q, w.proc h = some p → v.proc h = some q → R p q)
  (fit : ∀ h, Fit (v.disk h))

theorem returned_of_ok {β : Type} (x : β) : returned (Result.ok x) = some x := by
  unfold returned
  split
  · next h => exact congrArg some (cast (by rw [Result.ok.injEq]) h.choose_spec : x = h.choose).symm
  · next h => exact absurd ⟨x, rfl⟩ h
theorem ok_of_returned {β : Type} {r : Result β} {x : β} (h : returned r = some x) : r = .ok x := by
  unfold returned at h
  split at h
  · next e => cases h; exact e.choose_spec
  · cases h

theorem World.Lifts.init {P Q : Program G} {g : Tables} (R : P.σ g → Q.σ g → Prop) (pk : Party G → Bytes)
    (s : Party G → Dig) : World.Lifts R ({ pk := pk, seeds := s } : World P g) ({ pk := pk, seeds := s } : World Q g) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ h _ => by cases h⟩,
    fun _ _ _ h => by cases h⟩

theorem World.Lifts.move {k : Kit G} {N : ℕ} {P Q : Program G} {g : Tables} {R : P.σ g → Q.σ g → Prop}
    (hs : ∀ seed hedge roster c box q, Fit box.disk → box.count < 2 ^ 64 → Q.start g seed hedge roster c box = .ok q →
      ∃ p, P.start g seed hedge roster c box = .ok p ∧ (p = none ↔ q = none) ∧ ∀ a b, p = some a → q = some b → R a b)
    (hc : ∀ x box p q, R p q → x.Sized box → ∀ z q', Q.call g x box q = .ok (z, q') → ∃ p', P.call g x box p = .ok (z, p') ∧ R p' q')
    (hd : ∀ p q, R p q → P.disk g p = Q.disk g q) {w : World P g} {v : World Q g} (hl : World.Lifts R w v)
    (u : Fin 3 → Sixty) (x : Move G) (hb : (World.move k N Q g u x v).2.broke = false) :
    (World.move k N P g u x w).1 = (World.move k N Q g u x v).1 ∧
      World.Lifts R (World.move k N P g u x w).2 (World.move k N Q g u x v).2 := by
  cases x with
  | ora z => exact ⟨rfl, hl⟩
  | fn f => exact ⟨rfl, hl⟩
  | committee ρ data =>
    have hf : w.Fits k ρ data ↔ v.Fits k ρ data := by unfold World.Fits; rw [hl.committees, hl.pk]
    simp only [World.move]
    by_cases h : v.Fits k ρ data
    · rw [if_pos (hf.2 h), if_pos h]
      exact ⟨rfl, ⟨⟨hl.pk, hl.seeds, congrArg ((ρ, data) :: ·) hl.committees, hl.calls, hl.made, hl.disk, hl.started, hl.log,
        hl.broke⟩, hl.proc, hl.fit⟩⟩
    · rw [if_neg (mt hf.1 h), if_neg h]; exact ⟨rfl, hl⟩
  | spawn h roster hedge c f =>
    simp only [World.move] at hb ⊢
    by_cases hv : k.host h = h ∧ (∃ x ∈ v.committees, x.2 = roster) ∧ hedge.length = 64 ∧ c < 2 ^ 64
    · have hw : k.host h = h ∧ (∃ x ∈ w.committees, x.2 = roster) ∧ hedge.length = 64 ∧ c < 2 ^ 64 := by rwa [hl.committees]
      rw [if_pos hw, if_pos hv]; rw [if_pos hv] at hb
      rw [hl.seeds, hl.disk]
      generalize hQ : Q.start g (List.ofFn (v.seeds h)) hedge roster c ⟨u, f, v.disk h, c⟩ = rq at hb ⊢
      cases hret : returned rq with
      | none => simp [World.spawn, hret] at hb
      | some q =>
        have hok := ok_of_returned hret
        subst hok
        obtain ⟨p, hp, hn, hR⟩ := hs _ _ _ _ _ q (hl.fit h) hv.2.2.2 hQ
        rw [hp]
        cases q with
        | none =>
          have : p = none := hn.2 rfl
          subst this
          simp only [World.spawn, returned_of_ok]; exact ⟨by trivial, hl⟩
        | some b =>
          cases p with
          | none => exact absurd (hn.1 rfl) (by simp)
          | some a =>
            simp only [World.spawn, returned_of_ok]
            refine ⟨by trivial, ⟨⟨hl.pk, hl.seeds, hl.committees, by rw [hl.calls], by rw [hl.made], hl.disk, by rw [hl.started, hl.made],
              hl.log, hl.broke⟩, fun h' => ?_, hl.fit⟩⟩
            by_cases e : h' = h
            · subst e; simp only [update_self]
              exact ⟨by simp, fun p' q' h1 h2 => by
                cases h1; cases h2; exact hR a b rfl rfl⟩
            · simp only [update_of_ne e]; exact hl.proc h'
    · have hw : ¬ (k.host h = h ∧ (∃ x ∈ w.committees, x.2 = roster) ∧ hedge.length = 64 ∧ c < 2 ^ 64) := by rwa [hl.committees]
      rw [if_neg hw, if_neg hv]; exact ⟨rfl, hl⟩
  | ask h x f c =>
    simp only [World.move] at hb ⊢
    have hpass : w.Passes k N h x ↔ v.Passes k N h x := by
      unfold World.Passes World.Admits World.Holds World.Stored World.Caps World.LedRun World.Leads World.Lists
      rw [hl.calls, hl.committees, hl.disk, hl.log]
    obtain ⟨hn, hR⟩ := hl.proc h
    cases hvq : v.proc h with
    | none =>
      rw [hn.2 hvq]; exact ⟨rfl, hl⟩
    | some q =>
      cases hwp : w.proc h with
      | none => exact absurd (hn.1 hwp) (by simp [hvq])
      | some p =>
        have hpq := hR p q hwp hvq
        rw [hvq] at hb
        simp only at hb ⊢
        by_cases hv : v.Passes k N h x ∧ x.lastCount c < 2 ^ 64 ∧ (f.fails = true → ∀ d, x ≠ .start d ∧ x ≠ .join d)
        · rw [if_pos ⟨hpass.2 hv.1, hv.2⟩, if_pos hv]; rw [if_pos hv] at hb
          rw [hl.disk]
          generalize hQ : Q.call g x ⟨u, f, v.disk h, c⟩ q = rq at hb ⊢
          cases hret : returned rq with
          | none => simp [World.take, hret] at hb
          | some zq =>
            have hok := ok_of_returned hret
            subst hok
            obtain ⟨z, q'⟩ := zq
            obtain ⟨p', hp, hR'⟩ := hc x _ p q hpq ⟨hl.fit h, hv.1.2.2.1, hv.1.2.1, lt_of_le_of_lt (x.le_lastCount c) hv.2.1⟩ z q' hQ
            rw [hp]
            simp only [World.take, returned_of_ok] at hb ⊢
            have hkq : Keeps' (v.disk h) (Q.disk g q') ∧ Fit (Q.disk g q') := by
              by_contra hn; rw [if_pos hn] at hb; simp at hb
            have hkp : Keeps' (w.disk h) (P.disk g p') ∧ Fit (P.disk g p') := by rw [hl.disk, hd p' q' hR']; exact hkq
            rw [if_neg (not_not.2 hkp), if_neg (not_not.2 hkq)]
            refine ⟨by trivial, ⟨⟨hl.pk, hl.seeds, hl.committees, by rw [hl.calls], hl.made, by rw [hl.disk, hd p' q' hR'],
              hl.started, by rw [hl.log, hl.started, hd p' q' hR'], hl.broke⟩, fun h' => ?_, fun h' => ?_⟩⟩
            rotate_left
            · by_cases e : h' = h
              · subst e; simp only [update_self]; exact hkq.2
              · simp only [update_of_ne e]; exact hl.fit h'
            by_cases e : h' = h
            · subst e; simp only [update_self]
              exact ⟨by simp, fun p'' q'' h1 h2 => by
                cases h1; cases h2; exact hR'⟩
            · simp only [update_of_ne e]; exact hl.proc h'
        · rw [if_neg (fun hw' => hv ⟨hpass.1 hw'.1, hw'.2⟩), if_neg hv]; exact ⟨rfl, hl⟩

theorem keeps_of_refines {k : Kit G} {N : ℕ} {P Q : Program G} {r : Rest} {M : ℕ} {B : Fed G α}
    {winP : (g : Tables) → α → World P g → Prop} {winQ : (g : Tables) → α → World Q g → Prop}
    {good : Tables → Prop} (hr : Refines P Q good) (hgood : ∀ d, good (Tables.of k r d))
    (hw : ∀ g a (w : World P g) (v : World Q g), World.Same w v → winP g a w → winQ g a v)
    (hk : Keeps k N Q r M B winQ) : Keeps k N P r M B winP := by
  intro d
  obtain ⟨R, hs, hc, hd⟩ := hr (Tables.of k r d) (hgood d)
  obtain ⟨Rel, h0, h1, h2, h3⟩ := hk d
  refine ⟨fun n w t hist => ∃ v, World.Lifts R w v ∧ Rel n v t hist, ?_, ?_, ?_, ?_⟩
  · intro s hc t ht; exact ⟨_, World.Lifts.init R _ s, h0 s hc t ht⟩
  · rintro x n w t hist u ⟨v, hl, hv⟩ hn res hres hst
    obtain ⟨e1, e2⟩ := h1 x n v t hist u hv hn res hres hst
    obtain ⟨m1, m2⟩ := hl.move hs hc hd u x (h2 _ _ _ _ e2)
    exact ⟨m1.trans e1, _, m2, e2⟩
  · rintro n w t hist ⟨v, hl, hv⟩; rw [hl.broke]; exact h2 n v t hist hv
  · rintro a n w t hist ⟨v, hl, hv⟩ hwin; exact h3 a n v t hist hv (hw _ a w v hl.toSame hwin)

end Refine.MoulinMajorityFull
