import Gyre.Engine.Proof.Deal
/-! # Rules for the soundness of a program with challenges -/
noncomputable section
namespace Gyre.Engine.Sound
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {S κ : Type}

theorem foldl_run (V : View p) (c : Plan S) (b : Bool) :
    V.foldl (fun x e => let y := x.1.after e; (y.1, x.2 || y.2)) (c, b) = ((c.run V).1, b || (c.run V).2) := by
  induction V generalizing c b with
  | nil => simp [Plan.run]
  | cons e V ih => simp only [Plan.run, List.foldl_cons]; rw [ih, ih]; simp [Bool.or_assoc]
theorem run_nil (c : Plan S) : c.run ([] : View p) = (c, false) := rfl
theorem run_cons (c : Plan S) (e : Event p) (V : View p) :
    c.run (e :: V) = (((c.after e).1.run V).1, (c.after e).2 || ((c.after e).1.run V).2) := by
  rw [Plan.run, List.foldl_cons, foldl_run]; simp
theorem after_stop (e : Event p) : (Plan.stop : Plan S).after e = (.stop, false) := by cases e <;> rfl
theorem run_stop (V : View p) : (Plan.stop : Plan S).run V = (.stop, false) := by
  induction V with
  | nil => rfl
  | cons e V ih => rw [run_cons, after_stop, ih]; rfl
/-- The program does not begin with a lock. -/
def Open (c : Plan S) : Prop := ∀ d, c ≠ .lock d
theorem after_sum {v : List S} {k : List Fq → Plan S} {o} (h : Open (k o)) :
    (Plan.sum v k).after (.sums o : Event p) = (k o, false) := by
  simp only [Plan.after]
  cases hk : k o <;> first | rfl | exact (h _ hk).elim
theorem after_coin {k : Ext Fq → Plan S} {r} (h : Open (k r)) : (Plan.coin k).after (.coin r : Event p) = (k r, false) := by
  simp only [Plan.after]
  cases hk : k r <;> first | rfl | exact (h _ hk).elim

/-- The premises of soundness on a transcript. -/
structure Pre (c : Plan Fq) (bad : View p → Finset (Ext Fq)) (V : View p) : Prop where
  locks : c.LocksAt V
  sized : c.Sized V
  lucky : ∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀
  ends : ∀ V₀ o, V = V₀ ++ [.shown o] → o = (c.run V₀).1.front.2.1
theorem Pre.ne_nil {c : Plan Fq} {bad} (h : Pre c bad ([] : View p)) : False := by simpa [Plan.LocksAt, run_nil] using h.locks
theorem Pre.stop {bad} {V : View p} (h : Pre .stop bad V) : False := by simpa [Plan.LocksAt, run_stop] using h.locks
theorem Pre.cons {c d : Plan Fq} {bad} {e : Event p} {V : View p} (h : Pre c bad (e :: V)) (hd : c.after e = (d, false)) :
    Pre d (fun V₀ => bad (e :: V₀)) V := by
  have hr : ∀ W : View p, c.run (e :: W) = d.run W := fun W => by rw [run_cons, hd]; simp
  refine ⟨?_, fun V₀ o hp => ?_, fun V₀ r hp => h.lucky (e :: V₀) r (by simpa using hp), fun V₀ o hV => ?_⟩
  · obtain ⟨h1, h2⟩ := h.locks
    rw [hr] at h1
    cases V with
    | nil => simp [run_nil] at h1
    | cons e' V => exact ⟨h1, by rwa [List.dropLast_cons_cons, hr] at h2⟩
  · have := h.sized (e :: V₀) o (by simpa using hp); rwa [hr] at this
  · have := h.ends (e :: V₀) o (by simp [hV]); rwa [hr] at this

/-- A family of programs has one choice of bad challenges, off which a lock gives `P` and a true transcript. -/
def Safe (p : Setup) (P : Prop) (c : κ → Plan Fq) : Prop := (∀ k, Open (c k)) ∧
  ∃ bad : View p → Finset (Ext Fq), (∀ V, #(bad V) ≤ 16 ^ 6) ∧ ∀ k V, Pre (c k) bad V → P ∧ (c k).True V
theorem Safe.mono {P Q : Prop} {c : κ → Plan Fq} (h : Safe p P c) (hPQ : P → Q) : Safe p Q c :=
  ⟨h.1, h.2.imp fun _ hb => ⟨hb.1, fun k V hV => (hb.2 k V hV).imp_left hPQ⟩⟩
theorem safe_stop (P : Prop) : Safe p P fun _ : κ => .stop :=
  ⟨fun _ _ h => (by cases h), fun _ => ∅, (by simp), fun _ _ h => h.stop.elim⟩
theorem safe_sum {P : Prop} {Q : List Fq → Prop} {v : List Fq} {d : List Fq → κ → Plan Fq} (hd : ∀ o, Safe p (Q o) (d o))
    (hQ : ∀ o, o.length = v.length → Q o → P ∧ o = v) : Safe p P fun k => .sum v fun o => d o k := by
  choose bad hc hb using fun o => (hd o).2
  refine ⟨fun _ _ h => (by cases h), fun V => match V with | .sums o :: V => bad o V | _ => ∅, fun V => ?_, fun k V h => ?_⟩
  · dsimp only
    split
    · exact hc _ _
    · simp
  · cases V with
    | nil => exact h.ne_nil.elim
    | cons e V =>
      cases e with
      | sums o =>
        have ha : (Plan.sum v fun o => d o k).after (.sums o : Event p) = (d o k, false) := after_sum ((hd o).1 k)
        obtain ⟨h1, h2⟩ := hb o k V (h.cons ha)
        obtain ⟨h3, h4⟩ := hQ o (h.sized [] o (by simp)) h1
        exact ⟨h3, h4, by rw [ha]; exact h2⟩
      | _ => exact (h.cons (d := .stop) rfl).stop.elim
theorem safe_coin {P : Prop} {Q : Ext Fq → Prop} {d : Ext Fq → κ → Plan Fq} (hd : ∀ r, Safe p (Q r) (d r))
    (B : Finset (Ext Fq)) (hB : #B ≤ 16 ^ 6) (hQ : ∀ r ∉ B, Q r → P) : Safe p P fun k => .coin fun r => d r k := by
  choose bad hc hb using fun o => (hd o).2
  refine ⟨fun _ _ h => (by cases h), fun V => match V with | [] => B | .coin r :: V => bad r V | _ => ∅, fun V => ?_, fun k V h => ?_⟩
  · dsimp only
    split
    · exact hB
    · exact hc _ _
    · simp
  · cases V with
    | nil => exact h.ne_nil.elim
    | cons e V =>
      cases e with
      | coin r =>
        have ha : (Plan.coin fun r => d r k).after (.coin r : Event p) = (d r k, false) := after_coin ((hd r).1 k)
        obtain ⟨h1, h2⟩ := hb r k V (h.cons ha)
        exact ⟨hQ r (h.lucky [] r (by simp)) h1, trivial, by rw [ha]; exact h2⟩
      | _ => exact (h.cons (d := .stop) rfl).stop.elim
theorem safe_ends (v : List Fq) (test : List Fq → Prop) [DecidablePred test] (f : κ → Plan Fq) :
    Safe p (test v) fun k => .echo (.show v [] fun o => if test o then .lock (f k) else .stop) := by
  refine ⟨fun _ _ h => (by cases h), fun _ => ∅, (by simp), fun k V h => ?_⟩
  cases V with
  | nil => exact h.ne_nil.elim
  | cons e V =>
    cases e with
    | echoed =>
      have h1 := h.cons (d := .show v [] fun o => if test o then .lock (f k) else .stop) rfl
      cases V with
      | nil => exact h1.ne_nil.elim
      | cons e V =>
        cases e with
        | shown o =>
          by_cases ht : test o
          · have ha : (Plan.show v [] fun o => if test o then .lock (f k) else .stop).after (.shown o : Event p) = (f k, true) := by
              simp [Plan.after, ht]
            cases V with
            | nil =>
              have e : o = v := h1.ends [] o rfl
              exact ⟨e ▸ ht, trivial, e, trivial⟩
            | cons e V =>
              have := h1.locks.2
              rw [List.dropLast_cons_cons, run_cons, ha] at this
              simp at this
          · exact (h1.cons (d := .stop) (by simp [Plan.after, ht])).stop.elim
        | _ => exact (h1.cons (d := .stop) rfl).stop.elim
    | _ => exact (h.cons (d := .stop) rfl).stop.elim
end Gyre.Engine.Sound
