import Block.Proof.Tossed.Defs
/-! # The facts on tosses, and the steps that keep them -/
noncomputable section
namespace Block.Tossed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
open MoulinUnaided.EngineWire
set_option linter.unusedSectionVars false
variable [kit : Kit] {Q : Caps} {C : Finset ℕ}

/-- The party has opened its piece. -/
def Stage.Past : Stage → Prop | .opened .. | .ended => True | _ => False
variable (C) in
/-- The facts on the stages, the ledger with its coins, the ideal toss, and the joined sessions and coins of the trusted resource. -/
structure Facts (st : ℕ → ℕ → Stage) (K : Ledger × Coins) (z : Tosses.State (plan C)) (J : Set ℕ) (l : Coins) : Prop where
  joined : ∀ i sid, st i sid ≠ .idle → sid ∈ J
  fresh : ∀ i sid S, st i sid = .idle ∨ st i sid = .joined → z.vowed ((sid, S), i) = none
  vowed : ∀ i sid S c, st i sid = .vowed S c → K.1.bound sid = some S ∧ i ∈ S ∧ #S ≤ 128 ∧
    ∃ o, z.vowed ((sid, S), i) = some (c, o) ∧ (o = none ↔ i = lead C S)
  opened : ∀ i sid S k, st i sid = .opened S k → K.1.bound sid = some S ∧ i ∈ S ∧
    (i = lead C S → ∃ v u, z.done (sid, S) = some (k, v, u) ∧ l.lookup sid = some v)
  drawn : ∀ sid v, l.lookup sid = some v → ∃ S, K.1.bound sid = some S ∧ (st (lead C S) sid).Past
  count : l.length ≤ K.1.opened
  entered : ∀ sid j v, K.1.entered sid j = some v → ∃ S, K.1.bound sid = some S ∧ (j = lead C S → l.lookup sid = some v)
  added : ∀ sid v, K.2.lookup sid = some v → l.lookup sid = some v
variable {st : ℕ → ℕ → Stage} {K : Ledger × Coins} {z z' : Tosses.State (plan C)} {J J' : Set ℕ} {l : Coins} {i sid : ℕ} {S : Finset ℕ}

omit kit in
theorem stage_cases (x : Stage) (j y : ℕ) :
    (j = i ∧ y = sid ∧ update st i (update (st i) sid x) j y = x) ∨ (¬ (j = i ∧ y = sid) ∧ update st i (update (st i) sid x) j y = st j y) := by
  by_cases e : j = i
  · subst e
    by_cases e' : y = sid
    · subst e'; exact .inl ⟨rfl, rfl, by rw [update_self, update_self]⟩
    · exact .inr ⟨fun h => e' h.2, by rw [update_self, update_of_ne e']⟩
  · exact .inr ⟨fun h => e h.1, by rw [update_of_ne e]⟩
omit kit in
theorem lead_mem (h : i ∈ S) (hi : i ∉ C) : lead C S ∈ S ∧ lead C S ∉ C := Nat.sInf_mem (s := {j | j ∈ S ∧ j ∉ C}) ⟨i, h, hi⟩
theorem lookup_keeps {x v} (y : ℕ × kit.Pub) (h : l.lookup x = some v) : (l ++ [y]).lookup x = some v := by
  rw [List.lookup_append, h]; rfl
theorem lookup_new {v} (h : l.lookup sid = none) : (l ++ [(sid, v)]).lookup sid = some v := by
  rw [List.lookup_append, h]; simp
theorem lookup_cases {x v w} (h : (l ++ [(sid, v)]).lookup x = some w) : l.lookup x = some w ∨ (x = sid ∧ w = v) := by
  rw [List.lookup_append] at h
  cases e : l.lookup x with
  | some y => rw [e] at h; exact .inl h
  | none =>
    rw [e] at h
    by_cases c : x = sid
    · subst c; simp at h; exact .inr ⟨rfl, h.symm⟩
    · simp [List.lookup_cons, beq_eq_false_iff_ne.2 c] at h

namespace Facts
variable (F : Facts C st K z J l)
include F
theorem mono (h : J ⊆ J') : Facts C st K z J' l := { F with joined := fun i sid e => h (F.joined i sid e) }
theorem same (h : z'.vowed = z.vowed ∧ z'.done = z.done) : Facts C st K z' J l :=
  { F with fresh := h.1 ▸ F.fresh, vowed := h.1 ▸ F.vowed, opened := h.2 ▸ F.opened }
theorem join (h : st i sid = .idle) (hJ : sid ∈ J) : Facts C (update st i (update (st i) sid .joined)) K z J l := by
  refine { F with joined := fun j y e => ?_, fresh := fun j y T e => ?_, vowed := fun j y T c e => ?_, opened := fun j y T k e => ?_,
                  drawn := fun y v e => ?_ }
  · rcases stage_cases (st := st) (i := i) (sid := sid) .joined j y with ⟨-, rfl, -⟩ | ⟨-, q⟩
    exacts [hJ, F.joined j y (q ▸ e)]
  · rcases stage_cases (st := st) (i := i) (sid := sid) .joined j y with ⟨rfl, rfl, -⟩ | ⟨-, q⟩
    exacts [F.fresh _ _ _ (.inl h), F.fresh j y T (q ▸ e)]
  · rcases stage_cases (st := st) (i := i) (sid := sid) .joined j y with ⟨-, -, q⟩ | ⟨-, q⟩
    exacts [(nomatch q.symm.trans e), F.vowed j y T c (q.symm.trans e)]
  · rcases stage_cases (st := st) (i := i) (sid := sid) .joined j y with ⟨-, -, q⟩ | ⟨-, q⟩
    exacts [(nomatch q.symm.trans e), F.opened j y T k (q.symm.trans e)]
  · obtain ⟨T, b, p⟩ := F.drawn y v e
    refine ⟨T, b, ?_⟩
    rcases stage_cases (st := st) (i := i) (sid := sid) .joined (lead C T) y with ⟨a, a', -⟩ | ⟨-, q⟩
    · rw [a, a', h] at p; exact p.elim
    · rwa [q]
theorem commit {c} (h : st i sid = .joined) (mem : i ∈ S ∧ #S ≤ 128) (ok : ∀ T ∈ K.1.bound sid, T = S) (d : z'.done = z.done)
    (other : ∀ x, x ≠ ((sid, S), i) → z'.vowed x = z.vowed x) (new : ∃ o, z'.vowed ((sid, S), i) = some (c, o) ∧ (o = none ↔ i = lead C S)) :
    Facts C (update st i (update (st i) sid (.vowed S c))) ({ K.1 with bound := update K.1.bound sid (some S) }, K.2) z' J l := by
  have keeps {y T} (e : K.1.bound y = some T) : update K.1.bound sid (some S) y = some T := by
    by_cases q : y = sid
    · subst q; rw [update_self, ok T e]
    · rwa [update_of_ne q]
  have ne {j y T} (n : ¬ (j = i ∧ y = sid)) : ((y, T), j) ≠ ((sid, S), i) := fun e => n (by cases e; exact ⟨rfl, rfl⟩)
  refine ⟨fun j y e => ?_, fun j y T e => ?_, fun j y T c' e => ?_, fun j y T k e => ?_, fun y v e => ?_, F.count, fun y j v e => ?_, F.added⟩
  · rcases stage_cases (st := st) (i := i) (sid := sid) (.vowed S c) j y with ⟨rfl, rfl, -⟩ | ⟨-, q⟩
    exacts [F.joined _ _ (by rw [h]; nofun), F.joined j y (q ▸ e)]
  · rcases stage_cases (st := st) (i := i) (sid := sid) (.vowed S c) j y with ⟨-, -, q⟩ | ⟨n, q⟩
    · rw [q] at e; rcases e with e | e <;> cases e
    · rw [other _ (ne n)]; exact F.fresh j y T (q ▸ e)
  · rcases stage_cases (st := st) (i := i) (sid := sid) (.vowed S c) j y with ⟨rfl, rfl, q⟩ | ⟨n, q⟩
    · cases q.symm.trans e; exact ⟨update_self .., mem.1, mem.2, new⟩
    · obtain ⟨a, b, b', o⟩ := F.vowed j y T c' (q.symm.trans e)
      exact ⟨keeps a, b, b', by rwa [other _ (ne n)]⟩
  · rcases stage_cases (st := st) (i := i) (sid := sid) (.vowed S c) j y with ⟨-, -, q⟩ | ⟨n, q⟩
    · cases q.symm.trans e
    · obtain ⟨a, b, o⟩ := F.opened j y T k (q.symm.trans e)
      exact ⟨keeps a, b, by rwa [d]⟩
  · obtain ⟨T, b, p⟩ := F.drawn y v e
    refine ⟨T, keeps b, ?_⟩
    rcases stage_cases (st := st) (i := i) (sid := sid) (.vowed S c) (lead C T) y with ⟨a, a', -⟩ | ⟨-, q⟩
    · rw [a, a', h] at p; exact p.elim
    · rwa [q]
  · obtain ⟨T, b, p⟩ := F.entered y j v e; exact ⟨T, keeps b, p⟩
/-- A stage moves on to one that is past the opening. -/
theorem past {x : Stage} (hx : x.Past) (h : st i sid ≠ .idle) {K' : Ledger × Coins} {l' : Coins} (b : K'.1.bound = K.1.bound)
    (other : ∀ j y T, ¬ (j = i ∧ y = sid) → z'.vowed ((y, T), j) = z.vowed ((y, T), j))
    (done : ∀ y T, ¬ (lead C T = i ∧ y = sid) → z'.done (y, T) = z.done (y, T))
    (keeps : ∀ y v, l.lookup y = some v → l'.lookup y = some v)
    (new : ∀ y v, l'.lookup y = some v → l.lookup y = some v ∨ (y = sid ∧ ∃ T, K.1.bound sid = some T ∧ lead C T = i))
    (now : ∀ T k, x = .opened T k → K.1.bound sid = some T ∧ i ∈ T ∧
      (i = lead C T → ∃ v u, z'.done (sid, T) = some (k, v, u) ∧ l'.lookup sid = some v))
    (count : l'.length ≤ K'.1.opened)
    (entered : ∀ y j v, K'.1.entered y j = some v → ∃ T, K.1.bound y = some T ∧ (j = lead C T → l'.lookup y = some v))
    (added : ∀ y v, K'.2.lookup y = some v → l'.lookup y = some v) :
    Facts C (update st i (update (st i) sid x)) K' z' J l' := by
  refine ⟨fun j y e => ?_, fun j y T e => ?_, fun j y T c' e => ?_, fun j y T k e => ?_, fun y v e => ?_, count, b ▸ entered, added⟩
  · rcases stage_cases (st := st) (i := i) (sid := sid) x j y with ⟨rfl, rfl, -⟩ | ⟨-, q⟩
    exacts [F.joined _ _ h, F.joined j y (q ▸ e)]
  · rcases stage_cases (st := st) (i := i) (sid := sid) x j y with ⟨-, -, q⟩ | ⟨n, q⟩
    · rw [q] at e; rcases e with rfl | rfl <;> exact hx.elim
    · rw [other _ _ _ n]; exact F.fresh j y T (q ▸ e)
  · rcases stage_cases (st := st) (i := i) (sid := sid) x j y with ⟨-, -, q⟩ | ⟨n, q⟩
    · cases q.symm.trans e; exact hx.elim
    · rw [b, other _ _ _ n]; exact F.vowed j y T c' (q.symm.trans e)
  · rw [b]
    rcases stage_cases (st := st) (i := i) (sid := sid) x j y with ⟨rfl, rfl, q⟩ | ⟨n, q⟩
    · exact now T k (q.symm.trans e)
    · obtain ⟨a, a', o⟩ := F.opened j y T k (q.symm.trans e)
      refine ⟨a, a', fun w => ?_⟩
      obtain ⟨v, u, d, m⟩ := o w
      exact ⟨v, u, (done y T (w ▸ n)).trans d, keeps _ _ m⟩
  · rw [b]
    rcases new y v e with e | ⟨rfl, T, a, rfl⟩
    · obtain ⟨T, a, p⟩ := F.drawn y v e
      refine ⟨T, a, ?_⟩
      rcases stage_cases (st := st) (i := i) (sid := sid) x (lead C T) y with ⟨-, -, q⟩ | ⟨-, q⟩ <;> rwa [q]
    · exact ⟨T, a, by rwa [update_self, update_self]⟩
/-- The first honest signer has not opened, so the session has no trusted coin. -/
theorem undrawn {c} (h : st (lead C S) sid = .vowed S c) : l.lookup sid = none := by
  cases e : l.lookup sid with
  | none => rfl
  | some v =>
    obtain ⟨T, a, p⟩ := F.drawn sid v e
    cases a.symm.trans (F.vowed _ _ _ _ h).1
    rw [h] at p; exact p.elim
end Facts
end Block.Tossed
