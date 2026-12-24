import Freshet.Proof.Late.Plan
import ShortLived.Proof.Ahead
/-! # What the simulated signer keeps

Each slot lies below the cap, each set point is the point of a bound slot, and the key stays once it is fixed. -/
noncomputable section
namespace Freshet.Core.Late
open Common ShortLived ShortLived.Steps Classical Finset Function
open scoped ENNReal
variable {S : Signer} {α β : Type}

/-- The ways in which one step of the simulated signer changes its state. -/
inductive Next (S : Signer) (p : Fixed) (st : Sim) : Sim → Prop
  | same : Next S p st st
  | key (o) : st.t = none → Next S p st { st with t := some (p.key o) }
  | shown (k z) : k < S.cap → st.slots k = none → Next S p st { st with slots := update st.slots k (some ⟨z, none, false⟩) }
  | read (k z c mu w) : st.slots k = some ⟨z, none, c⟩ →
      Next S p st ⟨st.table, st.t, update st.slots k (some ⟨z, some (mu, w), c⟩)⟩
  | set (k z c mu w v) : st.slots k = some ⟨z, none, c⟩ → mu.length = 64 →
      Next S p st ⟨update st.table (mu ++ w1Encode w) (some v), st.t, update st.slots k (some ⟨z, some (mu, w), c⟩)⟩
  | answered (k z b c) : st.slots k = some ⟨z, some b, c⟩ →
      Next S p st { st with slots := update st.slots k (some ⟨z, some b, true⟩) }
theorem leaves_next (a : Rho × Mat) (p : Fixed) (g : Option ℕ) (x : Move S.X S.Off) (st : Sim) :
    Leaves (fun r => Next S p st r.2) (simStep S a p g x st) := by
  cases x with
  | hash x => exact leaves_map _ fun _ => .same
  | key r o =>
    simp only [simStep]
    split
    · rename_i h; exact .key o h
    · exact .same
  | «show» k r =>
    simp only [simStep]
    split
    · rename_i h
      split
      · rename_i l
        split <;> exact leaves_seq' _ fun _ => .shown k _ l h
      · exact .same
    · exact .same
  | bind k msg w =>
    simp only [simStep]
    split
    · rename_i h
      refine leaves_seq' _ fun salt => leaves_seq (Plan.leaves_digest _ _ _) fun mu hm => ?_
      split
      · rw [bind_map_left]
        exact leaves_seq' _ fun _ => .read k _ _ mu w h
      · exact .set k _ _ mu w _ h hm
    · exact .same
  | answer k =>
    simp only [simStep]
    split
    · rename_i h
      split
      · exact .answered k _ _ _ h
      · exact .same
    · exact .same
/-- A property of states that each answer keeps holds at the end of each run. -/
theorem leaves_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → Prop}
    (stay : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (k x s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    Leaves (fun r => Inv r.2) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l f ih => exact fun b => ih b hs
  | ask x f ih => exact leaves_seq (stay x s hs) fun r hr => ih r.1 hr
theorem leaves_run (a : Rho × Mat) (p : Fixed) (g : Option ℕ) {Inv : Sim → Prop}
    (keep : ∀ st st', Next S p st st' → Inv st → Inv st') (A : Prog (Move S.X S.Off) Move.Reply α) {st : Sim} (h : Inv st) :
    Leaves (fun r => Inv r.2) (A.serve (simStep S a p g) st) :=
  leaves_serve (fun x s hs => Plan.leaves_mono (leaves_next a p g x s) fun _ n => keep _ _ n hs) A h

/-- Each slot lies below the cap, and each set point is the point of a bound slot. -/
def Tracked (S : Signer) (st : Sim) : Prop := (∀ k e, st.slots k = some e → k < S.cap) ∧
  ∀ x, st.table x ≠ none → ∃ k z mu w c, st.slots k = some ⟨z, some (mu, w), c⟩ ∧ mu.length = 64 ∧ x = mu ++ w1Encode w
theorem Tracked.empty : Tracked S .empty := ⟨fun _ _ h => (nomatch h), fun _ h => absurd rfl h⟩
theorem Tracked.below {st : Sim} (h : Tracked S st) {k : ℕ} (hk : k < S.cap) (e : Held) :
    ∀ j e', update st.slots k (some e) j = some e' → j < S.cap := fun j e' hj => by
  by_cases c : j = k
  · exact c ▸ hk
  · rw [update_of_ne c] at hj; exact h.1 j e' hj
/-- A slot that was not bound may be written without losing a set point. -/
theorem Tracked.points {st : Sim} (h : Tracked S st) {k : ℕ} (free : ∀ z b c, st.slots k ≠ some ⟨z, some b, c⟩) (e : Held) {x : Bytes}
    (hx : st.table x ≠ none) : ∃ j z mu w c, update st.slots k (some e) j = some ⟨z, some (mu, w), c⟩ ∧ mu.length = 64 ∧
      x = mu ++ w1Encode w := by
  obtain ⟨j, z, mu, w, c, hj, l, e'⟩ := h.2 x hx
  have ne : j ≠ k := fun c' => free _ _ _ (c' ▸ hj)
  exact ⟨j, z, mu, w, c, by rwa [update_of_ne ne], l, e'⟩
theorem Tracked.next {p : Fixed} {st st' : Sim} (n : Next S p st st') (h : Tracked S st) : Tracked S st' := by
  cases n with
  | same => exact h
  | key o _ => exact h
  | shown k z l e => exact ⟨h.below l _, fun x hx => h.points (by simp [e]) _ hx⟩
  | read k z c mu w e => exact ⟨h.below (h.1 k _ e) _, fun x hx => h.points (by simp [e]) _ hx⟩
  | set k z c mu w v e l =>
    refine ⟨h.below (h.1 k _ e) _, fun x hx => ?_⟩
    by_cases c' : x = mu ++ w1Encode w
    · exact ⟨k, z, mu, w, c, update_self .., l, c'⟩
    · exact h.points (by simp [e]) _ (by simpa only [update_of_ne c'] using hx)
  | answered k z b c e =>
    refine ⟨h.below (h.1 k _ e) _, fun x hx => ?_⟩
    obtain ⟨j, z', mu, w, c', hj, l, e'⟩ := h.2 x hx
    by_cases ne : j = k
    · subst ne
      rw [e] at hj; cases hj
      exact ⟨j, z, mu, w, true, update_self .., l, e'⟩
    · exact ⟨j, z', mu, w, c', (update_of_ne ne _ _).trans hj, l, e'⟩
theorem tracked_run (a : Rho × Mat) (p : Fixed) (g : Option ℕ) (A : Prog (Move S.X S.Off) Move.Reply α) :
    Leaves (fun r => Tracked S r.2) (A.serve (simStep S a p g) .empty) :=
  leaves_run a p g (fun _ _ n h => h.next n) A Tracked.empty

theorem oddsAt_pure (P : Prop) (T) : oddsAt (pure P) T = ind P := mean_pure _ _
end Freshet.Core.Late
