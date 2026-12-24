import Refine.Freshet.Statement.Progress
import Refine.Freshet.Proof.Base
/-! # A finalization passes the stock verifier -/
noncomputable section
namespace Refine.Freshet.Progress
open Common Rust Spec Classical
variable {O : Oracles}

theorem signed_verifies {pk σ : Bytes} {ch : Challenge} {z : Vec 5 Fq} (h : signed pk ch z = some σ) :
    Fips204.verifyMu Fips204.ml65 Fips204.real Refine.Mldsa.used pk ch.mu σ = some true := by
  simp only [signed, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨A, -, τ, -, h⟩ := h
  split_ifs at h with e
  exact Option.some_inj.1 h ▸ e
theorem verified_length {pk mu σ : Bytes} (h : Fips204.verifyMu Fips204.ml65 Fips204.real Refine.Mldsa.used pk mu σ = some true) :
    σ.length = 3309 := by
  by_contra e
  unfold Fips204.verifyMu at h
  rw [if_pos (.inr e)] at h
  exact absurd h (by decide)
theorem take_real (hO : Refine.Nilas.IsReal O.toRange.toOracles) (x : Bytes) : take 64 (O.h x) = Fips204.real.h x 64 := by
  refine List.ext_getElem (by rw [take, Fips204.Xof.h, List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun i _ _ => ?_
  simp only [take, Fips204.Xof.h, List.getElem_take, List.getElem_ofFn, hO.h]

/-- A challenge names the place of the view and the message representative of the standard. -/
theorem challenge_ok (hO : Refine.Nilas.IsReal O.toRange.toOracles) {o : Opened} {T : Table} {ch : Challenge}
    (h : o.challenge O T = .ok ch) : T.terms.viewOf o.message >>= T.terms.place = .ok ch.place ∧
      ch.mu = Fips204.real.h (Fips204.real.h (T.terms.keyFor ch.place) 64 ++ Nilas.formatted [] (o.salt ++ o.message)) 64 := by
  unfold Opened.challenge at h
  split_ifs at h
  cases e : T.placeOf o.message with
  | error _ => rw [e] at h; cases h
  | ok p =>
    rw [e] at h
    cases h
    refine ⟨?_, by rw [take_real hO, take_real hO]⟩
    unfold Table.placeOf Table.place at e
    cases v : T.terms.viewOf o.message with
    | error _ => rw [v] at e; cases e
    | ok view =>
      rw [v] at e
      change (T.terms.place view >>= _) = _ at e
      change T.terms.place view = _
      cases w : T.terms.place view with
      | error _ => rw [w] at e; cases e
      | ok r =>
        rw [w] at e
        change (if _ then _ else _) = _ at e
        split_ifs at e
        cases e; rfl

variable [Lock]
/-- The bytes are what some shares give for the task. -/
def Made (k : Task) (r : Option Bytes) : Prop := ∀ σ, r = some σ → ∃ (x : Shares) (P : List ℕ), x.sign k P = some σ
theorem attempt_made (x : Shares) (k : Task) (kept : List ℕ) (y : ℕ → Fq) : Made k (x.attempt k kept y).made := by
  intro σ h
  simp only [Shares.attempt] at h
  split_ifs at h
  all_goals first | cases h | skip
  all_goals
    split at h
    · rename_i e; cases h; exact ⟨_, _, e⟩
    · cases h
theorem guess_made (x : Shares) (k : Task) (round : ℕ) (P : List ℕ) : Made k (x.guess O k round P).made := by
  unfold Shares.guess
  refine List.foldlRecOn (motive := fun r : Try => Made k r.made) _ _ (attempt_made _ _ _ _) fun r hr j _ => ?_
  split_ifs
  all_goals first | exact attempt_made _ _ _ _ | exact hr
theorem assemble_made {x : Shares} {T : Table} {o : Opened} {coins fin : Bytes} {order liars : List ℕ}
    (h : (x.assemble O T o coins order).1 = some (fin, liars)) :
    ∃ ch, o.challenge O T = .ok ch ∧ Made ⟨T, o.salt, ch, coins⟩ (some fin) := by
  simp only [Shares.assemble] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i ch e
  refine ⟨ch, e, ?_⟩
  split at h
  · cases h
  split at h
  · rename_i e; cases h; rintro _ ⟨⟩; exact ⟨_, _, e⟩
  split at h
  · rename_i e
    cases h
    rw [← e]
    split
    exacts [guess_made _ _ _ _, guess_made _ _ _ _]
  · cases h

theorem verifies' (O : Oracles) : Verifies O := by
  intro x T o coins order fin liars hO _ hs h
  obtain ⟨ch, e, m⟩ := assemble_made h
  obtain ⟨y, P, m⟩ := m fin rfl
  obtain ⟨σ, a, rfl⟩ := Option.map_eq_some_iff.1 m
  obtain ⟨e1, e2⟩ := challenge_ok hO e
  have v := signed_verifies a
  dsimp only at v ⊢
  refine ⟨ch.place, e1, by rw [List.length_append, hs, verified_length v], ?_⟩
  rw [List.take_left' hs, List.drop_left' hs]
  rw [e2] at v
  exact congrArg (some <$> ·) v

end Refine.Freshet.Progress
