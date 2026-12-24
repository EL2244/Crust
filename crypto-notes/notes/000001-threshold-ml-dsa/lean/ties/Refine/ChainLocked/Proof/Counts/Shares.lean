import Refine.ChainLocked.Proof.Base
import Refine.Freshet.Proof.Finds
/-! # What one call of open or assemble adds to the counts -/
noncomputable section
namespace Refine.ChainLocked.Counting
open Common Rust Classical
open Refine.Freshet Refine.Freshet.Spec Refine.Freshet.Found
variable [Lock] {O : Oracles} {k : Task} {x : Shares}

/-- A polynomial meets T voters only in a turn that decodes. -/
theorem attempt_met (ok : k.T.s.Ok) (h : x.met ≤ x.decodings) (kept : List ℕ) (w : ℕ → Fq) :
    (x.attempt k kept w).x.met ≤ (x.attempt k kept w).x.decodings := by
  have t : 0 < k.T.s.t := by have := degree_lt ok; omega
  have d : (x.attempt k kept w).x.decodings = x.decodings + if kept = [] then 0 else 1 := by
    unfold Shares.attempt
    dsimp only
    split
    · rfl
    split
    · rfl
    split <;> rfl
  rw [attempt_counts.2, d]
  by_cases e : kept = []
  · rw [if_pos (by rw [Shares.decode, if_pos e]; exact t)]; omega
  · rw [if_neg e]; split <;> omega
theorem guess_met (ok : k.T.s.Ok) (h : x.met ≤ x.decodings) (round : ℕ) (P : List ℕ) :
    (x.guess O k round P).x.met ≤ (x.guess O k round P).x.decodings := by
  unfold Shares.guess
  refine List.foldlRecOn (motive := fun r : Try => r.x.met ≤ r.x.decodings) _ _ (attempt_met ok h _ _) fun r hr j _ => ?_
  split
  · exact attempt_met ok hr _ _
  · exact hr
theorem uncover_met {s : Setting} (l : List ℕ) (x : Shares) : (l.foldl (Shares.uncover O s) x).met = x.met :=
  List.foldlRecOn (motive := fun y : Shares => y.met = x.met) _ _ rfl fun y hy i _ => by
    unfold Shares.uncover
    split <;> exact hy
theorem open_counts {s : Setting} (ok : s.Ok) (y : Tally) (order : List ℕ) : (y.open O s order).tests ≤ y.tests + 24 := by
  have := Progress.open_tests (O := O) (s := s) y order
  have := plan_le (O := O) ok y
  have := ok.sizes.2.1
  omega

/-- The shares have a place for each of n parties, and their counts are at most b. -/
def Low (n b : ℕ) (x : Shares) : Prop :=
  x.tally.ballots.length = n ∧ x.tally.tests ≤ b ∧ x.met ≤ x.decodings ∧ x.decodings ≤ b
theorem Low.assemble {T : Table} {b : ℕ} (ok : T.s.Ok) (h : Low T.s.n b x) (o : Opened) (coins : Bytes) (order : List ℕ) :
    Low T.s.n (b + 8000) (x.assemble O T o coins order).2 := by
  obtain ⟨hb, ht, hm, hd⟩ := h
  let y : Shares := { x with tally := x.tally.open O T.s order }
  have len : y.tally.ballots.length = T.s.n := (congrArg _ (Progress.open_keeps _ order).2.2).trans hb
  have tests : y.tally.tests ≤ b + 8000 := (open_counts ok _ order).trans (by omega)
  have stay : Low T.s.n (b + 8000) y := ⟨len, tests, hm, hd.trans (Nat.le_add_right ..)⟩
  unfold Shares.assemble
  dsimp only
  split
  · exact ⟨hb, by dsimp only; omega, hm, hd.trans (Nat.le_add_right ..)⟩
  split
  · exact stay
  split
  · exact stay
  rename_i ch hch
  split
  · exact stay
  let k : Task := ⟨T, o.salt, ch, coins⟩
  let P := y.ranked O T.s order
  have hP : P.length ≤ k.T.s.n := ranked_length len order
  let y₁ := (P.take (T.s.degree + 1)).foldl (Shares.uncover O T.s) y
  have c₁ : y₁.tally = y.tally ∧ y₁.decodings = x.decodings := uncover_counts ..
  have m₁ : y₁.met = x.met := uncover_met ..
  split
  · exact ⟨(congrArg (·.ballots.length) c₁.1).trans len, (congrArg _ c₁.1).trans_le tests, m₁.trans_le (hm.trans c₁.2.ge),
      c₁.2.le.trans (hd.trans (Nat.le_add_right ..))⟩
  let z := P.foldl (Shares.uncover O T.s) y₁
  have c₂ : z.tally = y₁.tally ∧ z.decodings = y₁.decodings := uncover_counts ..
  have m₂ : z.met ≤ z.decodings := by rw [show z.met = y₁.met from uncover_met .., m₁, c₂.2, c₁.2]; exact hm
  have ends (u : Shares) (r : Try) (e : r = if (z.guess O k 0 P).made = none ∧ z.met < (z.guess O k 0 P).x.met then
      (z.guess O k 0 P).x.guess O k 1 P else z.guess O k 0 P) (h1 : u.decodings = r.x.decodings) (h2 : u.tally = r.x.tally)
      (h3 : u.met = r.x.met) : Low T.s.n (b + 8000) u := by
    have first := guess_counts (O := O) (x := z) (round := 0) ok hP
    have second := guess_counts (O := O) (x := (z.guess O k 0 P).x) (round := 1) ok hP
    have ⟨same, count, met⟩ : Same k z r.x ∧ r.x.decodings ≤ z.decodings + 2 * 3877 ∧ r.x.met ≤ r.x.decodings := by
      rw [e]
      split
      exacts [⟨guess_same ok (guess_same ok Same.rfl), by omega, guess_met ok (guess_met ok m₂ _ _) _ _⟩,
        ⟨guess_same ok Same.rfl, by omega, guess_met ok m₂ _ _⟩]
    have e : u.tally = y.tally := by rw [h2, same.tally, c₂.1, c₁.1]
    exact ⟨e ▸ len, e ▸ tests, by omega, by omega⟩
  split <;> exact ends _ _ rfl rfl rfl rfl

theorem tally_add {s : Setting} {y z : Tally} {i : ℕ} {v : Bytes} (h : y.add s i v = .ok z) :
    z.tests = y.tests ∧ z.ballots.length = y.ballots.length := by
  simp only [Tally.add] at h
  split_ifs at h
  cases e : readBallot s y.lock v <;> simp only [e, bind, Except.bind, pure, Except.pure] at h <;> cases h
  exact ⟨rfl, List.length_set⟩
theorem rows_add {s : Setting} {y z : Rows} {i : ℕ} {v : Bytes} (h : y.add s i v = .ok z) : z.tally.tests = y.tally.tests := by
  simp only [Rows.add] at h
  split_ifs at h
  cases e : y.tally.add s i v <;> simp only [e, bind, Except.bind, pure, Except.pure] at h <;> cases h
  exact (tally_add e).1
theorem Low.add {s : Setting} {n b i : ℕ} {z : Shares} {v : Bytes} (h : Low n b x) (e : x.add s i v = .ok z) : Low n b z := by
  simp only [Shares.add] at e
  split_ifs at e
  split at e
  · cases e
  cases f : x.tally.add s i v <;> simp only [f, bind, Except.bind, pure, Except.pure] at e <;> cases e
  exact ⟨(tally_add f).2.trans h.1, (tally_add f).1.trans_le h.2.1, h.2.2⟩

end Refine.ChainLocked.Counting
