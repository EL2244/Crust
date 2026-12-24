import Seed.Witness.EpochRealPlays
/-! # Votes and verdicts on the named row

The rule that keeps the named row closed refuses no more than it must. In any state of the epoch's game, before the
phase's start or after it, a vote is answered exactly if the session's book takes it. With the named row as the one
tested row, the book takes a new voter exactly if voters, corrupt and exposed parties stay below T with it. So the
adversary gets T - 1 points of the row's polynomial beside the challenge, and not T. Verdicts under another label are
those of a reader with the true key. -/
noncomputable section
namespace Seed.Witness.EpochReal
open Classical Finset Common Seed.Keys Seed.Witness.Session Seed.EpochReal Seed.EpochReal.World Seed.KeysSim
open Seed.Session.Frame (Safe Book)
variable {w : Seed.EpochReal.World} {seeds : Bool} {pk : w.Pr → w.VK} {ψ : w.Pr → w.Ss} {d : w.SeedDraws}
  {e : w.KeysDraws} {σ : w.State} {r : w.Run} {v : w.V} {j h : Zp}

/-- A vote gives a key exactly if the book takes it. -/
theorem vote_answered (s : Option w.Run × Bool) (c : w.Ct) :
    (∃ κ : w.K, (whole seeds pk ψ d e (.seed (onGame (.vote r v j h c))) (s, σ)).1 = some (some (some κ))) ↔
      (r, v, j) ∈ ((st pk d σ).book.step Safe (.vote r v j h c)).votes := by
  obtain ⟨a, -, -⟩ := game_call (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e) (x := .vote r v j h c) id σ
  have b : (whole seeds pk ψ d e (.seed (onGame (.vote r v j h c))) (s, σ)).1 =
      some (ends (inside seeds pk ψ d e) (ask (.seed (onGame (.vote r v j h c)))) σ).1 := by
    simp only [whole, joined, front]
    rw [if_neg (by exact id), ends_bind, ends_bind]
    rfl
  rw [b, a]
  change (∃ κ, some (some (@ite _ ((r, v, j) ∈ ((st pk d σ).book.step Safe (.vote r v j h c)).votes) (_) _ _)) = _) ↔ _
  split_ifs with x <;> simp [x]
/-- With the row v of the run r as the one tested row and at most f parties read, a party that has not voted on it is
answered exactly if voters, corrupt and exposed parties number less than T with it. -/
theorem votes_below (s : Option w.Run × Bool) (c : w.Ct) (h1 : (st pk d σ).book.seedTests = ∅)
    (h2 : (st pk d σ).book.tailTests = {(r, v)}) (h3 : (r, v, j) ∉ (st pk d σ).book.votes)
    (h4 : #((fr d).exposedIn (st pk d σ).book.exposedTail r) ≤ w.p.f r.1) :
    (∃ κ : w.K, (whole seeds pk ψ d e (.seed (onGame (.vote r v j h c))) (s, σ)).1 = some (some (some κ))) ↔
      #{i ∈ w.p.committee r.1 | w.p.party r.1 i ∈ (st pk d σ).book.corrupt ∨
        i ∈ (fr d).exposedIn (st pk d σ).book.exposed r ∨ i = j ∨ (r, v, i) ∈ (st pk d σ).book.votes} < w.p.T r.1 := by
  rw [vote_answered, Book.step]
  split_ifs with x
  · refine iff_of_true (by simp [Book.move]) ?_
    have := (x.2 (r, v) (by simp [Book.move, h2])).2
    simpa [Book.move] using this
  · refine iff_of_false h3 fun y => x ⟨by simp [Book.move, h1], fun z hz => ?_⟩
    obtain rfl : z = (r, v) := by simpa [Book.move, h2] using hz
    exact ⟨h4, by simpa [Book.move] using y⟩
/-- Once the phase has gone on with the values a and the named view has a key, a verdict under any label but the
challenge's is the reader's verdict under the true key. -/
theorem verdict_answered (s : Option w.Run × Bool) {θ u a x} (h1 : σ.2.named = some (θ, u))
    (h2 : σ.2.keys.secret = some (some a)) (h3 : secret (Phase.valsOf a u).1 = some x) (l : w.Lb) (b)
    (h4 : ∀ c ∈ σ.2.held, l ≠ c.1) :
    (whole seeds pk ψ d e (.seal (.verdict l b)) (s, σ)).1 =
      Timelock.verdict w.keys.kem e.2.2.2 (w.keys.kem.keyOf (rho (Phase.valsOf a u).2) x) l b := by
  simp only [whole, joined, front, ends_map, ask, ends_call, inside, World.host, KeysOpen.serve, h1, h2, h3, sealAt,
    Timelock.answer, Option.bind_some, Option.join_some, Option.map_some, Option.getD_some]
  exact if_pos fun c hc x => h4 c hc (congrArg Prod.fst x)
end Seed.Witness.EpochReal
