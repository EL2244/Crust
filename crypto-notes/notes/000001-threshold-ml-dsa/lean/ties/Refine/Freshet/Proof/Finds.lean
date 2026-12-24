import Refine.Freshet.Statement.Progress
import Refine.Freshet.Proof.Table
import Refine.Freshet.Proof.Progress.Open
import Refine.Freshet.Proof.Finds.Search
/-! # T true shares give a finalization, and the work of a call is bounded -/
noncomputable section
namespace Refine.Freshet
open Common Rust Spec Classical Found
open Refine.RangeKeys.Spec (inner pack)

theorem decodes : Decodes := fun x y d p hn hx hl hp he =>
  nearest_finds x y d p hn hx hl (by omega) hp (by rwa [card_range _ _ fun _ => decide_eq_true_iff.symm])

namespace Found
/-- The count of turns, for each number of parties and of voters. -/
theorem turns_le : ∀ n < 129, 4 ≤ n → ∀ all < n + 1, let s : Setting := ⟨n⟩; let g := all + s.degree + 1 - 2 * s.t
    let groups := if g < 2 then all else (all - s.t - 1) / (g - 1)
    0 < g → groups * ((all + groups - 1) / groups).choose g ≤ 3876 := by decide +kernel

variable [Lock] {O : Oracles} {k : Task} {y x : Shares} {P : List ℕ} {good : ℕ → Prop} {p : Polynomial Fq} {round : ℕ}
/-- What each turn keeps, and how many turns decode. -/
theorem loop_same (ok : k.T.s.Ok) (c : Prop) (b : Try → Prop) {_ : ∀ r, Decidable (c ∧ b r)} (K : ℕ → List ℕ) (w : ℕ → Fq) (L : List ℕ)
    (r : Try) (hr : Same k y r.x) : let r' := L.foldl (fun r j => if c ∧ b r then r.x.attempt k (K j) w else r) r
    Same k y r'.x ∧ r'.x.decodings ≤ r.x.decodings + L.length ∧ (¬ c → r' = r) := by
  induction L generalizing r with
  | nil => exact ⟨hr, le_rfl, fun _ => rfl⟩
  | cons a L ih =>
    rw [List.foldl_cons, List.length_cons]
    split
    · obtain ⟨h1, h2, -⟩ := ih _ (attempt_same (kept := K a) (w := w) ok hr)
      have := (attempt_counts (x := r.x) (k := k) (kept := K a) (w := w)).1
      exact ⟨h1, by omega, fun n => (n (And.left ‹_›)).elim⟩
    · obtain ⟨h1, h2, h3⟩ := ih _ hr
      exact ⟨h1, by omega, h3⟩
theorem guess_same (ok : k.T.s.Ok) (hx : Same k y x) : Same k y (x.guess O k round P).x := by
  unfold Shares.guess
  exact (loop_same ok _ _ _ _ _ _ (attempt_same ok hx)).1
theorem guess_counts (ok : k.T.s.Ok) (hP : P.length ≤ k.T.s.n) : (x.guess O k round P).x.decodings ≤ x.decodings + 3877 := by
  have few := turns_le k.T.s.n (by have := ok.2; omega) ok.1 P.length (by omega)
  unfold Shares.guess
  dsimp only at few ⊢
  by_cases c : 0 < P.length + k.T.s.degree + 1 - 2 * k.T.s.t
  · refine (loop_same ok _ _ _ _ _ _ (attempt_same ok Same.rfl)).2.1.trans ?_
    rw [List.length_range, card_choices]
    exact (Nat.add_le_add attempt_counts.1 (few c)).trans_eq (add_assoc ..)
  · rw [(loop_same ok _ _ _ _ _ _ (attempt_same ok Same.rfl)).2.2 c]
    exact attempt_counts.1.trans (by omega)

/-- The mixed values of a round. -/
def blended (O : Oracles) (k : Task) (y : Shares) (round : ℕ) (P : List ℕ) (i : ℕ) : Fq := inner y.values[i - 1]! (valsG O "freshet/private" (k.coins ++ y.dig ++ le 1 round ++
  (y.inClear k.T.s).flatMap fun i => le 1 i ++ pack y.values[i - 1]!) 0 (k.T.s.width + P.length))
/-- One mix reaches what a turn reaches that decodes to the good voters. -/
theorem guess_reaches (h : Scene k y P good (blended O k y round P) p) (hx : Same k y x) {goal : Try → Prop}
    (made : ∀ r : Try, r.made ≠ none → goal r)
    (hit : ∀ x kept, Same k y x → y.decode k.T.s kept (blended O k y round P) = (y.inClear k.T.s).filter good →
      goal (x.attempt k kept (blended O k y round P)))
    (stay : ∀ (r : Try) kept, r.made = none → goal r → goal (r.x.attempt k kept (blended O k y round P))) :
    goal (x.guess O k round P) := by
  have := h.split
  have := h.many
  unfold Shares.guess
  dsimp only
  rw [hx.dig, hx.inClear, hx.values]
  refine h.loop_reaches made hit stay _ _ _ _ (attempt_same h.ok hx) ?_
  rcases (P.length + k.T.s.degree + 1 - 2 * k.T.s.t).eq_zero_or_pos with e | e
  · refine .inl (hit _ _ hx (h.decode_few (List.take_sublist _ _).subperm ?_))
    rw [e, Nat.sub_zero, List.take_length]
    omega
  · exact or_iff_not_imp_right.2 fun b => hit _ _ hx
      (h.decode_many (not_le.1 fun l => b ⟨by rwa [attempt_fit, hx.decode], e, h.exists_turn _ rfl e rfl⟩))
/-- A mix that parts the good voters from the others ends at a signature. -/
theorem guess_finds (h : Scene k y P good (blended O k y round P) p) (hx : Same k y x) (sg : Signs k y good)
    (hy : ∀ J ∈ y.failed, ∃ i ∈ J, ¬ good i) : (x.guess O k round P).made ≠ none :=
  guess_reaches h hx (goal := (·.made ≠ none)) (fun _ => id) (fun _ _ => h.attempt_finds sg hy) fun _ _ a b => (b a).elim
/-- Each mix ends at a signature or meets T voters. -/
theorem guess_meets (h : Scene k y P good (blended O k y round P) p) :
    (y.guess O k round P).made ≠ none ∨ y.met < (y.guess O k round P).x.met := by
  refine guess_reaches h Same.rfl (goal := fun r => r.made ≠ none ∨ y.met < r.x.met) (fun _ => .inl) (fun x kept hx e => .inr ?_)
    fun r kept a b => .inr ?_
  · have := hx.met
    rw [attempt_counts.2, hx.decode, e, if_neg (not_lt.2 h.fit_many)]
    omega
  · have := b.resolve_left (not_not.2 a)
    rw [attempt_counts.2]
    omega

/-- The plan is short for all refusals. -/
theorem plan_le {s : Setting} (hs : s.Ok) (x : Tally) : (x.plan O s).length ≤ (s.f + 1) / 2 + 1 := by
  obtain ⟨-, -, -, -, hn, -⟩ := hs.sizes
  let R (i j : Fin s.n) := x.Refuses O (i + 1) (j + 1)
  let W : Finset (Fin s.n) := Finset.univ.filter fun i => x.Has (i + 1)
  have k := QuorumLock.trims (R := R) (T := s.t) s.n W (QuorumLock.card_le _)
  have lp := QuorumLock.loops (R := R) (T := s.t) (ρ := s.f / 2 + 1) s.n (QuorumLock.trim R s.t s.n W) (QuorumLock.card_le _)
  have room := QuorumLock.card_le (QuorumLock.trim R s.t s.n W)
  rw [Tally.plan, List.length_map]
  rcases _root_.QuorumLock.Opening.loop_len lp k.2 with h | h
  exacts [h.trans (by omega), Nat.le_of_add_le_add_right (b := s.t + (s.f / 2 + 1)) ((Nat.add_assoc ..).ge.trans (h.trans (by omega)))]
end Found

theorem finds [Lock] (O : Oracles) : Finds O := by
  intro x₀ T o coins order ch p z ok s x P y right d h1 h2 h3 h4 h5 hb hv hc hP hd hz hs many hf ⟨round, hr, part⟩
  have range (i) (hi : i ∈ P) := ranked_parties hb hi
  have fold := uncover_fold (O := O) (s := s) P x
  have clear := inClear_perm (O := O) (ranked_nodup x order) range hc hP
  let k : Task := ⟨T, o.salt, ch, coins⟩
  have emix (r i) : blended O k y r P i = inner y.values[i - 1]! (d r) := by rw [blended, show y.dig = x.dig from fold.1]
  have sg : Signs k y fun i => y.values[i - 1]! = right i := fun J hn hl hJ => by
    rw [Shares.sign, response_eq hn hl hd hz fun i hi => have a := range i (clear.subset (hJ i hi).1)
      ⟨⟨a.1, a.2.trans ok.2⟩, (hJ i hi).2⟩]
    simpa [Option.isSome_iff_ne_none] using hs
  have scene : Scene k y P (fun i => y.values[i - 1]! = right i) (blended O k y round P) (mixed p s.width (d round)) := {
    ok, range, clear, degree := mixed_degree hd .., many := by convert many
    lies i hi := by
      rw [mixed_eval, emix]
      exact ⟨fun e => not_not.1 fun c => part i hi c e.symm, fun e => by rw [e]⟩ }
  have meets := guess_meets (O := O) (k := k) (y := y) (P := P) (round := 0) (p := mixed p s.width (d 0))
    (good := fun i => (mixed p s.width (d 0)).eval (i : Fq) = blended O k y 0 P i) {
    ok, range, clear, degree := mixed_degree hd .., lies _ _ := Iff.rfl
    many := many.trans (List.Sublist.length_le (List.monotone_filter_right _ fun i hi => by
      simp only [decide_eq_true_eq] at hi ⊢
      rw [mixed_eval, emix, hi])) }
  have hf' : ∀ J ∈ y.failed, ∃ i ∈ J, ¬ y.values[i - 1]! = right i := by rw [show y.failed = x.failed from fold.2.1]; exact hf
  have made : (if (y.guess O k 0 P).made = none ∧ y.met < (y.guess O k 0 P).x.met then (y.guess O k 0 P).x.guess O k 1 P
      else y.guess O k 0 P).made ≠ none := by
    obtain rfl | rfl : round = 0 ∨ round = 1 := by omega
    · have := guess_finds scene Same.rfl sg hf'
      rwa [if_neg fun c => this c.1]
    · split
      · exact guess_finds scene (guess_same ok Same.rfl) sg hf'
      · rename_i c
        exact fun e => c ⟨e, meets.resolve_left (not_not.2 e)⟩
  unfold Shares.assemble
  dsimp only
  rw [if_neg (by simp [h1, h2, x]), if_neg h3, h4]
  dsimp only
  rw [if_neg h5]
  split
  · rfl
  rw [uncover_twice _ _ x fun i hi => by have := range i hi; omega]
  split
  · rfl
  · exact (made ‹_›).elim

theorem bounded [Lock] (O : Oracles) : Bounded O := by
  intro x₀ T o coins order ok _ hb
  let x : Shares := { x₀ with tally := x₀.tally.open O T.s order }
  have tests : x.tally.tests ≤ x₀.tally.tests + (T.s.f + 1) / 2 + 2 :=
    (Progress.open_tests _ order).trans (by have := plan_le (O := O) ok x₀.tally; omega)
  have stay : x.decodings ≤ x₀.decodings + 2 * 3877 ∧ x.tally.tests ≤ x₀.tally.tests + (T.s.f + 1) / 2 + 2 ∧
      ∀ J ∈ x.failed, J ∉ x₀.failed → ∃ ch ∈ (o.challenge O T).toOption, J.length = T.s.degree + 1 ∧
        x.sign ⟨T, o.salt, ch, coins⟩ J = none := ⟨Nat.le_add_right .., tests, fun _ a b => (b a).elim⟩
  unfold Shares.assemble
  dsimp only
  split
  · exact ⟨Nat.le_add_right .., by dsimp only; omega, fun _ a b => (b a).elim⟩
  split
  · exact stay
  split
  · exact stay
  rename_i ch hch
  split
  · exact stay
  let k : Task := ⟨T, o.salt, ch, coins⟩
  let P := x.ranked O T.s order
  have hP : P.length ≤ k.T.s.n := ranked_length ((congrArg _ (Progress.open_keeps _ order).2.2).trans hb) order
  let x₁ := (P.take (T.s.degree + 1)).foldl (Shares.uncover O T.s) x
  have c₁ : x₁.tally = x.tally ∧ x₁.decodings = x₀.decodings := uncover_counts ..
  have f₁ : x₁.failed = x₀.failed := (uncover_fold ..).2.1
  split
  · exact ⟨c₁.2.le.trans (Nat.le_add_right ..), (congrArg _ c₁.1).trans_le tests, fun _ a b => (b (f₁ ▸ a)).elim⟩
  let y := P.foldl (Shares.uncover O T.s) x₁
  have c₂ : y.tally = x₁.tally ∧ y.decodings = x₁.decodings := uncover_counts ..
  have f₂ : y.failed = x₁.failed := (uncover_fold ..).2.1
  have ends (z : Shares) (r : Try) (e : r = if (y.guess O k 0 P).made = none ∧ y.met < (y.guess O k 0 P).x.met then
      (y.guess O k 0 P).x.guess O k 1 P else y.guess O k 0 P) (h1 : z.decodings = r.x.decodings) (h2 : z.tally = r.x.tally)
      (h3 : z.failed = r.x.failed) (h4 : z.values = r.x.values) :
      z.decodings ≤ x₀.decodings + 2 * 3877 ∧ z.tally.tests ≤ x₀.tally.tests + (T.s.f + 1) / 2 + 2 ∧
      ∀ J ∈ z.failed, J ∉ x₀.failed → ∃ ch ∈ (o.challenge O T).toOption, J.length = T.s.degree + 1 ∧
        z.sign ⟨T, o.salt, ch, coins⟩ J = none := by
    have first := guess_counts (O := O) (x := y) (round := 0) ok hP
    have second := guess_counts (O := O) (x := (y.guess O k 0 P).x) (round := 1) ok hP
    have ⟨same, count⟩ : Same k y r.x ∧ r.x.decodings ≤ y.decodings + 2 * 3877 := by
      rw [e]
      split
      exacts [⟨guess_same ok (guess_same ok Same.rfl), by omega⟩, ⟨guess_same ok Same.rfl, by omega⟩]
    refine ⟨by omega, by rw [h2, same.tally, c₂.1, c₁.1]; exact tests, fun J a b => ?_⟩
    obtain ⟨-, -, l, no⟩ := (same.failed J (h3 ▸ a)).resolve_left (by rwa [f₂, f₁])
    exact ⟨ch, by rw [hch]; rfl, l, (sign_congr (h4.trans same.values) J).trans no⟩
  split <;> exact ends _ _ rfl rfl rfl rfl rfl

end Refine.Freshet
