import RobustTables.Witness.Rows.CountsList

/-! # The premises on counts are met

The coordinator and cheaters with a bound on their calls for each word have explicit counts together. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p}

/-- Calls of the cheaters on oracles beside `H` and `H₊`, and tests on keys. -/
def PeepTries : X.Peep → Bool | .early _ | .hash _ | .late _ | .probe .. => true | _ => false
/-- For each word the cheaters make at most `c` calls of `H`, `c'` calls of other oracles or tests on keys, and `c''` other calls. -/
def EachWord (Z : X.Cheats) (c c' c'' : ℕ) : Prop := ∀ w s, Law.Calls Sum.isLeft (Z.act w s) c ∧
  Law.Calls (fun | .inr x => PeepTries x | _ => false) (Z.act w s) c' ∧ Law.Calls (fun | .inr x => !PeepTries x | _ => false) (Z.act w s) c''

namespace Counts
attribute [local irreducible] Cost Pays
variable {k : Price}
/-- The cost of a call against the honest holders. -/
def toll (X : Firm p) (k : Price) : Bytes ⊕ X.Move → ℕ | .inl _ => k.u | .inr x => if x.Tries then k.v else k.t
/-- The cost of a call of the cheaters. -/
def glance (X : Firm p) (k : Price) : Bytes ⊕ X.Peep → ℕ | .inl _ => k.u | .inr x => if PeepTries x then k.v else k.t
theorem play_takes (x : X.Move) {a : ℕ} (h : toll X k (.inr x) = a) : Takes (toll X k) (play x) a := h ▸ Cost.call (Sum.inr x)
theorem signers_takes (x : Call p) : Takes (toll X k) (signers (X := X) x) k.t := play_takes _ rfl
theorem peep_takes (fixed x T) : Takes (toll X k) (peep fixed x T) (glance X k x) := by
  rcases x with z | (z | a | y | z | (_ | _ | _ | _) | d | _ | _ | _)
  · exact .map (Cost.call (w := toll X k) (Sum.inl z))
  all_goals first
    | exact .map (play_takes _ rfl)
    | (refine .map ?_; split; exacts [play_takes _ rfl, .pure trivial])
theorem judged_takes (j c) : Takes (toll X k) (judged j c) k.t := by cases c <;> exact play_takes _ rfl
theorem honest_takes (j) (r : X.Round) : Takes (toll X k) (r.honest j) (answers r * k.t) := by
  cases r
  case opens b K =>
    have c₁ := Nat.mul_le_mul_right (k.t + k.t) ((List.length_filter_le (fun a => decide (a ∉ K)) _).trans (attempts_le (X := X) b))
    have c₂ := Nat.mul_le_mul_right k.t ((List.length_filter_le (fun a => decide (a ∈ K)) _).trans (leaves_le (X := X) b j))
    rw [show answers (.opens b K) * k.t = k.t + (X.items b).length * (k.t + k.t) + (X.items b).length * k.t by simp only [answers]; ring, Round.honest]
    refine .step (play_takes _ (a := k.t) rfl) (by omega) fun _ => ?_
    refine .step (.mapM (a := k.t + k.t) (fun _ => .seq (play_takes _ rfl) fun _ => .map (play_takes _ rfl)) _) (by omega) fun _ => ?_
    exact .step (.mapM (a := k.t) (fun _ => .map (play_takes _ rfl)) _) (by omega) fun _ => .pure trivial
  case sums K s => exact .map ((Cost.mapM (a := k.t) (fun _ => .map (play_takes _ rfl)) _).mono (by rw [K.length_toList]; rfl))
  case sign =>
    refine .step (judged_takes ..) (by simp only [answers]; omega) fun _ => ?_
    exact .step (play_takes _ (a := k.t) rfl) (by simp only [answers]; omega) fun _ => .pure trivial
  all_goals first
    | exact play_takes _ (one_mul _).symm
    | exact .map (play_takes _ (one_mul _).symm)
theorem notice_takes (j) (x : X.Notice) : Takes (toll X k) (x.honest j) (follows x * k.t) := by
  cases x
  case ready b =>
    refine (Cost.seq (play_takes _ (a := k.t) rfl) fun _ => .forM (a := k.t) (fun y => ?_) _).mono (by simp only [follows]; ring_nf; rfl)
    cases y
    exacts [.pure trivial, play_takes _ rfl, play_takes _ rfl]
  all_goals exact .map (play_takes _ (one_mul _).symm)
variable {Z : X.Cheats} (hZ : ∀ w s, Takes (glance X k) (Z.act w s) k.c)
include hZ
theorem tell_takes (w N) : Takes (toll X k) (tell Z w N) k.c := .map (.serve (peep_takes _) (hZ _ _) _)
theorem aloud_takes (x N) : Takes (toll X k) (aloud Z x N) (k.t + k.c) :=
  .seq (signers_takes _) fun _ => .step (tell_takes hZ ..) le_rfl fun _ => .pure trivial
theorem naming_takes (y N) : Takes (toll X k) (naming Z y N) (k.c + k.t) :=
  .seq (tell_takes hZ ..) fun _ => .step (play_takes _ rfl) le_rfl fun _ => .pure trivial
theorem making_takes (y N) : Takes (toll X k) (making Z y N) (k.c + (k.t + k.c)) := by
  cases y
  exacts [.seq (tell_takes hZ ..) fun _ => .map (aloud_takes hZ ..), .seq (tell_takes hZ ..) fun _ => .map (aloud_takes hZ ..),
    .map ((aloud_takes hZ ..).mono (Nat.le_add_left ..))]
theorem network_takes (C : Finset p.Party) (x N) : Takes (toll X k) (network C Z x N) (fee X k x) := by
  rcases x with z | (_ | _ | _ | _ | _ | b | _ | ⟨S, r⟩ | ⟨S, x⟩ | ⟨S, c⟩ | _ | _)
  · exact .map (Cost.call (w := toll X k) (Sum.inl z))
  · exact .step (aloud_takes hZ ..) (by simp only [fee]; omega) fun _ => .step (naming_takes hZ ..) (by simp only [fee]; omega) fun _ => .pure trivial
  iterate 4 exact .map (play_takes _ rfl)
  · exact .foldlM (fun _ _ => .step (making_takes hZ ..) (by omega) fun _ => .step (naming_takes hZ ..) (by omega) fun _ => .pure trivial) _ _
  · refine .step (tell_takes hZ ..) (by simp only [fee]; omega) fun _ => ?_
    dsimp only
    split
    exacts [.step (play_takes _ (a := k.t) rfl) (by simp only [fee]; omega) fun _ => .pure trivial, .pure trivial]
  · have e : fee X k (.inr (.round S r)) = p.N * (answers r * k.t) + k.c := by simp only [fee]; ring
    rw [e, network]
    exact .seq (.each fun j => by split; exacts [honest_takes .., .pure trivial]) fun _ => .step (tell_takes hZ ..) le_rfl fun _ => .pure trivial
  · have e : fee X k (.inr (.notice S x)) = p.N * (follows x * k.t) + k.c := by simp only [fee]; ring
    rw [e, network]
    exact .seq ((Cost.forM (fun j => notice_takes ..) _).mono
      (Nat.mul_le_mul_right _ (by simpa using card_le_univ (S \ C)))) fun _ => tell_takes hZ ..
  · have e : fee X k (.inr (.account S c)) = ∑ j, (if j ∈ C then 0 else k.t) + (k.c + ∑ j, if j ∈ C then k.t else 0) := by
      rw [add_left_comm, ← sum_add_distrib, sum_congr rfl fun j _ => show _ = k.t by split <;> omega]
      simp [fee, Price.r]
    rw [e, network]
    refine .seq (.each_sum fun j => ?_) fun _ => .seq (tell_takes hZ ..) fun y => .map (.each_sum fun j => ?_)
    · split
      · next h => rw [if_neg (mem_sdiff.1 h).2]; exact .map (judged_takes ..)
      · exact .pure trivial
    · split
      · next h =>
        rw [if_pos (mem_inter.1 h).2]
        cases y.1 j
        · exact .pure trivial
        · rw [Option.elim_some]; split; exacts [.map (judged_takes ..), .pure trivial]
      · exact .pure trivial
  · exact .step (play_takes _ (a := k.t) rfl) (by simp only [fee]; omega) fun _ => .step (tell_takes hZ ..) (by simp only [fee]; omega) fun _ => .pure trivial
  · exact .map (play_takes _ rfl)
theorem together_takes (C : Finset p.Party) {Q β : ℕ} {next : Books p → Turn p} (hβ : ∀ B b a, next B = .batch b a → (X.items b).length ≤ β) (n : ℕ) :
    Takes (toll X k) (together C Z Q next n) (2 * k.c + 2 * k.t + n * k.turn p.N β) := .serve (network_takes hZ C) (coordinator_takes hβ n) _
end Counts
open Counts

/-- **The counts are met.** Let each batch that the rule names have at most `β` items, and let the cheaters make at most `c`, `c'` and `c''` calls of the three kinds for each
word. In `n` steps they hear at most `2 + n (7 β + 39)` words, and the coordinator adds the other terms. -/
theorem counts_met (C : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (next : Books p → Turn p) (n β c c' c'' : ℕ) (hZ : EachWord Z c c' c'')
    (hβ : ∀ B b a, next B = .batch b a → (X.items b).length ≤ β) :
    (together C Z Q next n).Calls (2 * c + n * ((7 * β + 39) * c + 616)) (2 * c' + n * ((7 * β + 39) * c' + (β * (p.N + 1) ^ 2 + 81 * p.N + 2)))
      (2 * c'' + 2 + n * ((7 * β + 39) * c'' + (β * (9 * p.N + 2) + 39 * p.N + 50))) := by
  have one (k : Price) {o : Bytes ⊕ X.Peep → Bool} {o' : Bytes ⊕ X.Move → Bool} (a : ∀ x, glance X k x ≤ (o x).toNat) (b : ∀ x, (o' x).toNat ≤ toll X k x)
      (h : ∀ w s, Law.Calls o (Z.act w s) k.c) : Law.Calls o' (together C Z Q next n) (2 * k.c + 2 * k.t + n * k.turn p.N β) :=
    Cost.calls.1 ((together_takes (fun w s => (Cost.calls.2 (h w s)).lighter a) C hβ n).lighter b)
  refine ⟨?_, ?_, ?_⟩
  · simpa [Price.turn] using one ⟨c, 1, 0, 0⟩ (by rintro (_ | x) <;> simp [glance]) (by rintro (_ | x) <;> simp [toll]) fun w s => (hZ w s).1
  · simpa [Price.turn] using one ⟨c', 0, 1, 0⟩ (by rintro (_ | x); exacts [le_rfl, by cases e : PeepTries x <;> simp [glance, e]])
      (by rintro (_ | x); exacts [le_rfl, by cases e : x.Tries <;> simp [toll, e]]) fun w s => (hZ w s).2.1
  · simpa [Price.turn] using one ⟨c'', 0, 0, 1⟩ (by rintro (_ | x); exacts [le_rfl, by cases e : PeepTries x <;> simp [glance, e]])
      (by rintro (_ | x); exacts [le_rfl, by cases e : x.Tries <;> simp [toll, e]]) fun w s => (hZ w s).2.2
/-- Cheaters that make at most `c` calls in all for each word make at most `c` of each kind. -/
theorem eachWord_of_all (Z : X.Cheats) (c : ℕ) (h : ∀ w s, Law.Calls (fun _ => true) (Z.act w s) c) : EachWord Z c c c := fun w s =>
  have t (o : Bytes ⊕ X.Peep → Bool) : Law.Calls o (Z.act w s) c := Cost.calls.1 ((Cost.calls.2 (h w s)).lighter fun _ => Bool.toNat_le _)
  ⟨t _, t _, t _⟩
/-- Some cheaters make no call at all. -/
theorem eachWord_met (X : Firm p) : ∃ Z : X.Cheats, ∀ c c' c'', EachWord Z c c' c'' :=
  ⟨⟨Unit, (), fun w _ => pure (match w with
      | .name _ => ({}, 0) | .cover _ => 0 | .pool _ => 0 | .hear .. => () | .settle .. => none | .round .. => fun _ => none | .notice .. => ()
      | .account .. => fun _ => none | .pair .. => (), ())⟩, fun _ _ _ _ _ => ⟨trivial, trivial, trivial⟩⟩
/-- **In numbers.** Among at most 25 holders, with batches of at most 200 items, at most `2^20` calls of each kind for each word and at most `2^30` steps, all three counts are
at most `2^61`. -/
theorem counts_in_numbers (C : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (next : Books p → Turn p) (n : ℕ) (hN : p.N ≤ 25) (hn : n ≤ 2 ^ 30)
    (hZ : EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20)) (hβ : ∀ B b a, next B = .batch b a → (X.items b).length ≤ 200) :
    (together C Z Q next n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61) := by
  obtain ⟨a, b, c⟩ := counts_met C Z Q next n 200 _ _ _ hZ hβ
  have up {o : Bytes ⊕ X.Move → Bool} {x y : ℕ} (h : Law.Calls o (together C Z Q next n) x) (l : x ≤ y) : Law.Calls o (together C Z Q next n) y :=
    Cost.calls.1 ((Cost.calls.2 h).mono l)
  replace a := up a (y := 2 ^ 61) (le_trans (by gcongr) (show 2 * 2 ^ 20 + 2 ^ 30 * ((7 * 200 + 39) * 2 ^ 20 + 616) ≤ _ by norm_num))
  replace b := up b (y := 2 ^ 61)
    (le_trans (by gcongr) (show 2 * 2 ^ 20 + 2 ^ 30 * ((7 * 200 + 39) * 2 ^ 20 + (200 * (25 + 1) ^ 2 + 81 * 25 + 2)) ≤ _ by norm_num))
  replace c := up c (y := 2 ^ 61)
    (le_trans (by gcongr) (show 2 * 2 ^ 20 + 2 + 2 ^ 30 * ((7 * 200 + 39) * 2 ^ 20 + (200 * (9 * 25 + 2) + 39 * 25 + 50)) ≤ _ by norm_num))
  exact ⟨a, b, c⟩

end RobustTables.Witness
