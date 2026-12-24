import Aggregate.Flat.Proof.Hashed.Live3Front
import Aggregate.Flat.Proof.Hashed.Live3Open
import Aggregate.Registered.Proof.CompleteJoin
open Aggregate.Iop Aggregate.Iop.Fields Aggregate.Registered

/-! # Survival run by run for the whole check of category 3 -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Inner Aggregate.Flat Aggregate.Hashed
open Aggregate.Iop.Fields (K E4)

/-- **The runs of category 3.** For valid signatures and their digest, a witness table whose rows of tree 1 the check
reads, and some prover passes each run of the whole check, commitments by rows, with chance at least `oddsQ` of its
grinding value. -/
def Flat3Runs : Prop := Honestly fun T x => ∀ y ∈ systems.lookup (byte x).val,
  let S := digestOf y T #x.signers (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0) x.ct
  ∃ (a : Tab K) (rw : ℕ → ℕ → List Word), Witness S (y.slot a) ∧ On y.group (range (y.cols S.s)) a ∧
    (∀ r, (rw 0 r).length = y.cols S.s) ∧
    (∀ r t, t < y.cols S.s → Fields.word ((rw 0 r).getD t 0) = Iop.enc y.group.logMsg (a t) (cm r)) ∧
    SurvQ (F := whole) (y.trees S.s) (fun _ => True) (Iop.after (first nine five S) (rest y S)) rw
      ((firstGrinds nine five S).map oddsQ ++ ((secondGrinds S.toPub).map oddsQ ++ (openGrinds y).map oddsQ))

theorem flat3Runs : Flat3Runs := Flat.slots.mono fun T x ⟨hx, z, h1, h2, h3, h4, h5⟩ y hy => by
  intro S
  have hm := mem_of_lookup hy
  obtain ⟨b1, b2⟩ := byte_facts hx hy
  obtain ⟨c1, c2, c3⟩ := (by decide +kernel : ∀ x ∈ systems,
    (x.2.n, x.2.r) ∈ [(6, 5), (8, 6), (10, 7)] ∧ x.2.lo ≤ x.2.n ∧ x.2.spare = if x.2.spare ≠ 0 then 10 else 0) _ hm
  have sl : S.slots = #x.signers + y.spare := by
    show _ + (if decide (y.spare ≠ 0) = true then 10 else 0) = _
    simp only [decide_eq_true_eq]; exact congrArg _ c3.symm
  have sl' : x.slots = #x.signers + y.spare := by
    rw [Shown.slots, b2]; simp only [decide_eq_true_eq]; exact congrArg _ c3.symm
  have p : 0 < 2 ^ y.lo := by positivity
  let a : Tab K := fun c k => if c < y.cols #x.signers ∧ k < 2 ^ (y.lo + 13) then
    Fields.word (z (k % 2 ^ y.lo + 2 ^ y.lo * c) (k / 2 ^ y.lo)).toNat else 0
  have e : y.slot a = z := funext₂ fun j i => by
    rw [Sys.slot]
    split_ifs with hi
    swap
    · exact (h2 j i (by omega)).symm
    have lt := Nat.mod_lt j p
    have k : j % 2 ^ y.lo + 2 ^ y.lo * i < 2 ^ (y.lo + 13) :=
      calc _ < 2 ^ y.lo * (i + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ 2 ^ y.lo * 2 ^ 13 := Nat.mul_le_mul_left _ hi
        _ = _ := (pow_add _ _ _).symm
    by_cases c : j / 2 ^ y.lo < y.cols #x.signers
    · simp only [a, if_pos (And.intro c k), Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_add_div,
        Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt lt, zero_add]
      exact BoolProof.ofNat_wordNat _
    · have := Nat.lt_mul_div_succ (#x.signers + y.spare + 2 ^ y.lo - 1) p
      have := Nat.mul_le_mul_left (2 ^ y.lo) (not_lt.1 c)
      have := Nat.mod_add_div j (2 ^ y.lo)
      simp only [a, if_neg fun h : _ ∧ _ => c h.1]
      rw [Sys.cols, Nat.mul_succ] at *
      rw [h4 j (by omega)]
      exact word_zero
  have wit : Witness S (y.slot a) := by
    rw [e]
    have eS : S = x.data T (y.n, y.r, []) := by rw [Shown.data, b2]; rfl
    rw [eS]
    exact ⟨fun j hj => ⟨(h1 j hj).1, (h1 j hj).2 _⟩, h5 _⟩
  have on : On y.group (range (y.cols S.s)) a := fun c k h => if_neg fun g =>
    h.elim (fun n => n (mem_range.2 g.1)) fun n => n.not_gt g.2
  have ne : a ≠ 0 := fun h0 => not_check_zero (by
    have := (h1 0 (card_pos.2 hx.2.1)).1
    rwa [← e, h0, show y.slot 0 0 = 0 from funext fun i => by
      rw [Sys.slot]
      split_ifs
      exacts [word_zero, rfl]] at this)
  have ok : Fits S y := ⟨⟨c1, card_pos.2 hx.2.1, sl.trans_le b1⟩, rfl, c2, sl⟩
  have fr := frontRuns S y a ok wit (fun j _ i _ => by rw [e]; exact h2 j _ (by omega)) fun j hj => by rw [e]; exact h3 j hj
  let f : Tab K := fun r c => Iop.enc y.group.logMsg (a c) (cm r)
  let rw : ℕ → ℕ → List Word := fun i r => if i = 0 then (List.range (y.cols S.s)).map fun t => toWord (f r t) else []
  refine ⟨a, rw, wit, on, fun r => by simp [rw], fun r t ht => by simp [rw, List.getD_eq_getElem?_getD, ht, word_toWord]; rfl, ?_⟩
  exact sq_after (fun c hc => sq_after (fun pc hpc => openRuns _ hm S.s b1 a f pc rw _ on ne (fun _ _ _ _ => rfl)
    (fun r t ht => by
      show (if (0 : ℕ) = 0 then algebraMap K E4 (Fields.word ((rw 0 r).getD t 0)) else _) = _
      rw [if_pos rfl]
      simp [rw, List.getD_eq_getElem?_getD, mem_range.1 ht, word_toWord]) hpc)
    (fr.2 c hc.1 hc.2.1 hc.2.2)) fr.1

end Aggregate.Flat3
