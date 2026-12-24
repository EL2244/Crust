import Refine.MoulinSealedBound.ChosenMoves.Witness.Stores
import Refine.MoulinMajority.Witness.Party
import Refine.MoulinSealedBound.ChosenMoves.Witness.BesideBids
/-! # A run on the code that moves a key beside a chosen key -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.MoulinSealedBound.Keys (upper_above)
open scoped ENNReal
variable {G : Setup} {α : Type}
variable {X : Tables} {e : (z : Spare G) → Spare.Ans G z} {seeds hedge : Party G → Dig} {spare : Party G × Party G → Dig}
open MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen (one)
open MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen.Beside hiding seen after
open MoulinMajority.ByteMove.Hand (zeros)
open MoulinMajority.Moved.ByteMove.Hand (Tri Sit tK tH Kind privateOf)
theorem pieces' {t} (k : Kind t) {i n} (hn : n < takesOf t i) :
    (F t n).length ≤ 8 ∧ ∀ f ∈ F t n, (f.senders t).length ≤ 6 ∧ Form.size (f.piece t).1 ≤ 2 ^ 30 ∧ ¬ (f matches .packed _) := by
  rcases k with rfl | ⟨key, home, rfl⟩
  · have d : ∀ b, Form.size (dealForm tK b) ≤ 2 ^ 30 := by
      have w : tK.width = 2 := by rw [Task.width, dealers, kind.f]; rfl
      simp only [dealForm, w]; decide +kernel
    have hn : n < 27 := hn
    interval_cases n <;> simp [F, MoulinMajority.Moved.ByteMove.Hand.at', Task.rounds, checkRounds, Field.senders, Field.piece, olds, dealers, Seen.Beside.groups, news] <;>
      first | exact ⟨d _, d _⟩ | simp [Form.size, MoulinMajority.width]
  · have dl : (tH key).dealers = (tH key).partyList := rfl
    rw [olds'] at dl
    have d : ∀ b, Form.size (dealForm (tH key) b) ≤ 2 ^ 30 := by
      have w : (tH key).width = 2 := by rw [Task.width, dl, show (tH key).f = 1 by simp only [Task.f, Task.committee, home]; rfl]; rfl
      have e (b) : (tH key).plan.count (tH key) b = (tH ⟨0, 0, 0, 0, 0⟩).plan.count (tH ⟨0, 0, 0, 0, 0⟩) b := by
        cases b <;> rfl
      simp only [dealForm, w, e]; decide +kernel
    have hn : n < 6 := by unfold takesOf at hn; dsimp only at hn; split_ifs at hn <;> omega
    interval_cases n <;> simp [F, MoulinMajority.Moved.ByteMove.Hand.at', Task.rounds, Field.senders, Field.piece, olds', news', dl] <;>
      first | exact ⟨d _, d _⟩ | simp [Form.size, MoulinMajority.width]
theorem private_short' {t} (k : Kind t) (b i) {n} (hn : n < takesOf t i) : (privateOf t (F t n) b (fun _ _ => zeros 1568) i).length < 2 ^ 40 := by
  obtain ⟨a, h⟩ := pieces' k hn
  have flat {β : Type} (l : List β) (u : β → Bytes) (k m : ℕ) (hl : l.length ≤ k) (hu : ∀ x ∈ l, (u x).length ≤ m) : (l.flatMap u).length ≤ k * m := by
    rw [List.length_flatMap]
    exact (List.sum_le_card_nsmul _ m fun y my => by obtain ⟨x, mx, rfl⟩ := List.mem_map.1 my; exact hu x mx).trans (by
      rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ hl)
  refine (flat _ _ 8 (6 * 2 ^ 31) a fun f m => ?_).trans_lt (by norm_num)
  obtain ⟨s, p, k⟩ := h f m
  refine flat _ _ 6 _ (by cases f <;> first | exact (k rfl).elim | exact (List.length_filter_le ..).trans s) fun j _ => ?_
  cases f <;> first | exact (k rfl).elim | (simp only [zeros, List.length_append, List.length_replicate, Byte.pack_length _, List.length_nil, Field.piece] at p ⊢; omega)
theorem open_short' (t p joins) (k : Kind t) (h : Option.isSome joins → t ≠ tK) : Short (G := Tri) (.inr (.open p (encode (partsOf t)) 0 0 joins (roster 0) (roster 1))) := by
  have r : (roster 0).length < 2 ^ 60 ∧ (roster 1).length < 2 ^ 60 := by
    have c (ρ) : #(Tri.members ρ) ≤ 6 := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have a := c 0; have b := c 1
    rw [(lists_roster zero_le_one).2.1, (lists_roster le_rfl).2.1]; omega
  rcases k with rfl | ⟨key, -, rfl⟩
  · exact ⟨by decide +kernel, fun u => (h u rfl).elim, r⟩
  · have e : partsOf (tH key) = partsOf (tH ⟨0, 0, 0, 0, 0⟩) := rfl
    have l : (encode (partsOf (tH ⟨0, 0, 0, 0, 0⟩))).length < 2 ^ 60 := by decide +kernel
    rw [e]
    refine ⟨l, fun _ => ?_, r⟩
    rw [Refine.Moulin.part, Byte.decode_encode _ (l.trans (Nat.pow_lt_pow_right (by decide) (by decide)))]; rfl
theorem feed_short' (t b n j p) (k : Kind t) (hn : n < takesOf t j) : Short (G := Tri) (.inr (.feed p (.reply (replyTo t b n j)))) := by
  show (replyTo ..).length < _
  have a : (common t b n).length < 256 ^ 4 := short k b (fun _ => zeros 64) (fun _ => List.length_replicate) hn
  have q := private_short' k b j hn
  have z : (if n ≤ 1 then [] else zeros 48).length ≤ 48 := by split_ifs <;> simp [zeros]
  have w : (zeros (64 * Seen.Beside.places t)).length ≤ 384 := by rw [zeros, List.length_replicate]; cases t <;> simp [Seen.Beside.places]
  simp only [replyTo, List.length_append, show ∀ x, (le 4 x).length = 4 from fun _ => by simp [le]]
  omega
theorem tri_laid' : Laid Tri := ⟨MoulinMajority.Moved.Witness.trio_ok 2, fun ρ => by
  by_cases h : ρ ≤ 1
  · interval_cases ρ <;> decide
  · rw [show Tri.members ρ = ∅ from eq_empty_of_forall_notMem fun j m => h (by
      have : j.val / 3 = ρ := (mem_filter.1 m).2
      have : j.val < 6 := j.2
      omega)]; simp⟩
theorem beside_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : StoresBeside := fun wide => by
  let r : Rest := let X := Refine.Moulin.Witness.tables; ⟨X.hx, X.ux, X.x128, X.more⟩
  obtain ⟨g, f, l, key, home, s, h⟩ := Seen.Beside.run_with (P := fun x => Short (G := Tri) (.inr x.2) ∧ ∀ p t n s k old new, x.2 = .open p t n s k old new → new = roster 1)
    (fun _ t p joins k u => ⟨open_short' t p joins k u, fun _ _ _ _ _ _ _ e => by cases e; rfl⟩) fun t b n j p k u => ⟨feed_short' t b n j p k u, nofun⟩
  have len (x : Dig) : (kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have suits : Suits Tri kem := ⟨tri_laid', ⟨len, fun ek m _ => by
      by_cases c : ek.getD 1567 0 = 1
      · rw [enc_odd c]; exact List.length_replicate
      · rw [enc_plain c]; exact (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩
  let e : (z : Spare Tri) → Spare.Ans Tri z := fun x => tableAt g f 0 (.inr (.inr x))
  let d₀ : Refine.Moulin.Drawn := fun | .inl z => g z | .inr x => f x
  have t : tab (tablesOf kem r d₀) e = tableAt g f 0 := funext fun z => by rcases z with z | z | z <;> rfl
  have same (l : List (Sit × Bid)) (s : ∀ x ∈ l, Short (G := Tri) (.inr x.2)) (c) (b : Base (tablesOf kem r d₀) e seed 0 0 c) :
      nexts (tablesOf kem r d₀) e seed 0 0 l c = Seen.Beside.after (tableAt g f 0) l c := by
    induction l generalizing c with
    | nil => rfl
    | cons x l ih =>
      refine (ih (fun y m => s y (by simp [m])) _ (next_base wp b (bidding x)).1).trans (Eq.trans ?_ (Seen.Beside.after_cons _ x l c).symm)
      exact congrArg (Seen.Beside.after _ l) ((next_eq b x (s x (by simp))).trans (by rw [t]; rfl))
  have hE : Seen.Beside.Ends key 1 1 one (nexts (tablesOf kem r d₀) e seed 0 0 l (first (tablesOf kem r d₀) seed 0 0)) := by
    rw [same l (fun x m => (s x m).1) _ first_base, show first (tablesOf kem r d₀) seed 0 0 = start from rfl]; exact h
  have kb : Making.keyAt (roster 1) bad = listedKey bad := key_roster bad
  refine ⟨Tri, tablesOf kem r d₀, l, key, 1, 1, one, seed, 0, roster 1, bad, suits, by rw [home]; decide, by decide, corrupt_eq,
    fun u e' => by have := listed_bad; rw [← kb, e'] at this; exact absurd ((Seen.Beside.even u).symm.trans this : (0 : Fin 256) = 1) (by decide), fun x m => (s x m).2, ?_⟩
  obtain ⟨At, Mv, l₁, l₂, all⟩ := parts_at (X := tablesOf kem r d₀) us mk mv suits e seed 0 0
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁⟩ := hE
  have R := follows wp (At := At) (Mv := Mv) l₁ l₂ (fun i n k m => (all i n k m).1) (fun i n k m => (all i n k m).2) l
    (w := ⟨⟨([], ()), Tri.corrupt.toList.map .corrupt⟩, seed, 0, fun _ => {}, false⟩)
    ⟨first_base, by simp [first, ChosenMoves.seen, asRead, RealKem.plain, List.map_map, Function.comp_def], rfl, rfl, rfl, fun _ => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩ fun u => u.elim a₆ a₇
  have back (i k) (u : ∃ r' ∈ ((ChosenMoves.seen (nexts (tablesOf kem r d₀) e seed 0 0 l (first (tablesOf kem r d₀) seed 0 0))).state i).2.records, r'.1 = k) :
      ∃ x ∈ ((ends (tablesOf kem r d₀) l seed 0).bench i).shares, x.1 = k := by
    obtain ⟨r, m, er⟩ := u
    have q := records_eq (R.desks i)
    rw [List.map_map, List.map_map] at q
    obtain ⟨x, m', e'⟩ := List.mem_map.1 (q.symm ▸ (List.mem_map_of_mem (f := fun y : Record Tri => (y.1, y.2.1)) m :) : (r.1, r.2.1) ∈ List.map _ _)
    exact ⟨x, m', (congrArg Prod.fst e').trans er⟩
  exact ⟨R.sound, R.log ▸ a₁, R.log ▸ a₂, R.log ▸ a₃, R.log ▸ a₄, R.log ▸ a₅, fun i u => back i _ (a₈ i u), fun i u => back i _ (a₉ i u),
    by rw [home]; decide, by decide, a₁₀, fun i u k hk => R.log ▸ a₁₁ i u k hk⟩
end Refine.MoulinSealedBound.ChosenMoves
