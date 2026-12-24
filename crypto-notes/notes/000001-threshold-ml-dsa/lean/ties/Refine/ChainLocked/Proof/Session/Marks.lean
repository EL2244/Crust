import Refine.ChainLocked.Proof.Base
/-! # The marks of notarize votes, and a share on a head that was read twice -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting Holding Table mark readClaim)
open Refine.RangeKeys (Wide zref)
open Refine.RangeKeys.Spec (zeros)
open Refine.Chain (dig)
variable {S : _root_.Consensus.Suite} {O : Oracles} {R : Relay}

theorem shareRead [Lock] (O) : ShareRead O := by
  intro s h T i view M known x e
  unfold share at e
  have none' {y : Holding} {r} : (plainly y r).1 ≠ some (some x) := by cases r <;> simp [plainly]
  split at e
  · exact (none' e).elim
  rename_i head o hk
  obtain ⟨hk, me⟩ := Option.filter_eq_some_iff.1 hk
  split at e
  · cases e
  rename_i c hc
  dsimp only at e
  by_cases h1 : (tried h (h.finalize O T M o)).1 ≠ (tried (tried h (h.finalize O T M o)).2
      ((tried h (h.finalize O T M o)).2.finalize O T M c.accept)).1
  · rw [if_pos h1] at e; cases e
  rw [if_neg h1] at e
  split at e
  · exact (none' e).elim
  have e1 : (tried h (h.finalize O T M o)).1 = some x := Option.some.inj e
  have e2 := (not_not.1 h1).symm.trans e1
  refine ⟨by simpa using me, _, hk, c, ?_⟩
  rcases f1 : h.finalize O T M o with k | ⟨v, y⟩ <;> rw [f1] at e1 e2 <;> cases e1
  rcases f2 : y.finalize O T M c.accept with k | ⟨v', z⟩ <;> simp only [tried, f2] at e2 <;> cases e2
  exact ⟨y, z, hc, rfl, f2⟩

section
variable [Lock] {h : Holding} {T : Table} {view p : ℕ} {M : Bytes}
theorem notarize_mark (hp : T.terms.place view = .ok p) (hM : T.terms.viewOf M = .ok view) {v y} (e : h.notarize O T M = .ok (v, y)) :
    ∃ l, mark h.first p (Refine.Freshet.Spec.digest O h.tab M) = .ok l ∧ y = { h with first := l } := by
  unfold Holding.notarize Table.placeOf Table.place at e
  by_cases c : (T.entry p).nonce = Refine.Freshet.Spec.noNonce <;>
    simp only [hM, hp, c, if_true, if_false, Bind.bind, Except.bind, pure, Except.pure] at e <;> repeat' split at e
  all_goals simp_all
omit [Lock] in
theorem pass_mark (hp : T.terms.place view = .ok p) {y} (e : h.pass T view = .ok y) :
    ∃ l, mark h.first p Refine.Freshet.Spec.plain = .ok l ∧ y = { h with first := l } := by
  unfold Holding.pass at e
  simp only [hp, Bind.bind, Except.bind, pure, Except.pure] at e
  repeat' split at e
  all_goals simp_all
omit [Lock] in
theorem mark_again {l m : List Bytes} {p v} (e : mark l p v = .ok m) : mark m p v = .ok m := by
  unfold mark at e ⊢
  split at e <;> cases e
  by_cases lt : p < l.length
  · rw [if_neg (by simp [getElem!_pos (l.set p v) p (by simpa using lt)]), List.set_set]
  · rw [List.set_eq_of_length_le (not_lt.1 lt), if_neg ‹_›, List.set_eq_of_length_le (not_lt.1 lt)]
/-- A second computation of a row gives the same row and state. -/
theorem notarize_again {v y} (e : h.notarize O T M = .ok (v, y)) : y.notarize O T M = .ok (v, y) := by
  unfold Holding.notarize at e ⊢
  simp only [Bind.bind, Except.bind, pure, Except.pure] at e
  repeat' split at e
  all_goals cases e
  rename_i on _ p place _ _ parts _ l marked
  simp only [Bind.bind, Except.bind, pure, Except.pure, place, mark_again marked,
    show Holding.on { h with first := l } T = _ from on, show Holding.parts { h with first := l } T p 0 3 = _ from parts]
  rfl
/-- What a call of row can give: a row from notarize, or a plain vote from pass. -/
theorem row_cases {i k} : (∃ v y, h.notarize O T M = .ok (v, y) ∧ row O h T i k view M = (some (some v), y)) ∨
    (∃ y, h.pass T view = .ok y ∧ row O h T i k view M = (some none, y)) ∨ (row O h T i k view M).1 = none := by
  unfold row
  split
  · rcases h.notarize O T M with _ | ⟨v, y⟩
    exacts [.inr (.inr rfl), .inl ⟨v, y, rfl, rfl⟩]
  · rcases h.pass T view with _ | y
    exacts [.inr (.inr rfl), .inr (.inl ⟨y, rfl, rfl⟩)]
end

end Refine.ChainLocked
