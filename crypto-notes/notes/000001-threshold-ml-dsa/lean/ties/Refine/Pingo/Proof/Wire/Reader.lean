import Refine.Pingo.Statement.Wire
import Refine.Pingo.Proof.Field
/-! # The reader -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open wire

theorem branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = ok (.Continue x) := rfl
theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
theorem residual_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- The three ends of a read: a value, bytes that the test refuses, and too few bytes. -/
theorem Read.cases {α β : Type} {R : α → β → Prop} {n keep r s x r'} (h : Read R n keep r s x r') : r'.b = r.b ∧
    ((∃ a y, n ≤ s.length ∧ keep (s.take n) = some y ∧ x = .Ok a ∧ R a y ∧ Left r' (s.drop n)) ∨
      (n ≤ s.length ∧ keep (s.take n) = none ∧ x = .Err .Malformed ∧ Left r' (s.drop n)) ∨
      (s.length < n ∧ x = .Err .Malformed ∧ r' = r)) := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i c
    cases e : keep (s.take n) with
    | none =>
      rw [e] at h2
      cases x with
      | Ok a => exact h2.1.elim
      | Err a => cases (show a = _ from h2.1); exact .inr (.inl ⟨c, rfl, rfl, h2.2⟩)
    | some y =>
      rw [e] at h2
      cases x with
      | Ok a => exact .inl ⟨a, y, c, rfl, rfl, h2.1, h2.2⟩
      | Err a => exact h2.1.elim
  · exact .inr (.inr ⟨by omega, h2⟩)
theorem Read.ok {α β : Type} {R : α → β → Prop} {n keep r s a y r'} (hb : r'.b = r.b) (c : n ≤ s.length) (e : keep (s.take n) = some y)
    (h : R a y) (l : Left r' (s.drop n)) : Read R n keep r s (.Ok a) r' := ⟨hb, by rw [if_pos c, e]; exact ⟨h, l⟩⟩
theorem Read.refused {α β : Type} {R : α → β → Prop} {n keep r s r'} (hb : r'.b = r.b) (c : n ≤ s.length) (e : keep (s.take n) = none)
    (l : Left r' (s.drop n)) : Read R n keep r s (.Err .Malformed) r' := ⟨hb, by rw [if_pos c, e]; exact ⟨rfl, l⟩⟩
theorem Read.short {α β : Type} {R : α → β → Prop} {n keep r s} (c : s.length < n) : Read R n keep r s (.Err .Malformed) r :=
  ⟨rfl, by rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩⟩

theorem reader_new_spec (b : Slice U8) : Reader.new b ⦃ r => r.b = b ∧ Left r (bytes b.val) ⦄ := by
  simp only [Reader.new, spec_ok, Left]
  exact ⟨trivial, by simp, by simp⟩

theorem take_spec {r s} (h : Left r s) (n : Usize) :
    Reader.take r n ⦃ x r' => Read (fun a b => bytes a.val = b) n.val some r s x r' ⦄ := by
  obtain ⟨h1, rfl⟩ := h
  have big : r.b.val.length ≤ Usize.max := by scalar_tac
  unfold Reader.take
  step as ⟨i, hi⟩
  have hl : ((bytes r.b.val).drop r.at.val).length = i.val := by simp [hi]
  split
  · rename_i c
    exact (spec_ok _).2 (Read.short (by scalar_tac))
  · rename_i c
    step as ⟨j, hj⟩
    step as ⟨x, hx1, hx2⟩
    step as ⟨k, hk⟩
    refine Read.ok rfl (by scalar_tac) rfl ?_ ⟨by scalar_tac, ?_⟩
    · rw [hx1, List.slice, bytes_take, bytes_drop, show j.val - r.at.val = n.val by omega]
    · simp [hk]

theorem array_spec {r s} (h : Left r s) (N : Usize) :
    Reader.array N r ⦃ x r' => Read (fun a b => bytes a.val = b) N.val some r s x r' ⦄ := by
  unfold Reader.array
  step as ⟨t, back, ht, hback⟩
  step with take_spec h as ⟨x, r', hx⟩
  obtain ⟨hb, ⟨a, y, c, e, rfl, h2, l⟩ | ⟨-, e, -⟩ | ⟨c, rfl, rfl⟩⟩ := hx.cases
  · simp only [branch_ok, bind_tc_ok]
    cases e
    have hl : a.length = N.val := by have := congrArg List.length h2; simpa [c] using this
    step as ⟨u, hu⟩
    refine Read.ok hb c rfl ?_ l
    rw [← h2, hback, hu]; simp [hl]
  · cases e
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Read.short c

theorem number_spec' {r s} (h : Left r s) : Reader.number r ⦃ x r' => Read (fun a b => a.val = b) 2 (some ∘ number) r s x r' ⦄ := by
  unfold Reader.number
  step with array_spec h as ⟨x, r', hx⟩
  obtain ⟨hb, ⟨a, y, c, e, rfl, h2, l⟩ | ⟨-, e, -⟩ | ⟨c, rfl, rfl⟩⟩ := hx.cases
  · simp only [branch_ok, bind_tc_ok, lift, spec_ok]
    cases e
    exact Read.ok hb c rfl (by rw [U16.cast_Usize_val_eq, u16_from_le, h2]) l
  · cases e
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Read.short c

/-- A score: a number below 2^13. -/
def getScore (b : Bytes) : Option ℕ := if number b < 2 ^ 13 then some (number b) else none
theorem score_spec {r s} (h : Left r s) : Reader.score r ⦃ x r' => Read (fun a b => a.val = b) 2 getScore r s x r' ⦄ := by
  unfold Reader.score
  step with number_spec' h as ⟨x, r', hx⟩
  obtain ⟨hb, ⟨a, y, c, e, rfl, h2, l⟩ | ⟨-, e, -⟩ | ⟨c, rfl, rfl⟩⟩ := hx.cases
  · simp only [branch_ok, bind_tc_ok]
    cases e
    have k : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
    have w : 13 < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
    step as ⟨i, hi⟩
    rw [k, Nat.shiftRight_eq_div_pow, h2] at hi
    split
    · rename_i z
      have z : number (s.take 2) < 2 ^ 13 := by have : i.val = 0 := by scalar_tac
                                                omega
      simp only [lift, bind_tc_ok, spec_ok]
      refine Read.ok (keep := getScore) hb c (if_pos z) ?_ l
      rw [UScalar.cast_val_eq, h2]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)
    · rename_i z
      have z : ¬ number (s.take 2) < 2 ^ 13 := by have : i.val ≠ 0 := by scalar_tac
                                                  omega
      exact (spec_ok _).2 (Read.refused (keep := getScore) hb c (if_neg z) l)
  · cases e
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Read.short c

theorem field_spec' {r s} (h : Left r s) : Reader.field r ⦃ x r' => Read Is 32 getF r s x r' ⦄ := by
  unfold Reader.field
  step with array_spec h as ⟨x, r', hx⟩
  obtain ⟨hb, ⟨a, y, c, e, rfl, h2, l⟩ | ⟨-, e, -⟩ | ⟨c, rfl, rfl⟩⟩ := hx.cases
  · simp only [branch_ok, bind_tc_ok]
    cases e
    step as ⟨o, ho, hc⟩
    rw [h2] at ho
    cases o with
    | none => exact (spec_ok _).2 (Read.refused hb c ho.symm l)
    | some v => exact (spec_ok _).2 (Read.ok hb c ho.symm ⟨hc v rfl, rfl⟩ l)
  · cases e
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact Read.short c

theorem done_spec {r s} (h : Left r s) : Reader.done r ⦃ x => x = if s = [] then .Ok () else .Err .Malformed ⦄ := by
  obtain ⟨h1, rfl⟩ := h
  unfold Reader.done
  dsimp only
  split
  · rename_i c
    rw [spec_ok, if_pos (List.drop_eq_nil_of_le (by simp; scalar_tac))]
  · rename_i c
    rw [spec_ok, if_neg]
    rw [List.drop_eq_nil_iff]; simp; scalar_tac

end Refine.Pingo
