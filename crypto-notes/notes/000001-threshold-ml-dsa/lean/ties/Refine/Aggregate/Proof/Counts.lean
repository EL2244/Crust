import Common.Threshold.Proof.Simulate
import Common.Tools.Calls
import Refine.Aggregate.Proof.Seeded
import Refine.Aggregate.Statement

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Common
open _root_.Aggregate Aggregate.Form
open Aggregate.Iop.KeyLists (Addr SName Lst tr sName)

theorem streamAt_salt (s : SName) : streamAt (slice (saltFrame s.1)) = none := by
  unfold streamAt
  rw [dif_neg]
  rintro ⟨z, e⟩
  have e' := congrArg (List.take 64) (slice_inj (by rw [matrix_length]; simp) (by rw [saltFrame_length]; have := s.2; omega) e)
  rw [saltFrame_take, matrix_take] at e'
  exact absurd e' (by decide)

variable {F : Fixed Nw} {b : Fips204.Bound} {U : ℕ}
  {o : ((Built.form F b Built.onRequest).Call U ⊕ Addr) ⊕ In → Bool}

theorem fresh_calls (x : Slice U8) (d : Block) : (fresh (F := F) (b := b) (U := U) x d).Calls o 1 := by
  rw [fresh]
  cases source x <;> cases streamAt x <;> cases saltAt x <;> first | exact ⟨Bool.toNat_le _, fun _ => trivial⟩ | trivial

theorem fresh_free (h1 : ∀ c, o (.inr c) = false) (h2 : ∀ a, o (.inl (.inr a)) = false)
    (h3 : ∀ l, o (.inl (.inl (.register l))) = false) (x : Slice U8) (d : Block) :
    (fresh (F := F) (b := b) (U := U) x d).Calls o 0 := by
  rw [fresh]
  cases source x <;> cases streamAt x <;> cases saltAt x <;> first
    | exact ⟨(congrArg Bool.toNat (h1 _)).le, fun _ => trivial⟩ | exact ⟨(congrArg Bool.toNat (h2 _)).le, fun _ => trivial⟩
    | exact ⟨(congrArg Bool.toNat (h3 _)).le, fun _ => trivial⟩ | trivial

theorem fresh_salt (h : ∀ l, o (.inl (.inl (.register l))) = false) (s : SName) (d : Block) :
    (fresh (F := F) (b := b) (U := U) (slice (saltFrame s.1)) d).Calls o 0 := by
  unfold fresh
  rw [source_salt, streamAt_salt]
  cases saltAt (slice (saltFrame s.1)) with
  | none => trivial
  | some z => exact ⟨(congrArg Bool.toNat (h _)).le, fun _ => trivial⟩

variable [Fintype Block]

theorem answer_calls {x : Slice U8} {k : ℕ} (h : ∀ d, (fresh (F := F) (b := b) (U := U) x d).Calls o k) (seen) :
    (answer (F := F) (b := b) (U := U) x seen).Calls o k := by
  unfold answer
  cases seen x with
  | some y => trivial
  | none => exact fun d => (h d).bind_le (fun _ => .pure _ 0) le_rfl

/-- The run of the adversary takes k marked calls for each call that c marks, and the last answer takes m. -/
theorem reader_calls (A : Forger F b U) {c : (Built.form F b Built.onRequest).Call U ⊕ Slice U8 → Bool} {n m : ℕ}
    (hA : ∀ pk, (A pk).Calls c n) (h1 : ∀ x, o (.inl (.inl x)) → c (.inl x))
    (h2 : ∀ x d, (fresh (F := F) (b := b) (U := U) x d).Calls o (c (.inr x)).toNat)
    (h3 : ∀ (s : SName) d, (fresh (F := F) (b := b) (U := U) (slice (saltFrame s.1)) d).Calls o m) (pk s) :
    (reader A pk s).Calls o (n + m) := by
  unfold reader
  refine Prog.Calls.bind (one_mul n ▸ Prog.Calls.serve (k := 1) (fun x seen => ?_) (hA pk) _) fun r => ?_
  · rw [one_mul]
    rcases x with x | x
    · exact ((Prog.Calls.call _).mono (by cases e : o (.inl (.inl x)) <;> simp [h1 x, *])).map
    · exact answer_calls (h2 x) seen
  · refine Prog.Calls.bind_le (answer_calls (fun d => ?_) _) (fun _ => .pure _ 0) le_rfl
    rw [← sName_val _ (by split <;> [omega; simp])]
    exact h3 _ d

theorem reader_hashes (A : Forger F b U) {n : ℕ} (hA : ∀ pk, (A pk).Calls (·.isRight) n) : Hashes (reader A).whole n := by
  intro pk T s
  refine one_mul n ▸ Prog.Calls.via (o := (·.isRight)) (k := 1) (fun x => ?_)
    (reader_calls (m := 0) A hA (fun _ h => Bool.noConfusion h) fresh_calls (fresh_salt fun _ => rfl) pk s)
  rcases x with (x | x) | x
  · exact Prog.Calls.call_zero rfl _
  · trivial
  · exact Prog.Calls.call_one _

theorem reader_reads (A : Forger F b U) {n : ℕ} (hA : ∀ pk, (A pk).Calls (·.isRight) n) :
    (reader A).Reads Built.named n 16129 := fun pk s =>
  ⟨reader_calls (m := 0) A hA (fun _ h => Bool.noConfusion h) fresh_calls (fresh_salt fun _ => rfl) pk s, by
    unfold reader
    refine Leaves.bind (.of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => ?_
    refine Leaves.bind (.of_forall (P := fun _ => True) (fun _ => trivial) _) fun d _ => ?_
    show (Built.named _).length ≤ 16129
    simp only [Built.named, Built.keys, List.length_cons, List.length_map]
    split <;> [omega; simp]⟩

theorem reader_registers (A : Forger F b U) {n c : ℕ} (hA : ∀ pk, (A pk).Calls (·.isRight) n)
    (hc : ∀ pk, (A pk).Calls (· matches .inl (.register _)) c) : (reader A).Registers (c + n + 1) :=
  reader_calls A (fun pk => (hc pk).or (hA pk)) (fun x => by cases x <;> simp) fresh_calls fun _ => fresh_calls _

theorem reader_signs (A : Forger F b U) {m : ℕ} (hm : ∀ pk, (A pk).Calls (· matches .inl (.sign ..)) m) :
    (reader A).Signs m :=
  reader_calls (m := 0) A hm (fun x => by cases x <;> simp) (fresh_free (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    (fresh_salt fun _ => rfl)

end Refine.Aggregate
