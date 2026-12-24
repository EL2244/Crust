import LargeFew.Proof.Plan
import LargeTables.Proof.Signer.Ruled.Top

/-! # Each call of the adversary names one pair of seeds and a list at most -/
noncomputable section
namespace LargeFew.Ideal
open Common Common.KeyOnly Function Classical
open LargeTables.Signer.Ruled (only_bind only_call only_map only_each only_mapM)
open LargeTables.Signer.Counting (elim_of ite_of)
variable {p : Profile} {α β : Type} {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ}

variable (p) in
abbrev Asked := Seeds p × Listing p
/-- The pair that a call of H₊ names. -/
def pairOf : Bytes ⊕ Ask p → Option (Asked p) | .inr (.plus e l _) => some (e, l) | _ => none
/-- The pair of the call, if it is not in S. -/
def fresh (x : Bytes ⊕ Ask p) (S : List (Asked p)) : List (Asked p) := ((pairOf x).filter (· ∉ S)).toList
/-- On each path the calls name at most n pairs outside S. -/
def Names : Code p α → List (Asked p) → ℕ → Prop
  | .ret _, _, _ => True
  | .draw q k, S, n => ∀ b ∈ q.support, Names (k b) S n
  | .ask x k, S, n => (fresh x S).length ≤ n ∧ ∀ r, Names (k r) (fresh x S ++ S) (n - (fresh x S).length)
theorem Names.mono {c : Code p α} {S n n'} (h : Names c S n) (le : n ≤ n') : Names c S n' := by
  induction c generalizing S n n' with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) le
  | ask x k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (by omega)⟩
/-- The call names no pair but z. -/
def On (z : Option (Asked p)) (x : Bytes ⊕ Ask p) : Prop := ∀ y ∈ pairOf x, z = some y
theorem names_old {z} {c : Code p α} {f : α → Code p β} {n} (h : Only (On z) c) (hf : ∀ a S, Names (f a) S n) {S} (hz : ∀ y ∈ z, y ∈ S) :
    Names (c >>= f) S n := by
  induction c with
  | ret a => exact hf a S
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have e : fresh x S = [] := by
      unfold fresh
      cases e : pairOf x with
      | none => rfl
      | some y => simp [hz y (h.1 y e)]
    refine ⟨by simp [e], fun r => ?_⟩
    rw [e]; exact ih r (h.2 r)
theorem names_new {z} {c : Code p α} {f : α → Code p β} {n} (h : Only (On z) c) (hf : ∀ a S, Names (f a) S n) (S) : Names (c >>= f) S (n + 1) := by
  induction c with
  | ret a => exact (hf a S).mono (Nat.le_succ n)
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    by_cases e : fresh x S = []
    · refine ⟨by simp [e], fun r => ?_⟩
      rw [e]; exact ih r (h.2 r)
    · obtain ⟨y, hy, e⟩ : ∃ y, pairOf x = some y ∧ fresh x S = [y] := by
        unfold fresh at e ⊢
        cases e' : pairOf x with
        | none => simp [e'] at e
        | some y => exact ⟨y, rfl, by by_cases m : y ∈ S <;> simp_all⟩
      refine ⟨by simp [e], fun r => ?_⟩
      rw [e]
      exact names_old (h.2 r) hf fun y' hz => by rw [h.1 y hy] at hz; cases hz; exact List.mem_cons_self

theorem only_pick (k l e i) : Only (On (some (e, l))) (pick (p := p) k l e i) := by
  have hh (x) : Only (On (some (e, l))) (hash (p := p) x) := only_call nofun
  unfold pick
  refine only_bind (only_call (by rintro _ ⟨⟩; rfl)) fun y => only_bind (only_bind (hh _) fun _ => only_bind (hh _) fun _ => trivial) fun mu => ?_
  exact only_bind (only_each fun _ => only_bind (hh _) fun _ => only_bind (hh _) fun _ => trivial) fun _ => trivial
theorem step_on (gate : Prop) (x : Call p) (B : Book p) : ∃ z, Only (On z) (Book.step C Cs Q gate x B) := by
  have v {y : Ask p} (h : pairOf (.inr y) = none) {γ : Type} (f : y.Reply → γ) : Only (On none) (f <$> vault y) :=
    only_map _ (only_call fun _ e => by rw [h] at e; cases e)
  unfold Book.step
  split
  swap
  · refine ⟨none, ?_⟩
    split
    · split_ifs; exacts [trivial, v rfl _]
    · trivial
  rename_i k _
  cases x with
  | nonce | kit => refine ⟨none, ?_⟩; simp only [Book.act]; split_ifs; exacts [trivial, v rfl _]
  | commit => refine ⟨none, ?_⟩; simp only [Book.act]; split_ifs; exacts [v rfl _, trivial]
  | plus e l i => exact ⟨some (e, l), only_map _ (only_call (by rintro _ ⟨⟩; rfl))⟩
  | list => refine ⟨none, ?_⟩; simp only [Book.act]; split_ifs; exacts [v rfl _, v rfl _, v rfl _, trivial]
  | step j n numbers count said =>
    simp only [Book.act]
    cases B.lists j n with
    | none => exact ⟨none, trivial⟩
    | some o =>
      simp only [Option.elim_some]
      split
      · rename_i e _
        exact ⟨some (e, o.list), ite_of (P := Only _) (only_bind (only_mapM (only_pick k _ _) _) fun _ => ite_of (P := Only _) trivial trivial) trivial⟩
      · exact ⟨none, trivial⟩
  | number n i π =>
    refine ⟨none, ?_⟩
    simp only [Book.act]
    exact elim_of (P := Only _) trivial fun r => ite_of (P := Only _) (v rfl _) trivial
  | ask w =>
    refine ⟨none, ?_⟩
    simp only [Book.act]
    exact elim_of (P := Only _) trivial fun r => elim_of (P := Only _) trivial fun y => ite_of (P := Only _) (v rfl _) trivial
  | _ => exact ⟨none, trivial⟩
theorem names_around {A : Adversary p α} {m : ℕ} (hA : Law.Calls Sum.isRight A m) : Names (around C Cs Q A) [] m := by
  unfold around
  suffices ∀ (B : Book p) S, Names (A.serve _ B) S m from this _ _
  induction A generalizing m with
  | ret a => exact fun _ _ => trivial
  | draw q f ih => exact fun B S b hb => ih b (hA b hb) B S
  | ask x f ih =>
    intro B S
    rcases x with x | x
    · exact ⟨Nat.zero_le _, fun r => ih r (hA.2 r) B _⟩
    · obtain ⟨z, hz⟩ := step_on (C := C) (Cs := Cs) (Q := Q) (B.Lets C x) x B
      have one : 1 ≤ m := hA.1
      exact (names_new (only_map _ hz) (fun r S => ih r.1 (hA.2 r.1) r.2 S) S).mono (by show m - 1 + 1 ≤ m; omega)

end LargeFew.Ideal
