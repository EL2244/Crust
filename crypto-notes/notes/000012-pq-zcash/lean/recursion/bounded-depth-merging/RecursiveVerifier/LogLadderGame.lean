import RecursiveVerifier.RankLadder
/-! The ladder over logs: at rank r the answers are those that a good log names. -/
namespace RecursiveVerifier
open List
variable {Ob Nm Lg : Type} (rk : Nm → Nat) (Kid : Ob → Nm → Prop) (Know : Nat → Lg → Prop) (Held : Lg → Nm → Prop) (Named : Lg → Ob → Nm → Prop) (n : Nat) (G : List Ob → Prop)
variable {rk Kid Know Held Named n G} {Acc : Nm → Prop} {Opens : Ob → Nm → Prop} {Ok : Ob → Prop}
variable (rk Know Held Named G Acc) (kids : Ob → List Nm) (BadEvent : Ob → Nm → Prop)
/-- no choice: ALL children are named. Every name of rank r has a named object, and for ANY such objects: a bad event, or the lower names and all children are accepted and the ladder goes on -/
def All : Nat → List Nm → List Ob → Prop
  | 0, _, l => G l
  | r + 1, N, l => ∀ D, Know r D → (∀ a ∈ N, rk a = r → Held D a) → (∀ a ∈ N, rk a = r → ∃ x, Named D x a) ∧ ∀ xs : List Ob, (∀ x ∈ xs, ∃ a ∈ N, rk a = r ∧ Named D x a) → (∀ a ∈ N, rk a = r → ∃ x ∈ xs, Named D x a) →
      let M := N.filter (rk · < r) ++ xs.flatMap kids; (∃ x ∈ xs, ∃ a ∈ N, BadEvent x a) ∨ (∀ b ∈ M, Acc b ∧ rk b < r) ∧ All r M (l ++ xs)
variable {rk Know Held Named G Acc kids BadEvent}
theorem Lad.all (h : ∀ D a, Know (rk a) D → Acc a → Held D a → ∃ x, Opens x a ∧ Named D x a ∧ Ok x) (g : ∀ D x a, Acc a → Named D x a → Opens x a ∧ Ok x ∧ (BadEvent x a ∨ ∀ b ∈ kids x, Acc b ∧ rk b < rk a))
    (e : ∀ x b, Kid x b → b ∈ kids x) : ∀ {r N l}, (∀ a ∈ N, Acc a) → (∀ x ∈ l, Ok x) → Lad rk Acc Opens Kid n (fun l => (∀ x ∈ l, Ok x) → G l) r N l → All rk Know Held Named G Acc kids BadEvent r N l
  | 0, _, _, _, o, k => k o
  | r + 1, N, l, a, o, k => fun D w u => ⟨fun y m z => (h D y (z ▸ w) (a y m) (u y m z)).imp fun _ p => p.2.1, fun xs p q => Classical.or_iff_not_imp_left.2 fun ne => by
    obtain ⟨M, -, m2, m3⟩ := k xs fun y m z => let ⟨x, i, j⟩ := q y m z; ⟨x, i, (g D x y (a y m) j).1⟩
    have t : ∀ b ∈ N.filter (rk · < r) ++ xs.flatMap kids, Acc b ∧ rk b < r := forall_mem_append.2 ⟨fun b m => have m := mem_filter.1 m; ⟨a b m.1, of_decide_eq_true m.2⟩, fun b m =>
      let ⟨x, i, j⟩ := mem_flatMap.1 m; let ⟨y, c, z, v⟩ := p x i; z ▸ ((g D x y (a y c) v).2.2.resolve_left fun f => ne ⟨x, i, y, c, f⟩) b j⟩
    exact ⟨t, Lad.all h g e (fun b m => (t b m).1) (forall_mem_append.2 ⟨o, fun x i => let ⟨y, c, _, v⟩ := p x i; (g D x y (a y c) v).2.1⟩) (m3.more fun b m => mem_append.2
      ((m2 b m).2.2.imp (fun i => mem_filter.2 ⟨i, decide_eq_true (m2 b m).2.1⟩) fun ⟨x, i, j⟩ => mem_flatMap.2 ⟨x, i, e x b j⟩))⟩⟩
end RecursiveVerifier
