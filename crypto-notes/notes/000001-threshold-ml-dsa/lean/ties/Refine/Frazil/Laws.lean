import Refine.Frazil.Statement.Levers
import Refine.SeedEngine.Laws.Places
import Rust.FrazilRun.Funs
/-! # The lanes of the batch builder -/
namespace Refine.Frazil.Laws
open Aeneas Aeneas.Std Result Rust frazil Refine.SeedEngine.Laws Refine.Frazil.Chained
open frazil.batch (Builder)
open seed_engine.program (Wire Public Program Form)

/-- Lane l of a wire or a public vector a has the value v in y, if the record x, u is true of the program. -/
def Reads (x u y : ℕ → ℕ → Bit) (c : Builder) (a : Usize) (l : ℕ) (v : Bit) : Prop := TrueOf x u c.program → y a.val l = v
/-- The builder of a batch meets InLanes on each record in the clear, also on programs that are marked as refused. -/
def Lanes [Ext] : Prop := ∀ x u, ∃ Keeps, Tables.InLanes Builder.Insts.FrazilTablesLeversLanesPublicWire (Reads x u x) (Reads x u u) Keeps

variable {x u : ℕ → ℕ → Bit}
theorem run_at {α β} (f : α → ℕ) (g : α → ℕ → β) (s : List α) (k y) (hy : y ∈ s[k]?) (i) (hi : i < f y) :
    (s.flatMap fun y => (List.range (f y)).map (g y))[((s.take k).map f).sum + i]? = some (g y i) := by
  induction s generalizing k with
  | nil => simp at hy
  | cons a s ih =>
    cases k with
    | zero => obtain rfl : a = y := by simpa using hy
              simp [List.getElem?_append_left, hi]
    | succ k => simpa [List.getElem?_append_right, add_assoc] using ih k (by simpa using hy)
theorem keeps {c d : Builder} {p : Prop} (h : TrueOf x u d.program → TrueOf x u c.program ∧ p) :
    (∀ b l v, Reads x u x c b l v → Reads x u x d b l v) ∧ ∀ e l v, Reads x u u c e l v → Reads x u u d e l v :=
  ⟨fun _ _ _ a g => a (h g).1, fun _ _ _ a g => a (h g).1⟩

theorem lanes [Ext] : Lanes := fun x u => by
  refine ⟨_, fun _ _ => .rfl, fun c s one ⟨w, d⟩ e => ?_, fun c s y ⟨w, d⟩ e => ?_, fun c s ⟨w, d⟩ e => ?_, fun c a ⟨w, d⟩ e => ?_,
    fun c a p ⟨w, d⟩ e => ?_⟩
  · obtain ⟨_, e, rfl⟩ := wraps e
    obtain ⟨_, a, h⟩ := (calls _ _).2.2.2.2.1 _ _ e
    refine ⟨keeps h.true, fun l v hv g => ?_⟩
    rw [(h.true g).2 l _ rfl, a, show s.val.map (x ·.val l) = v by
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]; exact hv.imp fun _ _ k => k (h.true g).1]
    cases one <;> simp [Tables.bit]
  · obtain ⟨_, e, rfl⟩ := wraps e
    have h := ((places _ _ _ _ rfl).1 _ e).true (x := x) (u := u) rfl
    refine ⟨keeps h, fun l v z hv hz g => ?_⟩
    have sum : s.val.map (fun a => x a.1.val l * x a.2.val l) = v.map fun a => a.1 * a.2 := by
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hv.imp fun _ _ k => by rw [k.1 (h g).1, k.2 (h g).1]
    have := ((h g).2 l).symm
    cases hz with
    | none => simpa [sum] using this
    | some k => simpa [sum, k (h g).1] using this
  · obtain ⟨_, e, rfl⟩ := wraps e
    obtain ⟨_, a, h⟩ := (calls _ _).2.2.2.2.2 _ e
    exact ⟨keeps h.true, fun k y hy i hi v hv g => (h.true g).2 _ _ (by
      rw [gate, a, ← hv (h.true g).1]; exact run_at (·.2.2.val) _ _ k y hy i hi)⟩
  · obtain ⟨_, e, rfl⟩ := wraps (m := Program.open c.program ⟨.new _, some a, none⟩ c.all 0#usize) (by simpa [Form.impl.linear,
      Builder.Insts.FrazilTablesLeversLanesPublicWire.open] using e)
    have h := ((places _ _ _ _ rfl).2 _ e).true (x := x) (u := u) rfl
    exact ⟨keeps h, fun l v hv g => by simpa [hv (h g).1] using ((h g).2 l).symm⟩
  · obtain ⟨_, e, rfl⟩ := wraps e
    have h := ((calls _ _).2.2.1 _ _ e).true (x := x) (u := u)
    exact ⟨keeps h, fun l v w hv hw g => by rw [(h g).2 l _ rfl, hv (h g).1, hw (h g).1]⟩

end Refine.Frazil.Laws
