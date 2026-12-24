import NistP.Small.Rust.Taint
/-! # Programs that leak are refused by the statement, not only by its check -/
namespace NistP.Small.Taint.Leaks
open NistP.Edge

def first' : Code := .load 1 (.get 0)
def toy (c : Code) : Program := ⟨[("f", ⟨2, 2, .seq c (.ret (.num 0))⟩)], []⟩
def t64 : Ty := ⟨64, false, true⟩
/-- A branch, an address, a count of a shift, a comparison and a division on a secret byte, and a copy of it behind the output. -/
def leaks : List Code := [.ite first' .unset .unset, .load 1 (.step 1 t64 (.get 0) first'), .bin .shl t64 (.num 1) first', .bin .eq t64 first' (.num 0), .bin .div t64 first' (.num 3),
  .store 1 (.step 1 t64 (.get 1) (.num 1)) first']
def start (b : UInt8) : Mem := #[⟨#[.byte b, .byte 0], true, 8, none⟩, ⟨#[.byte 0, .byte 0], true, 8, none⟩]
def apart (c : Code) : Bool := match run (toy c) blank 3 "f" (arguments (toy c) 2 2) ⟨#[], start 0, []⟩, run (toy c) blank 3 "f" (arguments (toy c) 2 2) ⟨#[], start 1, []⟩ with
  | some (.ok _, ⟨v, m, s⟩), some (.ok _, ⟨w, k, t⟩) => v == #[] && w == #[] && (s != t || m.cell 1 1 != k.cell 1 1)
  | _, _ => false

theorem refuted {c opens} (h : apart c = true) : ¬ ∀ X, Machine X "fastp_machine" opens → Alike (toy c) X "f" 2 2 1 fun _ => false := fun A => by
  unfold apart at h
  split at h <;> [skip; cases h]
  rename_i a v m s b w k t e1 e2
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  have := A blank (blank_machine _ _) (start 0) (start 1) a b m k s t nofun nofun rfl rfl nofun (runs_iff.2 ⟨3, e1⟩) (runs_iff.2 ⟨3, e2⟩)
  exact h.elim (· this.1) (· (this.2 1 (Nat.le_refl _) (by decide)))

/-- STATUS: each of them fails the first part of `Steady` and `Watched`. -/
theorem leaks_refused (opens) : ∀ c ∈ leaks, ¬ ∀ X, Machine X "fastp_machine" opens → Alike (toy c) X "f" 2 2 1 fun _ => false :=
  fun c hc => refuted (List.all_eq_true.1 (show leaks.all apart = true by decide +kernel) c hc)

end NistP.Small.Taint.Leaks
