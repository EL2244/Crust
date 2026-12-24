import Sylvanite.Proof.Math.Passwords.HardenStraySend
/-!
Helpers for the invariant of the thief's game under fixed functions: the predicates `IsX` and `OpenedOk`, and lemmas
on reading records and on `idxOf?`.
-/
namespace Sylvanite.Pw.Harden.Stray
open Final Final.Uc Sylvanite.Comp

variable {f : Bytes → Block} {F : ℕ → Bytes → Bytes → Bytes} {hard : Stretch → Bytes → Bytes → Bytes}
  {shape : Bytes → Option Shape} {rates : Rate × Rate}

variable (f) in
def IsX (pw : Option (PMF Bytes × Bytes)) (x : Bytes) : Prop := ∃ d ∈ pw, x = hashF f num(digestBytes) "input" [d.2]
theorem IsX.eq {pw x y} (h : IsX f pw x) (h' : IsX f pw y) : x = y := by
  obtain ⟨d, a, rfl⟩ := h; obtain ⟨d', a', rfl⟩ := h'; cases Option.mem_unique a a'; rfl

variable (f) in
def OpenedOk (pw : Option (PMF Bytes × Bytes)) (o : Opened) : Prop :=
  o.handle.length = 32 ∧ o.secret.length = 32 ∧ ∀ x ∈ o.stale, IsX f pw x

theorem read_bytes {r : Record} {b} (h : r.bytes = .ok b) (hh : r.handle.length = 32) (ok : r.stretch.ok)
    (he : r.envelope.length = num(64 + digestBytes)) : Record.read.all b = .ok r := by
  unfold Record.bytes at h
  cases e : put8 r.kref with
  | error _ => rw [e] at h; cases h
  | ok y =>
    rw [e] at h; cases h
    rw [Parser.all_eq_ok, Record.read]
    simp only [List.cons_append, List.append_assoc]
    rw [Parser.bind_of_ok (num_byte _ _), if_neg (by decide)]
    rw [Parser.bind_of_ok (field8_eq_ok.2 ⟨y, e, rfl⟩), Parser.bind_of_ok (take_append hh _),
      Parser.bind_of_ok (Stretch.read_eq_ok.2 ⟨ok, rfl⟩),
      Parser.bind_of_ok (take_eq_ok.2 ⟨he, (List.append_nil _).symm⟩)]
    rfl

theorem read_handle {b r} (h : Record.read.all b = .ok r) : r.handle.length = 32 := by
  simp only [Parser.all_eq_ok, Record.read, Parser.bind_eq_ok] at h
  obtain ⟨v, _, -, h⟩ := h
  split_ifs at h
  · simp [Parser.bind_eq_ok] at h
  · simp only [Parser.bind_eq_ok, take_eq_ok, Parser.pure_apply, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, -, _, _, ⟨l, -⟩, _, _, -, _, _, -, rfl, -⟩ := h
    exact l

theorem idx_append {l : List (Option Bytes)} {a i} (h : l.idxOf? a = some i) (l') : (l ++ l').idxOf? a = some i := by
  simp [List.idxOf?, List.findIdx?_append] at h ⊢; simp [h]

end Sylvanite.Pw.Harden.Stray
