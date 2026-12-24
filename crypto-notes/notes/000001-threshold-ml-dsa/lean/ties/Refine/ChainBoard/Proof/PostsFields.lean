import Refine.ChainBoard.Statement
import Refine.Seed.Proof.Log
import Rust.Std.Spec

/-! # Fields behind their lengths -/

namespace Refine.ChainBoard.Proof.Fields
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Rust
open Refine.Seed.Log (frame Short fieldAt within)
open Refine.Seed.Log.Proof (field_of_frame frame_of_field fieldAt_some frame_length nats_lt length_at_spec)

theorem frame_inj {p q r s : List ℕ} (hp : Short p) (hq : Short q) (h : frame p ++ r = frame q ++ s) : p = q ∧ r = s := by
  obtain ⟨a1, a2, a3, -⟩ := field_of_frame (b := frame p ++ r) (a := 0) rfl hp
  obtain ⟨b1, b2, b3, -⟩ := field_of_frame (b := frame p ++ r) (a := 0) h hq
  have e := Option.some.inj (a1.symm.trans b1)
  rw [e] at a2
  rw [(Prod.mk.inj e).2] at a3
  exact ⟨a2.symm.trans b2, a3.symm.trans b3⟩

theorem cancel {ps qs : List (List ℕ)} {rest : List ℕ} (hp : ∀ p ∈ ps, Short p) (hq : ∀ q ∈ qs, Short q)
    (h : ps.flatMap frame ++ rest = qs.flatMap frame) : ∃ qs', qs = ps ++ qs' ∧ rest = qs'.flatMap frame := by
  induction ps generalizing qs with
  | nil => exact ⟨qs, rfl, h⟩
  | cons p ps ih =>
    rcases qs with _ | ⟨q, qs⟩
    · simp [frame] at h
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := frame_inj (hp p (by simp)) (hq q (by simp)) h
    obtain ⟨qs', rfl, e⟩ := ih (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx])) h'
    exact ⟨qs', rfl, e⟩

theorem fields_inj {b : List ℕ} {ps qs} (h : Fields b ps) (h' : Fields b qs) : ps = qs := by
  obtain ⟨qs', rfl, e⟩ := cancel (rest := []) h.1 h'.1 (by rw [List.append_nil, ← h.2, ← h'.2])
  rcases qs' with _ | ⟨q, qs'⟩
  · simp
  · simp [frame] at e

theorem two {b x y : List ℕ} : Fields b [x, y] ↔ Short x ∧ Short y ∧ b = frame x ++ frame y := by
  simp [Fields, and_assoc]

/-- A field stands at place a and ends at place e. -/
def At (b : List ℕ) (a e : ℕ) : Prop :=
  a + 4 ≤ e ∧ e ≤ b.length ∧ Short (within b (a + 4, e)) ∧ (within b (a + 4, e)).length = e - a - 4 ∧
    b.drop a = frame (within b (a + 4, e)) ++ b.drop e
/-- No field stands at place a. -/
def NoneAt (b : List ℕ) (a : ℕ) : Prop := ∀ p rest, Short p → b.drop a ≠ frame p ++ rest

theorem At.unique {b p rest : List ℕ} {a e : ℕ} (h : At b a e) (hp : Short p) (e' : b.drop a = frame p ++ rest) :
    within b (a + 4, e) = p ∧ b.drop e = rest := frame_inj h.2.2.1 hp (h.2.2.2.2.symm.trans e')

theorem of_field {b : List ℕ} {a : ℕ} {x} (hb : ∀ y ∈ b, y < 256) (h : fieldAt b a = some x) : At b a x.2 := by
  obtain ⟨e1, e2, e3⟩ := frame_of_field hb h
  obtain ⟨f1, f2, f3⟩ := fieldAt_some h
  have ex : x = (a + 4, x.2) := Prod.ext f1 rfl
  have := congrArg Prod.snd e3
  unfold At
  rw [← ex]
  exact ⟨by omega, f3, e2, by dsimp only at this; omega, e1⟩

theorem none_of {b : List ℕ} {a : ℕ} (h : fieldAt b a = none) : NoneAt b a := fun _ _ hp e => by
  rw [(field_of_frame e hp).1] at h; cases h

theorem end_spec (b : Slice U8) (a : Usize) : posts.end b a ⦃ r =>
    (r = none ∧ NoneAt (nats b.val) a.val) ∨ ∃ e, r = some e ∧ At (nats b.val) a.val e.val ⦄ := by
  have hl : (nats b.val).length = b.length := by simp [nats]
  unfold posts.end
  step*
  · exact .inl (none_of (by rw [fieldAt, if_neg (by rw [hl]; scalar_tac)]))
  · exact .inl (none_of (by rw [fieldAt, if_neg (by rw [hl]; scalar_tac)]))
  · exact .inl (none_of (by rw [fieldAt, if_neg (by rw [hl, ← len_post]; scalar_tac)]))
  · have := of_field (a := a.val) (nats_lt b.val) (by rw [fieldAt, if_pos (by rw [hl, ← len_post]; scalar_tac)])
    exact .inr ⟨_, rfl, by rw [i7_post, i6_post, len_post]; exact this⟩

theorem push_sized_spec (out : alloc.vec.Vec U8) (b : Slice U8) (h : out.length + 4 + b.length ≤ Usize.max) :
    posts.push_sized out b ⦃ r => nats r.val = nats out.val ++ frame (nats b.val) ∧ r.length = out.length + 4 + b.length ⦄ :=
  Refine.Seed.Log.Proof.push_sized_spec out b h

end Refine.ChainBoard.Proof.Fields
