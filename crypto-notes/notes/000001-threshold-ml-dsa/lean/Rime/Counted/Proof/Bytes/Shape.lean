import Rime.Counted.Proof.Base
import Rime.Counted.Proof.Bytes.Own
open Rime.Encoding
noncomputable section
set_option maxRecDepth 20000
namespace Rime.Counted.Strings
open Classical Finset Function
open Rime
open Common (Bytes)
open Rime.Encoding (setNo digs wide wraps members le16)
variable {x : Caps} {y : Bytes} {n : ℕ}

def viewSlots (m l : ℕ) : List Slot := [free 64, free 2, (m, fun _ => m % 2 ^ 6 = 0), free l]
def ctSlots (x : Caps) (l : ℕ) : List Slot := [free 64, free l, aSet x x.ρ.t, free (64 * x.ρ.t), free (192 * bits 1 * x.ρ.K)]
def Shaped (x : Caps) (n : ℕ) (y : Bytes) : Prop := (∃ f ∈ forms x n, Framed y f.1 f.2) ∨ (∃ m l, Framed y "rime/keygen/view" (viewSlots m l)) ∨
  (∃ l, Framed y "rime/masked-65/session" (ctSlots x l)) ∨ Framed y "rime/keygen/public" [pubSlot x]
theorem frame_len {s : String} (h : s.length ≤ 26) (ps : List Bytes) : (frame s ps).length = 64 + (ps.map fun v => 8 + v.length).sum := by
  rw [frame_eq, List.length_append, padded_len h, List.length_flatMap]; simp [le64_length]
theorem form_at (k : ℕ) {s fs ps} (e : (forms x n)[k]? = some (s, fs)) (f : Fills ps fs) : Shaped x n (frame s ps) :=
  .inl ⟨_, List.mem_of_getElem? e, ps, f, rfl⟩
theorem flat_len (l : List Key) : (flat l).length = 32 * l.length := Encoding.flat_len _ 32 bytes_length l
theorem cts_len {K : ℕ} {c : Fin K → Bytes} (h : ∀ k, (c k).length = 48) : (List.ofFn c).flatten.length = 48 * K := by
  simp [List.length_flatten, List.map_ofFn, List.sum_ofFn, h, mul_comm]
variable (h : x.ρ ∈ Rime.rows)
include h

theorem shaped_own (s : Shaped x n y) (l : y.length < 2 ^ 64) : ∃ z, x.C.Own z ∧ x.C.code z = y := by
  have key (z : Point x.G) (a : Sized z) (e : input x.C.w z = y) : ∃ z, x.C.Own z ∧ x.C.code z = y := ⟨.h z, ⟨a, e ▸ l⟩, e⟩
  have ses (z : Masked.Point x.ρ x.W) (a : SizedMasked z) (e : inputMasked "rime/masked-65/" z = y) : ∃ z, x.C.Own z ∧ x.C.code z = y :=
    ⟨.s z, ⟨a, show (inputMasked "rime/masked-65/" z).length < _ from e ▸ l⟩, e⟩
  clear l
  rcases s with ⟨f, hf, s⟩ | ⟨m, l, s⟩ | ⟨l, s⟩ | ⟨ps, s, rfl⟩
  · simp only [forms, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Framed, ↓fills_two, fills_free, fills_spelt, ↓fills_zero, ↓fills_byte, fills_set h, fills_party h, fills_try h, fills_nil,
      fills_cons] at s
    · obtain ⟨_, ⟨a, _, rfl, rfl⟩, rfl⟩ := s; exact key (.identity a) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, c, _, rfl, rfl⟩, rfl⟩ := s; exact key (.run a b c) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, _, rfl, rfl⟩, rfl⟩ := s; exact key (.draw a b .nonce) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, _, rfl, rfl⟩, rfl⟩ := s; exact key (.draw a b .role) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, _, rfl, rfl⟩, rfl⟩ := s; exact key (.draw a b .kem) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, _, rfl, rfl⟩, rfl⟩ := s; exact key (.draw a b .sig) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, _, rfl, j, _, rfl, hj, c, _, rfl, rfl⟩, rfl⟩ := s; exact key (.draw a b (.m j c)) hj rfl
    · obtain ⟨_, ⟨a, _, rfl, l, c, rfl⟩, rfl⟩ := s
      obtain ⟨e, u, rfl⟩ := entry_onto (x := x) (l ▸ c); exact key (.entry e) u rfl
    · obtain ⟨_, ⟨a, _, rfl, i, _, rfl, hi, j, _, rfl, hj, c, _, rfl, rfl⟩, rfl⟩ := s; exact key (.round a i j c) ⟨hi, hj⟩ rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, i, _, rfl, hi, j, _, rfl, hj, c, _, rfl, rfl⟩, rfl⟩ := s; exact key (.pair a b i j c) ⟨hi, hj⟩ rfl
    · obtain ⟨_, ⟨a, _, rfl, rfl⟩, rfl⟩ := s; exact key (.pad a) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, v, _, rfl, l, c, rfl⟩, rfl⟩ := s
      obtain ⟨i, -, rfl⟩ := flat_keys (v := v) (k := v.length / 32) (by omega); exact key (.tag a i) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, rfl⟩, rfl⟩ := s; exact key (.give a) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, c, _, rfl, rfl⟩, rfl⟩ := s; exact key (.group a b c) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, i, _, rfl, hi, c, _, rfl, rfl⟩, rfl⟩ := s; exact key (.mac a b i c.bytes) hi rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, rfl⟩, rfl⟩ := s; exact key (.box a b) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, i, _, rfl, hi, v, _, rfl, l, c, rfl⟩, rfl⟩ := s
      obtain ⟨s, t, rfl, u, u'⟩ := split_at v (v.length - 64) (by omega)
      obtain ⟨d, rfl⟩ := of_len (v := t) (n := 64) (by omega); exact key (.certify a i (s, d)) hi rfl
    · obtain ⟨_, ⟨a, _, rfl, rfl⟩, rfl⟩ := s; exact key (.id a) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, c, _, rfl, rfl⟩, rfl⟩ := s; exact key (.piece a b c) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, c, _, rfl, rfl⟩, rfl⟩ := s; exact key (.pieceKey a b c) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, _, rfl, _, rfl, rfl⟩, rfl⟩ := s; exact key (.dealDraw a .coin) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, _, rfl, _, rfl, rfl⟩, rfl⟩ := s; exact key (.dealDraw a .root) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, _, rfl, b, _, rfl, rfl⟩, rfl⟩ := s; exact key (.dealDraw a (.seed b)) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, _, rfl, b, _, rfl, rfl⟩, rfl⟩ := s; exact key (.dealDraw a (.opening b)) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, rfl⟩, rfl⟩ := s; exact key (.rootKey a) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, c, _, rfl, rfl⟩, rfl⟩ := s; exact key (.coin a b c) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, d, _, rfl, v, _, rfl, l, c, rfl⟩, rfl⟩ := s
      obtain ⟨i, -, rfl⟩ := flat_keys (v := v) (k := v.length / 32) (by omega); exact key (.dealDigest a b d i) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, rfl⟩, rfl⟩ := s
      obtain ⟨c, e⟩ := fun_onto (f := B.bytes (n := 32)) (fun _ => of_len) (bytes_length b); exact key (.rho a c) trivial (e ▸ rfl)
    · obtain ⟨_, ⟨a, _, rfl, rfl⟩, rfl⟩ := s; exact key (.pairKey a) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, c, _, rfl, rfl⟩, rfl⟩ := s; exact key (.image a b c) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, rfl⟩, rfl⟩ := s; exact ses (.handle a) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, c, _, rfl, d, _, rfl, rfl⟩, rfl⟩ := s; exact ses (.token a b c d) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, rfl⟩, rfl⟩ := s; exact ses (.nonce a b) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, c, _, rfl, rfl⟩, rfl⟩ := s; exact ses (.coin a b c) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, rfl⟩, rfl⟩ := s; exact ses (.mask a b) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, c, _, rfl, rfl⟩, rfl⟩ := s; exact ses (.commit a b c) trivial rfl
    · obtain ⟨_, ⟨a, _, rfl, b, _, rfl, rfl⟩, rfl⟩ := s
      obtain ⟨c, e⟩ := fun_onto (f := B.bytes (n := 48)) (fun _ => of_len) (bytes_length b)
      exact ses (.challenges a fun k => (c k).bytes) (fun _ => bytes_length _) (by rw [← e, List.flatMap_def, List.map_ofFn]; rfl)
  · simp only [Framed, viewSlots, ↓fills_two, fills_free, fills_nil, fills_cons] at s
    obtain ⟨_, ⟨a, _, rfl, j, _, rfl, hj, v, _, rfl, l, c, d, _, rfl, rfl⟩, rfl⟩ := s
    obtain ⟨i, -, rfl⟩ := digs_onto (v := v) (k := v.length / 64) (by omega); exact key (.view a j i d.bytes) hj rfl
  · simp only [Framed, ctSlots, fills_free, fills_set h, fills_nil] at s
    obtain ⟨_, ⟨a, _, rfl, b, _, rfl, S, _, rfl, c, _, rfl, d, _, rfl, rfl⟩, rfl⟩ := s
    obtain ⟨c', e⟩ := members_onto S.1 (v := c.bytes) (by rw [bytes_length, S.2])
    obtain ⟨d', e'⟩ := wraps_onto (by have := row_small h; omega) (bytes_length d)
    exact ses (.session a b.bytes S c' d') trivial (by rw [← e, ← e']; rfl)
  · obtain ⟨P, a, rfl⟩ := pub_onto h s; exact key (.publicValues P) a rfl
theorem own_shaped {z : Ora x.T} (o : x.C.Own z) (p : ∀ p, z ≠ .h (.description p)) : Shaped x (x.C.code z).length (x.C.code z) := by
  have f := @fills_free; have e := @fills_nil; have w := @fills_spelt; have t := @fills_two
  have s := fun {a b c} => @fills_set x a b c h
  have i := fun {a b} => @fills_party x a b h
  have k := fun {a b} => @fills_try x a b h
  rcases z with z | _ | z | _
  · have a : Sized z := o.1
    cases z with
    | identity => exact form_at 0 rfl (f.2 ⟨_, _, rfl, e.2 rfl⟩)
    | description => exact absurd rfl (p _)
    | other => exact a.elim
    | run => exact form_at 1 rfl (f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩)
    | draw _ _ u => cases u with
      | nonce => exact form_at 2 rfl (f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, w.2 ⟨_, rfl, e.2 rfl⟩⟩⟩)
      | role => exact form_at 3 rfl (f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, w.2 ⟨_, rfl, e.2 rfl⟩⟩⟩)
      | kem => exact form_at 4 rfl (f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, w.2 ⟨_, rfl, e.2 rfl⟩⟩⟩)
      | sig => exact form_at 5 rfl (f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, w.2 ⟨_, rfl, e.2 rfl⟩⟩⟩)
      | m => exact form_at 6 rfl (f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, w.2 ⟨_, rfl, t.2 ⟨_, _, rfl, a, f.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩⟩⟩)
    | entry u =>
      have l : (x.C.code (.h (.entry u))).length - 72 = (entryBytes x.C.w u).length := by
        rw [show x.C.code (.h (.entry u)) = frame _ _ from rfl, frame_len (by decide)]; simp; omega
      exact form_at 7 rfl (fills_cons.2 ⟨_, _, rfl, l.symm, l ▸ entry_fits a, e.2 rfl⟩)
    | round => exact form_at 8 rfl (f.2 ⟨_, _, rfl, t.2 ⟨_, _, rfl, a.1, t.2 ⟨_, _, rfl, a.2, f.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩⟩)
    | view V j l c =>
      exact .inr (.inl ⟨_, c.length, _, f.2 ⟨_, _, rfl, t.2 ⟨_, _, rfl, a, fills_cons.2 ⟨_, _, rfl, rfl, by rw [digs_len]; omega,
        fills_cons.2 ⟨_, _, rfl, rfl, trivial, e.2 rfl⟩⟩⟩⟩, rfl⟩)
    | pair => exact form_at 9 rfl (f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, t.2 ⟨_, _, rfl, a.1, t.2 ⟨_, _, rfl, a.2, f.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩⟩⟩)
    | pad => exact form_at 10 rfl (f.2 ⟨_, _, rfl, e.2 rfl⟩)
    | tag b u =>
      have l : (x.C.code (.h (.tag b u))).length - 144 = (flat u).length := by
        rw [show x.C.code (.h (.tag b u)) = frame _ _ from rfl, frame_len (by decide)]; simp; omega
      exact form_at 11 rfl (f.2 ⟨_, _, rfl, fills_cons.2 ⟨_, _, rfl, l.symm, by rw [l, flat_len]; omega, e.2 rfl⟩⟩)
    | give => exact form_at 12 rfl (f.2 ⟨_, _, rfl, e.2 rfl⟩)
    | group => exact form_at 13 rfl (f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩)
    | publicValues P => exact .inr (.inr (.inr ⟨_, pub_fits h a, rfl⟩))
    | mac b c j u =>
      have l : (x.C.code (.h (.mac b c j u))).length - 194 = u.length := by
        rw [show x.C.code (.h (.mac b c j u)) = frame _ _ from rfl, frame_len (by decide)]; simp; omega
      exact form_at 14 rfl (f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, t.2 ⟨_, _, rfl, a, fills_cons.2 ⟨_, _, rfl, l.symm, trivial, e.2 rfl⟩⟩⟩⟩)
    | box => exact form_at 15 rfl (f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, e.2 rfl⟩⟩)
    | certify b j u =>
      have l : (x.C.code (.h (.certify b j u))).length - 154 = (boxBytes u).length := by
        rw [show x.C.code (.h (.certify b j u)) = frame _ _ from rfl, frame_len (by decide)]; simp; omega
      exact form_at 16 rfl (f.2 ⟨_, _, rfl, t.2 ⟨_, _, rfl, a, fills_cons.2 ⟨_, _, rfl, l.symm, by rw [l]; simp [boxBytes], e.2 rfl⟩⟩⟩)
    | id => exact form_at 17 rfl (f.2 ⟨_, _, rfl, e.2 rfl⟩)
    | piece => exact form_at 18 rfl (f.2 ⟨_, _, rfl, s.2 ⟨_, _, rfl, fills_byte.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩)
    | pieceKey => exact form_at 19 rfl (f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, s.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩)
    | dealDraw _ u => cases u with
      | coin => exact form_at 20 rfl (f.2 ⟨_, _, rfl, w.2 ⟨_, rfl, fills_zero.2 ⟨_, rfl, e.2 rfl⟩⟩⟩)
      | root => exact form_at 21 rfl (f.2 ⟨_, _, rfl, w.2 ⟨_, rfl, fills_zero.2 ⟨_, rfl, e.2 rfl⟩⟩⟩)
      | seed => exact form_at 22 rfl (f.2 ⟨_, _, rfl, w.2 ⟨_, rfl, s.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩)
      | opening => exact form_at 23 rfl (f.2 ⟨_, _, rfl, w.2 ⟨_, rfl, f.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩)
    | rootKey => exact form_at 24 rfl (f.2 ⟨_, _, rfl, e.2 rfl⟩)
    | coin => exact form_at 25 rfl (f.2 ⟨_, _, rfl, i.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩)
    | dealDigest b j j' u =>
      have l : (x.C.code (.h (.dealDigest b j j' u))).length - 164 = (flat u).length := by
        rw [show x.C.code (.h (.dealDigest b j j' u)) = frame "rime/masked-65/dkg/deal" _ from rfl, frame_len (by decide)]; simp; omega
      exact form_at 26 rfl (f.2 ⟨_, _, rfl, i.2 ⟨_, _, rfl, i.2 ⟨_, _, rfl,
        fills_cons.2 ⟨_, _, rfl, l.symm, by rw [l, flat_len]; omega, e.2 rfl⟩⟩⟩⟩)
    | rho => exact form_at 27 rfl (f.2 ⟨_, _, rfl, fills_cons.2 ⟨_, _, rfl, by rw [flat_len, List.length_ofFn], trivial, e.2 rfl⟩⟩)
    | pairKey => exact form_at 28 rfl (f.2 ⟨_, _, rfl, e.2 rfl⟩)
    | image => exact form_at 29 rfl (f.2 ⟨_, _, rfl, i.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩)
  · exact o.elim
  · have a : SizedMasked z := o.1
    cases z with
    | handle => exact form_at 30 rfl (f.2 ⟨_, _, rfl, e.2 rfl⟩)
    | token => exact form_at 31 rfl (f.2 ⟨_, _, rfl, i.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩⟩)
    | nonce => exact form_at 32 rfl (f.2 ⟨_, _, rfl, k.2 ⟨_, _, rfl, e.2 rfl⟩⟩)
    | coin => exact form_at 33 rfl (f.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, k.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩)
    | mask => exact form_at 34 rfl (f.2 ⟨_, _, rfl, k.2 ⟨_, _, rfl, e.2 rfl⟩⟩)
    | commit => exact form_at 35 rfl (f.2 ⟨_, _, rfl, i.2 ⟨_, _, rfl, f.2 ⟨_, _, rfl, e.2 rfl⟩⟩⟩)
    | session g mu S c d => exact .inr (.inr (.inl ⟨mu.length, _, f.2 ⟨_, _, rfl, fills_cons.2 ⟨_, _, rfl, rfl, trivial, s.2 ⟨_, _, rfl,
             fills_cons.2 ⟨_, _, rfl, by rw [members_len, S.2], trivial, fills_cons.2 ⟨_, _, rfl, wraps_len d, trivial, e.2 rfl⟩⟩⟩⟩⟩, rfl⟩))
    | challenges => exact form_at 36 rfl (f.2 ⟨_, _, rfl, fills_cons.2 ⟨_, _, rfl, cts_len a, trivial, e.2 rfl⟩⟩)
  · exact o.elim
end Rime.Counted.Strings
