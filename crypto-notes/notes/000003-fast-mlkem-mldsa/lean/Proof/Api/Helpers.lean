import Proof.Api.Rules
/-! # The functions that the public functions share -/
namespace PQ.Api
open NistP.Edge PQ.Top

variable {A : Program} {X : Outside} {Λ : Leak} {v : Array Val} {m : Mem} {p : Ptr}

theorem ok_write {q l n a} : (m.write q l).ok p n a = m.ok p n a := by
  rw [Bool.eq_iff_iff, Mem.ok_iff, Mem.ok_iff]; simp

theorem room_write {q l n a} : (m.write q l).room p n a = m.room p n a := by
  rw [Bool.eq_iff_iff, Mem.room_iff, Mem.room_iff, ok_write]; simp

theorem ok_push {x n a} (h : m.ok p n a = true) : Mem.ok (m.push x) p n a = true := by
  rw [Mem.ok_iff] at h ⊢
  simp only [Mem.extent_push, Mem.aligned_push, Nat.ne_of_lt h.1, ite_false, Array.size_push]
  exact ⟨by omega, h.2⟩

theorem room_push {x n a} (h : m.room p n a = true) : Mem.room (m.push x) p n a = true := by
  rw [Mem.room_iff] at h ⊢
  exact ⟨ok_push h.1, by rw [Mem.opened_push, ite_eq_right (Nat.ne_of_lt ((Mem.ok_iff ..).1 h.1).1)]; exact h.2⟩

theorem room_new {k al a} (h : al % a = 0) : Mem.room (m.push ⟨.replicate k .unset, true, al, none, 0⟩) ⟨m.size, 0, k, 0⟩ k a = true := by
  simp [Mem.room, Mem.ok, Block.aligned, h]

theorem ok_of_room {n a} (h : m.room p n a = true) : m.ok p n a = true := ((Mem.room_iff ..).1 h).1
theorem blk_lt {n a} (h : m.ok p n a = true) : p.blk < m.size := ((Mem.ok_iff ..).1 h).1

theorem room_less {n k} (h : m.room p n 1 = true) (le : k ≤ n) : m.room p k 1 = true := by
  rw [Mem.room_iff, Mem.ok_iff] at h ⊢; exact ⟨⟨h.1.1, h.1.2.1, by omega, h.1.2.2.2⟩, h.2⟩

theorem write_new {l} (h : p.blk = m.size) : m.write p l = m := by
  apply Array.ext_getElem?; intro i
  rw [Mem.getElem?_write]
  by_cases e : i = p.blk
  · rw [Array.getElem?_eq_none (by omega)]; rfl
  · simp [e]

theorem read_written {l n a} (h : m.ok p n a = true) (len : l.length = n) : (m.write p l).read p n = l := by
  rw [Mem.ok_iff] at h
  refine List.ext_getElem (by simp [len]) fun i a b => ?_
  simp only [Mem.read, List.getElem_map, List.getElem_range, Mem.cell_write]
  rw [ite_eq_left ⟨trivial, by omega, by omega, by omega⟩]; simp [b]

theorem decode_le {c} (h : c < 2 ^ 32) : decode (bytes (le 4 c)) = some (.int c) := by
  rw [decode_bytes, unle_le, Nat.mod_eq_of_lt h]

def traceCpu (n : Nat) (p : Ptr) : List Event := [.touch n 0 4, .touch n 0 4, .touch p.blk p.off 4, .word 4, .call "cpu_in" []]

variable (H : ∀ e ∈ helpers, A.funcs.lookup e.1 = some e.2)
include H

theorem ev_cpu {c} (ok : m.ok p 4 1 = true) (r : m.read p 4 = bytes (le 4 c)) (hc : c < 2 ^ 32) :
    Ev A X Λ (.call "cpu_in" [.ptr p]) v m (.ok [.int c]) v m (traceCpu m.size p) := by
  have ne := Nat.ne_of_lt (blk_lt ok)
  have := Ev.inside (X := X) (Λ := Λ) (v := v) (m := m) (args := [.ptr p]) (H _ (.head _)) rfl (by decide)
    (.scope ev_num (by simp) (.seq (ev_copy (c := le 4 c) (ev_get rfl nofun) (ev_get rfl nofun) ne.symm (room_new rfl) (ok_push ok)
      (by rw [Mem.read_push_ne _ _ _ _ ne, r])) (ev_ret (ev_load (w := .int c) (ev_get rfl nofun) (by rw [ok_write]; exact ok_of_room (room_new rfl))
      (by rw [read_written (ok_of_room (room_new (a := 1) (Nat.mod_one _))) (by simp), decode_le hc]))))) rfl
  rw [Mem.shrink_write, Mem.shrink_push _ _ _ (Nat.le_refl _), Mem.shrink_size, write_new rfl, Mem.shrink_size] at this
  exact this

def traceWipe (p : Ptr) (n : Nat) : List Event := [.touch p.blk p.off n, .call "fastpq_edge_wipe_portable" []]

theorem ev_wipe {n} (ok : m.room p n 1 = true) :
    Ev A X Λ (.call "fastpq_edge_wipe_portable" [.ptr p, .int n]) v m (.ok [.unset]) v (m.write p (.replicate n (.byte 0))) (traceWipe p n) := by
  have := Ev.inside (X := X) (Λ := Λ) (v := v) (m := m) (args := [.ptr p, .int n]) (H _ (.tail _ (.tail _ (.head _)))) rfl (by decide)
    (.seq (ev_fill (ev_get (by simp) nofun) (ev_get (by simp) nofun) ok) (ev_get (a := .ptr p) (by simp) nofun)) rfl
  rw [Mem.shrink_of_le _ _ (by simp)] at this
  exact this

def traceClear (n k : Nat) : List Event := [.touch n 0 (1024 * k), .word (1024 * k), .call "fastpq_edge_clear_portable" []]

theorem ev_clear {k} (hk : k < 2 ^ 32) : Ev A X Λ (.call "fastpq_edge_clear_portable" [.int k]) v m (.ok [.unset]) v m (traceClear m.size k) := by
  have size {w m} (h : w[0]? = some (.int k)) : Ev A X Λ (.code (kib 0)) w m (.ok [.int (1024 * k)]) w m [] :=
    ev_bin ev_num (ev_get h nofun) (by simp [Op.eval, Ty.fit, Ty.pat, Ty.val, u64]; omega)
  have := Ev.inside (X := X) (Λ := Λ) (v := v) (m := m) (args := [.int k]) (H _ (.tail _ (.tail _ (.tail _ (.head _))))) rfl (by decide)
    (.seq (ev_set (ev_one (e := .ok _) rfl (size (by simp)) rfl) (by simp))
      (.seq (ev_fill (ev_get rfl nofun) (size rfl) (room_new (Nat.mod_one _))) (ev_get (a := .ptr ⟨m.size, 0, 1024 * k, 0⟩) rfl nofun))) rfl
  rw [Mem.shrink_write, Mem.shrink_push _ _ _ (Nat.le_refl _), Mem.shrink_size, write_new rfl] at this
  exact this

def traceSeal (b : Nat) (p : Ptr) (n res : Nat) : List Event :=
  (if res = 0 then traceWipe p n else [.touch p.blk p.off 4, .touch b 0 4]) ++
    [.turn (res != 0), .touch b 0 4, .touch b 0 4, .touch b 0 4, .word 4, .call "seal" []]

theorem ev_seal {n c res} (ok : m.room p n 1 = true) (four : 4 ≤ n) (hc : c < 2 ^ 32) :
    Ev A X Λ (.call "seal" [.ptr p, .int n, .int c, .int res]) v m (.ok [.unset]) v
      (m.write p (if res = 0 then .replicate n (.byte 0) else bytes (le 4 (c ||| 2 ^ 31)))) (traceSeal m.size p n res) := by
  have ne := Nat.ne_of_lt (blk_lt (ok_of_room ok))
  let q : Ptr := ⟨m.size, 0, 4, 0⟩
  let w := ([Val.ptr p, .int n, .int c, .int res].toArray ++ Array.replicate 1 Val.unset).setIfInBounds 4 (.ptr q)
  let m0 : Mem := m.push ⟨.replicate 4 .unset, true, 4, none, 0⟩
  let m2 := (m0.write q (bytes (le 4 c))).write q (bytes (le 4 (c ||| 2 ^ 31)))
  have new {a} (h : 4 % a = 0) : m0.room q 4 a = true := room_new h
  have old : m2.room p n 1 = true := by rw [room_write, room_write]; exact room_push ok
  have last : ∃ x, Ev A X Λ (.code (if res != 0 then .copy false (.get 0) (.get 4) (.num 4) else calling "fastpq_edge_wipe_portable" [.get 0, .get 1])) w m2
      (.ok [x]) w (m2.write p (if res = 0 then .replicate n (.byte 0) else bytes (le 4 (c ||| 2 ^ 31))))
      (if res = 0 then traceWipe p n else [.touch p.blk p.off 4, .touch m.size 0 4]) := by
    by_cases e : res = 0
    · subst e
      exact ⟨_, traced (ev_call (ev_cons (ev_get (a := .ptr p) rfl nofun) (ev_cons (ev_get (a := .int n) rfl nofun) .nil)) (by simp) (ev_wipe H old)) (by simp)⟩
    · simp only [bne_iff_ne, ne_eq, e, not_false_eq_true, ite_true, ite_false]
      exact ⟨_, ev_copy (q := q) (ev_get rfl nofun) (ev_get rfl nofun) ne (room_less old four) (by rw [ok_write, ok_write]; exact ok_of_room (new rfl))
        (read_written (a := 1) (by rw [ok_write]; exact ok_of_room (new rfl)) (by simp))⟩
  obtain ⟨x, last⟩ := last
  have := Ev.inside (X := X) (Λ := Λ) (v := v) (m := m) (args := [.ptr p, .int n, .int c, .int res]) (H _ (.tail _ (.head _))) rfl (by decide)
    (.scope ev_num (by simp) (.seq (ev_store (p := q) (x := c) (ev_get rfl nofun) (ev_get rfl nofun) (new rfl))
      (.seq (ev_store (p := q) (x := c ||| 2 ^ 31) (ev_get rfl nofun) (ev_bin (ev_load (p := q) (w := .int c) (ev_get rfl nofun) (by rw [ok_write]; exact ok_of_room (new rfl))
        (by rw [read_written (ok_of_room (new (a := 1) rfl)) (by simp), decode_le hc])) ev_num rfl) (by rw [room_write]; exact new rfl))
        (ev_ite (ev_get rfl nofun) last)))) rfl
  simp only [m2, m0, Mem.shrink_write, Mem.shrink_push _ _ _ (Nat.le_refl _), Mem.shrink_size, write_new (p := q) rfl] at this
  exact traced this (by simp [traceSeal, q, Op.shows])

end PQ.Api
