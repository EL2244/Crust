import Small.Bridge.KitMem
import Small.X64
import Small.A64
/-! What the small machine reads is listed, and what it knows of the last comparison. -/
namespace Small.Bridge
open Isa Isa.Core Machine

theorem _root_.Small.X64.of_listed {i m} (h : X64.of i = some m) : listed i = true := by
  obtain ⟨mn, ops, k, z, p, e, v, o⟩ := i
  unfold X64.of at h
  split at h
  · next m' q =>
    cases q
    obtain ⟨rfl, h⟩ := Option.ite_none_right_eq_some.1 h
    unfold X64.scalar at h
    split at h <;> first | rfl | cases h
  · next m' q =>
    cases q
    obtain ⟨⟨rfl, -⟩, h⟩ := Option.ite_none_right_eq_some.1 h
    unfold X64.vector at h
    split at h
    iterate 8 rfl
    · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
      obtain ⟨_, h, -⟩ := Option.map_eq_some_iff.1 h
      unfold X64.packed at h
      split at h <;> first | rfl | cases h
    · next q =>
      obtain ⟨y, g, -⟩ := Option.bind_eq_some_iff.1 h
      obtain rfl : ops = _ := q
      unfold X64.moved at g
      split at g <;> first | rfl | cases g
    · cases h
  · cases h
theorem _root_.Small.A64.of_listed {i m} (h : A64.of i = some m) : listed i = true := by
  obtain ⟨mn, ops, k, z, p, e, v, o⟩ := i
  unfold A64.of at h
  split at h
  · next j q r =>
    cases q; cases r
    split at h
    · unfold A64.plain at h
      split at h <;> first | rfl | cases h
    · unfold A64.relative at h
      split at h <;> first | rfl | cases h
    · unfold A64.near at h
      split at h <;> first | rfl | cases h
    · cases h
  · cases h

def kills (m : Mop) : Bool := m matches .alu .. | .mul2 .. | .div2 ..
theorem run_flag {R s f m t l} (e : Mop.run R s f m = some (t, l)) (h : ∀ a b, m ≠ .cmp a b) :
    t.flag = none ∨ kills m = false ∧ t.flag = s.flag := by
  cases m with
  | cmp => exact absurd rfl (h _ _)
  | vec _ _ _ _ b => cases b <;> cases e <;> exact .inr ⟨rfl, rfl⟩
  | jump c =>
    cases c
    · cases e; exact .inr ⟨rfl, rfl⟩
    · obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 e
      cases e; split <;> exact .inr ⟨rfl, rfl⟩
  | call sp b =>
    obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
    cases sp
    · cases e; exact .inr ⟨rfl, rfl⟩
    · obtain ⟨y, h', e⟩ := Option.bind_eq_some_iff.1 e
      simp only [pushed] at h'; split at h' <;> cases h'; cases e; exact .inr ⟨rfl, rfl⟩
  | ret sp =>
    cases sp
    · cases e; exact .inr ⟨rfl, rfl⟩
    · obtain ⟨y, h', e⟩ := Option.bind_eq_some_iff.1 e
      simp only [popped] at h'; split at h' <;> cases h'; cases e; exact .inr ⟨rfl, rfl⟩
  | pop =>
    obtain ⟨y, h', e⟩ := Option.bind_eq_some_iff.1 e
    simp only [popped] at h'; split at h' <;> cases h'; cases e; exact .inr ⟨rfl, rfl⟩
  | push => simp only [Mop.run, pushed] at e; split at e <;> cases e; exact .inr ⟨rfl, rfl⟩
  | alu =>
    obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
    dsimp only at e
    split at e <;> cases e; exact .inl rfl
  | mul2 => cases e; exact .inl rfl
  | div2 => simp only [Mop.run] at e; split at e <;> cases e; exact .inl rfl
  | put => simp only [Mop.run] at e; split at e <;> cases e; exact .inr ⟨rfl, rfl⟩
  | lea | near | movk | dup => cases e; exact .inr ⟨rfl, rfl⟩
  | get | setb => obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 e; cases e; exact .inr ⟨rfl, rfl⟩
  | pick =>
    obtain ⟨x, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; exact .inr ⟨rfl, rfl⟩
/-- An instruction compares, or makes the small machine forget the comparison, or leaves the location alone. -/
theorem _root_.Small.X64.of_shadow {i m} (h : X64.of i = some m) :
    (∃ a o b, i.mn = .s .cmp ∧ i.ops = [.r a 64, o] ∧ a < 16 ∧ X64.src 64 true o = some b ∧ m = .cmp a b) ∨
    (∀ a b, m ≠ .cmp a b) ∧ (kills m = true ∨ ∀ e u σ, shadow i e u σ = σ.reg parity) := by
  obtain ⟨mn, ops, k, z, p, e, v, o⟩ := i
  unfold X64.of at h
  split at h
  · next m' q =>
    cases q
    obtain ⟨rfl, h⟩ := Option.ite_none_right_eq_some.1 h
    unfold X64.scalar at h
    split at h
    case h_15 =>
      obtain ⟨⟨a, rfl⟩, h'⟩ := Option.ite_none_right_eq_some.1 h
      obtain ⟨b, g, rfl⟩ := Option.map_eq_some_iff.1 h'
      exact .inl ⟨_, _, b, rfl, by assumption, a, g, rfl⟩
    all_goals
      refine .inr ?_
      (try unfold X64.alu at h)
      (try unfold X64.shift at h)
      (repeat' split at h) <;> simp only [Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at h <;>
        first
        | (subst h; exact ⟨nofun, by first | exact .inl rfl | exact .inr fun _ _ _ => rfl⟩)
        | (obtain ⟨_, -, rfl⟩ := h; exact ⟨nofun, by first | exact .inl rfl | exact .inr fun _ _ _ => rfl⟩)
  · next m' q =>
    cases q
    refine .inr ⟨?_, .inr fun _ _ _ => rfl⟩
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    rintro a b rfl
    unfold X64.vector at h
    split at h <;> simp [Option.bind_eq_some_iff] at h
  · cases h
theorem shadow_rel {R s σ i m t l e u} (h : X64.of i = some m) (r : Rel X64.full s σ) (w : Within R s.mem.size)
    (g : m.run R s s.flag = some (t, l)) (sh : Machine.words e = m.shows σ.rip.toNat l) {a b} (f : t.flag = some (a, b)) :
    shadow i e u σ = compared true a b parity := by
  rcases X64.of_shadow h with ⟨d, o, c, e1, e2, hd, hs, rfl⟩ | ⟨n, k⟩
  · obtain ⟨⟨y, l'⟩, v, g'⟩ := Option.bind_eq_some_iff.1 g
    cases g'
    obtain ⟨rfl, rfl⟩ : s.reg d = a ∧ y = b := Prod.mk.inj (Option.some.inj f)
    have ra : s.reg d = (σ.reg d).toNat := (r.reg d (by omega)).trans (if_pos hd)
    have key : ∃ x, o.read 64 = some x ∧ (x.eval (fun _ => 0) 0 σ.reg (σ.mem.word e.addr e.size)).toNat % 256 = y % 256 := by
      cases o with
      | r n k =>
        obtain ⟨⟨rfl, hn⟩, z⟩ := Option.ite_none_right_eq_some.1 hs
        cases z; cases v
        refine ⟨.reg n, by simp [Operand.read, hn, E.trunc], ?_⟩
        rw [(r.reg n (by omega)).trans (if_pos hn)]
        show (σ.reg n).toNat % 256 = _
        omega
      | imm x =>
        cases hs; cases v
        refine ⟨_, rfl, ?_⟩
        show (W.ext x 0 64).toNat % 256 = _
        simp only [W.ext, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.reduceEqDiff, false_and, if_false]
        omega
      | mem x =>
        obtain ⟨sz, z⟩ := Option.ite_none_right_eq_some.1 hs
        obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 z
        obtain ⟨i', z⟩ := Option.ite_none_right_eq_some.1 v
        cases z
        simp only [Machine.words, Mop.shows, Src.shows, List.cons.injEq, List.headD_cons] at sh
        refine ⟨.m 0, by simp [Operand.read, sz], ?_⟩
        show (σ.mem.word e.addr e.size 0).toNat % 256 = _
        rw [sh.2.2.1, Holds.word (m := s.mem) r.mem (by omega) (by rw [sh.2.1]; exact w.read i'), sh.2.1]
      | _ => cases hs
    obtain ⟨x, x1, x2⟩ := key
    have rd : (Operand.r d 64).read 64 = some (.reg d) := by simp [Operand.read, hd, E.trunc]
    unfold shadow
    rw [e1, e2, List.map_cons, List.map_cons, rd, x1]
    show BitVec.ofNat 64 ((σ.reg d).toNat % 256 + 256 * (_ % 256)) = _
    rw [x2, ← ra]; rfl
  · rcases run_flag g n with z | ⟨z, y⟩
    · rw [z] at f; cases f
    · rw [(k.resolve_left (by simp [z])) e u σ]
      exact (r.flag a b (y ▸ f)).2.2 _ List.mem_cons_self

end Small.Bridge
