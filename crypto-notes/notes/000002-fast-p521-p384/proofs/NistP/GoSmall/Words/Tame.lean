import NistP.GoSmall.Words.UnitsTime
import NistP.GoSmall.Words.Served
/-! # Units that serve the inversion and are tame -/
namespace NistP.GoSmall.Words
open Isa NistP.Edge NistP.Edge.Sym Classical

theorem ran_outside {P : Edge.Program} {X f args m v m'} (n : P.funcs.lookup f = none) : Ran P X f args m v m' ↔ X f args m = some (v, m') := by
  have e (k) : run P X (k + 1) f args ⟨#[], m, []⟩ = (X f args m).map fun r => (.ok r.1, ⟨#[], r.2, [.call f args]⟩) := by
    simp only [run, n]; rw [bind_run]; simp only [see, act, Option.map_some]; cases X f args m <;> rfl
  refine ⟨fun ⟨s, r⟩ => ?_, fun h => ⟨_, runs_iff.2 ⟨1, by rw [e, h]; rfl⟩⟩⟩
  obtain ⟨k, r⟩ := runs_iff.1 r
  cases k; · cases r
  rw [e] at r
  cases h : X f args m <;> rw [h] at r <;> cases r
  rfl

theorem ins_arr {m objs} : ∀ {ps vs x i r p h}, Ins m objs ps vs x → (Edge.Sym.Param.arr i r true, Edge.Val.ptr p) ∈ ps.zip vs → objs[i]? = some h → m.ok p h.len h.ew = true ∧ m.opened p.blk = true
  | .word :: _, _ :: _, _, _, _, _, _, ⟨_, _, _, _, k⟩, a, e | .num _ :: _, _ :: _, _, _, _, _, _, ⟨_, k⟩, a, e => ins_arr k (by simpa using a) e
  | .arr .. :: _, _ :: _, _, _, _, _, _, ⟨_, _, _, _, e', v, ok, o, w, _, _, _, k⟩, a, e => by
    rcases List.mem_cons.1 a with a | a
    · cases a; cases v; cases e.symm.trans e'; exact ⟨ok, o (w rfl)⟩
    · exact ins_arr k a e

/-- STATUS: the premise of `Served` and that of `Time.ifma`, `avx2` and `neon` hold together: there are functions outside that write what the units give and are tame, and with them the call has its result. -/
theorem Served.tame {P us u R} (S : Served P us u R) : ∃ X, (∀ far, Tame X far []) ∧ (∀ e ∈ us, ActsWith P X e.1 fun x y => y = e.2 x) ∧ ActsWith P X u R := by
  obtain ⟨X, hX⟩ := S.2.2.1
  let X' : Outside := fun f args m => if ∃ e ∈ us, e.1.name = f ∧ ∃ x, P.Loaded m ∧ Ins m e.1.objs e.1.params args x ∧ (e.1.params.zip args).Pairwise (PairOk e.1) then X f args m else none
  have a : ∀ e ∈ us, ActsWith P X' e.1 fun x y => y = e.2 x := fun e he m args x l i p => by
    obtain ⟨v, m', r, k⟩ := hX e he m args x l i p
    exact ⟨v, m', (ran_outside (S.2.1 e he)).2 ((if_pos ⟨e, he, rfl, x, l, i, p⟩).trans ((ran_outside (S.2.1 e he)).1 r)), k⟩
  refine ⟨X', fun far f _ args m v m' h => ?_, a, S.2.2.2 X' a⟩
  simp only [X'] at h
  split at h; swap; · cases h
  rename_i c
  obtain ⟨e, he, rfl, x, l, i, p⟩ := c
  obtain ⟨v2, m2, r, s, fr, -⟩ := hX e he m args x l i p
  cases h.symm.trans ((ran_outside (S.2.1 e he)).1 r)
  have out {b o} (c : Outside' e.1 args b o) : m.opened b = true ∧ ∃ p, .ptr p ∈ args ∧ p.blk = b ∧ p.lo ≤ o ∧ o < p.hi := by
    obtain ⟨j, r, p, h, a, e', rfl, lo, hi⟩ := c
    obtain ⟨ok, op⟩ := ins_arr i a e'
    have := (Edge.Mem.ok_iff ..).1 ok
    exact ⟨op, p, (List.of_mem_zip a).2, rfl, by omega, by omega⟩
  refine ⟨s, fun b hb => ?_, fun b o ne => ?_, nofun⟩
  · by_cases lt : b < m.size; swap
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    obtain ⟨sh, ce⟩ := fr b lt
    have no (o) : m'.cell b o = m.cell b o := ce o fun c => by
      have := (out c).1; simp [Edge.Mem.opened, lt] at this; simp [lt, this] at hb
    simp only [shape, Edge.Mem.cell, Array.getElem?_eq_getElem lt, Array.getElem?_eq_getElem (s ▸ lt : b < m'.size), Option.map_some, Option.some.injEq, Prod.mk.injEq, Option.bind_some] at sh no ⊢
    generalize m'[b] = y at *; generalize m[b] = z at *
    obtain ⟨c1, w1, a1, d1⟩ := y; obtain ⟨c2, w2, a2, d2⟩ := z
    obtain ⟨s1, rfl, rfl, rfl⟩ := sh
    congr 1
    exact Array.ext s1 fun j h1 h2 => by simpa [h1, h2] using no j
  · by_cases lt : b < m.size
    · exact (out (not_not.1 fun c => ne ((fr b lt).2 o c))).2
    · exact absurd (by simp [Edge.Mem.cell, Array.getElem?_eq_none (Nat.le_of_not_lt lt), Array.getElem?_eq_none (s ▸ Nat.le_of_not_lt lt : m'.size ≤ b)]) ne

end NistP.GoSmall.Words
