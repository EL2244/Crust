import Small.WalkInv
/-! What numbers say of operands, and how the invariant follows writes. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store
variable {x : Scope} {val : Nat → Nat} {E : Num} {s : Ir.St} {m : State} {o : Opd} {r d k n v y l : Nat} {a : Adr} {w : Bool}

theorem Scope.den_tag (x : Scope) (val val' : Nat → Nat) (h : k % 4 ≠ 0) : x.den val k = x.den val' k := by
  unfold Scope.den; (repeat' split) <;> first | rfl | omega
theorem Scope.den_lit (x : Scope) (val : Nat → Nat) (c : Nat) : x.den val (4 * c + 1) = c := by
  unfold Scope.den; rw [if_pos (by omega)]; omega
theorem Scope.den_two (x : Scope) (val : Nat → Nat) : x.den val 2 = x.fp := by simp [Scope.den]
theorem Scope.den_add (x : Scope) (val : Nat → Nat) (h : k % 4 ≠ 0) (c : Nat) : x.den val (k + 4 * c) = x.den val k + c := by
  unfold Scope.den; (repeat' split) <;> omega
theorem Scope.den_upd (x : Scope) (h : E.Has k) (hn : E.n % 4 = 0) : x.den (upd val E.n v) k = x.den val k := by
  unfold Scope.den upd; have := h.2; (repeat' split) <;> omega
theorem Val.has_zero (h : Val x val E s m) : E.Has 0 := ⟨by decide, fun _ => h.n.2.1⟩
theorem has_tag (h : k % 4 ≠ 0) (h' : k < 2 ^ 72) : E.Has k := ⟨h', fun e => absurd e h⟩
theorem Val.opd (h : Val x val E s m) (hk : E.opd o ≠ 0) : o.val s = x.den val (E.opd o) := by
  cases o with
  | var v => exact h.var v hk
  | lit c =>
    simp only [Num.opd] at hk ⊢
    split
    · exact (x.den_lit val c).symm
    · rename_i e; rw [if_neg e] at hk; exact absurd rfl hk
theorem Val.has_opd (h : Val x val E s m) : E.Has (E.opd o) := by
  cases o with
  | var v => exact h.hasA v
  | lit c => simp only [Num.opd]; split; exact has_tag (by omega) (by omega); exact h.has_zero
theorem Val.reg (h : Val x val E s m) (b : Base x s m) (hk : E.reg x.F r ≠ 0) : m.reg r = x.den val (E.reg x.F r) := by
  unfold Num.reg at hk ⊢
  split
  · rename_i e; rw [e, x.den_two]; exact b.regs.2.1
  · rename_i e; rw [if_neg e] at hk
    split
    · rename_i e'; rw [if_pos e'] at hk; have := (h.loc r hk).1; rwa [Scope.loc, if_pos e'] at this
    · rename_i e'; rw [if_neg e'] at hk; exact absurd rfl hk
theorem Val.has_reg (h : Val x val E s m) : E.Has (E.reg x.F r) := by
  unfold Num.reg
  split
  · exact has_tag (by decide) (by decide)
  · split; exact h.hasB r; exact h.has_zero
theorem Val.isReg (h : Val x val E s m) (b : Base x s m) (e : E.isReg x.F r o = true) : m.reg r = o.val s := by
  obtain ⟨p, q⟩ := same_iff.1 e
  rw [h.reg b (p ▸ q), h.opd q, p]
theorem Scope.Ok.work (ok : x.Ok) : x.c.P.work + x.c.work + 2 ^ 33 ≤ 2 ^ 64 ∧ x.c.P.code + x.c.I.bytes.length + 2 ^ 33 ≤ 2 ^ 64 := by
  have a := ok.lay.write (inside_work (c := x.c) (Nat.le_refl _) (Nat.le_refl _))
  have b := ok.lay.read (inside_code (c := x.c) (Nat.le_refl _) (Nat.le_refl _))
  have := ok.lay.size
  omega
/-- A word of the frames. -/
theorem Val.slot (h : Val x val E s m) (ok : x.Ok) (b : Base x s m) (e : E.slot x.F a = some l) :
    a.at m = x.fp + E.off x.F a ∧ x.word l = x.fp + E.off x.F a ∧ 64 ≤ l ∧ (96 ≤ l → 8 * (l - 96) + 8 ≤ x.gap) ∧
      inside x.c.rights.write (x.word l) 8 = true := by
  have fr := ok.frame
  have wk := ok.work.1
  unfold Num.slot at e
  dsimp only at e
  split at e
  · rename_i c
    obtain ⟨c1, c2, c3⟩ := c
    have r := h.reg b (r := a.base) (by omega)
    have d : x.den val (E.reg x.F a.base) = x.fp + E.reg x.F a.base / 4 := by unfold Scope.den; rw [if_neg (by omega), if_pos c1]
    have p : E.off x.F a ≤ x.frame + 256 → a.at m = x.fp + E.off x.F a := fun k => by
      unfold Adr.at; rw [c2, r, d]; unfold Num.off at k ⊢; simp only [Option.elim, Nat.zero_shiftLeft]; omega
    generalize E.off x.F a = o at *
    split at e
    · cases e
      have w : x.word (96 + o / 8) = x.fp + o := by unfold Scope.word; rw [if_neg (by omega)]; omega
      exact ⟨p (by omega), w, by omega, fun _ => by omega, w ▸ inside_work (by omega) (by omega)⟩
    · split at e
      · cases e
        have w : x.word (64 + (o - x.frame) / 8) = x.fp + o := by unfold Scope.word; rw [if_pos (by omega)]; omega
        exact ⟨p (by omega), w, by omega, fun _ => by omega, w ▸ inside_work (by omega) (by omega)⟩
      · cases e
  · cases e
theorem Val.isSrc (h : Val x val E s m) (ok : x.Ok) (b : Base x s m) {u : Src} (e : E.isSrc x.F n u o = true) :
    u.val x.c.rights m n = some (o.val s % 2 ^ (8 * n), (E.offs x.F u).map (x.fp + ·)) := by
  cases u with
  | reg r => simp only [Src.val, Num.offs, List.map_nil]; rw [h.isReg b e]
  | imm v =>
    simp only [Num.isSrc, Bool.and_eq_true, beq_iff_eq] at e
    have d : x.den val (E.opd o) = E.opd o / 4 := by unfold Scope.den; rw [if_pos e.1]
    simp only [Src.val, Num.offs, List.map_nil]; rw [h.opd (by omega), d, e.2]
  | mem a =>
    simp only [Num.isSrc] at e
    split at e
    · rename_i l hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      obtain ⟨p, q⟩ := same_iff.1 e.2
      obtain ⟨a1, a2, a3, -, a5⟩ := h.slot ok b hl
      have g := (h.loc l (p ▸ q)).1
      rw [Scope.loc, if_neg (by omega), p, ← h.opd q, a2] at g
      simp only [Src.val, Num.offs, List.map_cons, List.map_nil, a1]
      rw [if_pos (inside_right (inside_sub (a2 ▸ a5) (Nat.le_refl _) (by omega))), ← g, load_mod e.1]
    · cases e
theorem addr_eq {p q : Nat} (h : p = q) (hq : q < 2 ^ 64) : p % 2 ^ 64 = q := by rw [h, Nat.mod_eq_of_lt hq]
theorem Val.isAdr (h : Val x val E s m) (b : Base x s m) {q : Ref} (e : E.isAdr x.F a q = true) (hq : q.at x.fp s < 2 ^ 64) :
    a.at m = q.at x.fp s := by
  have base : q.base.elim 2 (fget E.A) ≠ 0 → q.base.elim x.fp s.var = x.den val (q.base.elim 2 (fget E.A)) := by
    cases q.base with
    | none => exact fun _ => (x.den_two val).symm
    | some v => exact h.var v
  unfold Num.isAdr at e
  dsimp only at e
  generalize q.base.elim 2 (fget E.A) = k at *
  have fin : ∀ c d, (decide (c < 2 ^ 32) && ((same (E.reg x.F a.base) k && c == d) ||
      (tagged (E.reg x.F a.base) && E.reg x.F a.base + 4 * c == k + 4 * d))) = true →
      m.reg a.base + c = q.base.elim x.fp s.var + d := fun c d e => by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, same_iff, tagged_iff] at e
    rcases e.2 with ⟨⟨p, r⟩, t⟩ | ⟨p, r⟩
    · rw [h.reg b (p ▸ r), base r, p, t]
    · rw [h.reg b (by omega), base (by omega), ← x.den_add val p, r, x.den_add val (by omega)]
  have g : q.index.elim 1 (fget E.A) % 4 = 1 → q.index.elim 0 s.var = q.index.elim 1 (fget E.A) / 4 := by
    cases q.index with
    | none => simp
    | some v => exact fun e => by simp only [Option.elim_some] at e ⊢; rw [h.var v (by omega), Scope.den, if_pos e]
  unfold Adr.at Ref.at at *
  split at e
  · rename_i u hi
    rw [hi, Option.elim_some]
    split at e
    · rename_i j
      have := fin _ _ e
      rw [g j.2] at hq ⊢
      rw [h.reg b (r := u) (by omega), Scope.den, if_pos j.1]
      exact addr_eq (by omega) hq
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, same_iff, beq_iff_eq] at e
      have := fin _ _ e.2
      obtain ⟨v, hj⟩ := Option.isSome_iff_exists.1 e.1.1.1
      have e1 := e.1.1.2
      rw [hj, Option.elim_some] at e1 hq ⊢
      rw [h.reg b (r := u) (e1.1 ▸ e1.2), e1.1, ← h.var v e1.2, e.1.2]
      exact addr_eq (by omega) hq
  · rename_i hi
    rw [Bool.and_eq_true, beq_iff_eq] at e
    have := fin _ _ e.2
    rw [g e.1] at hq ⊢
    rw [hi, Option.elim_none, Nat.zero_shiftLeft]
    exact addr_eq (by omega) hq
theorem Val.isCmp (h : Val x val E s m) (ok : x.Ok) (b : Base x s m) {u : Src} {c c' : Cond} {p q : Opd}
    (e : E.isCmp x.F r u c p q = some c') (hp : p.val s < 2 ^ 64) (hq : q.val s < 2 ^ 64) :
    ∃ y, u.val x.c.rights m 8 = some (y, (E.offs x.F u).map (x.fp + ·)) ∧ c'.holds (m.reg r) y = c.holds (p.val s) (q.val s) := by
  unfold Num.isCmp at e
  split at e
  · rename_i k; cases e
    exact ⟨_, h.isSrc ok b k.2.2, by rw [h.isReg b k.2.1, Nat.mod_eq_of_lt hq]⟩
  · split at e
    · rename_i k; cases e
      refine ⟨_, h.isSrc ok b k.2.2, ?_⟩
      rw [h.isReg b k.2.1, Nat.mod_eq_of_lt hp]
      cases c <;> simp [Cond.swap, Cond.holds, eq_comm]
    · cases e
theorem Cond.holds_neg (c : Cond) (p q : Nat) : c.neg.holds p q = !c.holds p q := by
  cases c <;> simp only [Cond.neg, Cond.holds] <;> rw [← decide_not] <;> exact decide_eq_decide.2 (by omega)

theorem reg_set (hs : m.r.size = 64) (hd : d < 64) : (m.set d v).reg r = if r = d then v else m.reg r := by
  show rd (wr m.r d v) r = _
  rw [rd_wr]
  by_cases e : r = d
  · rw [if_pos ⟨e, by omega⟩, if_pos e]
  · rw [if_neg fun k => e k.1, if_neg e]; rfl
theorem Sized.set (h : Sized m) (hv : v < 2 ^ (if d < 32 then 64 else 128)) : Sized (m.set d v) := by
  refine ⟨by show (wr m.r d v).size = 64; rw [size_wr, h.1], fun r => ?_⟩
  show rd (wr m.r d v) r < _
  rw [rd_wr]
  split
  · rename_i e; rw [e.1]; exact hv
  · exact h.2 r
theorem Base.set (b : Base x s m) (ok : x.Ok) (hd : x.F.okd d w = true) (hv : v < 2 ^ (if d < 32 then 64 else 128)) :
    Base x s (m.set d v) := by
  obtain ⟨a1, a2, a3, -, a5, -⟩ := ok.okd hd
  have e : ∀ r, r ≠ d → (m.set d v).reg r = m.reg r := fun r k => by rw [reg_set b.regs.1.1 a5, if_neg k]
  exact ⟨⟨b.regs.1.set hv, (e _ a3.symm).trans b.regs.2.1, (e _ a2.symm).trans b.regs.2.2⟩,
    fun r p q w => (e r fun k => p (k ▸ a1)).trans (b.others r p q w), b.back, b.size, b.read, b.write, b.agree, b.fixed, b.frame⟩
theorem Base.var (b : Base x s m) (y v : Nat) : Base x (s.set y v) m :=
  ⟨b.regs, b.others, b.back, b.size, b.read, b.write, b.agree, b.fixed, b.frame⟩
theorem loc_set (x : Scope) (hs : m.r.size = 64) (hd : d < 64) : x.loc (m.set d v) l = if l = d then v else x.loc m l := by
  unfold Scope.loc
  split
  · exact reg_set hs hd
  · rw [if_neg (by omega)]; rfl
theorem Val.setB (h : Val x val E s m) (hs : m.r.size = 64) (hd : d < 64) (hk : E.Has k) (hv : k ≠ 0 → v = x.den val k) :
    Val x val (E.setB d k) s (m.set d v) := by
  refine ⟨h.var, fun l => ?_, h.n, h.hasA, fun l => ?_⟩ <;> simp only [Num.setB, fget_fset hk.1]
  · rw [loc_set x hs hd]
    split
    · exact fun e => ⟨hv e, by omega⟩
    · exact h.loc l
  · split; exact hk; exact h.hasB l
theorem Val.setA (h : Val x val E s m) (hk : E.Has k) (hv : k ≠ 0 → v = x.den val k) : Val x val (E.setA y k) (s.set y v) m := by
  refine ⟨fun z => ?_, h.loc, h.n, fun z => ?_, h.hasB⟩ <;> simp only [Num.setA, fget_fset hk.1, Ir.St.set, upd]
  · split
    · exact hv
    · exact h.var z
  · split; exact hk; exact h.hasA z
theorem Val.new (h : Val x val E s m) (hs : m.r.size = 64) (hd : d < 64) (hn : E.n + 4 < 2 ^ 70) :
    Val x (upd val E.n v) (E.new y d) (s.set y v) (m.set d v) := by
  have n := h.n
  have dn : x.den (upd val E.n v) E.n = v := by unfold Scope.den upd; (repeat' split) <;> omega
  have up : ∀ {k}, E.Has k → (E.new y d).Has k := fun k => ⟨k.1, fun e => Nat.lt_add_right 4 (k.2 e)⟩
  have hn' : (E.new y d).Has E.n := ⟨by omega, fun _ => Nat.lt_add_of_pos_right (by decide)⟩
  refine ⟨fun z => ?_, fun l => ?_, by simp only [Num.new]; omega, fun z => ?_, fun l => ?_⟩ <;>
    simp only [Num.new, fget_fset hn'.1, Ir.St.set, upd]
  · split
    · exact fun _ => dn.symm
    · rw [x.den_upd (h.hasA z) n.1]; exact h.var z
  · rw [loc_set x hs hd]
    split
    · exact fun _ => ⟨dn.symm, by omega⟩
    · rw [x.den_upd (h.hasB l) n.1]; exact h.loc l
  · split; exact hn'; exact up (h.hasA z)
  · split; exact hn'; exact up (h.hasB l)
theorem Inv.new (h : Inv x E s m) (ok : x.Ok) (hd : x.F.okd d w = true) (hv : v < 2 ^ (if d < 32 then 64 else 128))
    (hn : E.n + 4 < 2 ^ 70) : Inv x (E.new y d) (s.set y v) (m.set d v) :=
  ⟨(h.1.set ok hd hv).var y v, h.2.elim fun _ k => ⟨_, k.new h.1.regs.1.1 (ok.okd hd).2.2.2.2.1 hn⟩⟩
theorem Inv.kill (h : Inv x E s m) (ok : x.Ok) (hd : x.F.okd d w = true) (hv : v < 2 ^ (if d < 32 then 64 else 128)) :
    Inv x (E.setB d 0) s (m.set d v) :=
  ⟨h.1.set ok hd hv, h.2.elim fun _ k => ⟨_, k.setB h.1.regs.1.1 (ok.okd hd).2.2.2.2.1 k.has_zero fun e => absurd rfl e⟩⟩

end Small
