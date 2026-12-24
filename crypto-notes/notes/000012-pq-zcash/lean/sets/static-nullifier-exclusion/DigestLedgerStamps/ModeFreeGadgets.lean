import CellSpec.SignatureGadget
import CellSpec.AbsenceFact
import CellSpec.WideSoundness
/-! The mode-independent gadgets. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace ClearedLeafRows.SharedGadgets
open TowerField RowChecker Leaf Cell
def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | d+1 => if f d then d + 1 else cnt f d
theorem cnt_spec (f : Nat → Bool) (d) (h : ∀ l, l + 1 < d → f (l + 1) → f l) : cnt f d ≤ d ∧ ∀ l < d, f l = decide (l < cnt f d) := by
  induction d with
  | zero => simp [cnt]
  | succ d ih =>
    have ih := ih fun l a => h l (by omega); rw [cnt]; split
    · next c =>
      refine ⟨by omega, fun l hl => ?_⟩; rw [decide_eq_true hl]
      have : ∀ k, k ≤ d → f (d - k) := by
        intro k; induction k with
        | zero => exact fun _ => c
        | succ k i => intro a; exact h _ (by omega) (by rw [show d - (k + 1) + 1 = d - k by omega]; exact i (by omega))
      have := this (d - l) (by omega); rwa [show d - (d - l) = l by omega] at this
    · next c =>
      refine ⟨by omega, fun l hl => ?_⟩; by_cases e : l = d
      · subst e; rw [decide_eq_false (by omega)]; simpa using c
      · exact ih.2 l (by omega)
def tb (k : Dg) (t : Nat) : Bool := k.nat.testBit (255 - t)
theorem tb_eq (k : Dg) (j) (hj : j < 4) (i) (hi : i < 64) : tb k (64 * j + i) = (k.rev.l.getD j 0).getLsbD (63 - i) := by
  unfold tb D.nat; rw [BitVec.testBit_toNat]; simp only [BitVec.getLsbD_append]
  interval_cases j <;> simp only [D.rev, D.l, List.getD_cons_zero, List.getD_cons_succ] <;> (repeat' split) <;> first | omega | (refine congrArg (BitVec.getLsbD _) ?_; omega)
theorem digit_eq (k : Dg) (i) (hi : i < 85) : digit k i = 4 * (tb k (3 * i)).toNat + 2 * (tb k (3 * i + 1)).toNat + (tb k (3 * i + 2)).toNat := by
  unfold digit tb; rw [if_pos hi, show 255 - 3 * i = 253 - 3 * i + 2 by omega, show 255 - (3 * i + 1) = 253 - 3 * i + 1 by omega, show 255 - (3 * i + 2) = 253 - 3 * i + 0 by omega]
  simp only [← Nat.testBit_shiftRight, Nat.toNat_testBit]; omega
/-- Valid with either block: narrow (dumped matrices) or wide (carry block) -/
def ValidW (o zb cap : Nat) (g : Glue) (w : Nat → K) : Prop := w o = 1#64 ∧ (∀ b, zb ≤ b → b < cap → Block.Sat (blk w b) ∨ Wide.Sat (blk w b)) ∧ g.Sat w
theorem ValidW.bk {o zb cap g w} (h : ValidW o zb cap g w) (b) (p : zb ≤ b) (q : b < cap) : BK false (blk w b) :=
  (h.2.1 b p q).elim .of fun s => ⟨(Wide.wide_sound _ s).1, (Wide.wide_sound _ s).2, nofun⟩
variable [X : Ctx]
abbrev F3 := Kv × Kv × Kv
def F3.e (x : F3) (w : Wv) : T := ⟨x.1.e w, x.2.1.e w, x.2.2.e w⟩
def toF (x : F3) : Lc := toL x.1 ++ scale ⟨0, 1, 0⟩ (toL x.2.1) ++ scale ⟨0, 0, 1⟩ (toL x.2.2)
theorem lcv_toF {w} (h : V w) (x) : lcv w (toF x) = x.e w := by simp [toF, lcv_append, lcv_scale, lcv_toL h, fadd, fmul, kT, F3.e]
def dotF (w : Wv) : List (F3 × F3) → T
  | [] => T.zero
  | p :: l => fadd (fmul (p.1.e w) (p.2.e w)) (dotF w l)
/-- a row whose left factors are not all in K -/
def reqF (ps : List (F3 × F3)) (c : F3) : C fun w => dotF w ps = c.e w := do
  let r := normR ⟨ps.map fun p => (toF p.1, toF p.2), toF c⟩
  let j := X.find r
  if h : X.R[j]? = some r then
    modify fun s => { s with used := s.used.setIfInBounds j true }
    pure ⟨fun w hw => by
      have := (holds_norm w _).1 (hw.2.2.1 r (Array.mem_of_getElem? h))
      unfold RowChecker.Row.Holds at this; rw [lcv_toF hw] at this; show dotF w ps = c.e w; rw [← this]; clear this h
      induction ps with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons, dotv, dotF, lcv_toF hw, ← ih]⟩
  else let s ← get; throw s!"F row missing at word {s.i} hash {s.nh}"
def k3 (a : Kv) : F3 := (a, ck 0, ck 0)
def IsB (a : Kv) (w : Wv) : Prop := kmul (a.e w) (a.e w) = a.e w
def bit3 (a b c : Kv) : C fun w => IsB a w ∧ IsB b w ∧ IsB c w := do
  let ⟨h⟩ ← reqF [((a, b, c), (a, b, c))] (a, c, b ^^^ c)
  pure ⟨by
    sp; simp only [dotF, fadd_zero, fmul, F3.e, T.mk.injEq, e_xor, IsB] at *; obtain ⟨x, y, z⟩ := h
    rw [kmul_comm (c.e w) (b.e w)] at x y; rw [kmul_comm (b.e w) (a.e w)] at y; rw [kmul_comm (c.e w) (a.e w)] at z
    simp only [BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at x y; refine ⟨x, ?_, y⟩
    rw [y, BitVec.xor_comm (kmul (a.e w) _), BitVec.xor_assoc (kmul (b.e w) _)] at z; simpa using z⟩
/-- n fresh bits, three to a row -/
def bitv (n : Nat) : M (Nat → Bit) := do
  let g0 ← many nw n; let g := fun i => if i < n then g0 i else ck 0
  let ⟨h⟩ ← allC _ (fun q => bit3 (g (3 * q)) (g (3 * q + 1)) (g (3 * q + 2))) ((n + 2) / 3)
  pure fun i => if hi : i < n then ⟨g i, fun w => (g i).e w == 1, fun w hw => by
    have := h w hw (i / 3) (by omega)
    have : IsB (g i) w := by
      have e : i = 3 * (i / 3) ∨ i = 3 * (i / 3) + 1 ∨ i = 3 * (i / 3) + 2 := by omega
      rcases e with e | e | e <;> rw [e] <;> simp only [this]
    rcases (kmul_idem _).1 this with e | e <;> rw [e] <;> rfl⟩ else bz
def topG (k : D Kv) (n : Nat) : G (Nat → Bit) fun b w => ∀ t < n, t < 256 → (b t).b w = tb (k.e w) t := do
  let ⟨g, h⟩ ← each (α := Nat → Bit) (fun j b w => ∀ i < 64, (b i).b w = ((k.rev.l.getD j (ck 0)).e w).getLsbD (63 - i)) (fun j => do
    let b ← bitv 64; let ⟨h⟩ ← eqk (pw (fun t => b (63 - t)) 0 0 1 64) (k.rev.l.getD j (ck 0))
    pure ⟨b, by sp; intro i hi; rw [← h, pw_bit hw, decide_eq_true (by omega), show 63 - (0 + (63 - i - 0)) = i by omega]; rfl⟩) ((n + 63) / 64)
  pure ⟨fun t => g (t / 64) (t % 64), by
    sp; intro t a b; rw [h _ (by omega) _ (by omega)]; conv_rhs => rw [show t = 64 * (t / 64) + t % 64 by omega, tb_eq _ _ (by omega) _ (by omega)]
    have : t / 64 < 4 := by omega
    generalize t / 64 = j at *; interval_cases j <;> rfl⟩
def xd (a b : D Kv) : D Kv := ⟨a.a ^^^ b.a, a.b ^^^ b.b, a.c ^^^ b.c, a.d ^^^ b.d⟩
def nzG (d : D Kv) (r : Kv) : C fun w => d.e w = Z → r.e w = 0 := do
  let i ← nd; let ⟨h⟩ ← reqF [((d.a, d.b, d.c), (i.a, i.b, i.c)), (k3 d.d, k3 i.d)] (k3 r)
  pure ⟨by sp; intro z; simp only [D.e, Z, D.mk.injEq] at z; have := congrArg T.c0 h; simpa [dotF, F3.e, k3, z, fadd, fmul, T.zero] using this.symm⟩
def neG (a b : D Kv) : C fun w => a.e w ≠ b.e w := do
  let ⟨h⟩ ← nzG (xd a b) (ck 1); pure ⟨by sp; intro e; simp only [D.e, D.mk.injEq] at e; have := h (by simp [xd, D.e, Z, e]); simp at this⟩
def monoG (b : Nat → Bit) (d : Nat) : C fun w => ∀ l, l + 1 < d → (b (l + 1)).b w → (b l).b w := do
  let ⟨h⟩ ← allC _ (fun l => imp (b (l + 1)) (b l)) (d - 1); pure ⟨by sp; exact fun l a => h l (by omega)⟩
def e3 (x : D3) (w : Wv) : Dg × Dg × Dg := (x.1.e w, x.2.1.e w, x.2.2.e w)
def nd3 : M D3 := do let k ← nd; let p ← nd; let q ← nd; pure (k, p, q)
end ClearedLeafRows.SharedGadgets
