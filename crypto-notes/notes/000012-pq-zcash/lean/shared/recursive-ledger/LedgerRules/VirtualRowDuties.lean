import LedgerRules.VirtualLockStep
import LedgerRules.RecursiveNode
import LedgerRules.SafeNum
import LedgerRules.LiveGap
/-! What virtLock owes the slot Virt, on one row. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits
namespace VirtSlotLock
open Safe
variable {W : Type} [DecidableEq W] (o : Ops W)
def lockC (ka : W) (n : U) : Call W := (DomainTagNumber.lock, [ka, (val o).n n])
def lfC (mu : W) (x w : U) : Call W := (DomainTagNumber.lf, [mu, (val o).n2 x w])
def wC (mu : W) (x i b : U) : Call W := (DomainTagNumber.vw, [mu, (val o).pk x i b 0])
variable (r : Rw W) (q : W) (x : U)
/-- the calls under the descriptor (they do not read x), and all calls of the row but Nf -/
def aC : List (Call W) := let A := val o
  if lk A r then [lockC o (s A r) (n A r), (DomainTagNumber.op, [th A r, key A r q, zero o])] else [(DomainTagNumber.vst, [th A r, R A r, y A r])]
def vC : List (Call W) := let A := val o; let c := key A r q
  aC o r q ++ if lk A r then [] else [(DomainTagNumber.mu, [q, s A r]), lfC o c (xp A r x) (w A r), wC o c (xp A r x) (ip A r) 0,
    wC o c (xp A r x) (ip A r) 1, wC o c x (j A r) 0] ++ climbC o DomainTagNumber.vn (lfOf A c (xp A r x) (w A r)) r.path
/-- what the checks say -/
structure Ok (age : U) : Prop where
  lock : lk (val o) r = true → n (val o) r ≤ x ∧ x.toNat < (n (val o) r).toNat + age.toNat
  tree : lk (val o) r = false → AppendTrees.climb (nd o DomainTagNumber.vn) (lfOf (val o) (key (val o) r q) (xp (val o) r x) (w (val o) r)) r.path = R (val o) r
  gap : step (val o) r = true → j (val o) r < i (val o) r ∧ (i (val o) r).toNat ≤ (j (val o) r).toNat + (w (val o) r).toNat
  rng : (w (val o) r).toNat < 8 ∧ (i (val o) r).toNat < 2 ^ 32
variable {o r q x}
theorem chk_iff {age} : (chk (val o) r age q x).all (·.2.ok) = true ↔ Ok o r q x age := by
  have sb : ∀ {a b : U}, a ≤ b → (b - a).toNat = b.toNat - a.toNat := fun h => UInt64.toNat_sub_of_le _ _ h
  simp only [chk, List.all_cons, List.all_nil, Chk.ok, climb_val, Bool.and_eq_true, Alg.le, Alg.tt, Bool.or_eq_true]
  simp only [show ∀ a b, (val o).lt a b = decide (a < b) from fun _ _ => rfl, show ∀ a, (val o).not a = !a from fun _ => rfl,
    show ∀ a b, (val o).sub a b = a - b from fun _ _ => rfl, show ∀ a, (val o).cN a = a from fun _ => rfl,
    show ∀ a, (val o).cB a = a from fun _ => rfl]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, _⟩
    refine ⟨fun e => ?_, fun e => by simpa [e] using a3, fun e => ?_, by simpa [UInt64.lt_iff_toNat_lt] using a6,
      by simpa [UInt64.lt_iff_toNat_lt] using a7⟩
    · simp only [e, Bool.not_true, Bool.false_eq_true, false_or, Bool.not_eq_true', decide_eq_false_iff_not, UInt64.not_lt,
        decide_eq_true_eq] at a1 a2
      have := sb a1; rw [UInt64.lt_iff_toNat_lt] at a2; have := UInt64.le_iff_toNat_le.1 a1
      exact ⟨a1, by omega⟩
    · simp only [e, Bool.not_true, Bool.false_eq_true, false_or, Bool.not_eq_true', decide_eq_false_iff_not, UInt64.not_lt,
        decide_eq_true_eq] at a4 a5
      have := sb (UInt64.le_of_lt a4); rw [UInt64.le_iff_toNat_le] at a5
      exact ⟨a4, by omega⟩
  · rintro ⟨a, b, c, d, e⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, by simpa [UInt64.lt_iff_toNat_lt] using d, by simpa [UInt64.lt_iff_toNat_lt] using e, trivial⟩
    · cases k : lk (val o) r <;> simp [k] at a ⊢; exact a.1
    · cases k : lk (val o) r <;> simp [k] at a ⊢
      have := sb a.1; have := UInt64.le_iff_toNat_le.1 a.1; rw [UInt64.lt_iff_toNat_lt]; omega
    · cases k : lk (val o) r <;> simp [k] at b ⊢; exact b
    · cases k : step (val o) r <;> simp [k] at c ⊢; exact c.1
    · cases k : step (val o) r <;> simp [k] at c ⊢
      have := sb (UInt64.le_of_lt c.1); rw [UInt64.le_iff_toNat_le]; omega
/-- nz r = [y ≠ 0], exactly -/
theorem nz_iff (ho : Gap.Ord o.lt) : nz (val o) r = true ↔ y (val o) r ≠ zero o := by
  show (o.lt (zero o) _ || o.lt _ (zero o)) = true ↔ _
  rw [Bool.or_eq_true]
  exact ⟨fun h e => by rw [e, ho.irr] at h; simp at h, fun h => ho.tot _ _ (Ne.symm h)⟩
theorem lock_eq (h : lk (val o) r = true) : key (val o) r q = lockOf (val o) (s (val o) r) (n (val o) r) ∧
    a (val o) r q = o.H DomainTagNumber.op [th (val o) r, key (val o) r q, zero o] ∧
    step (val o) r = false := by
  unfold a step; rw [key, h]; exact ⟨rfl, rfl, rfl⟩
theorem step_eq (h : lk (val o) r = false) : key (val o) r q = muOf (val o) q (s (val o) r) ∧
    a (val o) r q = o.H DomainTagNumber.vst [th (val o) r, R (val o) r, y (val o) r] ∧
    step (val o) r = nz (val o) r := by
  unfold a step; rw [key, h]; exact ⟨rfl, rfl, rfl⟩
theorem root_eq (h : nz (val o) r = false) : xp (val o) r x = 0 ∧ ip (val o) r = 0 := by unfold xp ip; rw [h]; exact ⟨rfl, rfl⟩
theorem slot_eq (h : nz (val o) r = true) : xp (val o) r x = x ∧ ip (val o) r = i (val o) r := by unfold xp ip; rw [h]; exact ⟨rfl, rfl⟩
theorem leaf_eq : leaf (val o) r q x = if 0 < j (val o) r then wOf (val o) (key (val o) r q) x (j (val o) r) 0 else y (val o) r := by
  show (if decide (0 < j (val o) r) = true then _ else _) = _; simp only [decide_eq_true_eq]
/-- LOCK, ROOT, STEP: exactly one -/
theorem one_hot : (lk (val o) r).toNat + (!lk (val o) r && !nz (val o) r).toNat + (step (val o) r).toNat = 1 := by
  show _ + _ + (!lk (val o) r && nz (val o) r).toNat = 1
  cases lk (val o) r <;> cases nz (val o) r <;> rfl

/-- y is the output of a call in D with a tag of the slot -/
def VT (o : Ops W) (D : List (Call W)) (y : W) : Prop := ∃ t xs, (t, xs) ∈ D ∧ y = o.H t xs ∧ 128 ≤ t ∧ t < 192
theorem aC_sub : aC o r q ⊆ vC o r q x := List.subset_append_left ..
theorem a_tag : VT o (aC o r q) (a (val o) r q) := by
  cases h : lk (val o) r
  · exact ⟨_, _, by simp [aC, h], (step_eq h).2.1, by decide⟩
  · exact ⟨_, _, by simp [aC, h], (lock_eq h).2.1, by decide⟩
theorem key_tag : VT o (vC o r q x) (key (val o) r q) := by
  cases h : lk (val o) r
  · exact ⟨_, _, by simp [vC, h], (step_eq h).1, by decide⟩
  · exact ⟨DomainTagNumber.lock, _, by simp [vC, aC, h, lockC], (lock_eq h).1, by decide⟩
theorem mem_step (h : lk (val o) r = false) {D} (d : vC o r q x ⊆ D) : let A := val o; let c := key A r q
    (DomainTagNumber.vst, [th A r, R A r, y A r]) ∈ D ∧ (DomainTagNumber.mu, [q, s A r]) ∈ D ∧ lfC o c (xp A r x) (w A r) ∈ D ∧ wC o c (xp A r x) (ip A r) 0 ∈ D ∧
    wC o c (xp A r x) (ip A r) 1 ∈ D ∧ wC o c x (j A r) 0 ∈ D ∧ climbC o DomainTagNumber.vn (lfOf A c (xp A r x) (w A r)) r.path ⊆ D := by
  simpa [vC, aC, h] using d
theorem mem_lock (h : lk (val o) r = true) {D} (d : aC o r q ⊆ D) :
    lockC o (s (val o) r) (n (val o) r) ∈ D ∧ (DomainTagNumber.op, [th (val o) r, key (val o) r q, zero o]) ∈ D := by simpa [aC, h] using d
theorem g_tag (h : lk (val o) r = false) : VT o (vC o r q x) (g (val o) r q x).1 ∧ VT o (vC o r q x) (g (val o) r q x).2 := by
  have m := mem_step (q := q) (x := x) h (List.Subset.refl _)
  exact ⟨⟨_, _, m.2.2.2.1, rfl, by decide⟩, ⟨_, _, m.2.2.2.2.1, rfl, by decide⟩⟩

variable {D : List (Call W)} (nc : NC o.H (zero o) D) (hn : Safe.NumInj o) {r' : Rw W} {q' : W} {x' : U}
include nc hn
theorem lock_inj {k n k' n'} (a : lockC o k n ∈ D) (b : lockC o k' n' ∈ D) (e : lockOf (val o) k n = lockOf (val o) k' n') : k = k' ∧ n = n' := by
  have := (nc.args a b e).2; simp only [List.cons.injEq, and_true] at this; exact ⟨this.1, hn.n this.2⟩
theorem lf_inj {m x w m' x' w'} (a : lfC o m x w ∈ D) (b : lfC o m' x' w' ∈ D) (e : lfOf (val o) m x w = lfOf (val o) m' x' w') :
    m = m' ∧ x = x' ∧ w = w' := by
  have := (nc.args a b e).2; simp only [List.cons.injEq, and_true] at this; exact ⟨this.1, hn.n2 this.2⟩
theorem w_inj {m x i b m' x' i' b'} (c : wC o m x i b ∈ D) (d : wC o m' x' i' b' ∈ D) (e : wOf (val o) m x i b = wOf (val o) m' x' i' b') :
    m = m' ∧ x = x' ∧ i = i' ∧ b = b' := by
  have := (nc.args c d e).2; simp only [List.cons.injEq, and_true] at this
  have k := hn.pk this.2; exact ⟨this.1, k.1, k.2.1, k.2.2.1⟩
/-- history key: c fixes kappa and the birth n -/
theorem key_birth (h : lk (val o) r = true) (h' : lk (val o) r' = true) (d : aC o r q ⊆ D) (d' : aC o r' q' ⊆ D)
    (e : key (val o) r q = key (val o) r' q') : s (val o) r = s (val o) r' ∧ n (val o) r = n (val o) r' := by
  rw [(lock_eq h).1, (lock_eq h').1] at e
  exact lock_inj nc hn (mem_lock h d).1 (mem_lock h' d').1 e
/-- mu fixes the handle and lam -/
theorem key_link (h : lk (val o) r = false) (h' : lk (val o) r' = false) (d : vC o r q x ⊆ D) (d' : vC o r' q' x' ⊆ D)
    (e : key (val o) r q = key (val o) r' q') : q = q' ∧ s (val o) r = s (val o) r' := by
  have m := (mem_step h d).2.1; have m' := (mem_step h' d').2.1
  rw [(step_eq h).1, (step_eq h').1] at e
  simpa using (nc.args m m' e).2
/-- what a press fixes: the kind, th, and (kappa, n) or (R, y) -/
def sgn (o : Ops W) (r : Rw W) : Bool × W × W × W × U := let A := val o
  if lk A r then (true, th A r, s A r, zero o, n A r) else (false, th A r, R A r, y A r, 0)
theorem a_inj (d : aC o r q ⊆ D) (d' : aC o r' q' ⊆ D) (e : a (val o) r q = a (val o) r' q') : sgn o r = sgn o r' := by
  cases h : lk (val o) r <;> cases h' : lk (val o) r'
  · rw [(step_eq h).2.1, (step_eq h').2.1] at e
    simpa [sgn, h, h'] using (nc.args (d (by simp [aC, h])) (d' (by simp [aC, h'])) e).2
  · rw [(step_eq h).2.1, (lock_eq h').2.1] at e
    exact absurd (nc.args (d (by simp [aC, h])) (mem_lock h' d').2 e).1 (by decide)
  · rw [(lock_eq h).2.1, (step_eq h').2.1] at e
    exact absurd (nc.args (mem_lock h d).2 (d' (by simp [aC, h'])) e).1 (by decide)
  · rw [(lock_eq h).2.1, (lock_eq h').2.1] at e
    have := (nc.args (mem_lock h d).2 (mem_lock h' d').2 e).2; simp only [List.cons.injEq, and_true] at this
    have k := key_birth nc hn h h' d d' this.2
    simp [sgn, h, h', this.1, k.1, k.2]
omit nc hn in
/-- and nothing else: i, j, w, lam and the place under R may change at a re-proof -/
theorem a_of_sgn (e : sgn o r = sgn o r') : a (val o) r q = a (val o) r' q' := by
  cases h : lk (val o) r <;> cases h' : lk (val o) r' <;> simp only [sgn, h, h', ite_true, ite_false, Bool.false_eq_true, Prod.mk.injEq,
    reduceCtorEq, false_and, true_and, and_true] at e
  · rw [(step_eq h).2.1, (step_eq h').2.1, e.1, e.2.1, e.2.2]
  · rw [(lock_eq h).2.1, (lock_eq h').2.1, (lock_eq h).1,
      (lock_eq h').1, e.1, e.2.1, e.2.2]
/-- the leaf word of a STEP is a leaf of the signed tree -/
theorem under {age d ls} (k : Ok o r q x age) (h : lk (val o) r = false) (v : vC o r q x ⊆ D) (l : r.path.length = d)
    (t : treeC o (zero o) DomainTagNumber.vn d ls ⊆ D) (e : R (val o) r = AppendTrees.root (nd o DomainTagNumber.vn) (zero o) d ls) :
    lfOf (val o) (key (val o) r q) (xp (val o) r x) (w (val o) r) ∈ ls := by
  have m := mem_step h v
  have := nc.climb m.2.2.2.2.2.2 t l ((k.tree h).trans e)
  rw [List.getD_eq_getElem?_getD] at this
  cases p : ls[AppendTrees.idx r.path]? with
  | none => rw [p] at this; exact (nc.ne m.2.2.1 this).elim
  | some z => rw [p] at this; exact this ▸ List.mem_of_getElem? p
/-- the word that climbs to the note root is never 0 -/
theorem leaf_nz (ho : Gap.Ord o.lt) (h : step (val o) r = true) (v : vC o r q x ⊆ D) : leaf (val o) r q x ≠ zero o := by
  have l : lk (val o) r = false := by
    cases l : lk (val o) r; rfl; rw [(lock_eq (q := q) l).2.2] at h; cases h
  rw [leaf_eq]; split
  · exact nc.ne (mem_step l v).2.2.2.2.2.1
  · exact (nz_iff ho).1 ((step_eq (q := q) l).2.2 ▸ h)
/-- If two STEP or ROOT rows share a word, they have the same link, date and slot, and so the same pair. -/
theorem word_inj (h : lk (val o) r = false) (h' : lk (val o) r' = false) (v : vC o r q x ⊆ D) (v' : vC o r' q' x' ⊆ D) {b b'}
    (hb : b = 0 ∨ b = 1) (hb' : b' = 0 ∨ b' = 1) (e : word (val o) r q x b = word (val o) r' q' x' b') :
    key (val o) r q = key (val o) r' q' ∧ xp (val o) r x = xp (val o) r' x' ∧ ip (val o) r = ip (val o) r' ∧ b = b' := by
  have m := mem_step h v; have m' := mem_step h' v'
  refine w_inj nc hn ?_ ?_ e
  · rcases hb with rfl | rfl; exact m.2.2.2.1; exact m.2.2.2.2.1
  · rcases hb' with rfl | rfl; exact m'.2.2.2.1; exact m'.2.2.2.2.1
end VirtSlotLock
/-! One position of V under virtLock. -/
open Safe VirtSlotLock
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {age : U} {d : Nat}
structure VPos (o : Ops W) (P : Par) (Hs : Hist) (age : U) (w : VWit W U Bool) (g : W × W) (p : Pos W U Bool) : Prop where
  kind : p.sp = false                          -- one-hot with spends
  zero : p.v = 0
  keeps : ∀ b, p.clr (val o) b = false         -- never clears owed
  ok : Ok o p.row p.o w.e age
  desc : ∀ rho, p.a (val o) P rho = VirtSlotLock.a (val o) p.row p.o
  hist : p.key (val o) P w.e = (lk (val o) p.row, VirtSlotLock.key (val o) p.row p.o, n (val o) p.row)
  lock : lk (val o) p.row = true → g = (Hs.Nf (val o) (VirtSlotLock.key (val o) p.row p.o) w.e, Hs.Nf (val o) (VirtSlotLock.key (val o) p.row p.o) (w.e + 1))
  pair : lk (val o) p.row = false → g = (word (val o) p.row p.o w.e 0, word (val o) p.row p.o w.e 1)
  leaf : p.leaf (val o) P w.rho w.e = (step (val o) p.row, VirtSlotLock.leaf (val o) p.row p.o w.e)
  path : step (val o) p.row = true → AppendTrees.climb (nd o DomainTagNumber.nd) (VirtSlotLock.leaf (val o) p.row p.o w.e) p.path = w.rt
theorem gate_ok (c : Chk W U Bool) : (c.gate (val o) true).ok = c.ok := by cases c <;> rfl
theorem vpos (on : ∀ c, P.off c = false) (hV : P.vt = virtLock age d) {w g p} (v : p.vt = true)
    (h : P.ok (Pos.cks (val o) P Hs w ((true, g), p)) = true) : VPos o P Hs age w g p := by
  have iv : p.isV (val o) P = true := by simp [Pos.isV, hV, virtLock, v]
  simp only [Par.ok, Pos.cks, List.all_append, List.all_cons, List.all_nil, on, Bool.false_or, Bool.and_eq_true, List.all_map,
    Function.comp_def, iv, show (val o).and true true = true from rfl, gate_ok, climb_val] at h
  obtain ⟨⟨_, g0, g1, pa, _, k, z, _⟩, c⟩ := h
  have sp : p.sp = false := by simpa [Chk.ok, val] using k
  have ky : p.key (val o) P w.e = (lk (val o) p.row, VirtSlotLock.key (val o) p.row p.o, n (val o) p.row) := by
    simp only [Pos.key, iv, sp, hV]; rfl
  have lf : p.leaf (val o) P w.rho w.e = (step (val o) p.row, VirtSlotLock.leaf (val o) p.row p.o w.e) := by
    simp only [Pos.leaf, iv, sp, hV]; rfl
  simp only [Chk.ok, Pos.g0, Pos.g1, ky, iv, Bool.not_true, Bool.false_or, beq_iff_eq, lf] at g0 g1 pa
  refine ⟨sp, by simpa [Chk.ok, val] using z, fun b => by simp [Pos.clr, sp, val], chk_iff.1 (by rw [hV] at c; exact c),
    fun rho => by simp only [Pos.a, iv, hV]; rfl, ky, fun l => ?_, fun l => ?_, lf, fun s => by rw [s] at pa; exact beq_iff_eq.1 pa⟩
  · rw [l] at g0 g1; exact Prod.ext g0 g1
  · rw [l, hV] at g0 g1; exact Prod.ext g0 g1
end LedgerRules.ChainCircuits
