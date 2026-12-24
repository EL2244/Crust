import Proof.Join.Stand
/-! # Records of earlier calls and pointers in results -/
namespace PQ.Join
open NistP.Edge PQ.Top

def repast (m : Mem) (f : Nat → Nat) : Mem := m.mapIdx fun b x => if x.writable then { x with past := f b } else x

variable {m : Mem} {f : Nat → Nat}

theorem get_repast (b : Nat) : (repast m f)[b]? = m[b]?.map fun x => if x.writable then { x with past := f b } else x := by simp [repast]

theorem cell_repast : (repast m f).cell = m.cell := by
  funext b o; simp only [Mem.cell, get_repast]
  rcases m[b]? with _ | x
  · rfl
  · cases e : x.writable <;> simp [e]

theorem same_repast : Same m (repast m f) := fun b => by
  simp only [form, get_repast]
  rcases m[b]? with _ | x
  · rfl
  · cases e : x.writable <;> simp [e]

theorem repast_write (p l) : repast (m.write p l) f = (repast m f).write p l := Array.ext_getElem? fun b => by
  simp only [get_repast, Mem.getElem?_write]
  rcases m[b]? with _ | x
  · rfl
  · cases e : x.writable <;> by_cases h : b = p.blk <;> simp [e, h]

theorem repast_shrink (k) : repast (m.shrink k) f = (repast m f).shrink k := Array.ext_getElem? fun b => by
  by_cases h : b < k
  · rw [get_repast, shrink_get h, shrink_get h, get_repast]
  · rw [Array.getElem?_eq_none (by simp [repast]; omega), Array.getElem?_eq_none (by simp; omega)]

theorem eq_repast {m' : Mem} (s : Same m m') (c : m'.cell = m.cell) : m' = repast m fun b => (m'[b]?.map (·.past)).getD 0 :=
  Mem.ext_cells (fun b => by
    have := s b
    simp only [form, get_repast] at this ⊢
    rcases e : m[b]? with _ | x <;> rcases e' : m'[b]? with _ | y <;> simp only [e, e', Option.map, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at this ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := this
    rw [h2] at h5
    cases w : x.writable <;> simp_all) (by simp [c, cell_repast])

theorem Str.repast {v c m x m' l} (h : Str v c m x m' l) : Str v c (repast m f) x (repast m' f) l := by
  induction h with
  | unset => exact .unset
  | num => exact .num
  | get a b => exact .get a b
  | step _ _ h a b => exact .step a b h
  | load _ h k a => exact .load a (same_repast.ok h) (by simpa only [Mem.read, cell_repast] using k)
  | store _ _ h k j a b => exact repast_write .. ▸ .store a b h (same_repast.room k) j
  | seq _ _ a b => exact .seq a b

theorem answer_past {μ a v m₁ m₂} (h : Answer μ m a (v, m₁)) (s : Same m₁ m₂) (c : m₂.cell = m₁.cell) : Answer μ m a (v, m₂) :=
  let ⟨i, o, x, y, z, w, n, k, j⟩ := h
  ⟨i, o, x, y, by rw [← z, Sig.outCells, show spanCells m₂ = spanCells m₁ by funext p s; simp only [spanCells, Mem.read, c]]; rfl, w, s.size.trans n, fun b => (s b).trans (k b), c ▸ j⟩

theorem through_past {k i} {E : Results} (hE : ∀ f a m v m₁ m₂, E f a m (v, m₁) → Same m₁ m₂ → m₂.cell = m₁.cell → E f a m (v, m₂))
    {a v m₁} (h : Through k i E a m (v, m₁)) : ((∀ r, Through k i E a m r → r = (v, m₁)) ∧ ∀ b : Nat, m₁[b]?.map (·.past) = m[b]?.map (·.past)) ∨
      ∀ m₂, Same m₁ m₂ → m₂.cell = m₁.cell → Through k i E a m (v, m₂) := by
  obtain ⟨Y, y, _, D⟩ := h
  by_cases hk : ∀ b, k ≠ .copy b
  · refine .inr fun m₂ s c => ?_
    obtain ⟨p, q, h, b, r, x, m1, l1, a1, a2, ps, s1, s2, u, hx, S, e, -, e', -⟩ := (kind_iff rfl rfl rfl hk).1 D
    rw [eq_repast s c]
    generalize (fun b : Nat => (m₂[b]?.map Block.past).getD 0) = f
    refine ⟨fun g b' n => if (g, b', n) = (h, b, m.push (record i p q)) then some (r.1, repast r.2 f) else none, fun _ _ _ _ e => ?_, _,
      (kind_iff rfl rfl rfl hk).2 ⟨p, q, h, b, _, x, _, l1, a1, a2, ps, s1, s2, u, ite_eq_left rfl, repast_shrink _ ▸ S.repast, e, rfl,
        by rw [show m₁ = _ from e', repast_shrink], rfl⟩⟩
    dsimp only at e
    split at e <;> cases e
    cases ‹(_, _, _) = _›
    exact hE _ _ _ _ _ _ (y _ _ _ _ hx) same_repast cell_repast
  · obtain ⟨b, rfl⟩ : ∃ b, k = .copy b := Classical.byContradiction fun c => hk fun b e => c ⟨b, e⟩
    refine .inl ⟨fun r ⟨Y', _, _, D'⟩ => ?_, fun j => ?_⟩
    · obtain ⟨_, _, e, -, -, -, -, -, -, g⟩ := stand_run (k := .copy b) (i := i) rfl rfl rfl (fun _ _ _ => rfl) D
      obtain ⟨_, D⟩ := g Y' fun _ e => by simp [helper, passed] at e; split at e <;> cases e
      obtain ⟨e₁, -, e₂, -⟩ := D.det D'
      cases e; cases r; cases e₁; cases e₂; rfl
    · obtain ⟨-, -, _, _, _, _, _, C, -, -, -, e, -⟩ := (call_iff rfl).1 D
      obtain ⟨d, s, n, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ := copying_iff.1 C
      rw [show m₁ = _ from e, Mem.shrink_of_le _ _ (by simp)]
      simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map (·.2.2.2.2)) (Mem.whole_write m d _ j)

/-! ## What a stand-in stores -/

def Moved (a : List Val) (v : Val) : Prop := v ∈ a ∨ ∃ p k, .ptr p ∈ a ∧ p.lo ≤ k ∧ k ≤ p.hi ∧ v = .ptr { p with off := k }

/-- The changes that `Derived` allows, with pointers as `Q` says. -/
def Changes (a : List Val) (Q : Val → Nat → Prop) (m m' : Mem) : Prop := ∀ b o, m'.cell b o = m.cell b o ∨
  (∃ p, .ptr p ∈ a ∧ p.blk = b) ∧ m[b]?.any (·.writable) ∧ ∀ v i, m'.cell b o = .part v i → v.before (b + 1) ∧ Q v i

theorem Changes.trans {a Q} {m₁ m₂ : Mem} (h : Changes a Q m m₁) (s : Same m m₁) (k : Changes a Q m₁ m₂) : Changes a Q m m₂ := fun b o => by
  rcases k b o with e | ⟨x, y, z⟩
  · rw [e]; exact h b o
  · refine .inr ⟨x, ?_, z⟩
    have := s b
    simp only [form] at this
    rcases e : m[b]? with _ | x <;> rcases e' : m₁[b]? with _ | y <;> simp_all

theorem Changes.write {a} {Q : Val → Nat → Prop} {p q c n al} (h : .ptr q ∈ a) (e : q.blk = p.blk) (room : m.room p n al = true)
    (bf : c.all (·.before (p.blk + 1)) = true) (k : ∀ v i, .part v i ∈ c → Q v i) : Changes a Q m (m.write p c) := fun b o => by
  rw [Mem.cell_write]
  split
  · rename_i w
    obtain ⟨rfl, -, w, -⟩ := w
    refine .inr ⟨⟨q, h, e⟩, (Bool.and_eq_true_iff.1 room).2, fun v i x => ?_⟩
    have mem : .part v i ∈ c := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem w] at x; exact x ▸ List.getElem_mem _
    exact ⟨List.all_eq_true.1 bf _ mem, k _ _ mem⟩
  · exact .inl rfl

def short : Code → Bool
  | .load n a => n != 8 && short a
  | .step _ _ a b | .store _ a b | .seq a b => short a && short b
  | _ => true

theorem Str.moved {a V c m x m' l} (hV : ∀ (j : Nat) w, V[j]? = some w → w ≠ .unset → w ∈ a) (h : Str V c m x m' l) (s : short c = true) :
    ((∃ n, x = .int n) ∨ x = .unset ∨ Moved a x) ∧ Changes a (fun v _ => Moved a v) m m' := by
  induction h with
  | unset => exact ⟨.inr (.inl rfl), fun _ _ => .inl rfl⟩
  | num => exact ⟨.inl ⟨_, rfl⟩, fun _ _ => .inl rfl⟩
  | get h k => exact ⟨.inr (.inr (.inl (hV _ _ h k))), fun _ _ => .inl rfl⟩
  | step h1 _ h i1 i2 =>
    simp only [short, Bool.and_eq_true] at s
    refine ⟨.inr (.inr (.inr ?_)), (i1 s.1).2.trans h1.form (i2 s.2).2⟩
    rcases (i1 s.1).1 with ⟨_, e⟩ | e | e | ⟨p, _, e, -, -, k⟩
    · cases e
    · cases e
    · exact ⟨_, _, e, by omega, by omega, rfl⟩
    · cases k; dsimp only at h ⊢; exact ⟨_, _, e, by omega, by omega, rfl⟩
  | load _ _ d i1 =>
    simp only [short, Bool.and_eq_true, bne_iff_ne] at s
    refine ⟨.inl ?_, (i1 s.2).2⟩
    unfold decode at d
    split at d
    · split at d
      · rename_i k; exact (s.1 ((length_read ..).symm.trans (congrArg List.length (‹Mem.read _ _ _ = _›.trans k)))).elim
      · cases d
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 d; exact ⟨_, rfl⟩
  | @store _ _ _ _ p _ _ x _ _ c h1 h2 e room bf i1 i2 =>
    simp only [short, Bool.and_eq_true] at s
    obtain ⟨q, hq, eq⟩ : ∃ q, .ptr q ∈ a ∧ q.blk = p.blk := by
      rcases (i1 s.1).1 with ⟨_, e⟩ | e | e | ⟨_, _, e, -, -, k⟩
      · cases e
      · cases e
      · exact ⟨_, e, rfl⟩
      · cases k; exact ⟨_, e, rfl⟩
    refine ⟨(i2 s.2).1, ((i1 s.1).2.trans h1.form (i2 s.2).2).trans (fun b => (h2.form b).trans (h1.form b)) (.write hq eq room bf fun v i mem => ?_)⟩
    rcases (i2 s.2).1 with ⟨_, rfl⟩ | rfl | mv
    · cases e; simp at mem
    · cases e
    · cases x <;> simp only [encode, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at e
      · subst e; simp at mem
      all_goals obtain ⟨-, rfl⟩ := e; simp only [List.mem_map, Cell.part.injEq] at mem; obtain ⟨_, -, rfl, -⟩ := mem; exact mv
  | seq h1 _ i1 i2 =>
    simp only [short, Bool.and_eq_true] at s
    exact ⟨(i2 s.2).1, (i1 s.1).2.trans h1.form (i2 s.2).2⟩

theorem short_rest (k : Kind) : short (rest k) = true := by
  have (s : Int) (l : List Nat) : short (l.foldr (fun n => .seq (.store 8 (.step 8 u64 (.get 0) (.num n))
      (.step s u64 (.get 2) (.load 2 (.step 2 u64 (.get 1) (.num n)))))) .unset) = true := by induction l <;> simp_all [short]
  cases k <;> first | rfl | exact this ..

theorem answer_changes {μ a r Q} (fits : μ.sig.Fits m a true) (h : Answer μ m a r) : Changes a Q m r.2 := fun b o => by
  obtain ⟨_, _, -, -, -, -, -, -, h⟩ := h
  refine (h b o).imp_right fun ⟨⟨n, al, i, l, j, pub, p, s, z, hs, e, _⟩, _, x⟩ => ⟨⟨p, (List.of_mem_zip z).2, e.symm⟩, ?_, fun _ _ k => nomatch x.symm.trans k⟩
  obtain ⟨-, _, ar, ok, -⟩ := fits
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 z
  obtain ⟨_, hy, ar⟩ := mapM_get ar k _ hk
  cases ar
  have := (ok _ (List.mem_flatten.2 ⟨_, List.mem_of_getElem? hy, List.mem_singleton_self _⟩)).2 (by simpa using List.ne_nil_of_mem hs)
  exact e ▸ (Bool.and_eq_true_iff.1 this).2

theorem through_changes {k i} {E : Results} (hE : ∀ f a m r, E f a m r → Same m r.2 ∧ ∀ Q, Changes a Q m r.2) {a r} (h : Through k i E a m r) :
    Changes a (fun v j => (∃ b o, m.cell b o = .part v j) ∨ Moved a v) m r.2 := by
  obtain ⟨Y, y, _, D⟩ := h
  by_cases hk : ∀ b, k ≠ .copy b
  · obtain ⟨p, q, h, a', r₀, x, m1, l1, -, -, ps, -, -, -, hx, S, -, -, e', -⟩ := (kind_iff rfl rfl rfl hk).1 D
    obtain ⟨s, c⟩ := hE _ _ _ _ (y _ _ _ _ hx)
    have sub (p) (hp : .ptr p ∈ a') : .ptr p ∈ a := by unfold passed at ps; split at ps <;> cases ps <;> simp_all <;> grind
    rw [show r.2 = _ from e', Mem.shrink_of_le _ _ (Nat.le_of_eq ((Same.size S.form).trans s.pop.size))]
    refine Changes.trans (fun b o => ?_) s.pop fun b o => ((S.moved (a := a) (fun n w hw ne => ?_) (short_rest k)).2 b o).imp_right
      fun ⟨x, y, z⟩ => ⟨x, y, fun v j e => (z v j e).imp_right .inr⟩
    · by_cases lt : b < m.size
      · rw [cell_pop lt]
        have := c (fun v j => (∃ b o, m.cell b o = .part v j) ∨ Moved a v) b o
        simp only [Mem.cell_push, Array.getElem?_push, Nat.ne_of_lt lt, ite_false] at this
        exact this.imp_right fun ⟨⟨p, hp, e⟩, z⟩ => ⟨⟨p, sub p hp, e⟩, z⟩
      · exact .inl (by simp only [Mem.cell]; rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by omega)])
    · have := List.mem_of_getElem? (List.getElem?_toArray ▸ hw)
      simp only [List.mem_append, List.mem_map, List.mem_singleton, ne, or_false, Val.outlive] at this
      obtain ⟨z, hz, rfl⟩ := this
      split at ne <;> simp_all
  · obtain ⟨_, rfl⟩ : ∃ b, k = .copy b := Classical.byContradiction fun c => hk fun b e => c ⟨b, e⟩
    obtain ⟨-, -, _, _, _, _, _, C, -, -, -, e', -⟩ := (call_iff rfl).1 D
    obtain ⟨d, s, n, h0, -, -, -, -, -, room, bf, -, -, rfl, -⟩ := copying_iff.1 C
    rw [show r.2 = _ from e', Mem.shrink_of_le _ _ (by simp)]
    refine .write (by simpa using Array.mem_of_getElem? h0) rfl room bf fun v j mem => ?_
    obtain ⟨_, -, c⟩ := List.mem_map.1 mem
    exact .inl ⟨_, _, c⟩

end PQ.Join
