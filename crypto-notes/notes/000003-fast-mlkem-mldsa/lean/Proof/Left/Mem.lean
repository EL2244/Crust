import Proof.Left.Rel
import Proof.Left.Bits
/-! # Reading and writing -/
namespace PQ.Left
open NistP.Edge
variable {Γ : Ctx} {s t : S} {m m' n n' : View}

theorem Obj.quiet_not {o : Obj} (h : o.quiet = true) (i : Nat) : ¬o.Differs i := by
  simp only [Obj.quiet, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [Obj.Differs, beq_zero_bit h.1, h.2]

/-- The bytes outside the mask are equal. -/
theorem mask_sound {a : V} {p : Ptr} {k i} (e : Equal Γ s m m') (h : a.Is Γ (.ptr p)) (hi : i < k) (z : (s.mask a k).testBit i = false) :
    m.cell p.blk (p.off + i) = m'.cell p.blk (p.off + i) := by
  have no : (ones k).testBit i ≠ false := by simp [testBit_ones, hi]
  unfold S.mask at z
  split at z
  case h_2 => exact absurd z no
  rename_i r off
  obtain ⟨real, q, hq, b, o⟩ := h
  cases hq
  rw [b]
  split at z
  · rename_i x c hx
    rw [o c rfl]
    refine e.cells r x _ hx real fun d => ?_
    unfold Obj.part at z
    cases y : x.rest && Nat.blt x.size (c + k) <;> simp only [y, Bool.cond_false, Bool.cond_true] at z
    · rcases d with d | d
      · simp [testBit_bits, hi, d] at z
      · simp [d.1, ← Bool.not_eq_true] at y; omega
    · exact no z
  · rename_i x hx
    cases y : x.quiet <;> simp only [y, Bool.cond_false, Bool.cond_true] at z
    · exact absurd z no
    · exact e.cells r x _ hx real (x.quiet_not y _)
  · exact absurd z no

theorem calm_sound {a : V} {p : Ptr} (e : Equal Γ s m m') (h : a.Is Γ (.ptr p)) (z : s.calm a = true) : m.cell p.blk = m'.cell p.blk := by
  cases a <;> simp only [S.calm, Bool.false_eq_true] at z
  obtain ⟨real, q, hq, b, -⟩ := h
  cases hq
  obtain ⟨o, ho, z⟩ := (Option.any_eq_true ..).1 z
  exact b ▸ funext fun i => e.cells _ o i ho real (o.quiet_not z i)

theorem find_mem {r off k v} : ∀ {l : List Fact}, find r off k l = some v → (⟨r, off, k, v⟩ : Fact) ∈ l
  | x :: l, h => by
    unfold find at h
    cases c : Nat.beq x.off off && Nat.beq x.n k && decide (x.r = r) <;> simp only [c, Bool.cond_false, Bool.cond_true] at h
    · exact List.mem_cons_of_mem _ (find_mem h)
    · simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at c
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := c
      cases h; exact List.mem_cons_self ..

theorem level_is {h x} : (level h).Is Γ x := by unfold level; cases Nat.beq h 0 <;> trivial
theorem level_low {h} (z : (level h).isHigh = false) : Nat.beq h 0 = true := by
  unfold level at z; cases c : Nat.beq h 0 <;> simp_all [V.isHigh]

theorem load_is {k a p y} (h : Holds Γ s m) (ha : V.Is Γ a (.ptr p)) (e : decode (m.read p.blk p.off k) = some y) : (load s k a).Is Γ y := by
  unfold load
  split
  case h_2 => exact level_is
  rename_i r c
  cases f : find r c k s.facts with
  | none => exact level_is
  | some v =>
    obtain ⟨-, q, hq, b, o⟩ := ha
    cases hq
    obtain ⟨-, z, hz, is⟩ := h.facts _ (find_mem f)
    rw [b, o c rfl, hz] at e
    cases e; exact is

theorem load_same {k a p} (_ : Holds Γ s m) (e : Equal Γ s m m') (ha : V.Is Γ a (.ptr p)) (z : (load s k a).isHigh = false) :
    m.read p.blk p.off k = m'.read p.blk p.off k := by
  have low : (level (s.mask a k)).isHigh = false → m.read p.blk p.off k = m'.read p.blk p.off k := fun z =>
    List.map_congr_left fun i hi => mask_sound e ha (List.mem_range.1 hi) (beq_zero_bit (level_low z) i)
  unfold load at z
  split at z
  case h_2 => exact low z
  rename_i r c
  cases f : find r c k s.facts with
  | none => exact low (by simpa only [f, Option.getD_none] using z)
  | some v =>
    obtain ⟨-, q, hq, b, o⟩ := ha
    cases hq
    rw [b, o c rfl]
    exact e.facts _ (find_mem f)

theorem obj_set {r r' : Ref} {o o' : Obj} (e : s.obj r = some o) (ng : ∀ g, r ≠ .glob g) (F : List Fact) :
    ({ s.setObj r o' with facts := F } : S).obj r' = if r' = r then some o' else s.obj r' := by
  cases r
  case glob => exact absurd rfl (ng _)
  all_goals
    have := (List.getElem?_eq_some_iff.1 e).1
    cases r' <;> simp only [S.obj, S.setObj, List.getElem?_set, reduceCtorEq, ite_false, Ref.arg.injEq, Ref.loc.injEq, this, ite_true, eq_comm]

theorem out_not_glob {r o} (e : s.obj r = some o) (out : o.out = true) (g : Nat) : r ≠ .glob g := by
  rintro rfl; cases e; cases out

theorem set_top (r : Ref) (o : Obj) : (s.setObj r o).locs.length = s.locs.length := by cases r <;> simp [S.setObj]
theorem set_vars (r : Ref) (o : Obj) : (s.setObj r o).vars = s.vars := by cases r <;> rfl

/-- A change of the block of `r` leaves the other objects alone. -/
theorem Changed.other {r r' o W} (c : Changed m n (Γ.at r) W) (a : Holds Γ s m) (e : s.obj r = some o) (out : o.out = true) (real : Γ.Real r)
    (real' : Γ.Real r') (ne : r' ≠ r) (i : Nat) : n.cell (Γ.at r') i = m.cell (Γ.at r') i :=
  (c.cell _ i).resolve_right fun h => (a.apart r r' o e out real real' ne.symm).elim (· h.1.symm) fun z => by have := h.2.1; omega

theorem Changed.read {r o W} (c : Changed m n (Γ.at r) W) (a : Holds Γ s m) (e : s.obj r = some o) (out : o.out = true) (real : Γ.Real r)
    {x : Fact} (hx : x ∈ s.facts) (away : x.r = r → ∀ i < x.n, ¬W (x.off + i)) : n.read (Γ.at x.r) x.off x.n = m.read (Γ.at x.r) x.off x.n :=
  List.map_congr_left fun i hi => by
    by_cases z : x.r = r
    · exact (c.cell _ _).resolve_right fun h => away z i (List.mem_range.1 hi) h.2.2
    · exact c.other a e out real (a.facts x hx).1 z _

theorem holds_set {r o o' W F} (c : Changed m n (Γ.at r) W) (a : Holds Γ s m) (e : s.obj r = some o) (out : o.out = true) (real : Γ.Real r)
    (like : o'.size = o.size ∧ o'.free = o.free ∧ o'.out = o.out ∧ o'.after = o.after)
    (fixed : ∀ i, o'.fixed.testBit i = true → o.fixed.testBit i = true ∨ o.after.testBit i = true)
    (hF : ∀ x ∈ F, x ∈ s.facts ∧ (x.r = r → ∀ i < x.n, ¬W (x.off + i))) : Holds Γ { s.setObj r o' with facts := F } n := by
  have ng := out_not_glob e out
  have back : ∀ r' y, ({ s.setObj r o' with facts := F } : S).obj r' = some y → ∃ z, s.obj r' = some z ∧ y.size = z.size ∧ y.free = z.free ∧ y.out = z.out ∧
      ∀ i, y.after.testBit i = true ∨ y.fixed.testBit i = true → z.after.testBit i = true ∨ z.fixed.testBit i = true := fun r' y h => by
    rw [obj_set e ng] at h
    split at h
    · rename_i q; cases h
      exact ⟨o, q ▸ e, like.1, like.2.1, like.2.2.1, fun i h => h.elim (.inl <| like.2.2.2 ▸ ·) fun h => (fixed i h).symm⟩
    · exact ⟨y, h, rfl, rfl, rfl, fun _ => id⟩
  refine ⟨c.size.trans (a.size.trans (congrArg _ (set_top r o').symm)), fun g hg => ⟨?_, c.extent ▸ (a.const g hg).2⟩, fun r' y h re u f => ?_,
    fun r1 r2 y h u => ?_, fun x hx => ?_, fun x hx => a.low x (hF x hx).1, fun j y i h z => ?_⟩
  · rw [← (a.const g hg).1]; exact funext (c.other (r' := .glob g) a e out real hg (ng g).symm)
  · obtain ⟨z, p, q⟩ := back r' y h
    rw [c.extent, q.1]; exact a.extent r' z p re (q.2.2.1 ▸ u) (q.2.1 ▸ f)
  · obtain ⟨z, p, q⟩ := back r1 y h
    rw [c.extent]; exact a.apart r1 r2 z p (q.2.2.1 ▸ u)
  · rw [c.read a e out real (hF x hx).1 (hF x hx).2]; exact a.facts x (hF x hx).1
  · obtain ⟨w, p, q⟩ := back (.arg j) y h
    exact a.after j w i p (q.2.2.2 i z)

/-- A change of the object `r` in both runs, outside its fixed bytes. -/
theorem moves_set {r o o' W F} {A : Prop} (c : Changed m n (Γ.at r) W) (c' : Changed m' n' (Γ.at r) W) (a : Holds Γ s m) (a' : Holds Γ s m')
    (e : s.obj r = some o) (out : o.out = true) (real : Γ.Real r) (like : o'.size = o.size ∧ o'.free = o.free ∧ o'.out = o.out ∧ o'.after = o.after)
    (fixed : ∀ i, o'.fixed.testBit i = true → o.fixed.testBit i = true ∨ o.after.testBit i = true)
    (kept : ∀ i, o.fixed.testBit i = true → o'.fixed.testBit i = true ∧ ¬W i)
    (hF : ∀ x ∈ F, x ∈ s.facts ∧ (x.r = r → ∀ i < x.n, ¬W (x.off + i)))
    (eq : Equal Γ s m m' → A → ∀ i, ¬o'.Differs i → (∃ j, r = .arg j) ∧ o'.fixed.testBit i = true ∨ n.cell (Γ.at r) i = n'.cell (Γ.at r) i) :
    Moves Γ s m m' { s.setObj r o' with facts := F } n n' A True := by
  have ng := out_not_glob e out
  refine ⟨holds_set c a e out real like fixed hF, holds_set c' a' e out real like fixed hF, set_top r o', fun ⟨j, y, i, h, re, z, ne⟩ => ?_, fun q x => ?_⟩
  · by_cases w : Ref.arg j = r
    · subst w
      cases e.symm.trans h
      have k := kept i z
      refine ⟨j, o', i, (obj_set (r' := .arg j) e ng F).trans (ite_eq_left rfl), re, k.1, ?_⟩
      exact fun u => ne (((c.cell _ i).resolve_right fun h => k.2 h.2.2).symm.trans (u.trans ((c'.cell _ i).resolve_right fun h => k.2 h.2.2)))
    · refine ⟨j, y, i, (obj_set (r' := .arg j) e ng F).trans ((ite_eq_right w).trans h), re, z, ?_⟩
      exact fun u => ne ((c.other a e out real re w i).symm.trans (u.trans (c'.other a' e out real re w i)))
  · refine (Classical.em _).imp_right fun nb => ⟨⟨fun r' y i h re d => ?_, fun x hx => ?_⟩, trivial⟩
    · rw [obj_set e ng] at h
      split at h
      · rename_i w
        subst w
        cases h
        rcases eq q x i d with ⟨⟨j, rfl⟩, z⟩ | z
        · exact Classical.byContradiction fun u => nb ⟨j, _, i, (obj_set (r' := .arg j) e ng F).trans (ite_eq_left rfl), re, z, u⟩
        · exact z
      · rename_i w
        rw [c.other a e out real re w, c'.other a' e out real re w]
        exact q.cells r' y i h re d
    · rw [c.read a e out real (hF x hx).1 (hF x hx).2, c'.read a' e out real (hF x hx).1 (hF x hx).2]
      exact q.facts x (hF x hx).1

theorem write_sound {r off k h} (e : s.write r off k h = some t) (real : Γ.Real r) (a : Holds Γ s m) (a' : Holds Γ s m')
    (c : Changed m n (Γ.at r) fun o => off ≤ o ∧ o < off + k) (c' : Changed m' n' (Γ.at r) fun o => off ≤ o ∧ o < off + k) :
    t.vars = s.vars ∧ Moves Γ s m m' t n n' (∀ i < k, h.testBit i = false → n.cell (Γ.at r) (off + i) = n'.cell (Γ.at r) (off + i)) True := by
  unfold S.write at e
  split at e
  case h_2 => cases e
  rename_i o ho
  cases z : o.out && Nat.beq (o.fixed &&& span off k) 0 <;> simp only [z, Bool.cond_false, Bool.cond_true] at e
  · cases e
  simp only [Bool.and_eq_true] at z
  obtain ⟨b, e, bb⟩ : ∃ b, some ({ s.setObj r { o with high := without (without o.high (span off k) ||| (h % 2 ^ k) <<< off) b, fixed := o.fixed ||| b } with
      facts := s.facts.filter (Fact.apart r off k) } : S) = some t ∧ ∀ i, b.testBit i = true → (∃ j, r = .arg j) ∧ o.after.testBit i = true :=
    ⟨_, e, by cases r <;> simp +contextual⟩
  cases e
  refine ⟨set_vars .., moves_set c c' a a' ho z.1 real ⟨rfl, rfl, rfl, rfl⟩ (fun i u => ?_) (fun i u => ⟨by simp [u], fun w => ?_⟩) (fun x hx => ?_) fun q x i d => ?_⟩
  · simp only [Nat.testBit_or, Bool.or_eq_true] at u
    exact u.imp_right fun u => (bb i u).2
  · have := beq_zero_bit z.2 i
    simp [u, testBit_span, w] at this
  · obtain ⟨p, u⟩ := List.mem_filter.1 hx
    refine ⟨p, fun w i hi => ?_⟩
    simp only [Fact.apart, w, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.ble_eq] at u
    omega
  · cases y : b.testBit i
    case true => exact .inl ⟨(bb i y).1, by simp [y]⟩
    refine .inr ?_
    simp only [Obj.Differs, testBit_without, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, testBit_span, y, not_or] at d
    by_cases w : off ≤ i ∧ i < off + k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le w.1
      have lt : j < k := by omega
      exact x j lt (by simpa [lt] using d.1)
    · rw [(c.cell _ i).resolve_right fun h => w h.2.2, (c'.cell _ i).resolve_right fun h => w h.2.2]
      refine q.cells r o i ho real fun u => u.elim (fun u => d.1 ?_) d.2
      simp [u, w]

theorem smear_sound {r high} (e : s.smear r high = some t) (real : Γ.Real r) (a : Holds Γ s m) (a' : Holds Γ s m')
    (c : Changed m n (Γ.at r) fun _ => True) (c' : Changed m' n' (Γ.at r) fun _ => True) :
    t.vars = s.vars ∧ Moves Γ s m m' t n n' (high = false → ∀ o, n.cell (Γ.at r) o = n'.cell (Γ.at r) o ∨
      n.cell (Γ.at r) o = m.cell (Γ.at r) o ∧ n'.cell (Γ.at r) o = m'.cell (Γ.at r) o) True := by
  unfold S.smear at e
  split at e
  case h_2 => cases e
  rename_i o ho
  cases z : o.out && Nat.beq o.fixed 0 <;> simp only [z, Bool.cond_false, Bool.cond_true] at e
  · cases e
  simp only [Bool.and_eq_true] at z
  cases e
  refine ⟨set_vars .., moves_set c c' a a' ho z.1 real (by cases high <;> exact ⟨rfl, rfl, rfl, rfl⟩) (fun i u => .inl (by cases high <;> exact u))
    (fun i u => by simp [beq_zero_bit z.2 i] at u) (fun x hx => ?_) fun q x i d => .inr ?_⟩
  · obtain ⟨p, u⟩ := List.mem_filter.1 hx
    exact ⟨p, fun w => by simp [w] at u⟩
  · cases high
    · exact (x rfl i).elim id fun y => y.1.trans ((q.cells r o i ho real d).trans y.2.symm)
    simp only [Bool.cond_true, Obj.Differs, Nat.testBit_or, testBit_ones, Bool.or_eq_true, decide_eq_true_eq, not_or, not_and] at d
    have le : o.size ≤ i := by omega
    have f : o.rest = false ∧ o.free = false := by
      cases u : o.rest <;> cases v : o.free <;> simp_all
    have x1 := a.extent r o ho real z.1 f.2
    have x2 := a'.extent r o ho real z.1 f.2
    rw [(c.cell _ i).resolve_right fun h => by have := h.2.1; omega, (c'.cell _ i).resolve_right fun h => by have := h.2.1; omega]
    exact q.cells r o i ho real fun u => u.elim d.1.2 fun u => by simp [f.1] at u

end PQ.Left
