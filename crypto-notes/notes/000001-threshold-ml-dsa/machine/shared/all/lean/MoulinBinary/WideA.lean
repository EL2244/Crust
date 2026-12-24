import MoulinBinary.WideDef
import Small.LowEnterA
import Small.VecMapA
/-! What the procedures that read or write a word byte by byte do. -/
namespace Small.Wide
open Threshold Threshold.Processor
open Lang Ir
variable {O : Oracle} {dur : Nat → Bool} {ρ : Places} {A : Array Nat}

def sum (A : Array Nat) (t : Terms) : Nat := (t.map fun u => rd A u.1 <<< u.2).sum
/-- v is the sum of the terms, which lie in A. -/
def Is (A : Array Nat) (t : Terms) (v : Nat) : Prop := v = sum A t ∧ ∀ u ∈ t, u.1 < A.size
def EnvOk (A : Array Nat) (env : List (Nat × Terms)) (s : Lang.St) : Prop := ∀ y t, env.lookup y = some t → Is A t (s.var y)
theorem lit_eq {e : Expr} {k : Nat} (h : lit? e = some k) : e = .lit k := by cases e <;> cases h <;> rfl
theorem given_some {p : Prop} [Decidable p] {a v : Nat} (h : given p a = some v) : p ∧ v = a := by
  unfold given at h
  split at h <;> cases h
  exact ⟨‹_›, rfl⟩
theorem sum_shift (k : Nat) : ∀ t : Terms, sum A (t.map fun u => (u.1, u.2 + k)) = sum A t <<< k
  | [] => (Nat.zero_shiftLeft k).symm
  | u :: t => by
    have := sum_shift k t
    simp only [sum, List.map_cons, List.sum_cons] at this ⊢
    rw [this, Nat.shiftLeft_add, Nat.shiftLeft_eq (_ + _), Nat.add_mul, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq]
theorem terms_sound {env : List (Nat × Terms)} {s : Lang.St} (he : EnvOk A env s) (hA : s.arr 0 = A) (e : Expr) :
    ∀ {t v}, terms env e = some t → e.eval s = some v → Is A t v := by
  induction e with
  | get a i _ =>
    intro t v h ev
    simp only [terms, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨rfl, k, hk, rfl⟩ := h
    obtain rfl := lit_eq hk
    obtain ⟨a, rfl⟩ := given_some (show given (k < (s.arr 0).size) (rd (s.arr 0) k) = some v from ev)
    rw [hA] at a ⊢
    exact ⟨by simp [sum], by simpa using a⟩
  | var y => intro t v h ev; cases ev; exact he y t h
  | bin op w a b iha ihb =>
    intro t v h ev
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at ev
    obtain ⟨x, ea, z, eb, ev⟩ := ev
    rw [terms] at h
    split at h
    · rename_i o
      subst o
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨t1, h1, t2, h2, rfl⟩ := h
      obtain ⟨rfl, i1⟩ := iha h1 ea
      obtain ⟨rfl, i2⟩ := ihb h2 eb
      obtain ⟨-, rfl⟩ := given_some ev
      exact ⟨by simp [sum], fun u hu => (List.mem_append.1 hu).elim (i1 u) (i2 u)⟩
    · split at h
      · rename_i o
        subst o
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨k, hk, t1, h1, rfl⟩ := h
        obtain rfl := lit_eq hk
        cases eb
        obtain ⟨rfl, i1⟩ := iha h1 ea
        obtain ⟨-, rfl⟩ := given_some ev
        exact ⟨(sum_shift _ _).symm, fun u hu => by obtain ⟨u', h', rfl⟩ := List.mem_map.1 hu; exact i1 u' h'⟩
      · cases h
  | _ => intro t v h; cases h

theorem gathers_sound {nv : Nat} (c : Stmt) : ∀ {env env' e m k t r}, gathers nv c env = some (env', e) → m.vars.size = nv →
    m.read (ρ.at 0) = A → EnvOk A env m → Big O dur c ρ m k t r →
    ∃ m' l, r = some (m', k) ∧ m'.arrs = m.arrs ∧ m'.vars.size = nv ∧ t = List.map .leak l ∧ l.length = e ∧ EnvOk A env' m' := by
  induction c with
  | skip => intro env env' e m k t r h hn _ he ⟨a, b⟩; cases h; exact ⟨m, [], b, rfl, hn, a, rfl, he⟩
  | seq a b iha ihb =>
    intro env env' e m k t r h hn hA he ⟨t1, r1, b1, b2⟩
    simp only [gathers, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨e1, c1⟩, h1, ⟨e2, c2⟩, h2, rfl, rfl⟩ := h
    obtain ⟨m1, l1, rfl, a1, n1, rfl, rfl, k1⟩ := iha h1 hn hA he b1
    obtain ⟨t2, b2, rfl⟩ := b2
    obtain ⟨m2, l2, rfl, a2, n2, rfl, rfl, k2⟩ := ihb h2 n1 (by rw [← hA]; simp only [Lang.St.read, Lang.St.arr, a1]) k1 b2
    exact ⟨m2, l1 ++ l2, rfl, a2.trans a1, n2, (List.map_append ..).symm, List.length_append, k2⟩
  | call g body res x args arrs _ =>
    intro env env' e m k t r h hn hA he hb
    simp only [gathers] at h
    split at h
    case h_2 => cases h
    rename_i y z _
    simp only [Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨z0, hy, hl⟩, o, ho, T, hT, rfl, rfl⟩ := h
    obtain ⟨vs, rs, t1, t2, t3, r3, t4, ⟨rfl, rfl⟩, ⟨q, _, _, _, ⟨_, _, ⟨eo, rfl⟩, ⟨el, rfl⟩, qa, qb, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, -, ⟨rfl, rfl⟩,
      ⟨_, ⟨v, ev, rfl, rfl⟩, rfl⟩, rfl⟩ := hb
    rw [lit_eq ho] at eo
    cases eo
    have ar : (entered g [] m).arrs = m.arrs := by simp [entered, Head.frame, List.isEmpty_iff.1 hl]
    have ar' : (left m (entered g [] m)).arrs = m.arrs := by simp [left, ar]
    obtain ⟨rfl, inb⟩ := terms_sound (A := m.read (ρ.ptr q)) (env := []) nofun (by
      rw [view_arr, at_old (r := ρ.ptr q) rfl]; simp only [Lang.St.read, Lang.St.arr, ar]) res hT ev
    rw [z0, view_arr, hA] at qb
    have le : A.size ≤ (ρ.at 0).len := hA ▸ size_slice_le
    have sub : ∀ u ∈ T, q.off + u.1 < A.size ∧ rd (m.read (ρ.ptr q)) u.1 = rd A (q.off + u.1) := fun u hu => by
      have : u.1 < q.len := Nat.lt_of_lt_of_le (inb u hu) size_slice_le
      refine ⟨by omega, ?_⟩
      rw [← hA, Lang.St.read, Lang.St.read, rd_slice_lt (by exact this), rd_slice_lt (by omega)]
      simp only [Places.ptr, qa, z0, Nat.add_assoc]
    refine ⟨_, [_, _, _, _, _], rfl, ar', by rw [← hn]; exact size_wr, rfl, rfl, fun y' t' e' => ?_⟩
    rw [List.lookup_cons] at e'
    split at e'
    · rename_i same
      cases e'
      obtain rfl := beq_iff_eq.1 same
      refine ⟨(rd_wr_same (show y' < m.vars.size by omega)).trans ?_, fun u hu => by
        obtain ⟨u', h', rfl⟩ := List.mem_map.1 hu; exact (sub u' h').1⟩
      simp only [sum, List.map_map]
      exact congrArg _ (List.map_congr_left fun u hu => by rw [(sub u hu).2]; rfl)
    · rename_i ne
      have : (Lang.St.setO (left m (entered g [] m)) (some y) (sum (m.read (ρ.ptr q)) T)).var y' = m.var y' := rd_wr_ne (by simpa using ne)
      rw [this]; exact he y' t' e'
  | _ => intro env env' e m k t r h; cases h

/-- Bytes j to j + n - 1 of x go to the same entries of r. -/
def Chain (r : Region) (x : Nat) : Nat → Nat → Lang.St → Lang.St → Prop
  | _, 0, m, m' => m'.arrs = m.arrs
  | j, n + 1, m, m' => j < r.len ∧ ∃ m1 : Lang.St, m1.arrs = (m.change r.a (wr · (r.off + j) (x >>> (8 * j) % 256))).arrs ∧ Chain r x (j + 1) n m1 m'
theorem Chain.start {r : Region} {x : Nat} {m0 m m' : Lang.St} (e : m.arrs = m0.arrs) : ∀ {n j}, Chain r x j n m m' → Chain r x j n m0 m'
  | 0, _, h => h.trans e
  | _ + 1, _, ⟨a, m1, b, c⟩ => ⟨a, m1, by rw [b]; simp only [St.change, e], c⟩
theorem Chain.trans {r : Region} {x k : Nat} {m'' : Lang.St} : ∀ {n j m m'}, Chain r x j n m m' → Chain r x (j + n) k m' m'' → Chain r x j (n + k) m m''
  | 0, _, _, _, h, h' => by rw [Nat.zero_add]; exact h'.start h
  | n + 1, j, _, _, ⟨a, m1, b, c⟩, h' => by
    rw [Nat.add_right_comm]
    exact ⟨a, m1, b, c.trans (by rwa [Nat.add_assoc, Nat.add_comm 1])⟩
theorem byte_eval {e z : Expr} {s : Lang.St} {v : Nat} (h : byte e = some z) (ev : e.eval s = some v) :
    ∃ k, z.eval s = some k ∧ v = s.var 0 >>> k % 256 := by
  unfold byte at h
  split at h <;> try cases h
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
  simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at ev
  obtain ⟨_, ⟨_, rfl, k, ek, ev⟩, rfl⟩ := ev
  obtain ⟨-, rfl⟩ := given_some ev
  exact ⟨k, ek, rfl⟩
theorem spells_sound (c : Stmt) : ∀ {j j' m k t r}, spells c j = some j' → Big O dur c ρ m k t r →
    ∃ m' l n, r = some (m', k) ∧ m'.vars = m.vars ∧ t = List.map .leak l ∧ l.length = 3 * n ∧ j' = j + n ∧ Chain (ρ.at 0) (m.var 0) j n m m' := by
  induction c with
  | seq a b iha ihb =>
    intro j j' m k t r h ⟨t1, r1, b1, b2⟩
    obtain ⟨j1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨m1, l1, n1, rfl, a1, rfl, c1, rfl, k1⟩ := iha h1 b1
    obtain ⟨t2, b2, rfl⟩ := b2
    obtain ⟨m2, l2, n2, rfl, a2, rfl, c2, rfl, k2⟩ := ihb h2 b2
    rw [show m1.var 0 = m.var 0 by simp only [Lang.St.var, a1]] at k2
    exact ⟨m2, l1 ++ l2, n1 + n2, rfl, a2.trans a1, (List.map_append ..).symm, by rw [List.length_append]; omega, Nat.add_assoc .., k1.trans k2⟩
  | put a i e =>
    rintro j j' m k t r h ⟨q, v, _, ⟨ei, rfl⟩, ev, hq, rfl, rfl⟩
    simp only [spells, Option.ite_none_right_eq_some, Option.some.injEq, Option.bind_eq_some_iff] at h
    obtain ⟨⟨rfl, hi, z, hz, hk⟩, rfl⟩ := h
    rw [lit_eq hi] at ei
    cases ei
    obtain ⟨k', ek, rfl⟩ := byte_eval hz ev
    rw [lit_eq hk] at ek
    cases ek
    exact ⟨_, [_, _, _], 1, rfl, rfl, rfl, rfl, rfl, hq, _, rfl, rfl⟩
  | _ => intro j j' m k t r h; cases h
theorem looped_sound {nv n : Nat} {c : Stmt} {m k t r} (h : looped nv c = some n) (hn : m.vars.size = nv) (hb : Big O dur c ρ m k t r) :
    ∃ m' l, r = some (m', k) ∧ t = List.map .leak l ∧ l.length = 4 + 3 * n ∧ Chain (ρ.at 0) (m.var 0) 0 n m m' := by
  unfold looped at h
  split at h <;> try cases h
  rename_i i lo hi a u e
  split at h <;> try cases h
  rename_i op w c v hz
  simp only [Option.ite_none_right_eq_some] at h
  obtain ⟨⟨h0, rfl, rfl, rfl, pos, lt, rfl, rfl⟩, hh⟩ := h
  obtain ⟨_, _, _, _, t3, ⟨e1, rfl⟩, ⟨e2, rfl⟩, it, rfl⟩ := hb
  rw [lit_eq h0] at e1
  rw [lit_eq hh] at e2
  cases e1; cases e2
  have key : ∀ cnt j (m1 : Lang.St) t r, m1.vars.size = nv → Iter (fun j s => Big O dur (.put 0 (.var v) e) ρ (s.set v j)) cnt j m1 k t r →
      ∃ m' l, r = some (m', k) ∧ t = List.map .leak l ∧ l.length = 3 * cnt ∧ Chain (ρ.at 0) (m1.var 0) j cnt m1 m' := fun cnt => by
    induction cnt with
    | zero => exact fun j m1 t r _ ⟨a, b⟩ => ⟨m1, [], b, a, rfl, rfl⟩
    | succ cnt ih =>
      rintro j m1 t r n1 ⟨_, _, ⟨q, x, _, ⟨ei, rfl⟩, ev, hq, rfl, rfl⟩, t2, it, rfl⟩
      have vj : (ρ.view (m1.set v j)).var v = j := rd_wr_same (by omega)
      have v0 : (ρ.view (m1.set v j)).var 0 = m1.var 0 := rd_wr_ne (by omega)
      obtain rfl : q = j := (Option.some.inj ei).symm.trans vj
      obtain ⟨k', ek, rfl⟩ := byte_eval hz ev
      simp only [Expr.eval, Option.bind_eq_bind, Option.bind_some, vj] at ek
      obtain ⟨-, rfl⟩ := given_some ek
      obtain ⟨m', l, rfl, rfl, ll, ch⟩ := ih _ _ _ _ (by rw [← n1]; exact size_wr) it
      rw [v0, show ∀ a f, ((m1.set v q).change a f).var 0 = m1.var 0 from fun _ _ => v0] at ch
      exact ⟨m', _ :: _ :: _ :: l, rfl, rfl, by simp only [List.length_cons]; omega, hq, _, by rfl, ch⟩
  obtain ⟨m', l, rfl, rfl, ll, ch⟩ := key _ _ _ _ _ hn it
  exact ⟨m', _ :: _ :: _ :: _ :: l, rfl, rfl, by simp only [List.length_cons]; omega, ch⟩

end Small.Wide
