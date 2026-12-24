import Proof.Join.Defs
/-! # Code without branches, calls and assignments -/
namespace PQ.Join
open NistP.Edge Top

inductive Str (v : Array Val) : Code → Mem → Val → Mem → List Event → Prop
  | unset {m} : Str v .unset m .unset m []
  | num {n m} : Str v (.num n) m (.int n) m []
  | get {x m w} : v[x]? = some w → w ≠ .unset → Str v (.get x) m w m []
  | step {z : Int} {t a b m p m1 l1 i m2 l2} : Str v a m (.ptr p) m1 l1 → Str v b m1 (.int i) m2 l2 →
      p.lo ≤ p.off + z * t.val i ∧ p.off + z * t.val i ≤ p.hi →
      Str v (.step z t a b) m (.ptr { p with off := (p.off + z * t.val i).toNat }) m2 (l2 ++ l1)
  | load {n a m p m1 l1 x} : Str v a m (.ptr p) m1 l1 → m1.ok p n n = true → decode (m1.read p n) = some x →
      Str v (.load n a) m x m1 (.touch p.blk p.off n :: l1)
  | store {n a b m p m1 l1 x m2 l2 c} : Str v a m (.ptr p) m1 l1 → Str v b m1 x m2 l2 → encode n x = some c →
      m2.room p c.length n = true → c.all (·.before (p.blk + 1)) = true →
      Str v (.store n a b) m x (m2.write p c) (.touch p.blk p.off c.length :: (l2 ++ l1))
  | seq {a b m x m1 l1 y m2 l2} : Str v a m x m1 l1 → Str v b m1 y m2 l2 → Str v (.seq a b) m y m2 (l2 ++ l1)

def simple : Code → Bool
  | .unset | .num _ | .get _ => true
  | .load _ a => simple a
  | .step _ _ a b | .store _ a b | .seq a b => simple a && simple b
  | _ => false

def Chain (v : Array Val) : List Code → Mem → List Val → Mem → List Event → Prop
  | [], m, xs, m', l => xs = [] ∧ m' = m ∧ l = []
  | c :: r, m, xs, m', l => ∃ x ys m1 l1 l2, xs = x :: ys ∧ Str v c m x m1 l1 ∧ Chain v r m1 ys m' l2 ∧ l = l2 ++ l1

variable {P : Program} {X : Outside} {Λ : Leak}

theorem fetch_run (p n al v m s) : fetch p n al ⟨v, m, s⟩ =
    if m.ok p n al then some (.ok (m.read p n), ⟨v, m, .touch p.blk p.off n :: s⟩) else none := by
  by_cases h : m.ok p n al <;> simp [fetch, bind_run, need, see, look, act_run, h]

theorem put_run (p l al v m s) : put p l al ⟨v, m, s⟩ = if m.room p l.length al && l.all (·.before (p.blk + 1)) then
    some (.ok (), ⟨v, m.write p l, .touch p.blk p.off l.length :: s⟩) else none := by
  split <;> rename_i h <;> simp only [put, bind_run, need, see, NistP.Edge.change, act_run, h] <;> rfl

theorem one {a v m x m1 l1} (h : Ev P X Λ (.code a) v m (.ok [x]) v m1 l1) : Ev P X Λ (.list [a]) v m (.ok [x]) v m1 l1 :=
  .cons h .nil

theorem Str.ev {v c m x m' l} (h : Str v c m x m' l) : Ev P X Λ (.code c) v m (.ok [x]) v m' l := by
  induction h with
  | unset | num => exact .op (e := .ok _) (l2 := []) rfl .nil rfl
  | get h k => exact .op (e := .ok _) (l2 := []) rfl .nil (by simp [action, act_run, h, k])
  | step _ _ h i1 i2 => exact .op (e := .ok _) (l2 := []) rfl (.cons i1 (one i2)) (by simp only [action, h, and_self, ite_true]; rfl)
  | load _ h k i1 => exact .op (e := .ok _) (l2 := [_]) rfl (one i1) (by simp [action, fetch_run, bind_run, must, act_run, h, k])
  | store _ _ h k b i1 i2 =>
    exact .op (e := .ok _) (l2 := [_]) rfl (.cons i1 (one i2))
      (by simp only [action, put_run, bind_run, must, act_run, h, k, b, pure_run, Option.map, Bool.and_self, ite_true])
  | seq _ _ i1 i2 => exact .seq i1 i2

theorem Chain.ev {v} : ∀ {a m xs m' l}, Chain v a m xs m' l → Ev P X Λ (.list a) v m (.ok xs) v m' l
  | [], _, _, _, _, ⟨rfl, rfl, rfl⟩ => .nil
  | _ :: _, _, _, _, _, ⟨_, _, _, _, _, rfl, h, k, rfl⟩ => .cons h.ev k.ev

theorem simple_operands {c a} (h : operands c = some a) (s : simple c = true) : a.all simple = true := by
  cases c <;> cases h <;> simp_all [simple]

theorem straight {t v m e v' m' l} (D : Ev P X Λ t v m e v' m' l) : match t with
    | .code c => simple c = true → ∃ x, e = .ok [x] ∧ v' = v ∧ Str v c m x m' l
    | .list a => a.all simple = true → ∃ xs, e = .ok xs ∧ v' = v ∧ Chain v a m xs m' l
    | _ => True := by
  induction D with
  | nil => exact fun _ => ⟨[], rfl, rfl, rfl, rfl, rfl⟩
  | cons _ _ i1 i2 =>
    simp only [List.all_cons, Bool.and_eq_true]; intro s
    obtain ⟨x, e, rfl, h⟩ := i1 s.1; cases e
    obtain ⟨xs, rfl, rfl, k⟩ := i2 s.2
    exact ⟨_, rfl, rfl, _, _, _, _, _, rfl, h, k, rfl⟩
  | consJump _ i1 => simp only [List.all_cons, Bool.and_eq_true]; exact fun s => nomatch i1 s.1
  | opJump o _ i1 => exact fun s => nomatch i1 (simple_operands o s)
  | @op c _ _ _ _ _ _ _ e _ _ _ o _ a i1 =>
    intro s
    obtain ⟨xs, k, rfl, h⟩ := i1 (simple_operands o s); cases k
    cases c <;> cases o <;> simp only [simple, Bool.false_eq_true] at s
    · obtain ⟨rfl, rfl, rfl⟩ := h; cases a; exact ⟨_, rfl, rfl, .unset⟩
    · obtain ⟨rfl, rfl, rfl⟩ := h; cases a; exact ⟨_, rfl, rfl, .num⟩
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [action, act_run, Option.map_map, Option.map_eq_some_iff, Option.filter_eq_some_iff] at a
      obtain ⟨w, k, a⟩ := a; cases a
      exact ⟨_, rfl, rfl, .get k.1 (by simpa using k.2)⟩
    · obtain ⟨x, _, _, _, _, rfl, h1, ⟨y, _, _, _, _, rfl, h2, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := h
      cases x <;> cases y <;> simp only [action] at a <;> try cases a
      split at a <;> cases a
      refine ⟨_, rfl, rfl, ?_⟩; simpa using Str.step h1 h2 ‹_›
    · obtain ⟨x, _, _, _, _, rfl, h1, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
      cases x <;> simp only [action] at a <;> try cases a
      simp only [fetch_run, bind_run] at a
      split at a <;> rename_i k <;> split at k <;> cases k <;> try cases a
      simp only [must, act_run, Option.map_map, Option.map_eq_some_iff] at a
      obtain ⟨y, d, a⟩ := a; cases a
      exact ⟨_, rfl, rfl, .load h1 ‹_› d⟩
    · obtain ⟨x, _, _, _, _, rfl, h1, ⟨y, _, _, _, _, rfl, h2, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := h
      cases x <;> simp only [action] at a <;> try cases a
      obtain ⟨c, d, a⟩ := must_bind a
      simp only [put_run, bind_run] at a
      split at a <;> rename_i k <;> split at k <;> cases k <;> cases a
      rename_i k; simp only [Bool.and_eq_true] at k
      refine ⟨_, rfl, rfl, ?_⟩; simpa using Str.store h1 h2 d k.1 k.2
  | seq _ _ i1 i2 =>
    simp only [simple, Bool.and_eq_true]; intro s
    obtain ⟨x, e, rfl, h⟩ := i1 s.1; cases e
    obtain ⟨y, rfl, rfl, k⟩ := i2 s.2
    exact ⟨_, rfl, rfl, .seq h k⟩
  | jump c _ i1 =>
    intro s
    rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp only [simple, Bool.and_eq_true, Bool.false_eq_true] at s
    exact nomatch i1 s.1
  | outside | inside => trivial
  | _ => exact nofun

theorem Str.calm {v c m x m' l} (h : Str v c m x m' l) : l.countP mark = 0 := by
  induction h <;> simp_all [mark]

theorem Str.form {v c m x m' l} (h : Str v c m x m' l) (b : Nat) : form m' b = form m b := by
  induction h with
  | step _ _ _ i1 i2 | seq _ _ i1 i2 => exact i2.trans i1
  | load _ _ _ i1 => exact i1
  | store _ _ _ _ _ i1 i2 => exact (Mem.shape_write ..).trans (i2.trans i1)
  | _ => rfl

end PQ.Join
