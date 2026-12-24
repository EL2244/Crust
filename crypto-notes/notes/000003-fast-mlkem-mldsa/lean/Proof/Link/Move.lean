import TCB.Link
import TCB.Serves
import Proof.Top.Interp
import Proof.Top.SoundMem
/-! # A run of one file is a run of the linked program, with the constant objects exchanged -/
namespace PQ.Port
open NistP.Edge

/-- An exchange of the first `D` blocks. -/
structure Swap where
  π : Nat → Nat
  D : Nat
  twice : ∀ b, π (π b) = b
  fix : ∀ b, D ≤ b → π b = b

namespace Swap
variable (S : Swap)

def ptr (p : Ptr) : Ptr := { p with blk := S.π p.blk }
def val : Val → Val
  | .ptr p => .ptr (S.ptr p)
  | v => v
def cell : Cell → Cell
  | .part v i => .part (S.val v) i
  | c => c
def jump : Jump → Jump
  | .ret v => .ret (S.val v)
  | j => j
def event (ρ : String → String) : Event → Event
  | .touch b o n => .touch (S.π b) o n
  | .call f a => .call (ρ f) a
  | e => e
def result {α : Type} (f : α → α) : Except Jump α → Except Jump α
  | .ok a => .ok (f a)
  | .error j => .error (S.jump j)

structure Moved (m n : Mem) : Prop where
  size : n.size = m.size
  low : S.D ≤ m.size
  shut : ∀ b, b < S.D → m.opened b = false
  form : ∀ b, form n (S.π b) = form m b
  cell : ∀ b o, n.cell (S.π b) o = S.cell (m.cell b o)

variable {S} {m n : Mem}

theorem inj {a b} (h : S.π a = S.π b) : a = b := by rw [← S.twice a, h, S.twice]
theorem lt_iff {a b} (h : S.D ≤ b) : S.π a < b ↔ a < b := by
  have k : ∀ a, a < b → S.π a < b := fun a c => Nat.lt_of_not_le fun d => by
    have := S.fix _ (Nat.le_trans h d); rw [S.twice] at this; omega
  exact ⟨fun c => S.twice a ▸ k _ c, k a⟩
@[simp] theorem ptr_ptr (p) : S.ptr (S.ptr p) = p := by simp [ptr, S.twice]
@[simp] theorem val_val (v) : S.val (S.val v) = v := by cases v <;> simp [val]
@[simp] theorem cell_cell (c) : S.cell (S.cell c) = c := by cases c <;> simp [cell]
theorem val_int (x) : S.val (.int x) = .int x := rfl
theorem val_ptr (p) : S.val (.ptr p) = .ptr (S.ptr p) := rfl
theorem val_unset {v} : S.val v = .unset ↔ v = .unset := by cases v <;> simp [val]
theorem val_before {b} (h : S.D ≤ b) (v) : (S.val v).before b = v.before b := by cases v <;> simp [val, Val.before, ptr, lt_iff h]
theorem cell_before {b} (h : S.D ≤ b) (c) : (S.cell c).before b = c.before b := by cases c <;> simp [cell, Cell.before, val_before h]
theorem val_outlive {b} (h : S.D ≤ b) (v) : (S.val v).outlive b = S.val (v.outlive b) := by
  simp only [Val.outlive, val_before h]; split <;> rfl
theorem apart (p k q j) : (S.ptr p).apart k (S.ptr q) j = p.apart k q j := by
  have : (S.π p.blk != S.π q.blk) = (p.blk != q.blk) := by
    by_cases e : p.blk = q.blk
    · simp [e]
    · rw [bne_iff_ne.2 e, bne_iff_ne.2 fun c => e (inj c)]
  simp only [Ptr.apart, ptr, this]; rfl

theorem forms {a b} (h : PQ.form n a = PQ.form m b) :
    n.extent a = m.extent b ∧ n.opened a = m.opened b ∧ ∀ o al, n.aligned a o al = m.aligned b o al := by
  simp only [PQ.form, Mem.extent, Mem.opened, Mem.aligned] at h ⊢
  cases e : n[a]? <;> cases e' : m[b]? <;> simp only [e, e', Option.map, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h ⊢
  · simp
  · simp only [Option.getD_some, Block.aligned, h.1, h.2.1, h.2.2.1, h.2.2.2, true_and, implies_true]

theorem Moved.symm (h : S.Moved m n) : S.Moved n m :=
  ⟨h.size.symm, h.size ▸ h.low, fun b c => by
      rw [← S.twice b, (forms (h.form _)).2.1]; exact h.shut _ ((lt_iff (Nat.le_refl _)).2 c),
    fun b => by rw [← h.form, S.twice], fun b o => by rw [← cell_cell (S := S) (m.cell _ o), ← h.cell, S.twice]⟩
theorem Moved.read (h : S.Moved m n) (p k) : n.read (S.ptr p) k = (m.read p k).map S.cell := by simp [Mem.read, ptr, h.cell]
theorem Moved.ok (h : S.Moved m n) {p k a} (c : m.ok p k a = true) : n.ok (S.ptr p) k a = true := by
  have f := forms (h.form p.blk)
  rw [Mem.ok_iff] at c ⊢
  simpa only [ptr, h.size, lt_iff h.low, f.1, f.2.2] using c
theorem Moved.room (h : S.Moved m n) {p k a} (c : m.room p k a = true) : n.room (S.ptr p) k a = true := by
  rw [Mem.room_iff] at c ⊢
  exact ⟨h.ok c.1, (forms (h.form p.blk)).2.1.trans c.2⟩
theorem Moved.write (h : S.Moved m n) (p l) : S.Moved (m.write p l) (n.write (S.ptr p) (l.map S.cell)) :=
  ⟨by simp [h.size], by simpa using h.low, by simpa using h.shut,
    fun b => (Mem.shape_write ..).trans ((h.form b).trans (Mem.shape_write ..).symm), fun b o => by
      have e : S.π b = S.π p.blk ↔ b = p.blk := ⟨inj, congrArg _⟩
      simp only [Mem.cell_write, ptr, e, (forms (h.form b)).1, List.length_map, h.cell]
      split
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[o - p.off]? <;> rfl
      · rfl⟩
theorem Moved.last (h : S.Moved m n) (b) : S.π b = m.size ↔ b = m.size := ⟨fun e => inj (e.trans (S.fix _ h.low).symm), fun e => e ▸ S.fix _ (e ▸ h.low)⟩
theorem Moved.push (h : S.Moved m n) (k al) :
    S.Moved (m.push ⟨.replicate k .unset, true, al, none, 0⟩) (n.push ⟨.replicate k .unset, true, al, none, 0⟩) :=
  ⟨by simp [h.size], by have := h.low; simp; omega, fun b c => by
      rw [Mem.opened_push, ite_eq_right (by have := h.low; omega)]; exact h.shut b c,
    fun b => by
      have := h.form b
      simp only [PQ.form, Array.getElem?_push, h.size, h.last] at this ⊢
      split
      · rfl
      · exact this,
    fun b o => by
      simp only [Mem.cell_push, h.size, h.last, h.cell, Array.getElem?_replicate]
      split
      · split <;> rfl
      · rfl⟩
theorem get_shrink (m : Mem) (k b) : (m.shrink k)[b]? = if b < k then m[b]? else none := by
  simp only [Array.shrink_eq_take, Array.take_eq_extract, Array.getElem?_extract]
  by_cases h : b < k
  · by_cases g : b < m.size
    · simp [h, g, Nat.lt_min]
    · simp [h, g, Nat.lt_min]
  · simp [h, Nat.lt_min]
theorem Moved.shrink (h : S.Moved m n) {k} (c : S.D ≤ k) : S.Moved (m.shrink k) (n.shrink k) :=
  ⟨by simp [h.size], by have := h.low; simp; omega, fun b d => by
      have := h.shut b d
      simp only [Mem.opened, get_shrink, show b < k by omega, ite_true] at this ⊢; exact this,
    fun b => by
      have := h.form b
      simp only [PQ.form, get_shrink, lt_iff c] at this ⊢
      split
      · exact this
      · rfl,
    fun b o => by
      simp only [cell_shrink, lt_iff c, h.cell]; split <;> rfl⟩

theorem number_map : ∀ {l : List Cell} {x}, number l = some x → l.map S.cell = l
  | [], _, _ => rfl
  | .byte _ :: r, _, h => by
    obtain ⟨_, e, -⟩ := Option.map_eq_some_iff.1 h
    rw [List.map_cons, number_map e]; rfl
theorem decode_map {l v} (h : decode l = some v) : decode (l.map S.cell) = some (S.val v) := by
  have k := h
  unfold decode at h; split at h
  · split at h <;> cases h
    rename_i e; rw [e]; simp [decode, List.range_succ, cell]
  · obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [number_map e, k]; rfl
theorem encode_map {k v l} (h : encode k v = some l) : encode k (S.val v) = some (l.map S.cell) := by
  cases v <;> simp only [encode, val, Option.some.injEq, reduceCtorEq, Option.ite_none_right_eq_some] at h ⊢
  · subst h; simp [cell]
  all_goals obtain ⟨e, rfl⟩ := h; simp [e, cell, val]

/-- `y` does in the moved state what `x` does. -/
def Does (S : Swap) (ρ : String → String) {α : Type} (f : α → α) (x y : M α) : Prop :=
  ∀ v m s r v' m' s' n, S.Moved m n → x ⟨v, m, s⟩ = some (r, ⟨v', m', s'⟩) →
    ∃ n', y ⟨v.map S.val, n, s.map (S.event ρ)⟩ = some (S.result f r, ⟨v'.map S.val, n', s'.map (S.event ρ)⟩) ∧ S.Moved m' n'

variable {ρ : String → String} {α β : Type} {f : α → α} {g : β → β}

theorem Does.bind {x y : M α} {a b : α → M β} (h : S.Does ρ f x y) (k : ∀ z, S.Does ρ g (a z) (b (f z))) : S.Does ρ g (x >>= a) (y >>= b) :=
  fun v m s r v' m' s' n c e => by
  rcases bind_inv e with ⟨j, e0, rfl⟩ | ⟨z, ⟨_, _, _⟩, e0, e'⟩ <;> obtain ⟨n1, e1, c1⟩ := h _ _ _ _ _ _ _ _ c e0 <;> rw [bind_run, e1]
  · exact ⟨n1, rfl, c1⟩
  · exact k z _ _ _ _ _ _ _ _ c1 e'
theorem Does.pure {a b : α} (e : b = f a := by rfl) : S.Does ρ f (pure a) (pure b) := fun _ _ _ _ _ _ _ n c h => by cases h; exact ⟨n, e ▸ rfl, c⟩
theorem Does.throw (j) : S.Does ρ f (throw j : M α) (throw (S.jump j)) := fun _ _ _ _ _ _ _ n c h => by cases h; exact ⟨n, rfl, c⟩
theorem Does.stuck {y} : S.Does ρ f (stuck : M α) y := fun _ _ _ _ _ _ _ _ _ h => by cases h
theorem Does.must {a b : Option α} (e : ∀ x, a = some x → b = some (f x)) : S.Does ρ f (must a) (must b) := by
  cases a with
  | none => exact .stuck
  | some x => rw [e x rfl]; exact .pure
theorem Does.see {l l'} (e : l' = l.map (S.event ρ)) : S.Does ρ id (see l) (see l') := fun _ _ _ _ _ _ _ n c h => by
  cases h; exact ⟨n, by simp [e, NistP.Edge.see, act_run, result], c⟩
theorem Does.ite {c : Prop} [Decidable c] {x y : M α} (h : S.Does ρ f x y) : S.Does ρ f (if c then x else NistP.Edge.stuck) (if c then y else NistP.Edge.stuck) := by
  split
  · exact h
  · exact .stuck
theorem Does.fetch (p k a) : S.Does ρ (·.map S.cell) (fetch p k a) (fetch (S.ptr p) k a) := fun v m s r v' m' s' n c h => by
  simp only [NistP.Edge.fetch, need, NistP.Edge.see, look, bind_run, act_run] at h ⊢
  by_cases o : m.ok p k a = true <;> simp only [o, ite_true, ite_false, Bool.false_eq_true] at h <;> cases h
  exact ⟨n, by simp only [c.ok o, ite_true, Option.map_some, c.read]; rfl, c⟩
theorem Does.put (p l a) : S.Does ρ id (put p l a) (put (S.ptr p) (l.map S.cell) a) := fun v m s r v' m' s' n c h => by
  simp only [NistP.Edge.put, need, NistP.Edge.see, change, bind_run, act_run] at h ⊢
  by_cases o : (m.room p l.length a && l.all (·.before (p.blk + 1))) = true <;> simp only [o, ite_true, ite_false, Bool.false_eq_true] at h <;> cases h
  rw [Bool.and_eq_true] at o
  have d : S.D ≤ p.blk := Nat.le_of_not_lt fun d => by have := c.shut _ d; rw [((Mem.room_iff ..).1 o.1).2] at this; cases this
  have : (l.map S.cell).all (·.before ((S.ptr p).blk + 1)) = true := by
    simpa only [List.all_map, Function.comp_def, ptr, S.fix _ d, cell_before (Nat.le_succ_of_le d)] using o.2
  exact ⟨_, by simp only [List.length_map, c.room o.1, this]; simp [result, event, ptr], c.write p l⟩

end Swap

/-- The code names the first `k` constant objects only, and names functions only to call them. -/
def direct (k : Nat) : Code → Bool
  | .glob g => Nat.blt g k
  | .fn _ => false
  | .call (.fn _) a => direct k a
  | .call .. => false
  | .set _ a | .cast _ _ a | .load _ a | .alloca a | .ret a => direct k a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b | .scope _ a _ b | .seq a b | .loop a b | .arg a b => direct k a && direct k b
  | .copy _ a b c | .fill a b c | .ite a b c => direct k a && direct k b && direct k c
  | .apart a b c d => direct k a && direct k b && direct k c && direct k d
  | _ => true

theorem eval_wraps {x : Op} {t a b r} (h : x.eval t a b = some r) : x.eval (wrapTy x t) a b = some r := by
  have fit : ∀ {z r}, t.fit z = some r → Ty.fit { t with wraps := true } z = some r := fun h => by
    simp only [Ty.fit, Option.ite_none_right_eq_some] at h ⊢; exact ⟨.inl trivial, h.2⟩
  cases x <;> simp only [Op.eval, wrapTy] at h ⊢ <;> try first | exact h | exact fit h
  split at h
  · rw [ite_eq_left ⟨‹_ ∧ _›.1, .inl trivial⟩]; exact fit h
  · cases h

variable {S : Swap} {ρ : String → String} {o k : Nat}

open Swap in
theorem action_moved (hπ : ∀ g, g < k → S.π g = o + g) {c : Code} (d : direct k c = true) (xs : List Val) :
    S.Does ρ S.val (action c xs) (action (move ρ o c) (xs.map S.val)) := by
  unfold action
  split <;> try simp only [direct, Bool.false_eq_true] at d
  all_goals try simp only [move, List.map_cons, List.map_nil, val_int, val_ptr]
  · exact .pure
  · exact .pure
  · rename_i g
    intro v m s r v' m' s' n c h
    have := (c.form g); rw [hπ g (by simpa using d)] at this
    simp only [look, must, bind_run, act_run, pure_run, PQ.form] at h this ⊢
    cases e : m[g]? <;> simp only [e, Option.map] at h this <;> cases h
    cases e' : n[o + g]? <;> simp only [e', reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨n, by simp [this.1, result, val, ptr, hπ g (by simpa using d)], c⟩
  · rename_i x
    intro v m s r v' m' s' n c h
    simp only [act_run, Array.getElem?_map] at h ⊢
    cases e : v[x]? with
    | none => simp [e] at h
    | some w =>
      by_cases u : w = .unset <;> simp [e, u, Option.filter] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨n, by simp [Option.filter, val_unset, u, result], c⟩
  · exact .throw .brk
  · exact .throw .cont
  · exact .throw (.ret _)
  · refine .bind (f := id) (fun v m s r v' m' s' n c h => ?_) fun _ => .pure
    simp only [assign, act_run, Array.size_map] at h ⊢
    split at h <;> cases h
    exact ⟨n, by simp [*, result, Array.map_setIfInBounds], c⟩
  · exact .pure
  · exact .bind (.fetch _ _ _) fun _ => .must fun _ => decode_map
  · refine .bind (.see rfl) fun _ v m s r v' m' s' n c h => ?_
    cases h
    exact ⟨_, by simp [birth, act_run, result, val, ptr, c.size, S.fix _ c.low], c.push ..⟩
  · rename_i x _ _ _ _ _
    exact .bind (f := id) (.must fun _ => eval_wraps) fun _ => .bind (.see (by cases x <;> rfl)) fun _ => .pure
  · exact .ite .pure
  · exact .ite .pure
  · exact .bind (.must fun _ => encode_map) fun _ => .bind (.put _ _ _) fun _ => .pure
  · rw [apart]; exact .ite (.bind (.fetch _ _ _) fun _ => .bind (.put _ _ _) fun _ => .pure)
  · refine .bind (f := id) ?_ fun _ => .pure
    have := Does.put (S := S) (ρ := ρ)
    rename_i p a b
    simpa [cell] using this p (.replicate b (.byte (UInt8.ofNat a))) 1
  · rw [apart]; exact .ite .pure
  · exact .stuck

theorem operands_moved {c a} (h : operands c = some a) (d : direct k c = true) :
    operands (move ρ o c) = some (a.map (move ρ o)) ∧ ∀ x ∈ a, direct k x = true := by
  cases c <;> cases h <;> simp_all [direct, move, operands]

theorem arguments_moved : ∀ {a}, direct k a = true →
    arguments (move ρ o a) = (arguments a).map (move ρ o) ∧ closed (move ρ o a) = closed a ∧ ∀ x ∈ arguments a, direct k x = true
  | .arg a r, d => by
    simp only [direct, Bool.and_eq_true] at d
    have := arguments_moved d.2
    exact ⟨by simp [move, arguments, this.1], this.2.1, List.forall_mem_cons.2 ⟨d.1, this.2.2⟩⟩
  | .unset, _ | .num _, _ | .fn _, _ | .glob _, _ | .get _, _ | .set .., _ | .bin .., _ | .cast .., _ | .step .., _ | .narrow .., _
  | .load .., _ | .store .., _ | .copy .., _ | .fill .., _ | .apart .., _ | .alloca _, _ | .scope .., _
  | .seq .., _ | .ite .., _ | .loop .., _ | .brk, _ | .cont, _ | .ret _, _ | .call .., _ | .nil, _ | .stop, _ => ⟨rfl, rfl, nofun⟩

def Direct (k : Nat) : Task → Prop
  | .code c => direct k c = true
  | .list l => ∀ c ∈ l, direct k c = true
  | .call .. => True

def Swap.task (S : Swap) (ρ : String → String) (o : Nat) : Task → Task
  | .code c => .code (move ρ o c)
  | .list l => .list (l.map (move ρ o))
  | .call f a => .call (ρ f) (a.map S.val)

theorem ev_fn_inv {P X Λ f v m e v' m' l} (h : Ev P X Λ (.code (.fn f)) v m e v' m' l) : e = .ok [.fn f] ∧ v' = v ∧ m' = m ∧ l = [] :=
  h.det (.op (e := .ok _) (l2 := []) rfl .nil rfl)

theorem direct_call {f a} (d : direct k (.call f a) = true) : ∃ g, f = .fn g ∧ direct k a = true := by
  cases f <;> first | exact ⟨_, rfl, d⟩ | cases d

open Swap in
theorem Ev.moved {Q L : Program} {X Λ Λ'} (hπ : ∀ g, g < k → S.π g = o + g)
    (hQ : ∀ f F, Q.funcs.lookup f = some F → direct k F.body = true ∧ L.funcs.lookup (ρ f) = some { F with body := move ρ o F.body })
    {t v m e v' m' l} (h : Ev Q nowhere Λ' t v m e v' m' l) : Direct k t → ∀ n, S.Moved m n →
      ∃ n', Ev L X Λ (S.task ρ o t) (v.map S.val) n (S.result (·.map S.val) e) (v'.map S.val) n' (l.map (S.event ρ)) ∧ S.Moved m' n' := by
  have fn {g v n} : Ev L X Λ (.code (move ρ o (.fn g))) v n (.ok [.fn (ρ g)]) v n [] := .op (e := .ok _) (l2 := []) rfl .nil rfl
  induction h with
  | nil => exact fun _ n c => ⟨n, .nil, c⟩
  | @cons _ _ _ _ _ _ _ _ e _ _ _ _ _ a b =>
    intro d n c
    obtain ⟨n1, e1, c1⟩ := a (d _ (List.mem_cons_self ..)) n c
    obtain ⟨n2, e2, c2⟩ := b (fun x k => d x (List.mem_cons_of_mem _ k)) n1 c1
    exact ⟨n2, by rw [List.map_append]; cases e <;> exact .cons e1 e2, c2⟩
  | consJump _ a => exact fun d n c => let ⟨n1, e1, c1⟩ := a (d _ (List.mem_cons_self ..)) n c; ⟨n1, .consJump e1, c1⟩
  | @op _ _ _ _ _ _ _ _ e _ _ _ h _ x a =>
    intro d n c
    have q := operands_moved (ρ := ρ) (o := o) h d
    obtain ⟨n1, e1, c1⟩ := a q.2 n c
    obtain ⟨n2, e2, c2⟩ := action_moved (ρ := ρ) hπ d _ _ _ _ _ _ _ _ n1 c1 x
    exact ⟨n2, by rw [List.map_append]; cases e <;> exact .op q.1 e1 e2, c2⟩
  | opJump h _ a => exact fun d n c => let q := operands_moved (ρ := ρ) (o := o) h d; let ⟨n1, e1, c1⟩ := a q.2 n c; ⟨n1, .opJump q.1 e1, c1⟩
  | seq _ _ a b =>
    intro d n c
    simp only [Direct, direct, Bool.and_eq_true] at d
    obtain ⟨n1, e1, c1⟩ := a d.1 n c
    obtain ⟨n2, e2, c2⟩ := b d.2 n1 c1
    exact ⟨n2, by rw [List.map_append]; exact .seq e1 e2, c2⟩
  | @ite _ _ _ _ _ x t _ _ _ _ _ _ _ _ h _ a b =>
    intro d n c
    simp only [Direct, direct, Bool.and_eq_true] at d
    obtain ⟨n1, e1, c1⟩ := a d.1.1 n c
    obtain ⟨n2, e2, c2⟩ := b (by cases t <;> first | exact d.2 | exact d.1.2) n1 c1
    exact ⟨n2, by rw [List.map_append]; exact .ite (t := t) e1 (by cases x <;> exact h) (by cases t <;> exact e2), c2⟩
  | @scope _ _ _ _ _ _ _ v1 m1 _ e v2 _ _ _ h _ a b =>
    intro d n c
    simp only [Direct, direct, Bool.and_eq_true] at d
    obtain ⟨n1, e1, c1⟩ := a d.1 n c
    obtain ⟨n2, e2, c2⟩ := b d.2 _ (c1.push ..)
    refine ⟨_, ?_, c2.shrink c1.low⟩
    rw [Array.map_setIfInBounds, val_ptr, ptr, S.fix _ c1.low, ← c1.size] at e2
    have := Ev.scope e1 (by simpa using h) e2
    rw [c1.size] at this
    rw [List.map_append, show (v2.map (·.outlive m1.size)).map S.val = (v2.map S.val).map (·.outlive m1.size) by simp [val_outlive c1.low],
      show S.result (·.map S.val) (e.outlive m1.size) = End.outlive m1.size (S.result (·.map S.val) e) by
        rcases e with (_ | _ | _) | _ <;> simp [result, jump, End.outlive, val_outlive c1.low]]
    exact this
  | jump h _ a =>
    intro d n c
    rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
    · simp only [Direct, direct, Bool.and_eq_true] at d
      exact let ⟨n1, e1, c1⟩ := a d.1 n c; ⟨n1, .jump (.inl ⟨_, rfl⟩) e1, c1⟩
    · simp only [Direct, direct, Bool.and_eq_true] at d
      exact let ⟨n1, e1, c1⟩ := a d.1.1 n c; ⟨n1, .jump (.inr (.inl ⟨_, _, rfl⟩)) e1, c1⟩
    · simp only [Direct, direct, Bool.and_eq_true] at d
      exact let ⟨n1, e1, c1⟩ := a d.1 n c; ⟨n1, .jump (.inr (.inr (.inl ⟨_, _, _, rfl⟩))) e1, c1⟩
    · obtain ⟨g, rfl, -⟩ := direct_call d
      cases (ev_fn_inv ‹_›).1
  | @leave _ _ _ _ j _ _ _ _ _ h k a =>
    intro d n c
    simp only [Direct, direct, Bool.and_eq_true] at d
    obtain ⟨n1, e1, c1⟩ := a d.1 n c
    exact ⟨n1, .leave e1 (by cases j <;> simp_all [jump]) (by cases j <;> cases k <;> rfl), c1⟩
  | @leaveNext _ _ _ _ x _ _ _ y _ _ _ _ _ h _ k a b =>
    intro d n c
    simp only [Direct, direct, Bool.and_eq_true] at d
    obtain ⟨n1, e1, c1⟩ := a d.1 n c
    obtain ⟨n2, e2, c2⟩ := b d.2 n1 c1
    exact ⟨n2, by
      rw [List.map_append]
      exact .leaveNext e1 (h.imp (by cases x <;> exact id) (by rintro rfl; rfl)) e2 (by rcases y with (_ | _ | _) | _ <;> cases k <;> rfl), c2⟩
  | @again _ _ _ _ x _ _ _ _ _ _ _ _ _ _ _ _ h _ _ a b r =>
    intro d n c
    have d' := d
    simp only [Direct, direct, Bool.and_eq_true] at d'
    obtain ⟨n1, e1, c1⟩ := a d'.1 n c
    obtain ⟨n2, e2, c2⟩ := b d'.2 n1 c1
    obtain ⟨n3, e3, c3⟩ := r d n2 c2
    exact ⟨n3, by rw [List.map_append, List.map_append]; exact .again e1 (h.imp (by cases x <;> exact id) (by rintro rfl; rfl)) e2 e3, c3⟩
  | call f h _ u _ _ b r =>
    intro d n c
    obtain ⟨g, rfl, d'⟩ := direct_call d
    obtain ⟨e, rfl, rfl, rfl⟩ := ev_fn_inv f
    cases e
    have q := arguments_moved (ρ := ρ) (o := o) d'
    obtain ⟨n2, e2, c2⟩ := b q.2.2 n c
    obtain ⟨n3, e3, c3⟩ := r trivial n2 c2
    exact ⟨n3, by
      rw [List.map_append, List.map_append]
      exact .call fn (q.2.1.trans h) (q.1 ▸ e2) (fun z => let ⟨_, a, b⟩ := List.mem_map.1 z; u (val_unset.1 b ▸ a)) e3, c3⟩
  | callJump f _ _ b =>
    intro d n c
    obtain ⟨g, rfl, d'⟩ := direct_call d
    obtain ⟨e, rfl, rfl, rfl⟩ := ev_fn_inv f
    cases e
    have q := arguments_moved (ρ := ρ) (o := o) d'
    obtain ⟨n2, e2, c2⟩ := b q.2.2 n c
    exact ⟨n2, by rw [List.map_append]; exact .callJump fn (q.1 ▸ e2), c2⟩
  | outside _ h => cases h
  | @inside _ xs _ w _ e x _ _ _ h a b _ r i =>
    intro _ n c
    obtain ⟨d, f⟩ := hQ _ _ h
    obtain ⟨n1, e1, c1⟩ := i d n c
    refine ⟨_, ?_, c1.shrink c.low⟩
    have := Ev.inside (X := X) (Λ := Λ) (args := xs.map S.val) (v := w.map S.val) (r := S.val x) f (by simpa using a) b (by simpa [val, task] using e1)
      (by rcases e with (_ | _ | _) | _ <;> cases r <;> rfl)
    rw [c.size, val_outlive c.low] at this
    simpa [result, event, task] using this

end PQ.Port
