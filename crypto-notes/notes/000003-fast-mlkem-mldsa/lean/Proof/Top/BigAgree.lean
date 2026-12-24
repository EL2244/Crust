import Proof.Top.Serves
import NistP.Edge.Rules
/-! # The big-step relation is deterministic, and the interpreter agrees with it -/
namespace PQ
open NistP.Edge

variable {P : Program} {X : Outside} {Λ : Leak}

theorem Ev.det {t v m e v1 m1 l} (h : Ev P X Λ t v m e v1 m1 l) :
    ∀ {e' v2 m2 l'}, Ev P X Λ t v m e' v2 m2 l' → e = e' ∧ v1 = v2 ∧ m1 = m2 ∧ l = l' := by
  induction h with
  | nil => intro _ _ _ _ k; cases k; simp
  | cons _ _ i1 i2 => intro _ _ _ _ k; cases k with
    | cons a b => obtain ⟨e, rfl, rfl, rfl⟩ := i1 a; cases e; obtain ⟨rfl, rfl, rfl, rfl⟩ := i2 b; simp
    | consJump a => cases (i1 a).1
  | consJump _ i1 => intro _ _ _ _ k; cases k with
    | cons a b => cases (i1 a).1
    | consJump a => exact i1 a
  | op ho _ ha i1 => intro _ _ _ _ k; cases k with
    | op ho' a ha' =>
      cases ho.symm.trans ho'; obtain ⟨e, rfl, rfl, rfl⟩ := i1 a; cases e; cases ha.symm.trans ha'; simp
    | opJump ho' a => cases ho.symm.trans ho'; cases (i1 a).1
    | jump c => rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases ho
    | _ => cases ho
  | opJump ho _ i1 => intro _ _ _ _ k; cases k with
    | op ho' a ha' => cases ho.symm.trans ho'; cases (i1 a).1
    | opJump ho' a => cases ho.symm.trans ho'; exact i1 a
    | jump c => rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases ho
    | _ => cases ho
  | seq _ _ i1 i2 => intro _ _ _ _ k; cases k with
    | seq a b => obtain ⟨e, rfl, rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl, rfl, rfl⟩ := i2 b; simp
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; cases (i1 a).1
  | ite _ ht _ i1 i2 => intro _ _ _ _ k; cases k with
    | ite a ht' b =>
      obtain ⟨e, rfl, rfl, rfl⟩ := i1 a; cases e; cases ht.symm.trans ht'; obtain ⟨rfl, rfl, rfl, rfl⟩ := i2 b; simp
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; cases (i1 a).1
  | scope _ _ _ i1 i2 => intro _ _ _ _ k; cases k with
    | scope a _ b => obtain ⟨e, rfl, rfl, rfl⟩ := i1 a; cases e; obtain ⟨rfl, rfl, rfl, rfl⟩ := i2 b; simp
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; cases (i1 a).1
  | jump c _ i1 =>
    intro _ _ _ _ k
    rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases k with
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; exact i1 a
    | _ => first | cases (i1 ‹_›).1 | (rename_i a _; cases (i1 a).1) | (rename_i a _ _; cases (i1 a).1) | (rename_i a _ _ _ _; cases (i1 a).1)
  | leave _ hj he i1 => intro _ _ _ _ k; cases k with
    | leave a _ he' => obtain ⟨e, rfl, rfl, rfl⟩ := i1 a; cases e; cases he.symm.trans he'; simp
    | leaveNext a go | again a go => obtain ⟨rfl, -⟩ := i1 a; rcases go with go | go <;> cases go; cases hj rfl
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | leaveNext _ go _ he i1 i2 => intro _ _ _ _ k; cases k with
    | leave a hj => obtain ⟨rfl, -⟩ := i1 a; rcases go with go | go <;> cases go; cases hj rfl
    | leaveNext a _ b he' =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl, rfl, rfl⟩ := i2 b; cases he.symm.trans he'; simp
    | again a _ b => obtain ⟨rfl, rfl, rfl, rfl⟩ := i1 a; obtain ⟨rfl, -⟩ := i2 b; cases he
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | again _ go _ _ i1 i2 i3 => intro _ _ _ _ k; cases k with
    | leave a hj => obtain ⟨rfl, -⟩ := i1 a; rcases go with go | go <;> cases go; cases hj rfl
    | leaveNext a _ b he' => obtain ⟨rfl, rfl, rfl, rfl⟩ := i1 a; obtain ⟨rfl, -⟩ := i2 b; cases he'
    | again a _ b d =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := i1 a; obtain ⟨-, rfl, rfl, rfl⟩ := i2 b; obtain ⟨rfl, rfl, rfl, rfl⟩ := i3 d; simp
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | call _ ha _ _ _ i1 i2 i3 => intro _ _ _ _ k; cases k with
    | call a ha' b _ d =>
      obtain ⟨e, rfl, rfl, rfl⟩ := i1 a; cases e
      obtain ⟨e, rfl, rfl, rfl⟩ := i2 b; cases e; obtain ⟨rfl, rfl, rfl, rfl⟩ := i3 d; simp
    | callJump a b => obtain ⟨e, rfl, rfl, rfl⟩ := i1 a; cases (i2 b).1
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; cases (i1 a).1
  | callJump _ _ i1 i2 => intro _ _ _ _ k; cases k with
    | call a ha' b _ d => obtain ⟨e, rfl, rfl, rfl⟩ := i1 a; cases (i2 b).1
    | callJump a b =>
      obtain ⟨e, rfl, rfl, rfl⟩ := i1 a; obtain ⟨e, rfl, rfl, rfl⟩ := i2 b; simp [e]
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; cases (i1 a).1
  | outside hf hx => intro _ _ _ _ k; cases k with
    | outside _ hx' => cases hx.symm.trans hx'; simp
    | inside hf' => cases hf.symm.trans hf'
  | inside hf _ _ _ hv i1 => intro _ _ _ _ k; cases k with
    | outside hf' => cases hf.symm.trans hf'
    | inside hf' _ _ a hv' => cases hf.symm.trans hf'; obtain ⟨rfl, rfl, rfl, rfl⟩ := i1 a; cases hv.symm.trans hv'; simp

/-- The result of `x` does not depend on the trace so far. -/
def Mute {α : Type} (x : M α) : Prop :=
  ∀ v m s, x ⟨v, m, s⟩ = (x ⟨v, m, []⟩).map fun r => (r.1, ⟨r.2.vars, r.2.mem, r.2.seen ++ s⟩)

theorem Mute.bind {α β : Type} {x : M α} {f : α → M β} (hx : Mute x) (hf : ∀ a, Mute (f a)) : Mute (x >>= f) := fun v m s => by
  rw [bind_run, bind_run, hx v m s]
  rcases x ⟨v, m, []⟩ with _ | ⟨_ | a, v1, m1, s1⟩
  · rfl
  · rfl
  · dsimp only [Option.map]; rw [hf a v1 m1 (s1 ++ s), hf a v1 m1 s1]
    rcases f a ⟨v1, m1, []⟩ with _ | _ <;> simp

theorem Mute.act {α : Type} {f : State → Option (α × State)} (h : Sim.Local f) : Mute (act f) := fun v m s => by
  rw [act_run, act_run, h v m s]; rcases f ⟨v, m, []⟩ with _ | _ <;> rfl

theorem Mute.must {α : Type} (o : Option α) : Mute (must o) := .act fun _ _ _ => by cases o <;> rfl
theorem Mute.need (c : Mem → Bool) : Mute (need c) := .act fun _ m _ => by by_cases h : c m <;> simp [h]
theorem Mute.see (l : List Event) : Mute (see l) := .act fun _ _ _ => by simp
theorem Mute.assign (x : Nat) (w : Val) : Mute (assign x w) := .act fun v _ _ => by by_cases h : x < v.size <;> simp [h]
theorem Mute.fetch (p : Ptr) (n al : Nat) : Mute (fetch p n al) := .bind (.need _) fun _ => .bind (.see _) fun _ _ _ _ => rfl
theorem Mute.put (p : Ptr) (l : List Cell) (al : Nat) : Mute (put p l al) := .bind (.need _) fun _ => .bind (.see _) fun _ _ _ _ => rfl

theorem mute_action (c : Code) (x : List Val) : Mute (action c x) := by
  unfold action
  split
  case h_5 =>
    exact .act fun v _ _ => by simp [Function.comp_def]
  all_goals repeat first
    | exact Mute.must _ | exact Mute.see _ | exact Mute.assign _ _ | exact Mute.fetch _ _ _ | exact Mute.put _ _ _
    | exact fun _ _ _ => rfl | refine Mute.bind ?_ fun _ => ?_ | (dsimp only; split) | split

def evalAll (ev : Code → M Val) : List Code → M (List Val)
  | [] => pure []
  | a :: r => do let x ← ev a; let l ← evalAll ev r; pure (x :: l)

theorem must_bind {α β : Type} {o : Option α} {f : α → M β} {s r} (h : (must o >>= f) s = some r) : ∃ a, o = some a ∧ f a s = some r := by
  cases o with
  | none => simp [bind_run, must, act_run] at h
  | some a => exact ⟨a, rfl, h⟩

theorem nat_some {x : Val} {n} (h : x.nat = some n) : x = .int n := by cases x <;> simp_all [Val.nat]
theorem place_some {x : Val} {p} (h : x.place = some p) : x = .ptr p := by cases x <;> simp_all [Val.place]

/-- `y` returns whatever `x` returns. -/
def Refines {α : Type} (x y : M α) : Prop := ∀ s r, x s = some r → y s = some r

theorem Refines.bind {α β : Type} {x : M α} {f g : α → M β} (h : ∀ a, Refines (f a) (g a)) : Refines (x >>= f) (x >>= g) := fun s r e => by
  rw [bind_run] at e ⊢
  rcases ex : x s with _ | ⟨_ | a, s1⟩ <;> rw [ex] at e
  · cases e
  · exact e
  · exact h a _ _ e

theorem Refines.nat {β : Type} {x : Val} {f : Nat → M β} {y : Val → M β} (h : ∀ n, Refines (f n) (y (.int n))) : Refines (must x.nat >>= f) (y x) :=
  fun _ _ e => by obtain ⟨n, e1, e2⟩ := must_bind e; rw [nat_some e1]; exact h n _ _ e2
theorem Refines.place {β : Type} {x : Val} {f : Ptr → M β} {y : Val → M β} (h : ∀ n, Refines (f n) (y (.ptr n))) : Refines (must x.place >>= f) (y x) :=
  fun _ _ e => by obtain ⟨n, e1, e2⟩ := must_bind e; rw [place_some e1]; exact h n _ _ e2

theorem eval_operands {call n c a} (h : operands c = some a) : Refines (eval call n c) (evalAll (eval call n) a >>= action c) := by
  cases c <;> cases h <;> simp only [eval, evalAll, bind_assoc, pure_bind]
  case set | ret =>
    exact fun _ _ h => h
  case bin o t a b =>
    exact .bind fun x => .nat (y := fun x => eval call n b >>= fun y => action (.bin o t a b) [x, y]) fun _ =>
      .bind fun y => .nat (y := fun y => action (.bin o t a b) [_, y]) fun _ _ _ h => h
  case cast s t a =>
    exact .bind fun x => .nat (y := fun x => action (.cast s t a) [x]) fun _ _ _ h => h
  case step z t a b =>
    exact .bind fun x => .place (y := fun x => eval call n b >>= fun y => action (.step z t a b) [x, y]) fun _ =>
      .bind fun y => .nat (y := fun y => action (.step z t a b) [_, y]) fun _ _ _ h => h
  case narrow a b =>
    exact .bind fun x => .place (y := fun x => eval call n b >>= fun y => action (.narrow a b) [x, y]) fun _ =>
      .bind fun y => .nat (y := fun y => action (.narrow a b) [_, y]) fun _ _ _ h => h
  case load k a =>
    exact .bind fun x => .place (y := fun x => action (.load k a) [x]) fun _ _ _ h => h
  case alloca a =>
    exact .bind fun x => .nat (y := fun x => action (.alloca a) [x]) fun _ _ _ h => h
  case store k a b =>
    exact .bind fun x => .place (y := fun x => eval call n b >>= fun y => action (.store k a b) [x, y]) fun _ =>
      .bind fun y _ _ h => h
  case copy o a b d =>
    exact .bind fun x => .place
      (y := fun x => eval call n b >>= fun y => eval call n d >>= fun z => action (.copy o a b d) [x, y, z]) fun _ =>
      .bind fun y => .place (y := fun y => eval call n d >>= fun z => action (.copy o a b d) [_, y, z]) fun _ =>
      .bind fun z => .nat (y := fun z => action (.copy o a b d) [_, _, z]) fun _ _ _ h => h
  case fill a b d =>
    exact .bind fun x => .place
      (y := fun x => eval call n b >>= fun y => eval call n d >>= fun z => action (.fill a b d) [x, y, z]) fun _ =>
      .bind fun y => .nat (y := fun y => eval call n d >>= fun z => action (.fill a b d) [_, y, z]) fun _ =>
      .bind fun z => .nat (y := fun z => action (.fill a b d) [_, _, z]) fun _ _ _ h => h
  case apart a b d e =>
    exact .bind fun x => .place (y := fun x => eval call n b >>= fun y => eval call n d >>= fun z =>
      eval call n e >>= fun w => action (.apart a b d e) [x, y, z, w]) fun _ =>
      .bind fun y => .nat (y := fun y => eval call n d >>= fun z => eval call n e >>= fun w => action (.apart a b d e) [_, y, z, w]) fun _ =>
      .bind fun z => .place (y := fun z => eval call n e >>= fun w => action (.apart a b d e) [_, _, z, w]) fun _ =>
      .bind fun w => .nat (y := fun w => action (.apart a b d e) [_, _, _, w]) fun _ _ _ h => h
  all_goals exact fun _ _ h => h

/-- A step `x` of the interpreter is a step of the relation for `t`; if routines leak nothing, the traces are equal. -/
def Agrees (P : Program) (X : Outside) (Λ : Leak) {α : Type} (f : α → List Val) (x : M α) (t : Task) : Prop :=
  ∀ v m s r v' m' s', x ⟨v, m, s⟩ = some (r, ⟨v', m', s'⟩) →
    ∃ l, Ev P X Λ t v m (r.map f) v' m' l ∧ ((∀ g a m, Λ g a m = []) → s' = l ++ s)

theorem bind_some {α β : Type} {x : M α} {f : α → M β} {s r} (h : (x >>= f) s = some r) :
    (∃ j, x s = some (.error j, r.2) ∧ r.1 = .error j) ∨ ∃ a v m e, x s = some (.ok a, ⟨v, m, e⟩) ∧ f a ⟨v, m, e⟩ = some r := by
  rw [bind_run] at h
  rcases ex : x s with _ | ⟨j | a, v, m, e⟩ <;> rw [ex] at h
  · cases h
  · cases h; exact .inl ⟨j, rfl, rfl⟩
  · exact .inr ⟨a, v, m, e, rfl, h⟩

theorem agrees_all {ev : Code → M Val} : ∀ {a : List Code}, (∀ c ∈ a, Agrees P X Λ ([·]) (ev c) (.code c)) → Agrees P X Λ id (evalAll ev a) (.list a)
  | [], _, _, _, _, _, _, _, _, e => by cases e; exact ⟨[], .nil, fun _ => rfl⟩
  | c :: a, h, v, m, s, r, v', m', s', e => by
    rcases bind_some e with ⟨j, e, rfl⟩ | ⟨x, v1, m1, s1, e1, e⟩
    · obtain ⟨l, k, t⟩ := h c (by simp) _ _ _ _ _ _ _ e; exact ⟨l, .consJump k, t⟩
    obtain ⟨l1, k1, t1⟩ := h c (by simp) _ _ _ _ _ _ _ e1
    rcases bind_some e with ⟨j, e, rfl⟩ | ⟨y, v2, m2, s2, e2, e⟩
    · obtain ⟨l2, k2, t2⟩ := agrees_all (fun c hc => h c (by simp [hc])) _ _ _ _ _ _ _ e
      exact ⟨_, .cons k1 k2, fun q => by rw [t2 q, t1 q, List.append_assoc]⟩
    · obtain ⟨l2, k2, t2⟩ := agrees_all (fun c hc => h c (by simp [hc])) _ _ _ _ _ _ _ e2
      cases e
      exact ⟨_, .cons k1 k2, fun q => by rw [t2 q, t1 q, List.append_assoc]⟩

theorem agrees_op {call n c a} (ho : operands c = some a) (h : ∀ c ∈ a, Agrees P X Λ ([·]) (eval call n c) (.code c)) :
    Agrees P X Λ ([·]) (eval call n c) (.code c) := fun v m s r v' m' s' e => by
  rcases bind_some (eval_operands ho _ _ e) with ⟨j, e, rfl⟩ | ⟨x, v1, m1, s1, e1, e⟩
  · obtain ⟨l, k, t⟩ := agrees_all h _ _ _ _ _ _ _ e; exact ⟨l, .opJump ho k, t⟩
  · obtain ⟨l, k, t⟩ := agrees_all h _ _ _ _ _ _ _ e1
    rw [mute_action] at e
    obtain ⟨⟨r, v2, m2, l2⟩, e2, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact ⟨_, .op ho k e2, fun q => by rw [t q, List.append_assoc]⟩

theorem agrees_loop {b n : Code} {x y : M Val} (hb : Agrees P X Λ ([·]) x (.code b)) (hn : Agrees P X Λ ([·]) y (.code n)) :
    ∀ k, Agrees P X Λ ([·]) (turns (do let _ ← catching x (fun j => if j = .cont then some .unset else none); y) k) (.code (.loop b n))
  | 0, _, _, _, _, _, _, _, e => by cases e
  | k + 1, v, m, s, r, v', m', s', e => by
    simp only [turns, bind_run, tryCatch_run, catching] at e
    have next {e1 v1 m1 s1 l1} (k1 : Ev P X Λ (.code b) v m e1 v1 m1 l1) (t1 : (∀ g a m, Λ g a m = []) → s1 = l1 ++ s)
        (go : e1.isOk ∨ e1 = .error .cont) : (∀ j v2 m2 s2, y ⟨v1, m1, s1⟩ = some (.error j, ⟨v2, m2, s2⟩) → ∀ e, End.leaves (.error j) = some e →
          ∃ l, Ev P X Λ (.code (.loop b n)) v m e v2 m2 l ∧ ((∀ g a m, Λ g a m = []) → s2 = l ++ s)) ∧
        ∀ w v2 m2 s2, y ⟨v1, m1, s1⟩ = some (.ok w, ⟨v2, m2, s2⟩) →
          turns (do let _ ← catching x (fun j => if j = .cont then some .unset else none); y) k ⟨v2, m2, s2⟩ = some (r, ⟨v', m', s'⟩) →
          ∃ l, Ev P X Λ (.code (.loop b n)) v m (r.map ([·])) v' m' l ∧ ((∀ g a m, Λ g a m = []) → s' = l ++ s) := by
      refine ⟨fun j v2 m2 s2 e2 e he => ?_, fun w v2 m2 s2 e2 e3 => ?_⟩
      · obtain ⟨l2, k2, t2⟩ := hn _ _ _ _ _ _ _ e2
        exact ⟨_, .leaveNext k1 go k2 he, fun q => by rw [t2 q, t1 q, List.append_assoc]⟩
      · obtain ⟨l2, k2, t2⟩ := hn _ _ _ _ _ _ _ e2
        obtain ⟨l3, k3, t3⟩ := agrees_loop hb hn k _ _ _ _ _ _ _ e3
        exact ⟨_, .again k1 go k2 k3, fun q => by rw [t3 q, t2 q, t1 q]; simp⟩
    rcases ex : x ⟨v, m, s⟩ with _ | ⟨r1, v1, m1, s1⟩ <;> rw [ex] at e
    · cases e
    obtain ⟨l1, k1, t1⟩ := hb _ _ _ _ _ _ _ ex
    rcases r1 with (_ | _ | w) | w
    · cases e; exact ⟨l1, .leave k1 (by simp) rfl, t1⟩
    · have := next k1 t1 (.inr rfl)
      simp only [ite_true, Option.elim, pure_run] at e
      rcases ey : y ⟨v1, m1, s1⟩ with _ | ⟨(_ | _ | w) | w, v2, m2, s2⟩ <;> rw [ey] at e
      · cases e
      · cases e; exact this.1 _ _ _ _ ey _ rfl
      · cases e; exact this.1 _ _ _ _ ey _ rfl
      · cases e; exact this.1 _ _ _ _ ey _ rfl
      · exact this.2 _ _ _ _ ey e
    · cases e; exact ⟨l1, .leave k1 (by simp) rfl, t1⟩
    · have := next k1 t1 (.inl rfl)
      dsimp only at e
      rcases ey : y ⟨v1, m1, s1⟩ with _ | ⟨(_ | _ | w) | w, v2, m2, s2⟩ <;> rw [ey] at e
      · cases e
      · cases e; exact this.1 _ _ _ _ ey _ rfl
      · cases e; exact this.1 _ _ _ _ ey _ rfl
      · cases e; exact this.1 _ _ _ _ ey _ rfl
      · exact this.2 _ _ _ _ ey e

theorem closing_some {b w} {x : M Val} {s r v m e} (h : closing b w x s = some (r, ⟨v, m, e⟩)) :
    ∃ r1 v1 m1, x s = some (r1, ⟨v1, m1, e⟩) ∧ r.map ([·]) = End.outlive b (r1.map ([·])) ∧ v = w v1 ∧ m = m1.shrink b := by
  obtain ⟨⟨r1, v1, m1, e1⟩, h1, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  refine ⟨r1, v1, m1, h1, ?_, rfl, rfl⟩
  rcases r1 with (_ | _ | _) | _ <;> rfl

variable {call : String → List Val → M Val} {n : Nat}

mutual
theorem agrees_eval (hc : ∀ f a, Agrees P X Λ ([·]) (call f a) (.call f a)) : ∀ c : Code, Agrees P X Λ ([·]) (eval call n c) (.code c)
  | .unset | .num _ | .fn _ | .glob _ | .get _ | .brk | .cont => agrees_op rfl (by simp)
  | .set _ a | .cast _ _ a | .load _ a | .alloca a | .ret a =>
    agrees_op rfl (by simpa using agrees_eval hc a)
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b => agrees_op rfl (by simpa using ⟨agrees_eval hc a, agrees_eval hc b⟩)
  | .copy _ a b c | .fill a b c => agrees_op rfl (by simpa using ⟨agrees_eval hc a, agrees_eval hc b, agrees_eval hc c⟩)
  | .apart a b c d => agrees_op rfl (by simpa using ⟨agrees_eval hc a, agrees_eval hc b, agrees_eval hc c, agrees_eval hc d⟩)
  | .nil | .arg .. | .stop => fun _ _ _ _ _ _ _ e => by simp only [eval] at e; cases e
  | .loop b c => by simp only [eval]; exact agrees_loop (agrees_eval hc b) (agrees_eval hc c) n
  | .seq a b => fun v m s r v' m' s' e => by
    simp only [eval] at e
    rcases bind_some e with ⟨j, e, rfl⟩ | ⟨x, v1, m1, s1, e1, e⟩
    · obtain ⟨l, k, t⟩ := agrees_eval hc a _ _ _ _ _ _ _ e; exact ⟨l, .jump (.inl ⟨_, rfl⟩) k, t⟩
    obtain ⟨l1, k1, t1⟩ := agrees_eval hc a _ _ _ _ _ _ _ e1
    obtain ⟨l2, k2, t2⟩ := agrees_eval hc b _ _ _ _ _ _ _ e
    exact ⟨_, .seq k1 k2, fun q => by rw [t2 q, t1 q, List.append_assoc]⟩
  | .ite c a b => fun v m s r v' m' s' e => by
    simp only [eval] at e
    rcases bind_some e with ⟨j, e, rfl⟩ | ⟨x, v1, m1, s1, e1, e⟩
    · obtain ⟨l, k, t⟩ := agrees_eval hc c _ _ _ _ _ _ _ e; exact ⟨l, .jump (.inr (.inl ⟨_, _, rfl⟩)) k, t⟩
    obtain ⟨l1, k1, t1⟩ := agrees_eval hc c _ _ _ _ _ _ _ e1
    obtain ⟨t, ht, e⟩ := must_bind e
    cases t
    · obtain ⟨l2, k2, t2⟩ := agrees_eval hc b _ _ _ _ _ _ _ e
      exact ⟨_, .ite k1 ht k2, fun q => by rw [t2 q, t1 q]; simp⟩
    · obtain ⟨l2, k2, t2⟩ := agrees_eval hc a _ _ _ _ _ _ _ e
      exact ⟨_, .ite k1 ht k2, fun q => by rw [t2 q, t1 q]; simp⟩
  | .scope x c al b => fun v m s r v' m' s' e => by
    simp only [eval] at e
    rcases bind_some e with ⟨j, e, rfl⟩ | ⟨y, v1, m1, s1, e1, e⟩
    · obtain ⟨l, k, t⟩ := agrees_eval hc c _ _ _ _ _ _ _ e; exact ⟨l, .jump (.inr (.inr (.inl ⟨_, _, _, rfl⟩))) k, t⟩
    obtain ⟨l1, k1, t1⟩ := agrees_eval hc c _ _ _ _ _ _ _ e1
    obtain ⟨k, hk, e3⟩ := must_bind e
    obtain rfl := nat_some hk
    obtain ⟨r1, v2, m2, e2, hr, h1, h2⟩ := closing_some (b := m1.size) (s := ⟨v1, m1, .word k :: s1⟩)
      (w := fun a => a.map (Val.outlive m1.size)) (x := do assign x (← birth k al); eval call n b) (r := r) (v := v') (m := m') (e := s') e3
    rw [h1, h2]
    by_cases lt : x < v1.size
    · simp only [bind_run, birth, assign, act_run, Option.map, lt, ite_true] at e2
      obtain ⟨l2, k2, t2⟩ := agrees_eval hc b _ _ _ _ _ _ _ e2
      rw [hr]
      exact ⟨_, .scope k1 lt k2, fun q => by rw [t2 q, t1 q]; simp⟩
    · simp [bind_run, birth, assign, act_run, lt] at e2
  | .call f a => fun v m s r v' m' s' e => by
    simp only [eval] at e
    rcases bind_some e with ⟨j, e, rfl⟩ | ⟨y, v1, m1, s1, e1, e⟩
    · obtain ⟨l, k, t⟩ := agrees_eval hc f _ _ _ _ _ _ _ e; exact ⟨l, .jump (.inr (.inr (.inr ⟨_, rfl⟩))) k, t⟩
    obtain ⟨l1, k1, t1⟩ := agrees_eval hc f _ _ _ _ _ _ _ e1
    cases y with
    | fn g =>
      rcases bind_some e with ⟨j, e, rfl⟩ | ⟨xs, v2, m2, s2, e2, e⟩
      · obtain ⟨l2, k2, t2, -⟩ := agrees_evals hc a _ _ _ _ _ _ _ e
        exact ⟨_, .callJump k1 k2, fun q => by rw [t2 q, t1 q, List.append_assoc]⟩
      · obtain ⟨l2, k2, t2, h⟩ := agrees_evals hc a _ _ _ _ _ _ _ e2
        obtain ⟨l3, k3, t3⟩ := hc _ _ _ _ _ _ _ _ _ e
        exact ⟨_, .call k1 (h xs rfl).1 k2 (h xs rfl).2 k3, fun q => by rw [t3 q, t2 q, t1 q]; simp⟩
    | _ => cases e

theorem agrees_evals (hc : ∀ f a, Agrees P X Λ ([·]) (call f a) (.call f a)) : ∀ (c : Code) v m s r v' m' s', evals call n c ⟨v, m, s⟩ = some (r, ⟨v', m', s'⟩) →
    ∃ l, Ev P X Λ (.list (arguments c)) v m r v' m' l ∧ ((∀ g a m, Λ g a m = []) → s' = l ++ s) ∧
      ∀ xs, r = .ok xs → closed c = true ∧ Val.unset ∉ xs
  | .nil => fun _ _ _ _ _ _ _ e => by cases e; exact ⟨[], .nil, fun _ => rfl, fun _ e => by cases e; simp [closed]⟩
  | .arg a c => fun v m s r v' m' s' e => by
    simp only [evals] at e
    rcases bind_some e with ⟨j, e, rfl⟩ | ⟨x, v1, m1, s1, e1, e⟩
    · obtain ⟨l, k, t⟩ := agrees_eval hc a _ _ _ _ _ _ _ e; exact ⟨l, .consJump k, t, fun _ e => nomatch e⟩
    obtain ⟨l1, k1, t1⟩ := agrees_eval hc a _ _ _ _ _ _ _ e1
    split at e
    · cases e
    rcases bind_some e with ⟨j, e, rfl⟩ | ⟨y, v2, m2, s2, e2, e⟩
    · obtain ⟨l2, k2, t2, -⟩ := agrees_evals hc c _ _ _ _ _ _ _ e
      exact ⟨_, .cons k1 k2, fun q => by rw [t2 q, t1 q, List.append_assoc], fun _ e => nomatch e⟩
    · obtain ⟨l2, k2, t2, h⟩ := agrees_evals hc c _ _ _ _ _ _ _ e2
      cases e
      exact ⟨_, .cons k1 k2, fun q => by rw [t2 q, t1 q, List.append_assoc], fun _ e => by
        cases e; exact ⟨(h y rfl).1, by simp [(h y rfl).2, Ne.symm ‹_›]⟩⟩
  | .unset | .num _ | .fn _ | .glob _ | .get _ | .set .. | .bin .. | .cast .. | .step .. | .narrow ..
  | .load .. | .store .. | .copy .. | .fill .. | .apart .. | .alloca _ | .scope .. | .seq .. | .ite ..
  | .loop .. | .brk | .cont | .ret _ | .call .. | .stop => fun _ _ _ _ _ _ _ e => by simp only [evals] at e; cases e
end

theorem agrees_run : ∀ n f a, Agrees P X Λ ([·]) (run P X n f a) (.call f a)
  | 0, _, _ => fun _ _ _ _ _ _ _ e => by cases e
  | n + 1, f, a => fun v m s r v' m' s' e => by
    cases hf : P.funcs.lookup f with
    | none =>
      rw [run_none hf] at e
      obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact ⟨_, .outside hf hx, fun q => by simp [q]⟩
    | some F =>
      rw [run_some hf] at e
      split at e
      · rename_i h
        obtain ⟨⟨r1, v1, m1, s1⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
        simp only [body, tryCatch_run, bind_run] at e1
        rcases e2 : eval (run P X n) n F.body ⟨a.toArray ++ Array.replicate (F.vars - F.params) .unset, m, .call f [] :: s⟩ with
          _ | ⟨r2, v2, m2, s2⟩ <;> rw [e2] at e1
        · cases e1
        obtain ⟨l, k, t⟩ := agrees_eval (agrees_run n) _ _ _ _ _ _ _ _ e2
        rcases r2 with (_ | _ | w) | w <;> cases e1 <;> cases e <;>
          exact ⟨_, .inside hf h.1 h.2 k rfl, fun q => by rw [t q]; simp⟩
      · cases e

theorem Ev.of_interpreter {f a m v m' seen} (h : Runs P X f a m v m' seen) :
    ∃ l, Ev P X Λ (.call f a) #[] m (.ok [v]) #[] m' l ∧ ((∀ g a m, Λ g a m = []) → l = seen) :=
  let ⟨n, e⟩ := h; let ⟨l, k, t⟩ := agrees_run n f a _ _ _ _ _ _ _ e; ⟨l, k, fun q => by simpa using (t q).symm⟩

/-- From the weakest-precondition form `Call` to the relation. -/
theorem Ev.of_call {f a m} {K : Val → Mem → Prop} (h : Call P X f a m K) :
    ∃ v m' l, Ev P X Λ (.call f a) #[] m (.ok [v]) #[] m' l ∧ K v m' :=
  let ⟨v, m', r, k⟩ := h; let ⟨_, e⟩ := r.runs; let ⟨l, e, _⟩ := Ev.of_interpreter (Λ := Λ) e; ⟨v, m', l, e, k⟩

end PQ
