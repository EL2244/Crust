import NistP.Small.Across.Stand
import NistP.Edge.Sym.MemLemmas
import NistP.Edge.Wp
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Common
/-! # Runs that have ended, read backwards: the single steps -/
namespace NistP.Small.Across
open NistP.Edge

/-- If x ends from v, m, then Q holds of its result, variables and memory. -/
def Post {α} (x : M α) (v : Array Val) (m : Mem) (Q : Except Jump α → Array Val → Mem → Prop) : Prop :=
  ∀ s r v' m' s', x ⟨v, m, s⟩ = some (r, ⟨v', m', s'⟩) → Q r v' m'
def Gives {α} (x : M α) (v : Array Val) (m : Mem) (Q : α → Array Val → Mem → Prop) : Prop := Post x v m fun r v' m' => ∃ a, r = .ok a ∧ Q a v' m'
/-- It changes nothing. -/
def Reads {α} (x : M α) (v : Array Val) (m : Mem) (Q : α → Prop) : Prop := Gives x v m fun a v' m' => v' = v ∧ m' = m ∧ Q a

section
variable {α β : Type} {x : M α} {f : α → M β} {v : Array Val} {m : Mem}
theorem Post.mono {Q Q'} (h : Post x v m Q) (k : ∀ r v' m', Q r v' m' → Q' r v' m') : Post x v m Q' := fun _ _ _ _ _ e => k _ _ _ (h _ _ _ _ _ e)
theorem Gives.mono {Q Q'} (h : Gives x v m Q) (k : ∀ a v' m', Q a v' m' → Q' a v' m') : Gives x v m Q' := Post.mono h fun _ _ _ ⟨a, e, q⟩ => ⟨a, e, k _ _ _ q⟩
theorem Reads.mono {Q Q' : α → Prop} (h : Reads x v m Q) (k : ∀ a, Q a → Q' a) : Reads x v m Q' := Gives.mono h fun _ _ _ q => ⟨q.1, q.2.1, k _ q.2.2⟩
theorem Post.bind' {Q R} (h : Post x v m Q) (k : ∀ a v1 m1, Q (.ok a) v1 m1 → Post (f a) v1 m1 R) (e : ∀ j v1 m1, Q (.error j) v1 m1 → R (.error j) v1 m1) : Post (x >>= f) v m R := by
  intro s r v' m' s' g
  rw [bind_run] at g
  rcases ex : x ⟨v, m, s⟩ with _ | ⟨j | a, ⟨v1, m1, s1⟩⟩ <;> rw [ex] at g
  · cases g
  · cases g; exact e _ _ _ (h _ _ _ _ _ ex)
  · exact k _ _ _ (h _ _ _ _ _ ex) _ _ _ _ _ g
theorem Gives.bind {Q R} (h : Gives x v m Q) (k : ∀ a v1 m1, Q a v1 m1 → Post (f a) v1 m1 R) : Post (x >>= f) v m R :=
  Post.bind' h (fun a v1 m1 ⟨_, e, q⟩ => by cases e; exact k _ _ _ q) fun _ _ _ ⟨_, e, _⟩ => nomatch e
theorem Reads.bind {Q : α → Prop} {R} (h : Reads x v m Q) (k : ∀ a, Q a → Post (f a) v m R) : Post (x >>= f) v m R :=
  Gives.bind h fun a _ _ ⟨e1, e2, q⟩ => e1 ▸ e2 ▸ k a q
theorem post_pure {a : α} {Q : Except Jump α → Array Val → Mem → Prop} (h : Q (.ok a) v m) : Post (pure a) v m Q := fun _ _ _ _ _ e => by cases e; exact h
theorem post_throw {j} {Q : Except Jump α → Array Val → Mem → Prop} (h : Q (.error j) v m) : Post (throw j : M α) v m Q := fun _ _ _ _ _ e => by cases e; exact h
theorem post_stuck {Q} : Post (stuck : M α) v m Q := fun _ _ _ _ _ e => nomatch e
theorem reads_pure {a : α} {Q : α → Prop} (h : Q a) : Reads (pure a) v m Q := post_pure ⟨a, rfl, rfl, rfl, h⟩
theorem reads_must (o : Option α) : Reads (Edge.must o) v m (o = some ·) := fun _ _ _ _ _ e => by
  cases o <;> cases e; exact ⟨_, rfl, rfl, rfl, rfl⟩
theorem reads_need (c : Mem → Bool) : Reads (need c) v m fun _ => c m = true := fun _ _ _ _ _ e => by
  simp only [need, act_run] at e; split at e <;> cases e; exact ⟨_, rfl, rfl, rfl, ‹_›⟩
theorem reads_look (g : Mem → α) : Reads (look g) v m (· = g m) := fun _ _ _ _ _ e => by cases e; exact ⟨_, rfl, rfl, rfl, rfl⟩
theorem reads_see (l) : Reads (see l) v m fun _ => True := fun _ _ _ _ _ e => by cases e; exact ⟨_, rfl, rfl, rfl, trivial⟩
theorem gives_change (g) : Gives (change g) v m fun _ v' m' => v' = v ∧ m' = g m := fun _ _ _ _ _ e => by cases e; exact ⟨_, rfl, rfl, rfl⟩
theorem gives_assign (i w) : Gives (assign i w) v m fun _ v' m' => i < v.size ∧ v' = v.setIfInBounds i w ∧ m' = m := fun _ _ _ _ _ e => by
  simp only [assign, act_run] at e; split at e <;> cases e; exact ⟨_, rfl, ‹_›, rfl, rfl⟩
theorem reads_fetch (p n al) : Reads (fetch p n al) v m fun l => m.ok p n al = true ∧ l = m.read p n :=
  (reads_need _).bind fun _ h => (reads_see _).bind fun _ _ => (reads_look _).mono fun _ e => ⟨h, e⟩
theorem gives_put (p l al) : Gives (put p l al) v m fun _ v' m' => v' = v ∧ m.room p l.length al = true ∧ m' = m.write p l :=
  (reads_need _).bind fun _ h => (reads_see _).bind fun _ _ => (gives_change _).mono fun _ _ _ e => ⟨e.1, (Bool.and_eq_true_iff.1 h).1, e.2⟩
end

variable {c : String → List Val → M Val} {n : ℕ} {v : Array Val} {m : Mem}

theorem reads_get (x) : Reads (eval c n (.get x)) v m fun a => v[x]? = some a ∧ a ≠ .unset := fun _ _ _ _ _ e => by
  simp only [eval, act_run, Option.map_map, Option.map_eq_some_iff, Option.filter_eq_some_iff, Function.comp, Prod.mk.injEq, State.mk.injEq] at e
  obtain ⟨a, ⟨h, k⟩, rfl, rfl, rfl, -⟩ := e
  exact ⟨a, rfl, rfl, rfl, h, by simpa using k⟩
theorem reads_num (k) : Reads (eval c n (.num k)) v m (· = .int k) := by rw [eval]; exact reads_pure rfl
theorem reads_unset : Reads (eval c n .unset) v m fun _ => True := by rw [eval]; exact reads_pure trivial

def shift (p : Ptr) (k : ℕ) : Ptr := { p with off := p.off + k }
theorem place_some {a : Val} {p} (h : a.place = some p) : a = .ptr p := by cases a <;> cases h; rfl
theorem nat_some {a : Val} {k} (h : a.nat = some k) : a = .int k := by cases a <;> cases h; rfl

theorem reads_at (x k) : Reads (eval c n (at' x k)) v m fun a => ∃ p, v[x]? = some (.ptr p) ∧ a = .ptr (shift p k) := by
  rw [at', eval]
  refine (reads_get x).bind fun a ⟨h, _⟩ => (reads_must _).bind fun p e => ?_
  cases place_some e
  refine (reads_num k).bind fun _ e => e ▸ (reads_must _).bind fun _ e => ?_
  cases e
  dsimp only
  split
  · exact reads_pure ⟨p, h, by simp [shift, Ty.val, u64]; omega⟩
  · exact post_stuck

theorem reads_load (w x k) : Reads (eval c n (.load w (at' x k))) v m fun a => ∃ p, v[x]? = some (.ptr p) ∧ m.ok (shift p k) w w = true ∧ Edge.decode (m.read (shift p k) w) = some a := by
  rw [eval]
  refine (reads_at x k).bind fun _ ⟨p, h, e⟩ => e ▸ (reads_must _).bind fun _ e => ?_
  cases e
  exact (reads_fetch _ _ _).bind fun _ ⟨a, b⟩ => (reads_must _).mono fun _ e => ⟨p, h, a, b ▸ e⟩

theorem reads_bin {o t a b} {A B : Val → Prop} (ha : Reads (eval c n a) v m A) (hb : Reads (eval c n b) v m B) :
    Reads (eval c n (.bin o t a b)) v m fun r => ∃ x y z, A (.int x) ∧ B (.int y) ∧ o.eval t x y = some z ∧ r = .int z := by
  rw [eval]
  refine ha.bind fun _ p => (reads_must _).bind fun x e => hb.bind fun _ q => (reads_must _).bind fun y e' => (reads_must _).bind fun z k => (reads_see _).bind fun _ _ => ?_
  cases nat_some e; cases nat_some e'
  exact reads_pure ⟨x, y, z, p, q, k, rfl⟩

theorem reads_cast {s t a} {A : Val → Prop} (ha : Reads (eval c n a) v m A) : Reads (eval c n (.cast s t a)) v m fun r => ∃ x, A (.int x) ∧ r = .int (t.pat (s.val x)) := by
  rw [eval]
  refine ha.bind fun _ p => (reads_must _).bind fun x e => ?_
  cases nat_some e; exact reads_pure ⟨x, p, rfl⟩

theorem post_ite {a x y} {A : Val → Prop} {Q} (ha : Reads (eval c n a) v m A) (hx : ∀ r, A r → r.truth = some true → Post (eval c n x) v m Q)
    (hy : ∀ r, A r → r.truth = some false → Post (eval c n y) v m Q) : Post (eval c n (.ite a x y)) v m Q := by
  rw [eval]
  refine ha.bind fun r p => (reads_must _).bind fun t e => (reads_see _).bind fun _ _ => ?_
  cases t
  exacts [hy r p e, hx r p e]

theorem reads_stop {Q} : Post (eval c n .stop) v m Q := by rw [eval]; exact post_stuck

/-- The word k behind x is the number z. -/
def IsWord (v : Array Val) (m : Mem) (x k z : ℕ) : Prop := ∃ p, v[x]? = some (.ptr p) ∧ m.ok (shift p (8 * k)) 8 8 = true ∧ Edge.decode (m.read (shift p (8 * k)) 8) = some (.int z)

theorem reads_test (o x k z) : Reads (eval c n (.bin o u64 (word x k) (.num z))) v m fun r => ∃ y t, IsWord v m x k y ∧ o.eval u64 y z = some t ∧ r = .int t :=
  (reads_bin (reads_load 8 x (8 * k)) (reads_num z)).mono fun _ ⟨y, _, t, a, b, e, r⟩ => by cases b; exact ⟨y, t, a, e, r⟩

theorem reads_eq (x k z) : Reads (eval c n (must (.bin .eq u64 (word x k) (.num z)))) v m fun _ => IsWord v m x k z :=
  post_ite (reads_test _ x k z) (fun _ ⟨y, t, a, e, r⟩ h => reads_unset.mono fun _ _ => by
    subst r; cases e; by_cases q : y = z <;> [exact q ▸ a; simp [Val.truth, q] at h]) fun _ _ _ => reads_stop
theorem reads_lt (x k z) : Reads (eval c n (must (.bin .lt u64 (word x k) (.num z)))) v m fun _ => ∃ y < z, IsWord v m x k y :=
  post_ite (reads_test _ x k z) (fun _ ⟨y, t, a, e, r⟩ h => reads_unset.mono fun _ _ => by
    subst r; cases e; by_cases q : y < z <;> [exact ⟨y, q, a⟩; simp [Val.truth, Ty.val, u64, q] at h]) fun _ _ _ => reads_stop

theorem reads_among (x k) : ∀ l, Reads (eval c n (among x k l)) v m fun _ => ∃ y ∈ l, IsWord v m x k y
  | [] => reads_stop
  | z :: l => post_ite (reads_test _ x k z) (fun _ ⟨y, t, a, e, r⟩ h => reads_unset.mono fun _ _ => by
      subst r; cases e; by_cases q : y = z <;> [exact ⟨z, .head _, q ▸ a⟩; simp [Val.truth, q] at h]) fun _ _ _ => (reads_among x k l).mono fun _ ⟨y, a, b⟩ => ⟨y, .tail _ a, b⟩

theorem reads_touch (x k) : Reads (eval c n (touch x k)) v m fun _ => k = 0 ∨ ∃ p, v[x]? = some (.ptr p) ∧ p.blk < m.size := by
  unfold touch; split
  · exact reads_unset.mono fun _ _ => .inl ‹_›
  rw [eval]
  refine (reads_get x).bind fun a ⟨h, _⟩ => (reads_must _).bind fun p e => (reads_fetch _ _ _).bind fun _ k => ?_
  cases place_some e; exact reads_pure (.inr ⟨p, h, ((Mem.ok_iff ..).1 k.1).1⟩)

theorem reads_apart (x k y l) : Reads (eval c n (apart x k y l)) v m fun _ => k = 0 ∨ l = 0 ∨ ∃ p q, v[x]? = some (.ptr p) ∧ v[y]? = some (.ptr q) ∧ p.apart k q l = true := by
  unfold apart; split
  · exact reads_unset.mono fun _ _ => ‹_ ∨ _›.imp_right .inl
  rw [eval]
  refine (reads_get x).bind fun a ⟨h, _⟩ => (reads_must _).bind fun p e => (reads_num k).bind fun _ e1 => e1 ▸ (reads_must _).bind fun _ e2 =>
    (reads_get y).bind fun b ⟨h', _⟩ => (reads_must _).bind fun q e' => (reads_num l).bind fun _ e3 => e3 ▸ (reads_must _).bind fun _ e4 => ?_
  cases place_some e; cases place_some e'; cases e2; cases e4
  split
  · exact reads_pure (.inr (.inr ⟨p, q, h, h', ‹_›⟩))
  · exact post_stuck

theorem gives_move (x i y j k) : Gives (eval c n (move x i y j k)) v m fun _ v' m' => v' = v ∧ (k = 0 ∧ m' = m ∨ ∃ p q, v[x]? = some (.ptr p) ∧ v[y]? = some (.ptr q) ∧
    m.room (shift p i) k 1 = true ∧ m.ok (shift q j) k 1 = true ∧ m' = m.write (shift p i) (m.read (shift q j) k)) := by
  unfold move; split
  · exact Gives.mono reads_unset fun _ _ _ e => ⟨e.1, .inl ⟨‹_›, e.2.1⟩⟩
  rw [eval]
  refine (reads_at x i).bind fun _ ⟨p, h, e⟩ => e ▸ (reads_must _).bind fun _ e1 => (reads_at y j).bind fun _ ⟨q, h', e'⟩ => e' ▸ (reads_must _).bind fun _ e2 =>
    (reads_num k).bind fun _ e3 => e3 ▸ (reads_must _).bind fun _ e4 => ?_
  cases e1; cases e2; cases e4
  split
  · refine (reads_fetch _ _ _).bind fun _ ⟨a, b⟩ => (gives_put _ _ _).bind fun _ _ _ ⟨e1, r, e2⟩ => ?_
    subst e1 e2 b
    exact post_pure ⟨_, rfl, rfl, .inr ⟨p, q, h, h', by simpa [Mem.read] using r, a, rfl⟩⟩
  · exact post_stuck

theorem gives_fill (x k) : Gives (eval c n (.fill (.get x) (.num 0) (.num k))) v m fun _ v' m' => v' = v ∧ ∃ p, v[x]? = some (.ptr p) ∧ m.room p k 1 = true ∧ m' = m.write p (.replicate k (.byte 0)) := by
  rw [eval]
  refine (reads_get x).bind fun _ ⟨h, _⟩ => (reads_must _).bind fun p e => (reads_num 0).bind fun _ e1 => e1 ▸ (reads_must _).bind fun _ e2 =>
    (reads_num k).bind fun _ e3 => e3 ▸ (reads_must _).bind fun _ e4 => (gives_put _ _ _).bind fun _ _ _ ⟨a, r, b⟩ => ?_
  cases place_some e; cases e2; cases e4
  exact post_pure ⟨_, rfl, a, p, h, by simpa using r, b⟩

theorem gives_store {w x k e} {A : ℕ → Prop} (he : Reads (eval c n e) v m fun a => ∃ z, A z ∧ a = .int z) :
    Gives (eval c n (.store w (at' x k) e)) v m fun _ v' m' => v' = v ∧ ∃ p z, v[x]? = some (.ptr p) ∧ A z ∧ m.room (shift p k) w w = true ∧ m' = m.write (shift p k) (bytes (le w z)) := by
  rw [eval]
  refine (reads_at x k).bind fun _ ⟨p, h, e⟩ => e ▸ (reads_must _).bind fun _ e1 => he.bind fun _ ⟨z, a, e2⟩ => e2 ▸ (reads_must _).bind fun _ e3 => (gives_put _ _ _).bind fun _ _ _ ⟨b, r, d⟩ => ?_
  cases e1; rw [encode_int] at e3; cases e3
  exact post_pure ⟨_, rfl, b, p, z, h, a, by simpa [bytes, le] using r, d⟩

theorem post_seq {a b Q R} (ha : Gives (eval c n a) v m Q) (hb : ∀ x v1 m1, Q x v1 m1 → Post (eval c n b) v1 m1 R) : Post (eval c n (.seq a b)) v m R := by
  rw [eval]; exact ha.bind hb
theorem reads_seq {a b R} {Q : Val → Prop} (ha : Reads (eval c n a) v m Q) (hb : ∀ x, Q x → Post (eval c n b) v m R) : Post (eval c n (.seq a b)) v m R := by
  rw [eval]; exact ha.bind hb
theorem seqs_append (l k : List Code) : eval c n (seqs (l ++ k)) = eval c n (.seq (seqs l) (seqs k)) := by
  induction l with
  | nil => simp [seqs, eval]
  | cons a l ih => simp only [seqs, List.cons_append, List.foldr_cons, eval, bind_assoc] at ih ⊢; rw [ih]
theorem reads_all {α} {g : α → Code} {Q : α → Prop} : ∀ {l : List α}, (∀ e, Reads (eval c n (g e)) v m fun _ => Q e) → Reads (eval c n (seqs (l.map g))) v m fun _ => ∀ e ∈ l, Q e
  | [], _ => reads_unset.mono fun _ _ => nofun
  | a :: l, h => reads_seq (h a) fun _ q => (reads_all (l := l) h).mono fun _ k => List.forall_mem_cons.2 ⟨q, k⟩

/-- An object is born, x points to it, and it ends with a return. -/
theorem post_scope {x k body} {Q : ℕ → Mem → Prop}
    (h : x < v.size → Post (eval c n body) (v.setIfInBounds x (.ptr ⟨m.size, 0, k, 0⟩)) (m.push ⟨.replicate k .unset, true, 8, none⟩) fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ Q z (m'.shrink m.size)) :
    Post (eval c n (.scope x (.num k) 8 body)) v m fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ Q z m' := by
  rw [eval]
  refine (reads_num k).bind fun _ e => e ▸ (reads_must _).bind fun _ e => (reads_look _).bind fun _ e1 => (reads_see _).bind fun _ _ => ?_
  cases e; cases e1
  intro s r v' m' s' e
  simp only [closing, Option.map_eq_some_iff] at e
  obtain ⟨⟨r1, v1, m1, s1⟩, e, e'⟩ := e
  have : Post (do assign x (← birth k 8); eval c n body) v m fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ Q z (m'.shrink m.size) :=
    Gives.bind (Q := fun a v' m' => a = .ptr ⟨m.size, 0, k, 0⟩ ∧ v' = v ∧ m' = m.push ⟨.replicate k .unset, true, 8, none⟩) (fun _ _ _ _ _ e => by cases e; exact ⟨_, rfl, rfl, rfl, rfl⟩)
      fun _ _ _ ⟨a, b, d⟩ => a ▸ b ▸ d ▸ (gives_assign _ _).bind fun _ _ _ ⟨a, b, d⟩ => b ▸ d ▸ h a
  obtain ⟨z, rfl, q⟩ := this _ _ _ _ _ e
  cases e'; exact ⟨z, rfl, q⟩

/-- and its first cell is a byte -/
def IsBytes (v : Array Val) (m : Mem) (k z : ℕ) : Prop := IsWord v m 0 k z ∧ ∃ p a, v[0]? = some (.ptr p) ∧ Edge.decode (m.read (shift p (8 * k)) 1) = some a

/-- Either nothing has happened, or the words are those of prog and the code has returned. -/
theorem post_ifProgram {prog body} {Q : ℕ → Mem → Prop} (h : (∀ e ∈ prog.zipIdx, IsBytes v m e.2 e.1) → Post (eval c n body) v m fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ Q z m') :
    Post (eval c n (ifProgram prog body)) v m fun r v' m' => (∃ a, r = .ok a ∧ v' = v ∧ m' = m) ∨ ∃ z, r = .error (.ret (.int z)) ∧ Q z m' := by
  have tests : ∀ (l : List (ℕ × ℕ)), ((∀ e ∈ l, IsBytes v m e.2 e.1) → Post (eval c n body) v m fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ Q z m') →
      Post (eval c n (seqs (l.map (fun e => Code.ite (.bin .eq u64 (word 0 e.2) (.num e.1)) (.load 1 (at' 0 (8 * e.2))) .brk) ++ [body]))) v m
        fun r v' m' => (r = .error .brk ∧ v' = v ∧ m' = m) ∨ ∃ z, r = .error (.ret (.int z)) ∧ Q z m' := by
    intro l; induction l with
    | nil =>
      intro h; simp only [seqs, List.map_nil, List.nil_append, List.foldr, eval]
      exact (h nofun).bind' (fun _ _ _ ⟨_, e, _⟩ => nomatch e) fun _ _ _ q => .inr q
    | cons a l ih =>
      intro h
      have one : Post (eval c n (.ite (.bin .eq u64 (word 0 a.2) (.num a.1)) (.load 1 (at' 0 (8 * a.2))) .brk)) v m fun r v' m' => v' = v ∧ m' = m ∧ (r = .error .brk ∨ (∃ x, r = .ok x) ∧ IsBytes v m a.2 a.1) :=
        post_ite (reads_test _ _ _ _) (fun _ ⟨y, t, w, e, r⟩ k => Post.mono (reads_load 1 0 _) fun _ _ _ ⟨x, e1, e2, e3, p, g1, _, g2⟩ => ⟨e2, e3, .inr ⟨⟨x, e1⟩, by
          subst r; cases e; by_cases q : y = a.1 <;> [exact q ▸ w; simp [Val.truth, q] at k], p, x, g1, g2⟩⟩) fun _ _ _ => by rw [eval]; exact post_throw ⟨rfl, rfl, .inl rfl⟩
      simp only [seqs, List.map_cons, List.cons_append, List.foldr_cons] at ih ⊢
      rw [eval]
      refine one.bind' (fun _ _ _ ⟨e1, e2, k⟩ => ?_) fun _ _ _ ⟨e1, e2, k⟩ => ?_
      · subst e1 e2; rcases k with k | ⟨-, k⟩ <;> [cases k; exact ih fun g => h (List.forall_mem_cons.2 ⟨k, g⟩)]
      · rcases k with k | ⟨⟨_, k⟩, -⟩ <;> [exact .inl ⟨k, e1, e2⟩; cases k]
  have t := tests _ h
  unfold ifProgram
  rw [eval]
  generalize eval c n (seqs _) = y at t ⊢
  cases n with
  | zero => exact post_stuck
  | succ n =>
    intro s r v' m' s' e
    simp only [turns, catching, bind_run, tryCatch_run, eval] at e
    rcases ey : y ⟨v, m, s⟩ with _ | ⟨r1, v1, m1, s1⟩ <;> rw [ey] at e
    · cases e
    rcases t _ _ _ _ _ ey with ⟨rfl, rfl, rfl⟩ | ⟨z, rfl, q⟩
    · simp [throw_run, pure_run] at e; obtain ⟨rfl, rfl, rfl, -⟩ := e; exact .inl ⟨_, rfl, rfl, rfl⟩
    · simp [throw_run, pure_run] at e; obtain ⟨rfl, rfl, rfl, -⟩ := e; exact .inr ⟨z, rfl, q⟩

end NistP.Small.Across
