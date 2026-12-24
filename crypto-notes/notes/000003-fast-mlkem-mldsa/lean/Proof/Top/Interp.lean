import Proof.Top.BigAgree
import NistP.Edge.Rules
import NistP.Edge.Memory
/-! # Traces: what external calls add, and independence of uninitialized memory -/
namespace PQ
open NistP.Edge

section
variable {α β : Type}

theorem bind_inv {x : M α} {f : α → M β} {s r t} (h : (x >>= f) s = some (r, t)) :
    (∃ j, x s = some (.error j, t) ∧ r = .error j) ∨ ∃ a u, x s = some (.ok a, u) ∧ f a u = some (r, t) := by
  rw [bind_run] at h
  split at h
  · cases h
  · exact .inr ⟨_, _, ‹_›, h⟩
  · cases h; exact .inl ⟨_, ‹_›, rfl⟩

theorem catch_inv {x : M α} {f : Jump → M α} {s r t} (h : tryCatch x f s = some (r, t)) :
    (∃ a, x s = some (.ok a, t) ∧ r = .ok a) ∨ ∃ j u, x s = some (.error j, u) ∧ f j u = some (r, t) := by
  rw [tryCatch_run] at h
  split at h
  · cases h
  · cases h; exact .inl ⟨_, ‹_›, rfl⟩
  · exact .inr ⟨_, _, ‹_›, h⟩

/-- The step appends the same events whatever the trace so far, and none of them is a call. -/
def Adds (x : M α) : Prop := ∀ v m s r t, x ⟨v, m, s⟩ = some (r, t) →
  ∃ l, t.seen = l ++ s ∧ (∀ f a, .call f a ∉ l) ∧ ∀ s', x ⟨v, m, s'⟩ = some (r, ⟨t.vars, t.mem, l ++ s'⟩)

theorem Adds.pure (a : α) : Adds (pure a : M α) := fun _ _ _ _ _ h => by cases h; exact ⟨[], rfl, by simp, fun _ => rfl⟩
theorem Adds.throw (j : Jump) : Adds (throw j : M α) := fun _ _ _ _ _ h => by cases h; exact ⟨[], rfl, by simp, fun _ => rfl⟩
theorem Adds.stuck : Adds (stuck : M α) := fun _ _ _ _ _ h => by cases h
theorem Adds.must (o : Option α) : Adds (must o) := by
  cases o
  · exact Adds.stuck
  · exact Adds.pure _
theorem Adds.look (f : Mem → α) : Adds (look f) := fun _ _ _ _ _ h => by cases h; exact ⟨[], rfl, by simp, fun _ => rfl⟩
theorem Adds.change (f : Mem → Mem) : Adds (change f) := fun _ _ _ _ _ h => by cases h; exact ⟨[], rfl, by simp, fun _ => rfl⟩
theorem Adds.birth (n a : Nat) : Adds (birth n a) := fun _ _ _ _ _ h => by cases h; exact ⟨[], rfl, by simp, fun _ => rfl⟩
theorem Adds.see {l : List Event} (k : ∀ f a, .call f a ∉ l) : Adds (see l) := fun _ _ _ _ _ h => by
  cases h; exact ⟨l.reverse, rfl, by simpa using k, fun _ => rfl⟩
theorem Adds.need (c : Mem → Bool) : Adds (need c) := fun _ m _ _ _ h => by
  simp only [NistP.Edge.need, act_run] at h ⊢
  by_cases e : c m = true <;> simp only [e, ite_true, ite_false, Bool.false_eq_true] at h ⊢ <;> cases h
  exact ⟨[], rfl, by simp, fun _ => rfl⟩
theorem Adds.assign (x : Nat) (w : Val) : Adds (assign x w) := fun v _ _ _ _ h => by
  simp only [NistP.Edge.assign, act_run] at h ⊢
  by_cases e : x < v.size <;> simp only [e, ite_true, ite_false] at h ⊢ <;> cases h
  exact ⟨[], rfl, by simp, fun _ => rfl⟩
theorem Adds.get (x : Nat) : Adds (act fun s => (s.vars[x]?.filter (· != .unset)).map (·, s)) := fun v _ _ _ _ h => by
  simp only [act_run] at h ⊢
  cases e : v[x]?.filter (· != .unset) <;> simp only [e] at h ⊢ <;> cases h
  exact ⟨[], rfl, by simp, fun _ => rfl⟩
theorem Adds.bind {x : M α} {f : α → M β} (hx : Adds x) (hf : ∀ a, Adds (f a)) : Adds (x >>= f) := fun v m s r t h => by
  rcases bind_inv h with ⟨j, a, rfl⟩ | ⟨a, ⟨v1, m1, s1⟩, b, c⟩
  · obtain ⟨l, e, n, k⟩ := hx _ _ _ _ _ a
    exact ⟨l, e, n, fun s' => by rw [bind_run, k]⟩
  · obtain ⟨l, e, n, k⟩ := hx _ _ _ _ _ b
    obtain ⟨l', e', n', k'⟩ := hf a _ _ _ _ _ c
    exact ⟨l' ++ l, by rw [e', show s1 = _ from e, List.append_assoc], by simp [n, n'], fun s' => by rw [bind_run, k, List.append_assoc]; exact k' _⟩
theorem Adds.ite {c : Prop} [Decidable c] {x y : M α} (hx : Adds x) (hy : Adds y) : Adds (if c then x else y) := by split <;> assumption
end

theorem shows_none (o : Op) (a b r f x) : .call f x ∉ o.shows a b r := by cases o <;> simp [Op.shows]

theorem adds_action (c : Code) (xs : List Val) : Adds (action c xs) := by
  unfold action
  split <;> (try simp only [fetch, put]) <;> repeat' first
    | exact Adds.pure _ | exact Adds.throw _ | exact Adds.stuck | exact Adds.must _ | exact Adds.look _ | exact Adds.change _
    | exact Adds.birth _ _ | exact Adds.need _ | exact Adds.assign _ _ | exact Adds.get _
    | exact Adds.see (shows_none _ _ _ _) | exact Adds.see (by simp)
    | refine Adds.bind ?_ fun _ => ?_ | refine Adds.ite ?_ ?_

def silent : Leak := fun _ _ _ => []

section
variable {P : Program} {X : Outside} 

theorem Ev.of_runs {f a m v m' l} (h : Runs P X f a m v m' l) : Ev P X silent (.call f a) #[] m (.ok [v]) #[] m' l :=
  let ⟨_, e, k⟩ := Ev.of_interpreter (Λ := silent) h; k (fun _ _ _ => rfl) ▸ e

/-- The trace with the leakage of external calls inserted. -/
def spell (P : Program) (G : String → List Val → List Event) (l : List Event) : List Event :=
  l.flatMap fun e => match e with
    | .call f a => if P.funcs.lookup f = none then G f a ++ [e] else [e]
    | _ => [e]

theorem spell_append (G a b) : spell P G (a ++ b) = spell P G a ++ spell P G b := List.flatMap_append

theorem spell_plain {G} : ∀ {l : List Event}, (∀ f a, .call f a ∉ l) → spell P G l = l
  | [], _ => rfl
  | e :: l, h => by
    have := spell_plain (G := G) (l := l) fun f a k => h f a (List.mem_cons_of_mem _ k)
    cases e <;> first | exact congrArg (_ :: ·) this | exact absurd (List.mem_cons_self ..) (h _ _)

/-- From a part `Q` of the program and a part `X'` of `X`, on which `Λ` depends only on the arguments. -/
theorem Ev.spelled {Q : Program} {X' Λ G T v m e v' m' l} (hQ : ∀ f F, Q.funcs.lookup f = some F → P.funcs.lookup f = some F)
    (hX : ∀ f a m r, X' f a m = some r → P.funcs.lookup f = none ∧ X f a m = some r ∧ Λ f a m = G f a)
    (h : Ev Q X' silent T v m e v' m' l) : Ev P X Λ T v m e v' m' (spell Q G l) := by
  induction h with
  | nil => exact .nil
  | cons _ _ a b => rw [spell_append]; exact .cons a b
  | consJump _ a => exact .consJump a
  | op h _ k a =>
    obtain ⟨l, q, n, -⟩ := adds_action _ _ _ _ _ _ _ k
    rw [spell_append, spell_plain (by simpa [show _ = l by simpa using q] using n)]; exact .op h a k
  | opJump h _ a => exact .opJump h a
  | seq _ _ a b => rw [spell_append]; exact .seq a b
  | ite _ h _ a b => rw [spell_append]; exact .ite a h b
  | scope _ h _ a b => rw [spell_append]; exact .scope a h b
  | jump h _ a => exact .jump h a
  | leave _ h k a => exact .leave a h k
  | leaveNext _ h _ k a b => rw [spell_append]; exact .leaveNext a h b k
  | again _ h _ _ a b c => rw [spell_append, spell_append]; exact .again a h b c
  | call _ h _ k _ a b c => rw [spell_append, spell_append]; exact .call a h b k c
  | callJump _ _ a b => rw [spell_append]; exact .callJump a b
  | outside h k =>
    have := Ev.outside (P := P) (Λ := Λ) (v := ‹Array Val›) (hX _ _ _ _ k).1 (hX _ _ _ _ k).2.1
    rw [(hX _ _ _ _ k).2.2] at this
    simpa [spell, silent, h] using this
  | @inside _ _ _ v _ _ _ _ _ _ h a b _ c d =>
    have := Ev.inside (v := v) (hQ _ _ h) a b d c
    rw [spell_append]; simpa [spell, h] using this

end

/-! ## Two runs, the first from a memory in which fewer cells are initialized -/

def Below (m0 m : Mem) : Prop := m0.size = m.size ∧ ∀ b o, m0.cell b o = m.cell b o ∨ m0.cell b o = .unset

def Twin {α : Type} (R : α → α → Prop) (x y : M α) : Prop := ∀ v m0 m s r0 t0 r t, Below m0 m → x ⟨v, m0, s⟩ = some (r0, t0) → y ⟨v, m, s⟩ = some (r, t) →
  (match r0, r with | .ok a, .ok b => R a b | .error i, .error j => i = j | _, _ => False) ∧
    t0.vars = t.vars ∧ t0.seen = t.seen ∧ Below t0.mem t.mem

abbrev Same {α : Type} (x : M α) : Prop := Twin Eq x x

def Under (l0 l : List Cell) : Prop := l0.length = l.length ∧ ∀ i, l0.getD i .unset = l.getD i .unset ∨ l0.getD i .unset = .unset

section
variable {α β : Type} {R : α → α → Prop} {S : β → β → Prop}

theorem Twin.bind {x y : M α} {f g : α → M β} (h : Twin R x y) (k : ∀ a b, R a b → Twin S (f a) (g b)) : Twin S (x >>= f) (y >>= g) :=
  fun v m0 m s r0 t0 r t b g0 g' => by
  rcases bind_inv g0 with ⟨i, e0, rfl⟩ | ⟨a0, ⟨_, _, _⟩, e0, c0⟩ <;> rcases bind_inv g' with ⟨j, e, rfl⟩ | ⟨a, ⟨_, _, _⟩, e, c⟩ <;>
    obtain ⟨h1, h2, h3, h4⟩ := h _ _ _ _ _ _ _ _ b e0 e
  · exact ⟨h1, h2, h3, h4⟩
  · exact h1.elim
  · exact h1.elim
  · cases h2; cases h3; exact k _ _ h1 _ _ _ _ _ _ _ _ h4 c0 c
theorem Same.bind {x : M α} {f : α → M β} (h : Same x) (k : ∀ a, Same (f a)) : Same (x >>= f) := Twin.bind h fun a _ e => e ▸ k a
theorem Same.catch {x : M α} {f : Jump → M α} (h : Same x) (k : ∀ j, Same (f j)) : Same (tryCatch x f) := fun v m0 m s r0 t0 r t b g0 g' => by
  rcases catch_inv g0 with ⟨i, e0, rfl⟩ | ⟨a0, ⟨_, _, _⟩, e0, c0⟩ <;> rcases catch_inv g' with ⟨j, e, rfl⟩ | ⟨a, ⟨_, _, _⟩, e, c⟩ <;>
    obtain ⟨h1, h2, h3, h4⟩ := h _ _ _ _ _ _ _ _ b e0 e
  · exact ⟨h1, h2, h3, h4⟩
  · exact h1.elim
  · exact h1.elim
  · cases h1; cases h2; cases h3; exact k _ _ _ _ _ _ _ _ _ h4 c0 c
theorem Same.pure (a : α) : Same (pure a : M α) := fun _ _ _ _ _ _ _ _ b e0 e => by cases e0; cases e; exact ⟨rfl, rfl, rfl, b⟩
theorem Same.throw (j : Jump) : Same (throw j : M α) := fun _ _ _ _ _ _ _ _ b e0 e => by cases e0; cases e; exact ⟨rfl, rfl, rfl, b⟩
theorem Same.stuck : Same (stuck : M α) := fun _ _ _ _ _ _ _ _ _ e0 _ => by cases e0
theorem Same.must (o : Option α) : Same (must o) := by
  cases o
  · exact Same.stuck
  · exact Same.pure _
theorem Same.see (l : List Event) : Same (see l) := fun _ _ _ _ _ _ _ _ b e0 e => by cases e0; cases e; exact ⟨rfl, rfl, rfl, b⟩
theorem Same.need (c : Mem → Bool) : Same (need c) := fun _ _ _ _ _ _ _ _ b e0 e => by
  simp only [NistP.Edge.need, act_run] at e0 e
  split at e0 <;> split at e <;> cases e0 <;> cases e
  exact ⟨rfl, rfl, rfl, b⟩
theorem Same.assign (x : Nat) (w : Val) : Same (assign x w) := fun _ _ _ _ _ _ _ _ b e0 e => by
  simp only [NistP.Edge.assign, act_run] at e0 e
  split at e0 <;> cases e0
  rw [ite_eq_left ‹_›] at e; cases e
  exact ⟨rfl, rfl, rfl, b⟩
theorem Same.get (x : Nat) : Same (act fun s => (s.vars[x]?.filter (· != .unset)).map (·, s)) := fun v _ _ _ _ _ _ _ b e0 e => by
  simp only [act_run] at e0 e
  cases h : v[x]?.filter (· != .unset) <;> simp only [h] at e0 e <;> cases e0
  cases e; exact ⟨rfl, rfl, rfl, b⟩
theorem Same.size : Same (look (·.size)) := fun _ _ _ _ _ _ _ _ b e0 e => by cases e0; cases e; exact ⟨b.1, rfl, rfl, b⟩
theorem Same.birth (n a : Nat) : Same (birth n a) := fun _ m0 m _ _ _ _ _ b e0 e => by
  cases e0; cases e
  exact ⟨by rw [b.1], rfl, rfl, by simp [b.1], fun x o => by simp only [Mem.cell_push, b.1]; split; exact .inl rfl; exact b.2 x o⟩
theorem Same.ite {c : Prop} [Decidable c] {x y : M α} (hx : Same x) (hy : Same y) : Same (if c then x else y) := by split <;> assumption

theorem cell_shrink (m : Mem) (k b o : Nat) : Mem.cell (m.shrink k) b o = if b < k then m.cell b o else .unset := by
  simp only [Mem.cell, Array.shrink_eq_take, Array.take_eq_extract, Array.getElem?_extract]
  by_cases h : b < k
  · by_cases g : b < m.size
    · simp [h, g, Nat.lt_min]
    · simp [h, g, Nat.lt_min]
  · simp [h, Nat.lt_min]

theorem Same.closing {b : Nat} {w : Array Val → Array Val} {x : M Val} (h : Same x) : Same (closing b w x) := fun v m0 m s _ _ _ _ u g0 g => by
  obtain ⟨⟨r0, t0⟩, e0, c0⟩ := Option.map_eq_some_iff.1 g0
  obtain ⟨⟨r, t⟩, e, c⟩ := Option.map_eq_some_iff.1 g
  cases c0; cases c
  obtain ⟨h1, h2, h3, h4⟩ := h _ _ _ _ _ _ _ _ u e0 e
  refine ⟨?_, congrArg w h2, h3, by simp [h4.1], fun x o => by simp only [cell_shrink]; split; exact h4.2 x o; exact .inl rfl⟩
  rcases r0 with i | a <;> rcases r with j | a' <;> cases h1
  · cases i <;> rfl
  · rfl

theorem Same.turns {x : M Val} (h : Same x) : ∀ n, Same (turns x n)
  | 0 => Same.stuck
  | n + 1 => Same.bind (Same.catch (Same.bind h fun _ => Same.pure _) fun _ => Same.ite (Same.pure _) (Same.throw _))
      fun _ => Same.ite (Same.turns h n) (Same.pure _)

theorem twin_fetch (p : Ptr) (n al : Nat) : Twin Under (fetch p n al) (fetch p n al) :=
  Twin.bind (Same.need _) fun _ _ _ => Twin.bind (Same.see _) fun _ _ _ _ _ _ _ _ _ _ _ b e0 e => by
    cases e0; cases e
    refine ⟨⟨by simp [Mem.read], fun i => ?_⟩, rfl, rfl, b⟩
    by_cases h : i < n
    · simpa [Mem.read, h] using b.2 p.blk (p.off + i)
    · simp [Mem.read, h]

theorem twin_put (p : Ptr) (al : Nat) {l0 l : List Cell} (h : Under l0 l) : Twin Eq (put p l0 al) (put p l al) := fun v m0 m s _ _ _ _ b e0 e => by
  simp only [put, need, bind_run, act_run] at e0 e
  by_cases c0 : (m0.room p l0.length al && l0.all (·.before (p.blk + 1))) = true <;> simp only [c0, ite_true, ite_false, Bool.false_eq_true] at e0 <;> cases e0
  by_cases c : (m.room p l.length al && l.all (·.before (p.blk + 1))) = true <;> simp only [c, ite_true, ite_false, Bool.false_eq_true] at e <;> cases e
  simp only [Bool.and_eq_true, Mem.room_iff, Mem.ok_iff] at c0 c
  refine ⟨rfl, rfl, by rw [h.1], by simp [b.1], fun x o => ?_⟩
  have l := h.1
  simp only [Mem.cell_write]
  by_cases z : x = p.blk ∧ p.off ≤ o ∧ o - p.off < l0.length
  · obtain ⟨rfl, z⟩ := z
    rw [ite_eq_left ⟨rfl, z.1, z.2, by omega⟩, ite_eq_left ⟨rfl, z.1, by omega, by omega⟩]; exact h.2 _
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact b.2 x o

theorem Under.refl (l : List Cell) : Under l l := ⟨rfl, fun _ => .inl rfl⟩

theorem number_set : ∀ {l : List Cell} {x}, number l = some x → .unset ∉ l
  | [], _, _ => by simp
  | .byte _ :: r, _, h => by
    obtain ⟨_, e, -⟩ := Option.map_eq_some_iff.1 h
    simpa using number_set e

theorem Under.decode {l0 l : List Cell} (h : Under l0 l) {x} (e : decode l0 = some x) : l0 = l := by
  have n : .unset ∉ l0 := by
    unfold NistP.Edge.decode at e; split at e
    · split at e
      · rename_i q; rw [q]; simp
      · cases e
    · obtain ⟨_, e, -⟩ := Option.map_eq_some_iff.1 e; exact number_set e
  refine List.ext_getElem h.1 fun i h1 h2 => ?_
  rcases h.2 i with a | a
  · simpa [h1, h2] using a
  · exact absurd (by simpa [h1] using a : l0[i] = .unset) fun c => n (c ▸ List.getElem_mem h1)

theorem same_load (p : Ptr) (n : Nat) : Same (do must (decode (← fetch p n n))) :=
  Twin.bind (twin_fetch p n n) fun l0 l h => by
    cases e : decode l0 with
    | none => exact fun _ _ _ _ _ _ _ _ _ e0 _ => by cases e0
    | some x => rw [← h.decode e, e]; exact Same.must _
end

/-- The code names no global object and converts no pointer to or from an integer. -/
def blind : Code → Bool
  | .glob _ => false
  | .set _ a | .cast _ _ a | .load _ a | .alloca a | .ret a => blind a
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b | .scope _ a _ b | .seq a b | .loop a b | .arg a b | .call a b => blind a && blind b
  | .copy _ a b c | .fill a b c | .ite a b c => blind a && blind b && blind c
  | .apart a b c d => blind a && blind b && blind c && blind d
  | _ => true

theorem same_eval {call : String → List Val → M Val} {n : Nat} (hc : ∀ f a, Same (call f a)) (c : Code) :
    blind c = true → Same (eval call n c) ∧ Same (evals call n c) := by
  have left {a} (i : blind a = true → Same (eval call n a) ∧ Same (evals call n a)) (h : blind a = true) := (i h).1
  have right {a} (i : blind a = true → Same (eval call n a) ∧ Same (evals call n a)) (h : blind a = true) := (i h).2
  induction c <;> intro h <;> simp only [blind, Bool.and_eq_true, Bool.false_eq_true] at h <;> refine ⟨?_, ?_⟩ <;>
    simp only [eval, evals, catching] <;> repeat' first
      | with_reducible exact Same.stuck | with_reducible exact Same.pure _ | with_reducible exact Same.throw _ | with_reducible exact Same.must _ | with_reducible exact Same.see _ | with_reducible exact Same.assign _ _
      | with_reducible exact Same.get _ | with_reducible exact Same.size | with_reducible exact Same.birth _ _ | with_reducible exact same_load _ _ | with_reducible exact hc _ _
      | with_reducible exact twin_put _ _ (Under.refl _)
      | with_reducible exact Twin.bind (twin_fetch _ _ _) fun _ _ _ => Same.pure _
      | with_reducible exact Twin.bind (twin_fetch _ _ _) fun _ _ u => Twin.bind (twin_put _ _ u) fun _ _ _ => Same.pure _
      | ((with_reducible refine left ?_ ?_); (with_reducible assumption); simp [h]; done)
      | ((with_reducible refine right ?_ ?_); (with_reducible assumption); simp [h]; done)
      | with_reducible refine Same.turns ?_ _ | with_reducible refine Same.closing ?_ | with_reducible refine Same.catch ?_ fun _ => ?_
      | with_reducible refine Same.bind ?_ fun _ => ?_ | with_reducible refine Same.ite ?_ ?_ | split | simp only [Option.elim]

def nowhere : Outside := fun _ _ _ => none

theorem same_run {P : Program} (hP : ∀ f F, P.funcs.lookup f = some F → blind F.body = true) : ∀ n f a, Same (run P nowhere n f a)
  | 0, _, _ => Same.stuck
  | n + 1, f, a => by
    rw [run]
    cases e : P.funcs.lookup f with
    | none => exact Same.bind (Same.see _) fun _ => Same.stuck
    | some F =>
      refine Same.bind (Same.see _) fun _ => Same.bind (Same.need _) fun _ => Same.bind ?_ fun _ => Same.closing (Same.catch
        (Same.bind (same_eval (same_run hP n) _ (hP f F e)).1 fun _ => Same.pure _) fun j => by cases j <;> first | exact Same.pure _ | exact Same.stuck)
      exact fun v _ _ _ _ _ _ _ b e0 e => by cases e0; cases e; exact ⟨congrArg (·, v) b.1, rfl, rfl, b⟩

theorem Runs.same {P : Program} (hP : ∀ f F, P.funcs.lookup f = some F → blind F.body = true) {f a m0 m v0 v m0' m' l0 l}
    (b : Below m0 m) (h0 : Runs P nowhere f a m0 v0 m0' l0) (h : Runs P nowhere f a m v m' l) : l0 = l := by
  obtain ⟨n0, h0⟩ := h0
  obtain ⟨n, h⟩ := h
  have k0 := Sim.run' (t := []) (Nat.le_max_left n0 n) f a _ _ _ _ _ _ _ h0
  have k := Sim.run' (t := []) (Nat.le_max_right n0 n) f a _ _ _ _ _ _ _ h
  simpa using (same_run hP _ f a _ _ _ _ _ _ _ _ b k0 k).2.2.1

end PQ
