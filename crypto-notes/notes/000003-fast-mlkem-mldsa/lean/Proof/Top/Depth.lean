import TCB.Frames
import Proof.Top.Interp
/-! # `Fits` bounds the memory at the calls of external functions and at the birth of each local object -/
namespace PQ.Frames
open NistP.Edge

theorem sizes_write (m : Mem) (p l) : sizes (m.write p l) = sizes m := by
  refine List.ext_getElem? fun b => ?_
  have := Mem.extent_write m p l b
  have s := Mem.size_write m p l
  simp only [sizes, List.getElem?_map, Array.getElem?_toList, Mem.extent] at this ⊢
  by_cases h : b < m.size
  · rw [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem (s ▸ h)] at this ⊢; simpa using this
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

theorem sizes_length (m : Mem) : (sizes m).length = m.size := by simp [sizes]

theorem sizes_shrink (m : Mem) (k) : sizes (m.shrink k) = (sizes m).take k := by simp [sizes, List.map_take]

section
variable {α β : Type}
def Keeps (x : M α) : Prop := ∀ s r t, x s = some (r, t) → sizes t.mem = sizes s.mem

theorem Keeps.pure (a : α) : Keeps (pure a : M α) := fun _ _ _ h => by cases h; rfl
theorem Keeps.throw (j : Jump) : Keeps (throw j : M α) := fun _ _ _ h => by cases h; rfl
theorem Keeps.stuck : Keeps (stuck : M α) := fun _ _ _ h => by cases h
theorem Keeps.must (o : Option α) : Keeps (must o) := by
  cases o
  · exact Keeps.stuck
  · exact Keeps.pure _
theorem Keeps.look (f : Mem → α) : Keeps (look f) := fun _ _ _ h => by cases h; rfl
theorem Keeps.write (p l) : Keeps (change (·.write p l)) := fun _ _ _ h => by cases h; exact sizes_write ..
theorem Keeps.see (l : List Event) : Keeps (see l) := fun _ _ _ h => by cases h; rfl
theorem Keeps.need (c : Mem → Bool) : Keeps (NistP.Edge.need c) := fun s _ _ h => by
  simp only [NistP.Edge.need, act_run] at h
  by_cases e : c s.mem = true <;> simp only [e, ite_true, ite_false, Bool.false_eq_true] at h <;> cases h
  rfl
theorem Keeps.assign (x : Nat) (w : Val) : Keeps (assign x w) := fun s _ _ h => by
  simp only [NistP.Edge.assign, act_run] at h
  by_cases e : x < s.vars.size <;> simp only [e, ite_true, ite_false] at h <;> cases h
  rfl
theorem Keeps.get (x : Nat) : Keeps (act fun s => (s.vars[x]?.filter (· != .unset)).map (·, s)) := fun s _ _ h => by
  simp only [act_run] at h
  cases e : s.vars[x]?.filter (· != .unset) <;> simp only [e] at h <;> cases h
  rfl
theorem Keeps.bind {x : M α} {f : α → M β} (hx : Keeps x) (hf : ∀ a, Keeps (f a)) : Keeps (x >>= f) := fun s r t h => by
  rcases bind_inv h with ⟨j, a, rfl⟩ | ⟨a, u, b, c⟩
  · exact hx _ _ _ a
  · exact (hf a _ _ _ c).trans (hx _ _ _ b)
theorem Keeps.ite {c : Prop} [Decidable c] {x y : M α} (hx : Keeps x) (hy : Keeps y) : Keeps (if c then x else y) := by split <;> assumption
end

theorem keeps_action (c : Code) (xs : List Val) (h : ∀ a, c ≠ .alloca a) : Keeps (action c xs) := by
  unfold action
  split <;> (try exact absurd rfl (h _)) <;> (try simp only [fetch, put]) <;> repeat' first
    | exact Keeps.pure _ | exact Keeps.throw _ | exact Keeps.stuck | exact Keeps.must _ | exact Keeps.look _ | exact Keeps.write _ _
    | exact Keeps.need _ | exact Keeps.assign _ _ | exact Keeps.get _ | exact Keeps.see _
    | refine Keeps.bind ?_ fun _ => ?_ | refine Keeps.ite ?_ ?_

/-- The code has a bound, of at most `n`. -/
def Le (d : String → Nat) (c : Code) (n : Nat) : Prop := ∃ k, need d c = some k ∧ k ≤ n

/-- What may stand first in a call, and the bound on the functions that it can give. -/
def Callee (d : String → Nat) (c : Code) (n : Nat) : Prop :=
  (∃ f, c = .fn f ∧ d f ≤ n) ∨ ∃ x f g, c = .ite x (.fn f) (.fn g) ∧ Le d x n ∧ d f ≤ n ∧ d g ≤ n

variable {d : String → Nat}

theorem most_le {a b : Option Nat} {n} : (∃ k, need.most a b = some k ∧ k ≤ n) ↔ (∃ k, a = some k ∧ k ≤ n) ∧ ∃ k, b = some k ∧ k ≤ n := by
  cases a <;> cases b <;> simp [need.most, Nat.max_le]

theorem Le.call {f a n} (h : Le d (.call f a) n) : Callee d f n ∧ Le d a n := by
  unfold Le need at h
  split at h <;> try contradiction
  all_goals rename_i e; cases e
  · obtain ⟨k, h, l⟩ := h
    obtain ⟨j, q, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨.inl ⟨_, rfl, by omega⟩, j, q, by omega⟩
  · obtain ⟨k, h, l⟩ := h
    obtain ⟨j, q, rfl⟩ := Option.map_eq_some_iff.1 h
    have := (most_le (n := n)).1 ⟨j, q, by omega⟩
    exact ⟨.inr ⟨_, _, _, rfl, this.1, by omega, by omega⟩, this.2⟩
  · simp at h

theorem Le.scope {x a al b n} (h : Le d (.scope x a al b) n) : ∃ k j, a = .num k ∧ Le d b j ∧ k + j ≤ n := by
  unfold Le need at h
  split at h <;> try contradiction
  all_goals rename_i e; cases e
  · obtain ⟨k, h, l⟩ := h
    obtain ⟨j, q, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, j, rfl, ⟨j, q, Nat.le_refl _⟩, by omega⟩
  · simp at h

theorem Le.operands {c a n} (h : Le d c n) (o : operands c = some a) : (∀ x ∈ a, Le d x n) ∧ ∀ x, c ≠ .alloca x := by
  cases c <;> cases o <;> simp only [Le, need, most_le] at h <;> simp_all [Le]

theorem Le.arguments {a n} (h : Le d a n) : ∀ x ∈ arguments a, Le d x n := by
  induction a <;> simp only [PQ.arguments, List.not_mem_nil, false_imp_iff, implies_true]
  rename_i ih
  simp only [Le, need, most_le] at h
  simpa using ⟨h.1, ih h.2⟩

theorem Le.mono {c n k} (h : Le d c n) (l : n ≤ k) : Le d c k := let ⟨j, a, b⟩ := h; ⟨j, a, Nat.le_trans b l⟩

def Bound (d : String → Nat) (n : Nat) : Task → Prop
  | .code c => Le d c n ∨ Callee d c n
  | .list l => ∀ x ∈ l, Le d x n
  | .call f _ => d f ≤ n

variable {P : Program} {X : Outside} {Λ : Leak} {out : String → Nat}

theorem ev_fn {f v m e v' m' l} (h : Ev P X Λ (.code (.fn f)) v m e v' m' l) : e = .ok [.fn f] := by
  cases h with
  | op o a k => cases o; cases a; cases k; rfl
  | opJump o a => cases o; cases a
  | jump o => simp at o

theorem ev_num {k v m e v' m' l} (h : Ev P X Λ (.code (.num k)) v m e v' m' l) : e = .ok [.int k] := by
  cases h with
  | op o a k => cases o; cases a; cases k; rfl
  | opJump o a => cases o; cases a
  | jump o => simp at o

theorem Callee.ev {c n g v m v' m' l} (h : Callee d c n) (e : Ev P X Λ (.code c) v m (.ok [.fn g]) v' m' l) : d g ≤ n := by
  rcases h with ⟨f, rfl, h⟩ | ⟨x, f, f', rfl, -, a, b⟩
  · cases ev_fn e; exact h
  · generalize hr : (Except.ok [Val.fn g] : End) = r at e
    cases e with
    | op o => cases o
    | opJump o => cases o
    | jump => cases hr
    | @ite _ _ _ _ _ _ t _ _ _ _ _ _ _ _ _ k => subst hr; cases t <;> cases ev_fn k <;> assumption

theorem not_callee {c n} (h : Le d c n ∨ Callee d c n) (a : ∀ f, c ≠ .fn f) (b : ∀ x y z, c ≠ .ite x y z) : Le d c n :=
  h.elim id fun h => by rcases h with ⟨f, e, -⟩ | ⟨x, f, g, e, -⟩; exact absurd e (a _); exact absurd e (b _ _ _)

theorem Fits.within (F : Fits P out d) (hX : ∀ f a m r m', X f a m = some (r, m') → sizes m' = sizes m) (N : Nat)
    {T v m e v' m' l} (h : Ev P X Λ T v m e v' m' l) :
    ∀ n, Bound d n T → (sizes m).sum + n ≤ N → Ev P (capped X out N) Λ T v m e v' m' l ∧ sizes m' = sizes m := by
  induction h with
  | nil => exact fun _ _ _ => ⟨.nil, rfl⟩
  | cons _ _ a b =>
    intro n k s
    obtain ⟨a, a'⟩ := a n (.inl (k _ (List.mem_cons_self ..))) s
    obtain ⟨b, b'⟩ := b n (fun x hx => k x (List.mem_cons_of_mem _ hx)) (a' ▸ s)
    exact ⟨.cons a b, b'.trans a'⟩
  | consJump _ a => exact fun n k s => (a n (.inl (k _ (List.mem_cons_self ..))) s).imp .consJump id
  | @op c _ _ _ _ _ _ _ _ _ _ _ o _ t a =>
    intro n k s
    have : (∀ x ∈ _, Le d x n) ∧ ∀ x, c ≠ .alloca x := k.elim (·.operands o) fun k => by
      rcases k with ⟨f, rfl, -⟩ | ⟨x, f, g, rfl, -⟩ <;> cases o; simp
    obtain ⟨a, a'⟩ := a n this.1 s
    exact ⟨.op o a t, (keeps_action _ _ this.2 _ _ _ t).trans a'⟩
  | @opJump c _ _ _ _ _ _ _ o _ a =>
    intro n k s
    have : ∀ x ∈ _, Le d x n := k.elim (fun k => (k.operands o).1) fun k => by
      rcases k with ⟨f, rfl, -⟩ | ⟨x, f, g, rfl, -⟩ <;> cases o; simp
    exact (a n this s).imp (.opJump o) id
  | seq _ _ a b =>
    intro n k s
    have k := most_le.1 (not_callee k nofun nofun)
    obtain ⟨a, a'⟩ := a n (.inl k.1) s
    obtain ⟨b, b'⟩ := b n (.inl k.2) (a' ▸ s)
    exact ⟨.seq a b, b'.trans a'⟩
  | @ite c x y _ _ _ t _ _ _ _ _ _ _ _ h _ a b =>
    intro n k s
    have k : Le d c n ∧ (Le d (if t then x else y) n ∨ Callee d (if t then x else y) n) := by
      rcases k with k | ⟨f, e, -⟩ | ⟨_, f, g, e, k, kf, kg⟩
      · have k := most_le.1 k; have j := most_le.1 k.2
        exact ⟨k.1, .inl (by cases t; exact j.2; exact j.1)⟩
      · cases e
      · cases e; exact ⟨k, .inr (.inl (by cases t; exact ⟨_, rfl, kg⟩; exact ⟨_, rfl, kf⟩))⟩
    obtain ⟨a, a'⟩ := a n (.inl k.1) s
    obtain ⟨b, b'⟩ := b n k.2 (a' ▸ s)
    exact ⟨.ite a h b, b'.trans a'⟩
  | @scope _ _ _ _ _ _ _ _ m1 _ _ _ _ _ z h _ a b =>
    intro n k s
    obtain ⟨i, j, rfl, hj, l⟩ := (not_callee k nofun nofun).scope
    cases ev_num z
    obtain ⟨a, a'⟩ := a n (.inl ⟨0, rfl, Nat.zero_le _⟩) s
    have p (i al) : sizes (m1.push ⟨.replicate i .unset, true, al, none, 0⟩) = sizes m1 ++ [i] := by simp [sizes]
    obtain ⟨b, b'⟩ := b j (.inl hj) (by rw [p, a']; simp; omega)
    exact ⟨.scope a h b, by rw [sizes_shrink, b', p, ← sizes_length, List.take_left, a']⟩
  | jump h z a =>
    intro n k s
    refine (a n ?_ s).imp (.jump h) id
    rcases h with ⟨b, rfl⟩ | ⟨b, c, rfl⟩ | ⟨x, al, b, rfl⟩ | ⟨b, rfl⟩
    · exact .inl (most_le.1 (not_callee k nofun nofun)).1
    · rcases k with k | ⟨f, e, -⟩ | ⟨_, f, g, e, k, -⟩
      · exact .inl (most_le.1 k).1
      · cases e
      · cases e; exact .inl k
    · obtain ⟨k, j, rfl, -⟩ := (not_callee k nofun nofun).scope
      cases ev_num z
    · exact .inr (not_callee k nofun nofun).call.1
  | leave _ h t a => exact fun n k s => (a n (.inl (most_le.1 (not_callee k nofun nofun)).1) s).imp (.leave · h t) id
  | leaveNext _ h _ t a b =>
    intro n k s
    have k := most_le.1 (not_callee k nofun nofun)
    obtain ⟨a, a'⟩ := a n (.inl k.1) s
    obtain ⟨b, b'⟩ := b n (.inl k.2) (a' ▸ s)
    exact ⟨.leaveNext a h b t, b'.trans a'⟩
  | again _ h _ _ a b c =>
    intro n k s
    have j := most_le.1 (not_callee k nofun nofun)
    obtain ⟨a, a'⟩ := a n (.inl j.1) s
    obtain ⟨b, b'⟩ := b n (.inl j.2) (a' ▸ s)
    obtain ⟨c, c'⟩ := c n k (b' ▸ a' ▸ s)
    exact ⟨.again a h b c, c'.trans (b'.trans a')⟩
  | call z h _ t _ a b c =>
    intro n k s
    have k := (not_callee k nofun nofun).call
    obtain ⟨a, a'⟩ := a n (.inr k.1) s
    obtain ⟨b, b'⟩ := b n k.2.arguments (a' ▸ s)
    obtain ⟨c, c'⟩ := c n (k.1.ev z) (b' ▸ a' ▸ s)
    exact ⟨.call a h b t c, c'.trans (b'.trans a')⟩
  | callJump _ _ a b =>
    intro n k s
    have k := (not_callee k nofun nofun).call
    obtain ⟨a, a'⟩ := a n (.inr k.1) s
    obtain ⟨b, b'⟩ := b n k.2.arguments (a' ▸ s)
    exact ⟨.callJump a b, b'.trans a'⟩
  | @outside f _ _ m _ _ h t =>
    intro n k s
    have : (sizes m).sum + out f ≤ N := Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (F.1 f) k) _) s
    exact ⟨.outside h (by rw [capped, if_pos this, t]), hX _ _ _ _ _ t⟩
  | @inside f _ G _ _ _ _ _ _ _ h x y _ z a =>
    intro n k s
    obtain ⟨j, hj, l⟩ := F.2 (f, G) (by obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 h; simp [e])
    obtain ⟨a, a'⟩ := a n (.inl ⟨j, hj, by have : d f ≤ n := k; simp only at l; omega⟩) s
    exact ⟨.inside h x y a z, by rw [sizes_shrink, a', ← sizes_length, List.take_length]⟩

theorem Fits.capped (F : Fits P out d) (hX : ∀ f a m r m', X f a m = some (r, m') → sizes m' = sizes m)
    {f a v m e v' m' l} (h : Ev P X Λ (.call f a) v m e v' m' l) : Ev P (capped X out ((sizes m).sum + d f)) Λ (.call f a) v m e v' m' l :=
  (F.within hX _ h (d f) (Nat.le_refl _) (Nat.le_refl _)).1

/-! ## Probes -/

variable {g : String}

theorem need_congr {d' : String → Nat} (h : ∀ f, f ≠ g → d' f = d f) (c : Code) (u : Top.names g c = false) : need d' c = need d c := by
  fun_induction need d c <;> simp_all [need, Top.names] <;> grind

theorem need_probe (z : d g = 0) (c : Code) {k} (h : need d c = some k) : need d (probe g c) = some k := by
  fun_induction need d c generalizing k <;> simp_all [need, probe, need.most, Option.bind_eq_some_iff] <;> grind

theorem Fits.change (F : Fits P out d) (u : Unused g P) (n : Nat) : Fits P (fun f => if f = g then n else out f) fun f => if f = g then n else d f :=
  ⟨fun f => by dsimp only; split; exact Nat.le_refl _; exact F.1 f, fun e m => by
    rw [need_congr (d := d) (fun f h => if_neg h) _ (u e m).2]; simpa only [(u e m).1, ite_false] using F.2 e m⟩

theorem Fits.probed (F : Fits P out d) (z : d g = 0) : Fits (probed g P) out d :=
  ⟨F.1, fun e m => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    obtain ⟨n, a, b⟩ := F.2 x hx
    exact ⟨n, need_probe z _ a, b⟩⟩

theorem lookup_probed (f) : (probed g P).funcs.lookup f = (P.funcs.lookup f).map fun F => { F with body := probe g F.body } := by
  unfold Frames.probed
  induction P.funcs with
  | nil => rfl
  | cons e r ih => simp only [List.map_cons, List.lookup]; split <;> simp_all

theorem operands_probe {c a} (h : operands c = some a) : operands (probe g c) = some (a.map (probe g)) ∧ action (probe g c) = action c := by
  cases c <;> cases h <;> refine ⟨rfl, funext fun xs => ?_⟩ <;> simp only [probe] <;> unfold action <;> split <;> simp_all

theorem arguments_probe (c : Code) : arguments (probe g c) = (arguments c).map (probe g) ∧ closed (probe g c) = closed c := by
  induction c <;> simp_all [probe, arguments, closed]

def Task.probe (g : String) : Task → Task
  | .code c => .code (Frames.probe g c)
  | .list l => .list (l.map (Frames.probe g))
  | T => T

theorem probes (u : P.funcs.lookup g = none) (hX : ∀ a m, X g a m = none) {T v m e v' m' l} (h : Ev P X Λ T v m e v' m' l) :
    ∃ l', l.Sublist l' ∧ Ev (probed g P) (fun f a m => if f = g then some (.unset, m) else X f a m) Λ (Task.probe g T) v m e v' m' l' := by
  induction h with
  | nil => exact ⟨_, .refl _, .nil⟩
  | cons _ _ a b => obtain ⟨_, s, a⟩ := a; obtain ⟨_, t, b⟩ := b; exact ⟨_, t.append s, .cons a b⟩
  | consJump _ a => obtain ⟨_, s, a⟩ := a; exact ⟨_, s, .consJump a⟩
  | op o _ t a => obtain ⟨_, s, a⟩ := a; exact ⟨_, (List.Sublist.refl _).append s, .op (operands_probe o).1 a ((operands_probe o).2 ▸ t)⟩
  | opJump o _ a => obtain ⟨_, s, a⟩ := a; exact ⟨_, s, .opJump (operands_probe o).1 a⟩
  | seq _ _ a b => obtain ⟨_, s, a⟩ := a; obtain ⟨_, t, b⟩ := b; exact ⟨_, t.append s, .seq a b⟩
  | @ite _ _ _ _ _ _ k _ _ _ _ _ _ _ _ h _ a b =>
    obtain ⟨_, s, a⟩ := a; obtain ⟨_, t, b⟩ := b
    exact ⟨_, t.append (s.cons_cons _), .ite a h (by cases k <;> exact b)⟩
  | scope _ h _ a b =>
    obtain ⟨_, s, a⟩ := a; obtain ⟨_, t, b⟩ := b
    refine ⟨_, ?_, .scope a h (.seq (.call (.op (e := .ok (.fn g)) (l2 := []) rfl .nil rfl) rfl .nil nofun (.outside (by rw [lookup_probed, u]; rfl) (if_pos rfl))) b)⟩
    exact (t.trans (List.sublist_append_left ..)).append (s.cons_cons _)
  | jump h _ a =>
    obtain ⟨_, s, a⟩ := a
    refine ⟨_, s, .jump ?_ a⟩
    rcases h with ⟨b, rfl⟩ | ⟨b, c, rfl⟩ | ⟨x, al, b, rfl⟩ | ⟨b, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr (.inl ⟨_, _, rfl⟩)
    · exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
    · exact .inr (.inr (.inr ⟨_, rfl⟩))
  | leave _ h t a => obtain ⟨_, s, a⟩ := a; exact ⟨_, s, .leave a h t⟩
  | leaveNext _ h _ k a b => obtain ⟨_, s, a⟩ := a; obtain ⟨_, t, b⟩ := b; exact ⟨_, t.append s, .leaveNext a h b k⟩
  | again _ h _ _ a b c =>
    obtain ⟨_, s, a⟩ := a; obtain ⟨_, t, b⟩ := b; obtain ⟨_, r, c⟩ := c
    exact ⟨_, r.append (t.append s), .again a h b c⟩
  | call _ h _ k _ a b c =>
    obtain ⟨_, s, a⟩ := a; obtain ⟨_, t, b⟩ := b; obtain ⟨_, r, c⟩ := c
    exact ⟨_, r.append (t.append s), .call a ((arguments_probe _).2.trans h) ((arguments_probe _).1 ▸ b) k c⟩
  | callJump _ _ a b => obtain ⟨_, s, a⟩ := a; obtain ⟨_, t, b⟩ := b; exact ⟨_, t.append s, .callJump a ((arguments_probe _).1 ▸ b)⟩
  | @outside f _ _ _ _ _ h t =>
    have : f ≠ g := fun e => by rw [e, hX] at t; cases t
    exact ⟨_, .refl _, .outside (by rw [lookup_probed, h]; rfl) ((if_neg this).trans t)⟩
  | inside h x y _ z a => obtain ⟨_, s, a⟩ := a; exact ⟨_, s.append (.refl _), .inside (F := ⟨_, _, probe g _⟩) (by rw [lookup_probed, h]; rfl) x y a z⟩

/-- A cap that leaves no room for `g` shows that the run does not call it; the cap is then applied to the program with probes. -/
theorem Fits.gauged (F : Fits P out d) (hX : ∀ f a m r m', X f a m = some (r, m') → sizes m' = sizes m) (u : Unused g P)
    {f a v m e v' m' l} (n : f ≠ g) (h : Ev P X Λ (.call f a) v m e v' m' l) :
    ∃ l', l.Sublist l' ∧ Ev (Frames.probed g P) (gauged g X out ((sizes m).sum + d f)) Λ (.call f a) v m e v' m' l' := by
  have a := (F.change u ((sizes m).sum + d f + 1)).capped hX h
  simp only [if_neg n] at a
  obtain ⟨l', s, b⟩ := probes (g := g) (List.lookup_eq_none_iff.2 fun x hx => by simpa using (u x hx).1.symm)
    (fun _ _ => by simp only [Frames.capped, ite_true]; exact if_neg (by omega)) a
  have c := ((F.change u 0).probed (g := g) (if_pos rfl)).capped (fun f a m r m' h => by
    by_cases k : f = g
    · simp only [k, ite_true] at h; cases h; rfl
    · simp only [k, ite_false, Frames.capped] at h; split at h; exact hX _ _ _ _ _ h; cases h) b
  simp only [if_neg n] at c
  refine ⟨l', s, cast (congrArg (Ev _ · Λ _ v m e v' m' l') ?_) c⟩
  funext f a m
  by_cases k : f = g <;> simp only [Frames.gauged, Frames.capped, k, ite_true, ite_false]
  split <;> rfl

end PQ.Frames
