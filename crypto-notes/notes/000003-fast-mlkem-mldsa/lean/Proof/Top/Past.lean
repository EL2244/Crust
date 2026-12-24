import Proof.Top.Interp
import Proof.Top.Serves
import NistP.Edge.Layers
/-! # Runs do not depend on the record of earlier calls, except through external functions -/
namespace PQ
open NistP.Edge

def calmBlock (x : Block) : Block := { x with past := if x.writable then 0 else x.past }
def calm (m : Mem) : Mem := m.map calmBlock

/-- The memories differ at most in the record of earlier calls. -/
def Alike (m n : Mem) : Prop := calm m = calm n

section
variable {m n k : Mem}

theorem Alike.refl (m : Mem) : Alike m m := rfl
theorem Alike.symm (h : Alike m n) : Alike n m := Eq.symm h
theorem Alike.trans (h : Alike m n) (h' : Alike n k) : Alike m k := Eq.trans h h'
theorem Alike.of {α} {f : Mem → α} (hf : ∀ m, f (calm m) = f m) (h : Alike m n) : f m = f n := by rw [← hf m, ← hf n, h]

theorem Alike.size (h : Alike m n) : m.size = n.size := h.of (f := (·.size)) fun _ => by simp [calm]
theorem Alike.cell (h : Alike m n) (b o) : m.cell b o = n.cell b o :=
  h.of (f := (·.cell b o)) fun m => by simp only [Mem.cell, calm, Array.getElem?_map]; cases m[b]? <;> rfl
theorem Alike.form (h : Alike m n) (b) : form m b = form n b :=
  h.of (f := (PQ.form · b)) fun m => by
    simp only [PQ.form, calm, Array.getElem?_map]
    cases m[b]? with
    | none => rfl
    | some x => cases e : x.writable <;> simp [calmBlock, e]
theorem Alike.ok (h : Alike m n) (p a b) : m.ok p a b = n.ok p a b :=
  h.of (f := (·.ok p a b)) fun m => by simp only [Mem.ok, calm, Array.getElem?_map]; cases m[p.blk]? <;> rfl
theorem Alike.room (h : Alike m n) (p a b) : m.room p a b = n.room p a b := by
  rw [Mem.room, Mem.room, h.ok]
  exact congrArg _ (h.of (f := fun m => m[p.blk]?.any (·.writable)) fun m => by simp only [calm, Array.getElem?_map]; cases m[p.blk]? <;> rfl)
theorem Alike.read (h : Alike m n) (p a) : m.read p a = n.read p a := by simp only [Mem.read, h.cell]
theorem Alike.holds (h : Alike m n) {p s} (k : m.Holds p s) : n.Holds p s := ⟨h.ok .. ▸ k.1, h.read .. ▸ k.2⟩

theorem alike_of (f : ∀ b, form m b = form n b) (c : ∀ b o, m.cell b o = n.cell b o) : Alike m n := by
  have cell (m : Mem) (b o) : (calm m).cell b o = m.cell b o := by simp only [Mem.cell, calm, Array.getElem?_map]; cases m[b]? <;> rfl
  refine Mem.ext_cells (fun b => ?_) fun b o => by rw [cell, cell, c]
  simp only [calm, Array.getElem?_map, Option.map_map]; exact f b

theorem Alike.write (h : Alike m n) (p l) : Alike (m.write p l) (n.write p l) := by
  refine alike_of (fun b => (Mem.shape_write ..).trans ((h.form b).trans (Mem.shape_write ..).symm)) fun b o => ?_
  have : m.extent b = n.extent b := h.of (f := (·.extent b)) fun m => by simp only [Mem.extent, calm, Array.getElem?_map]; cases m[b]? <;> rfl
  rw [Mem.cell_write, Mem.cell_write, h.cell, this]
theorem Alike.push (h : Alike m n) (x) : Alike (m.push x) (n.push x) := by
  simp only [Alike, calm, Array.map_push] at h ⊢; rw [h]
theorem Alike.shrink (h : Alike m n) (s) : Alike (m.shrink s) (n.shrink s) := by
  have (m : Mem) : calm (m.shrink s) = (calm m).shrink s := by
    apply Array.ext'; simp [calm]
  rw [Alike, this, this, h]

/-- The memory `n` with the record of `m`. -/
def keep (m n : Mem) : Mem := n.mapIdx fun b x => { x with past := (m[b]?.map (·.past)).getD 0 }

theorem keep_write {p l} (h : Alike n (m.write p l)) : keep m n = m.write p l := by
  refine Mem.ext_cells (fun b => ?_) fun b o => ?_
  · have := (h.form b).trans (Mem.shape_write ..)
    rw [Mem.whole_write]
    simp only [form, keep, Array.getElem?_mapIdx] at this ⊢
    cases e : n[b]? <;> cases e' : m[b]? <;> simp_all
  · rw [← h.cell]; simp only [Mem.cell, keep, Array.getElem?_mapIdx]; cases n[b]? <;> rfl
end

section
variable {α β : Type}

def Even (x : M α) : Prop := ∀ v m s r t n, Alike m n → x ⟨v, m, s⟩ = some (r, t) →
  ∃ n', Alike t.mem n' ∧ x ⟨v, n, s⟩ = some (r, ⟨t.vars, n', t.seen⟩)

theorem Even.pure (a : α) : Even (pure a : M α) := fun _ _ _ _ _ n a h => by cases h; exact ⟨n, a, rfl⟩
theorem Even.throw (j : Jump) : Even (throw j : M α) := fun _ _ _ _ _ n a h => by cases h; exact ⟨n, a, rfl⟩
theorem Even.stuck : Even (stuck : M α) := fun _ _ _ _ _ _ _ h => by cases h
theorem Even.must (o : Option α) : Even (must o) := by
  cases o
  · exact Even.stuck
  · exact Even.pure _
theorem Even.look {f : Mem → α} (hf : ∀ m n, Alike m n → f m = f n) : Even (look f) := fun _ m _ _ _ n a h => by
  cases h; exact ⟨n, a, by rw [hf m n a]; rfl⟩
theorem Even.write (p l) : Even (change (·.write p l)) := fun _ _ _ _ _ _ a h => by cases h; exact ⟨_, a.write p l, rfl⟩
theorem Even.birth (n a : Nat) : Even (birth n a) := fun _ _ _ _ _ _ a h => by cases h; exact ⟨_, a.push _, by rw [a.size]; rfl⟩
theorem Even.see (l : List Event) : Even (see l) := fun _ _ _ _ _ n a h => by cases h; exact ⟨n, a, rfl⟩
theorem Even.need {c : Mem → Bool} (hc : ∀ m n, Alike m n → c m = c n) : Even (need c) := fun _ m _ _ _ n a h => by
  simp only [NistP.Edge.need, act_run, ← hc m n a] at h ⊢
  by_cases e : c m = true <;> simp only [e, ite_true, ite_false, Bool.false_eq_true] at h ⊢ <;> cases h
  exact ⟨n, a, rfl⟩
theorem Even.assign (x : Nat) (w : Val) : Even (assign x w) := fun v _ _ _ _ n a h => by
  simp only [NistP.Edge.assign, act_run] at h ⊢
  by_cases e : x < v.size <;> simp only [e, ite_true, ite_false] at h ⊢ <;> cases h
  exact ⟨n, a, rfl⟩
theorem Even.get (x : Nat) : Even (act fun s => (s.vars[x]?.filter (· != .unset)).map (·, s)) := fun v _ _ _ _ n a h => by
  simp only [act_run] at h ⊢
  cases e : v[x]?.filter (· != .unset) <;> simp only [e] at h ⊢ <;> cases h
  exact ⟨n, a, rfl⟩
theorem Even.bind {x : M α} {f : α → M β} (hx : Even x) (hf : ∀ a, Even (f a)) : Even (x >>= f) := fun v m s r t n al h => by
  rcases bind_inv h with ⟨j, a, rfl⟩ | ⟨a, ⟨v1, m1, s1⟩, b, c⟩
  · obtain ⟨n', e, k⟩ := hx _ _ _ _ _ _ al a
    exact ⟨n', e, by rw [bind_run, k]⟩
  · obtain ⟨n1, e, k⟩ := hx _ _ _ _ _ _ al b
    obtain ⟨n', e', k'⟩ := hf a _ _ _ _ _ _ e c
    exact ⟨n', e', by rw [bind_run, k]; exact k'⟩
theorem Even.ite {c : Prop} [Decidable c] {x y : M α} (hx : Even x) (hy : Even y) : Even (if c then x else y) := by split <;> assumption
theorem Even.fetch (p n al) : Even (fetch p n al) :=
  .bind (.need fun _ _ h => h.ok ..) fun _ => .bind (.see _) fun _ => .look fun _ _ h => h.read ..
theorem Even.put (p l al) : Even (put p l al) :=
  .bind (.need fun _ _ h => by rw [h.room]) fun _ => .bind (.see _) fun _ => .write p l
end

theorem even_action (c : Code) (xs : List Val) : Even (action c xs) := by
  have size (g : Nat) (m n : Mem) (h : Alike m n) : m[g]?.map (·.cells.size) = n[g]?.map (·.cells.size) :=
    h.of (f := fun m => m[g]?.map (·.cells.size)) fun m => by simp only [calm, Array.getElem?_map]; cases m[g]? <;> rfl
  unfold action
  split <;> repeat' first
    | exact Even.pure _ | exact Even.throw _ | exact Even.stuck | exact Even.must _ | exact Even.look (size _)
    | exact Even.birth _ _ | exact Even.assign _ _ | exact Even.get _ | exact Even.see _ | exact Even.fetch _ _ _ | exact Even.put _ _ _
    | refine Even.bind ?_ fun _ => ?_ | refine Even.ite ?_ ?_

/-- `X` and `Λ` act as `X'` and `Λ'` wherever `X'` is defined, whatever the record of earlier calls. -/
def Follows (X : Outside) (Λ : Leak) (X' : Outside) (Λ' : Leak) : Prop :=
  ∀ f a m r n, X' f a m = some r → Alike m n → ∃ n', Alike r.2 n' ∧ X f a n = some (r.1, n') ∧ Λ f a n = Λ' f a m

variable {P : Program} {X X' : Outside} {Λ Λ' : Leak} (hX : Follows X Λ X' Λ')
include hX

theorem Ev.follow {T v m e v' m' l} (h : Ev P X' Λ' T v m e v' m' l) : ∀ n, Alike m n → ∃ n', Alike m' n' ∧ Ev P X Λ T v n e v' n' l := by
  induction h with
  | nil => exact fun n a => ⟨n, a, .nil⟩
  | cons _ _ a b => exact fun n k => let ⟨_, k, a⟩ := a n k; let ⟨_, k, b⟩ := b _ k; ⟨_, k, .cons a b⟩
  | consJump _ a => exact fun n k => let ⟨_, k, a⟩ := a n k; ⟨_, k, .consJump a⟩
  | op h _ c a => exact fun n k => let ⟨_, k, a⟩ := a n k; let ⟨_, k, c⟩ := even_action _ _ _ _ _ _ _ _ k c; ⟨_, k, .op h a c⟩
  | opJump h _ a => exact fun n k => let ⟨_, k, a⟩ := a n k; ⟨_, k, .opJump h a⟩
  | seq _ _ a b => exact fun n k => let ⟨_, k, a⟩ := a n k; let ⟨_, k, b⟩ := b _ k; ⟨_, k, .seq a b⟩
  | ite _ h _ a b => exact fun n k => let ⟨_, k, a⟩ := a n k; let ⟨_, k, b⟩ := b _ k; ⟨_, k, .ite a h b⟩
  | scope _ h _ a b =>
    intro n k
    obtain ⟨_, k, a⟩ := a n k
    obtain ⟨_, j, b⟩ := b _ (k.push _)
    rw [k.size] at b ⊢
    exact ⟨_, j.shrink _, .scope a h b⟩
  | jump h _ a => exact fun n k => let ⟨_, k, a⟩ := a n k; ⟨_, k, .jump h a⟩
  | leave _ h j a => exact fun n k => let ⟨_, k, a⟩ := a n k; ⟨_, k, .leave a h j⟩
  | leaveNext _ h _ j a b => exact fun n k => let ⟨_, k, a⟩ := a n k; let ⟨_, k, b⟩ := b _ k; ⟨_, k, .leaveNext a h b j⟩
  | again _ h _ _ a b c => exact fun n k => let ⟨_, k, a⟩ := a n k; let ⟨_, k, b⟩ := b _ k; let ⟨_, k, c⟩ := c _ k; ⟨_, k, .again a h b c⟩
  | call _ h _ j _ a b c => exact fun n k => let ⟨_, k, a⟩ := a n k; let ⟨_, k, b⟩ := b _ k; let ⟨_, k, c⟩ := c _ k; ⟨_, k, .call a h b j c⟩
  | callJump _ _ a b => exact fun n k => let ⟨_, k, a⟩ := a n k; let ⟨_, k, b⟩ := b _ k; ⟨_, k, .callJump a b⟩
  | outside h j => exact fun n k => let ⟨_, k, x, y⟩ := hX _ _ _ _ n j k; ⟨_, k, y ▸ .outside h x⟩
  | inside h a b _ c d =>
    intro n k
    obtain ⟨_, j, d⟩ := d n k
    rw [k.size]
    exact ⟨_, j.shrink _, .inside h a b d c⟩

theorem ServesWith.follow {f μ T} (h : ServesWith P X' Λ' f μ T) : ServesWith P X Λ f μ T := fun m args ins a b c d e => by
  obtain ⟨v, m', l, ev, t, r, sz, fm, fr⟩ := h m args ins a b c d e
  obtain ⟨n, k, ev⟩ := ev.follow hX m (.refl m)
  have out : μ.sig.outCells n args v = μ.sig.outCells m' args v := by
    rw [Sig.outCells, Sig.outCells, show spanCells n = spanCells m' from funext fun _ => funext fun _ => (k.read ..).symm]
  refine ⟨v, n, l, ev, t, ?_, k.size ▸ sz, fun b => (k.form b).symm.trans (fm b), fun b o => k.cell b o ▸ fr b o⟩
  simpa only [out, Sig.Spared, ← k.cell] using r

theorem Steady.follow {f μ} (h : Steady P X' Λ' f μ) : Steady P X Λ f μ := let ⟨s, h⟩ := h; ⟨s, h.follow hX⟩

omit hX in
theorem Steadily.follow {ι : Type} {X X' : ι → Outside} {Λ Λ' : ι → Leak} {f μ} (h : Steadily P X' Λ' f μ)
    (k : ∀ w, Follows (X w) (Λ w) (X' w) (Λ' w)) : Steadily P X Λ f μ := let ⟨s, h⟩ := h; ⟨s, fun w => (h w).follow (k w)⟩

omit hX in
/-- A function that calls nothing outside the program. -/
theorem Steady.alone {ι : Type} {X : ι → Outside} {Λ : ι → Leak} {f μ} (h : Steady P (fun _ _ _ => none) Λ' f μ) : Steadily P X Λ f fun _ => μ :=
  let ⟨s, h⟩ := h; ⟨s, fun _ => h.follow fun _ _ _ _ _ e => by cases e⟩

omit hX in
theorem Steadily.serves {ι : Type} {P} {X : ι → Outside} {Λ f μ} (h : Steadily P X Λ f μ) (w) : Serves P (X w) (Λ w) f (μ w) :=
  let ⟨_, h⟩ := h; fun m a i x y z c p => let ⟨v, m', l, e, _, r⟩ := h w m a i x y z c p; ⟨v, m', l, e, trivial, r⟩

end PQ
