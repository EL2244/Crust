import Proof.Left.Scope
import Proof.Left.Call
/-! # Soundness of the checker -/
namespace PQ.Left
open NistP.Edge

structure Scene where
  E : Env
  P : Program
  X : Outside
  Λ : Leak
  R : String → Meaning → Prop
  Γ : Ctx
  data : E.data ≤ Γ.data
  tame : Tame R X
  lists : Lists R E.rows
  absent : ∀ f a l, E.rows f a = some l → l ≠ [] → P.funcs.lookup f = none
  mute : ∀ f a m, turns (Λ f a m) = []

def Found (P : Program) (fs : List (Nat × Func)) : Prop := ∀ e ∈ fs, ∀ f, key f = e.1 → P.funcs.lookup f = some e.2

theorem key_inj {f g : String} (h : key f = key g) : f = g := by
  have pos : ∀ l : List UInt8, 0 < l.foldr (fun c n => 256 * n + c.toNat) 1 := fun l => by induction l <;> simp only [List.foldr] <;> omega
  have : ∀ a b : List UInt8, a.foldr (fun c n => 256 * n + c.toNat) 1 = b.foldr (fun c n => 256 * n + c.toNat) 1 → a = b := fun a => by
    induction a with
    | nil => intro b e; cases b with
      | nil => rfl
      | cons _ r => have := pos r; simp only [List.foldr] at e; omega
    | cons x a ih => intro b e; cases b with
      | nil => have := pos a; simp only [List.foldr] at e; omega
      | cons y r =>
        have := x.toNat_lt; have := y.toNat_lt
        simp only [List.foldr] at e
        rw [ih r (by omega), UInt8.toNat_inj.1 (show x.toNat = y.toNat by omega)]
  exact String.toByteArray_inj.1 (ByteArray.ext (Array.toList_inj.1 (this _ _ h)))

theorem Found.of {P : Program} {l : List (String × Func)} (h : ∀ e ∈ l, P.funcs.lookup e.1 = some e.2) : Found P (l.map fun e => (key e.1, e.2)) := fun _ m f k => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 m
  exact key_inj k ▸ h e he

def turnOf (E : Env) (fs : List (Nat × Func)) (b n : Code) : Step := fun s => (exec E (calls E fs) b s).bind (afterBody (exec E (calls E fs) n))

/-- The checker has run the tasks from `s`; `A` says that their arguments are the same. -/
inductive Ran (Z : Scene) (fs : List (Nat × Func)) : Task → Task → S → Outs → Prop → Prop
  | code {c s outs} : exec Z.E (calls Z.E fs) c s = some outs → Ran Z fs (.code c) (.code c) s outs True
  | loop {b n s F outs} : (∀ u ∈ F, Ends Z.Γ (turnOf Z.E fs b n) F outs u) → s ∈ F → Ran Z fs (.code (.loop b n)) (.code (.loop b n)) s outs True
  | list {l s outs} : many (l.map (exec Z.E (calls Z.E fs))) s = some outs → Ran Z fs (.list l) (.list l) s outs True
  | call {f a x x' s outs} : calls Z.E fs f a s = some outs → Vals Z.Γ a x → Vals Z.Γ a x' → Ran Z fs (.call f x) (.call f x') s outs (Same a x x')

variable {Z : Scene} {fs : List (Nat × Func)}

theorem exec_operands {E call c a} (h : operands c = some a) : exec E call c = operate E c (a.map (exec E call)) := by
  cases c <;> cases h <;> rfl

theorem execs_arguments {E call} : ∀ c, execs E call c = (arguments c).map (exec E call)
  | .arg a r => by rw [execs, arguments, execs_arguments r]; rfl
  | .unset | .num _ | .fn _ | .glob _ | .get _ | .brk | .cont | .set .. | .cast .. | .load .. | .alloca _ | .ret _ | .bin .. | .step .. | .narrow ..
  | .store .. | .copy .. | .fill .. | .apart .. | .seq .. | .ite .. | .scope .. | .loop .. | .call .. | .nil | .stop => rfl

theorem Ran.plain {c t s outs A} (h : Ran Z fs (.code c) t s outs A) (n : ∀ b k, c ≠ .loop b k) :
    t = .code c ∧ A = True ∧ exec Z.E (calls Z.E fs) c s = some outs := by
  cases h with
  | code e => exact ⟨rfl, rfl, e⟩
  | loop => exact absurd rfl (n _ _)

theorem Ran.looping {b n t s outs A} (h : Ran Z fs (.code (.loop b n)) t s outs A) :
    t = .code (.loop b n) ∧ A = True ∧ ∃ F, (∀ u ∈ F, Ends Z.Γ (turnOf Z.E fs b n) F outs u) ∧ ∃ u ∈ F, Le Z.Γ s u := by
  cases h with
  | loop a m => exact ⟨rfl, rfl, _, a, _, m, .refl _⟩
  | code e =>
    obtain ⟨⟨F, _⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨-, -, c, d⟩ := iterate_spec (Γ := Z.Γ) e'
    exact ⟨rfl, rfl, F, fun u m => (d u m).resolve_left List.not_mem_nil, c s (List.mem_cons_self ..)⟩

/-- The first part of a sequence, a condition, a size or a callee. -/
theorem first_part {E call c a s outs} (k : (∃ b, c = .seq a b) ∨ (∃ b d, c = .ite a b d) ∨ (∃ x al b, c = .scope x a al b) ∨ (∃ b, c = .call a b))
    (h : exec E call c s = some outs) : ∃ o f, exec E call a s = some o ∧ andThen f o = some outs := by
  rcases k with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact let ⟨o, a, b⟩ := Option.bind_eq_some_iff.1 h; ⟨o, _, a, b⟩

theorem variants_spec {Γ x x'} : ∀ (r : List V) {a}, Vals Γ a x → Vals Γ a x' → ∃ b ∈ variants r a, Vals Γ b x ∧ Vals Γ b x' ∧ (Same a x x' → Same b x x')
  | [], a, h, h' => ⟨a, List.mem_singleton_self _, h, h', id⟩
  | .text j :: r, a, h, h' => by
    have is (e : Bool) (he : e = true ↔ Γ.given (j + 1) = .int 0) {y} (k : Vals Γ a y) : Vals Γ (a.map (V.split j e)) y :=
      ⟨by simpa using k.1, fun i _ z p q => by
        rw [List.getElem?_map, Option.map_eq_some_iff] at p
        obtain ⟨v, p, rfl⟩ := p
        have := k.2 i v z p q
        unfold V.split
        split
        · rename_i t; cases c : Nat.beq t j
          · exact this
          cases Nat.eq_of_beq_eq_true c; cases e
          · obtain ⟨real, w, u⟩ := this.2.resolve_left (by simpa using he)
            exact ⟨real, w, u.1, u.2.1, fun _ z => Option.some.inj z ▸ u.2.2⟩
          · trivial
        · rename_i t; cases c : Nat.beq t j
          · exact this
          cases Nat.eq_of_beq_eq_true c; cases e
          · trivial
          · exact Eq.trans this (he.1 rfl)
        · exact this⟩
    have same (e : Bool) (k : Same a x x') : Same (a.map (V.split j e)) x x' := fun i _ p q => by
      rw [List.getElem?_map, Option.map_eq_some_iff] at p
      obtain ⟨v, p, rfl⟩ := p
      exact k i v p (by cases v <;> first | rfl | exact q)
    by_cases c : Γ.given (j + 1) = .int 0
    · obtain ⟨b, m, u⟩ := variants_spec r (is true (by simp [c]) h) (is true (by simp [c]) h')
      exact ⟨b, List.mem_append_left _ m, u.1, u.2.1, u.2.2 ∘ same _⟩
    · obtain ⟨b, m, u⟩ := variants_spec r (is false (by simp [c]) h) (is false (by simp [c]) h')
      exact ⟨b, List.mem_append_right _ m, u.1, u.2.1, u.2.2 ∘ same _⟩
  | .k _ :: r, _, h, h' | .ptr .. :: r, _, h, h' | .fn _ :: r, _, h, h' | .length _ :: r, _, h, h' | .low :: r, _, h, h' | .high :: r, _, h, h' =>
    variants_spec r h h'

theorem each_spec {f : List V → Option Outs} : ∀ {l res}, each f l = some res → ∀ a ∈ l, ∃ o, f a = some o ∧ o ⊆ res
  | b :: l, res, h, a, m => by
    obtain ⟨x, p, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 h
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨x, p, List.subset_append_left ..⟩
    · exact (each_spec q a m).imp fun _ z => ⟨z.1, z.2.trans (List.subset_append_right ..)⟩

theorem calls_inside {f F a s outs} (hf : Z.P.funcs.lookup f = some F) : ∀ {fs}, Found Z.P fs → calls Z.E fs f a s = some outs →
    ∃ fs' l r, Found Z.P fs' ∧ each (fun a => exec Z.E (calls Z.E fs') F.body { s with vars := a ++ List.replicate (F.vars - F.params) .low })
      (variants r a) = some l ∧ outs = merge (back s.vars s.locs.length l)
  | [], _, h => by
    obtain ⟨l, e, h⟩ := Option.bind_eq_some_iff.1 h
    cases l with
    | nil => cases h
    | cons => cases hf.symm.trans (Z.absent _ _ _ e nofun)
  | (g, G) :: r, ok, h => by
    have tail : Found Z.P r := fun e m => ok e (List.mem_cons_of_mem _ m)
    rw [calls] at h
    cases z : Nat.beq (key f) g <;> simp only [z, Bool.cond_true, Bool.cond_false] at h
    · exact calls_inside hf tail h
    · cases hf.symm.trans (ok _ (List.mem_cons_self ..) f (Nat.eq_of_beq_eq_true z))
      obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 h
      cases c : Z.E.readers.elem g <;> rw [c] at e
      · exact ⟨r, l, [], tail, e, rfl⟩
      · exact ⟨r, l, a, tail, e, rfl⟩

theorem calls_outside {f a s outs} (hf : Z.P.funcs.lookup f = none) : ∀ {fs}, Found Z.P fs → calls Z.E fs f a s = some outs →
    ∃ l, Z.E.rows f a = some l ∧ runRows a s l none = some outs
  | [], _, h => by
    obtain ⟨l, e, h⟩ := Option.bind_eq_some_iff.1 h
    cases l with
    | nil => cases h
    | cons => exact ⟨_, e, h⟩
  | (g, G) :: r, ok, h => by
    rw [calls] at h
    cases z : Nat.beq (key f) g <;> simp only [z, Bool.cond_true, Bool.cond_false] at h
    · exact calls_outside hf (fun e m => ok e (List.mem_cons_of_mem _ m)) h
    · cases hf.symm.trans (ok _ (List.mem_cons_self ..) f (Nat.eq_of_beq_eq_true z))

theorem branch_spec {Γ c yes no s outs x} {t : Bool} (h : branch c yes no s = some outs) (i : c.Is Γ x) (k : x.truth = some t) :
    ∃ o, (if t then yes else no) s = some o ∧ ∀ y ∈ o, Covered Γ outs y := by
  have both : (yes s).bind (fun a => (no s).map fun b => merge (a ++ b)) = some outs → ∃ o, (if t then yes else no) s = some o ∧ ∀ y ∈ o, Covered Γ outs y := fun h => by
    obtain ⟨a, p, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, q, rfl⟩ := Option.map_eq_some_iff.1 h
    cases t
    · exact ⟨b, q, fun _ m => .merge (List.mem_append_right _ m)⟩
    · exact ⟨a, p, fun _ m => .merge (List.mem_append_left _ m)⟩
  cases c with
  | k n => cases i; cases k; cases n <;> exact ⟨_, h, fun _ => .mem⟩
  | ptr => obtain ⟨-, _, rfl, -⟩ := i; cases k; exact ⟨_, h, fun _ => .mem⟩
  | fn => cases i; cases k; exact ⟨_, h, fun _ => .mem⟩
  | _ => exact both h

theorem turn_eq {t t' l l' k k'} (h : Aligned (k ++ .turn t :: l) (k' ++ .turn t' :: l')) (e : turns l = turns l') : t = t' ∧ Aligned k k' := by
  have h : Aligned ((k ++ [.turn t]) ++ l) ((k' ++ [.turn t']) ++ l') := by simpa using h
  obtain ⟨a, a', h⟩ := h.rest e
  simp only [turns_append, ← List.append_assoc] at h
  have := List.append_inj' (t₁ := [Event.turn t]) (t₂ := [Event.turn t']) h rfl
  exact ⟨by simpa using this.2, a, a', this.1⟩

theorem Post.single {Γ outs s c c' A} {d d' : Done} {x : Res × S} (t : turns d.l = turns d'.l) (k : Covered Γ outs x) (i : x.1.Is Γ d.e) (i' : x.1.Is Γ d'.e)
    (st : Steps Γ s c c' x.2 d.c d'.c A (x.1.Same d.e d'.e ∧ large d.r = large d'.r)) : Post Γ outs s c c' d d' A :=
  Post.cover ⟨t, x, List.mem_singleton_self _, i, i', st⟩ fun _ p => List.mem_singleton.1 p ▸ k

/-- What follows the body of a loop that does not go on to `next`. -/
theorem Post.left {Γ a next res outs s c c' j e e1' u u' l l' r r'} (h : Post Γ a s c c' ⟨.error j, u, l, r⟩ ⟨e1', u', l', r'⟩ True)
    (k : afterBody next a = some res) (ends : ∀ x ∈ res, again x = false → Covered Γ outs x) (hj : j ≠ .cont) (he : End.leaves (.error j) = some e) :
    ∃ j', e1' = .error j' ∧ j' ≠ .cont ∧ ∀ e', End.leaves (.error j') = some e' → Post Γ outs s c c' ⟨e, u, l, r⟩ ⟨e', u', l', r'⟩ True := by
  obtain ⟨t, ⟨z, o⟩, m, i, i', st⟩ := h
  have := afterBody_spec k _ m
  cases z with
  | ok => obtain ⟨_, p, -⟩ := i; cases p
  | cont => cases i; exact absurd rfl hj
  | brk =>
    cases i; cases i'; cases he
    refine ⟨_, rfl, nofun, fun _ q => ?_⟩; cases q
    have one : Res.Is Γ (.ok [.low]) (.ok [.unset]) := ⟨_, rfl, .cons trivial ⟨rfl, nofun⟩⟩
    exact .single t (ends (.ok [.low], o) this rfl) one one (st.mono id fun _ q => ⟨fun _ _ _ _ => rfl, q.2⟩)
  | ret =>
    obtain ⟨_, p, i⟩ := i; obtain ⟨_, p', i'⟩ := i'; cases p; cases p'; cases he
    refine ⟨_, rfl, nofun, fun _ q => ?_⟩; cases q
    exact .single t (ends (.ret _, o) this rfl) ⟨_, rfl, i⟩ ⟨_, rfl, i'⟩ st

theorem Post.goes {Γ a next res s c c' e e' u u' l l' r r'} (h : Post Γ a s c c' ⟨e, u, l, r⟩ ⟨e', u', l', r'⟩ True)
    (k : afterBody next a = some res) (go : e.isOk ∨ e = .error .cont) : (e'.isOk ∨ e' = .error .cont) ∧ turns l = turns l' ∧
    ∃ t b w, next t = some b ∧ afterBody.afterNext b = some w ∧ w ⊆ res ∧ Steps Γ s c c' t u u' True (True ∧ large r = large r') := by
  obtain ⟨t, ⟨z, o⟩, m, i, i', st⟩ := h
  have := afterBody_spec k _ m
  cases z with
  | ok => obtain ⟨_, p, -⟩ := i'; obtain ⟨b, w, x⟩ := this; exact ⟨.inl (by rw [show e' = _ from p]; rfl), t, o, b, w, x.1, x.2.1, x.2.2, st.mono id fun _ q => ⟨trivial, q.2⟩⟩
  | cont => obtain ⟨b, w, x⟩ := this; exact ⟨.inr i', t, o, b, w, x.1, x.2.1, x.2.2, st.mono id fun _ q => ⟨trivial, q.2⟩⟩
  | brk => cases i; rcases go with go | go <;> cases go
  | ret => obtain ⟨_, p, -⟩ := i; cases p; rcases go with go | go <;> cases go

/-- After `next`: both runs leave the loop, or both go on from a state at its head. -/
theorem Post.turned {Γ b w res outs s c c' e e' u u' l l' r r'} {F : List S} (h : Post Γ b s c c' ⟨e, u, l, r⟩ ⟨e', u', l', r'⟩ True)
    (k : afterBody.afterNext b = some w) (sub : w ⊆ res) (ends : ∀ x ∈ res, if again x then ∃ w ∈ F, Le Γ x.2 w else Covered Γ outs x) :
    (∃ y y', e.leaves = some y ∧ e'.leaves = some y' ∧ Post Γ outs s c c' ⟨y, u, l, r⟩ ⟨y', u', l', r'⟩ True) ∨
      e.leaves = none ∧ e'.leaves = none ∧ turns l = turns l' ∧ ∃ t ∈ F, Steps Γ s c c' t u u' True (True ∧ large r = large r') := by
  obtain ⟨t, ⟨z, o⟩, m, i, i', st⟩ := h
  have := afterNext_spec k _ m
  cases z with
  | ok =>
    obtain ⟨_, p, -⟩ := i; obtain ⟨_, p', -⟩ := i'; cases p; cases p'
    obtain ⟨x, hx, le⟩ := ends _ (sub this)
    exact .inr ⟨rfl, rfl, t, x, hx, (st.trans (le _ _ st.both) fun _ _ => trivial).mono id fun _ q => ⟨trivial, q.1.2⟩⟩
  | cont => exact this.elim
  | brk =>
    cases i; cases i'
    have one : Res.Is Γ (.ok [.low]) (.ok [.unset]) := ⟨_, rfl, .cons trivial ⟨rfl, nofun⟩⟩
    exact .inl ⟨_, _, rfl, rfl, .single t (ends (.ok [.low], o) (sub this)) one one (st.mono id fun _ q => ⟨fun _ _ _ _ => rfl, q.2⟩)⟩
  | ret =>
    obtain ⟨_, p, i⟩ := i; obtain ⟨_, p', i'⟩ := i'; cases p; cases p'
    exact .inl ⟨_, _, rfl, rfl, .single t (ends (.ret _, o) (sub this)) ⟨_, rfl, i⟩ ⟨_, rfl, i'⟩ st⟩

theorem Post.prepend {Γ b res s c c' a x x' e e' u u' l l' r r'} (h : Post Γ b s c c' ⟨e, u, l, r⟩ ⟨e', u', l', r'⟩ True)
    (k : andThen (fun l s => some [(.ok (a :: l), s)]) b = some res) (i : V.Is Γ a x) (i' : V.Is Γ a x') :
    Post Γ res s c c' ⟨e.map (x :: ·), u, l, r⟩ ⟨e'.map (x' :: ·), u', l', r'⟩ (Same [a] [x] [x']) := by
  cases e with
  | error j =>
    cases e' with
    | ok => exact (h.clash (.inr ⟨rfl, rfl⟩)).elim
    | error => exact let ⟨t, o, m, p, p', st⟩ := h.jump k rfl; ⟨t, o, m, p, p', st.mono (fun _ => trivial) fun _ => id⟩
  | ok y =>
    cases e' with
    | error => exact (h.clash (.inl ⟨rfl, rfl⟩)).elim
    | ok =>
      obtain ⟨w, t, _, p, sub, j, j', tu, st⟩ := h.next k
      cases p
      exact ⟨tu, _, sub (List.mem_singleton_self _), ⟨_, rfl, .cons i j⟩, ⟨_, rfl, .cons i' j'⟩, st.mono (fun _ => trivial) fun q z => ⟨.cons q z.1, z.2⟩⟩

theorem sound {t v m e w n l r} (h : Run Z.P Z.X Z.Λ t v m e w n l r) : ∀ {fs t' s outs A v' m' e' w' n' l' r'}, Found Z.P fs → Ran Z fs t t' s outs A →
    Run Z.P Z.X Z.Λ t' v' m' e' w' n' l' r' → Both Z.Γ s ⟨v, m⟩ ⟨v', m'⟩ → Aligned l l' →
    Post Z.Γ outs s ⟨v, m⟩ ⟨v', m'⟩ ⟨e, ⟨w, n⟩, l, r⟩ ⟨e', ⟨w', n'⟩, l', r'⟩ A := by
  induction h with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ran k b _
    cases ran with | list x => cases k; cases x; exact ⟨rfl, _, List.mem_singleton_self _, ⟨_, rfl, rfl, nofun⟩, ⟨_, rfl, rfl, nofun⟩, (Steps.refl b).mono id fun _ _ => ⟨nofun, rfl⟩⟩
  | cons _ _ i1 i2 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    cases ran with | list x =>
    obtain ⟨o, x, y⟩ := Option.bind_eq_some_iff.1 x
    cases k with
    | consJump a => exact ((i1 ok (.code x) a b al.left).clash (.inl ⟨rfl, rfl⟩)).elim
    | cons a d =>
      obtain ⟨u, t, z, p, sub, j, j', tu, st⟩ := (i1 ok (.code x) a b al.first).next y
      obtain ⟨_, rfl, p⟩ := one_spec p
      obtain ⟨o2, p, q⟩ := Option.bind_eq_some_iff.1 p
      exact (Post.after st tu ((i2 ok (.list p) d st.both (al.rest tu)).prepend q j.one j'.one) id).sub sub
  | consJump _ i1 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    cases ran with | list x =>
    obtain ⟨o, x, y⟩ := Option.bind_eq_some_iff.1 x
    cases k with
    | consJump a => exact (i1 ok (.code x) a b al).jump y rfl
    | cons a => exact ((i1 ok (.code x) a b al.right).clash (.inr ⟨rfl, rfl⟩)).elim
  | op ho _ ha i1 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    obtain ⟨rfl, rfl, x⟩ := ran.plain fun _ _ z => by subst z; cases ho
    rw [exec_operands ho] at x
    obtain ⟨o, x, y⟩ := Option.bind_eq_some_iff.1 x
    cases k with
    | op ho' a ha' =>
      cases ho.symm.trans ho'
      obtain ⟨u, t, z, p, sub, j, j', tu, st⟩ := (i1 ok (.list x) a b al.first).next y
      obtain ⟨⟨res, t2⟩, p', rfl⟩ := Option.map_eq_some_iff.1 p
      obtain ⟨k1, k2, q, q', st2⟩ := act_sound Z.data p' st.both j j' ha ha'
      exact ⟨by simp only [turns_append, k1, k2, tu], _, sub (List.mem_singleton_self _), q, q', (st.trans st2 fun _ z => z.1).mono id fun _ z => ⟨z.2, z.1.2⟩⟩
    | opJump ho' a => cases ho.symm.trans ho'; exact ((i1 ok (.list x) a b al.left).clash (.inl ⟨rfl, rfl⟩)).elim
    | jump c => rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases ho
    | _ => cases ho
  | opJump ho _ i1 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    obtain ⟨rfl, rfl, x⟩ := ran.plain fun _ _ z => by subst z; cases ho
    rw [exec_operands ho] at x
    obtain ⟨o, x, y⟩ := Option.bind_eq_some_iff.1 x
    cases k with
    | op ho' a => cases ho.symm.trans ho'; exact ((i1 ok (.list x) a b al.right).clash (.inr ⟨rfl, rfl⟩)).elim
    | opJump ho' a => cases ho.symm.trans ho'; exact (i1 ok (.list x) a b al).jump y rfl
    | jump c => rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases ho
    | _ => cases ho
  | seq _ _ i1 i2 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    obtain ⟨rfl, rfl, x⟩ := ran.plain nofun
    obtain ⟨o, x, y⟩ := Option.bind_eq_some_iff.1 x
    cases k with
    | seq a d =>
      obtain ⟨u, t, z, p, sub, -, -, tu, st⟩ := (i1 ok (.code x) a b al.first).next y
      exact (Post.after st tu (i2 ok (.code p) d st.both (al.rest tu)) fun _ => trivial).sub sub
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; exact ((i1 ok (.code x) a b al.left).clash (.inl ⟨rfl, rfl⟩)).elim
  | @ite _ _ _ _ _ _ tt _ _ l1 _ _ _ _ l2 _ _ ht _ i1 i2 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    obtain ⟨rfl, rfl, x⟩ := ran.plain nofun
    obtain ⟨o, x, y⟩ := Option.bind_eq_some_iff.1 x
    cases k with
    | @ite _ _ _ _ _ _ tt' _ _ l1' _ _ _ _ l2' _ a ht' d =>
      have al1 : Aligned l1 l1' := Aligned.first (a := l2 ++ [.turn tt]) (a' := l2' ++ [.turn tt']) (by simpa using al)
      obtain ⟨u, t, z, p, sub, j, -, tu, st⟩ := (i1 ok (.code x) a b al1).next y
      obtain ⟨rfl, al2⟩ := turn_eq al tu
      obtain ⟨_, rfl, p⟩ := one_spec p
      obtain ⟨o2, p, cov⟩ := branch_spec p j.one ht
      exact (Post.after (l := .turn tt :: l1) (l' := .turn tt :: l1') st (congrArg (Event.turn tt :: ·) tu :)
        ((i2 ok (.code (by cases tt <;> exact p)) d st.both al2).cover cov) fun _ => trivial).sub sub
    | op ho | opJump ho => cases ho
    | jump c a =>
      rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
      exact ((i1 ok (.code x) a b (Aligned.left (a := l2 ++ [.turn tt]) (by simpa using al))).clash (.inl ⟨rfl, rfl⟩)).elim
  | @scope _ _ _ _ _ _ kk _ _ l1 _ _ _ _ l2 _ _ _ _ i1 i2 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    obtain ⟨rfl, rfl, x⟩ := ran.plain nofun
    obtain ⟨o, x, y⟩ := Option.bind_eq_some_iff.1 x
    cases k with
    | @scope _ _ _ _ _ _ kk' _ _ l1' _ _ _ _ l2' _ a _ d =>
      obtain ⟨u, t, z, p, sub, j, j', tu, st⟩ := (i1 ok (.code x) a b (Aligned.first (b := l1) (b' := l1') (a := l2 ++ [.word kk]) (a' := l2' ++ [.word kk']) (by simpa using al))).next y
      obtain ⟨u, rfl, p⟩ := one_spec p
      cases u <;> try cases p
      cases j.one; cases j'.one
      obtain ⟨o2, p, q⟩ := Option.bind_eq_some_iff.1 p
      have tu : turns (.word kk :: l1) = turns (.word kk :: l1') := tu
      have := (Post.after st tu (Post.scope st.both (fun b => i2 ok (.code p) d b (al.rest tu)) q) fun _ => trivial).sub sub
      simpa only [List.append_assoc] using this
    | op ho | opJump ho => cases ho
    | jump c a =>
      rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
      exact ((i1 ok (.code x) a b (Aligned.left (a := l2 ++ [.word kk]) (by simpa using al))).clash (.inl ⟨rfl, rfl⟩)).elim
  | @jump _ _ _ _ _ _ _ l1 _ c _ i1 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    obtain ⟨rfl, rfl, x⟩ := ran.plain fun _ _ z => by subst z; rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
    obtain ⟨o, f, x', y⟩ := first_part c x
    have no : ∀ {z v' m' w' n' l' r' k}, Run Z.P Z.X Z.Λ (.code _) v' m' (.ok z) w' n' l' r' → Both Z.Γ _ _ ⟨v', m'⟩ → Aligned l1 (k ++ l') → False :=
      fun a b al => (i1 ok (.code x') a b al.right).clash (.inr ⟨rfl, rfl⟩)
    cases k with
    | op ho | opJump ho => rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases ho
    | jump c' a =>
      rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rcases c' with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c <;>
        exact (i1 ok (.code x') a b al).jump y rfl
    | seq a | callJump a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; exact (no a b al).elim
    | ite a | scope a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; exact (no a b (by rw [List.append_cons] at al; exact al)).elim
    | call a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; exact (no a b (by rw [← List.append_assoc] at al; exact al)).elim
    | leave | leaveNext | again => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | leave _ hj he i1 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    obtain ⟨rfl, rfl, F, cl, u, hu, le⟩ := ran.looping
    obtain ⟨res, x, ends⟩ := cl u hu
    obtain ⟨o, x, y⟩ := Option.bind_eq_some_iff.1 x
    have ends : ∀ x ∈ res, again x = false → Covered Z.Γ _ x := fun x m z => by simpa [z] using ends x m
    refine .from le b ?_
    have b := (le _ _ b).both
    cases k with
    | leave a _ he' => obtain ⟨_, p, -, q⟩ := (i1 ok (.code x) a b al).left y ends hj he; cases p; exact q _ he'
    | leaveNext a go => obtain ⟨_, rfl, p, -⟩ := (i1 ok (.code x) a b al.right).left y ends hj he; rcases go with go | go <;> cases go; cases p rfl
    | again a go =>
      obtain ⟨_, rfl, p, -⟩ := (i1 ok (.code x) a b (by rw [← List.append_assoc] at al; exact al.right)).left y ends hj he
      rcases go with go | go <;> cases go; cases p rfl
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | leaveNext _ go _ he i1 i2 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    obtain ⟨rfl, rfl, F, cl, u, hu, le⟩ := ran.looping
    obtain ⟨res, x, ends⟩ := cl u hu
    obtain ⟨o, x, y⟩ := Option.bind_eq_some_iff.1 x
    refine .from le b ?_
    have b := (le _ _ b).both
    cases k with
    | leave a hj => rcases ((i1 ok (.code x) a b al.left).goes y go).1 with p | p <;> cases p; cases hj rfl
    | leaveNext a _ d he' =>
      obtain ⟨-, tu, t, _, _, p, q, sub, st⟩ := (i1 ok (.code x) a b al.first).goes y go
      rcases (i2 ok (.code p) d st.both (al.rest tu)).turned q sub ends with ⟨_, _, z, z', k⟩ | ⟨z, -⟩
      · cases he.symm.trans z; cases he'.symm.trans z'; exact Post.after st tu k id
      · cases he.symm.trans z
    | again a _ d =>
      rw [← List.append_assoc] at al
      obtain ⟨-, tu, t, _, _, p, q, sub, st⟩ := (i1 ok (.code x) a b al.first).goes y go
      rcases (i2 ok (.code p) d st.both (al.rest tu).right).turned q sub ends with ⟨_, _, -, z, -⟩ | ⟨z, -⟩
      · cases z
      · cases he.symm.trans z
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | again _ go _ _ i1 i2 i3 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    obtain ⟨rfl, rfl, F, cl, u, hu, le⟩ := ran.looping
    obtain ⟨res, x, ends⟩ := cl u hu
    obtain ⟨o, x, y⟩ := Option.bind_eq_some_iff.1 x
    refine .from le b ?_
    have b := (le _ _ b).both
    rw [← List.append_assoc] at al
    cases k with
    | leave a hj => rcases ((i1 ok (.code x) a b al.left).goes y go).1 with p | p <;> cases p; cases hj rfl
    | leaveNext a _ d he' =>
      obtain ⟨-, tu, t, _, _, p, q, sub, st⟩ := (i1 ok (.code x) a b al.first).goes y go
      rcases (i2 ok (.code p) d st.both (al.rest tu).left).turned q sub ends with ⟨_, _, z, -⟩ | ⟨-, z, -⟩
      · cases z
      · cases he'.symm.trans z
    | again a _ d g =>
      rw [← List.append_assoc] at al
      obtain ⟨-, tu, t, _, _, p, q, sub, st⟩ := (i1 ok (.code x) a b al.first).goes y go
      rcases (i2 ok (.code p) d st.both (al.rest tu).first).turned q sub ends with ⟨_, _, z, -⟩ | ⟨-, -, tu2, t2, m2, st2⟩
      · cases z
      · have := Post.after st tu (Post.after st2 tu2 (i3 ok (.loop cl m2) g st2.both ((al.rest tu).rest tu2)) id) id
        simpa only [List.append_assoc] using this
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | call _ _ _ _ _ i1 i2 i3 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    obtain ⟨rfl, rfl, x⟩ := ran.plain nofun
    obtain ⟨o, x, y⟩ := Option.bind_eq_some_iff.1 x
    rw [← List.append_assoc] at al
    cases k with
    | call a _ d _ g =>
      rw [← List.append_assoc] at al
      obtain ⟨u, t, z, p, sub, j, j', tu, st⟩ := (i1 ok (.code x) a b al.first).next y
      obtain ⟨u, rfl, p⟩ := one_spec p
      cases u <;> try cases p
      cases j.one; cases j'.one
      obtain ⟨o2, p, q⟩ := Option.bind_eq_some_iff.1 p
      rw [execs_arguments] at p
      obtain ⟨u2, t2, z2, p2, sub2, j2, j2', tu2, st2⟩ := (i2 ok (.list p) d st.both (al.rest tu).first).next q
      have := (Post.after st tu ((Post.after st2 tu2 (i3 ok (.call p2 j2 j2') g st2.both ((al.rest tu).rest tu2)) id).sub sub2) fun _ => trivial).sub sub
      simpa only [List.append_assoc] using this
    | callJump a d =>
      obtain ⟨u, t, z, p, sub, j, j', tu, st⟩ := (i1 ok (.code x) a b al.first).next y
      obtain ⟨u, rfl, p⟩ := one_spec p
      cases u <;> try cases p
      obtain ⟨o2, p, q⟩ := Option.bind_eq_some_iff.1 p
      rw [execs_arguments] at p
      exact ((i2 ok (.list p) d st.both (al.rest tu).left).clash (.inl ⟨rfl, rfl⟩)).elim
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; exact ((i1 ok (.code x) a b al.left).clash (.inl ⟨rfl, rfl⟩)).elim
  | callJump _ _ i1 i2 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    obtain ⟨rfl, rfl, x⟩ := ran.plain nofun
    obtain ⟨o, x, y⟩ := Option.bind_eq_some_iff.1 x
    cases k with
    | call a _ d =>
      rw [← List.append_assoc] at al
      obtain ⟨u, t, z, p, sub, j, j', tu, st⟩ := (i1 ok (.code x) a b al.first).next y
      obtain ⟨u, rfl, p⟩ := one_spec p
      cases u <;> try cases p
      obtain ⟨o2, p, q⟩ := Option.bind_eq_some_iff.1 p
      rw [execs_arguments] at p
      exact ((i2 ok (.list p) d st.both (al.rest tu).right).clash (.inr ⟨rfl, rfl⟩)).elim
    | callJump a d =>
      obtain ⟨u, t, z, p, sub, j, j', tu, st⟩ := (i1 ok (.code x) a b al.first).next y
      obtain ⟨u, rfl, p⟩ := one_spec p
      cases u <;> try cases p
      obtain ⟨o2, p, q⟩ := Option.bind_eq_some_iff.1 p
      rw [execs_arguments] at p
      exact (Post.after st tu ((i2 ok (.list p) d st.both (al.rest tu)).jump q rfl) fun _ => trivial).sub sub
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; exact ((i1 ok (.code x) a b al.left).clash (.inl ⟨rfl, rfl⟩)).elim
  | outside hf hx =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    cases ran with | call x j j' =>
    cases k with
    | inside hf' => cases hf.symm.trans hf'
    | outside _ hx' =>
      obtain ⟨l, p, q⟩ := calls_outside hf ok x
      obtain ⟨o, mo, i, i', st⟩ := rows_sound Z.tame Z.lists p q b j j' hx hx'
      exact ⟨by simp only [turns_append, Z.mute]; rfl, o, mo, i, i', st.mono id fun _ z => ⟨z, rfl⟩⟩
  | inside hf _ _ _ hv i1 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ok ran k b al
    cases ran with | call x j j' =>
    cases k with
    | outside hf' => cases hf.symm.trans hf'
    | inside hf' _ _ a hv' =>
      cases hf.symm.trans hf'
      obtain ⟨fs', l, r, ok', p, rfl⟩ := calls_inside hf ok x
      obtain ⟨c, mc, j, j', same⟩ := variants_spec r j j'
      obtain ⟨o, p, sub⟩ := each_spec p c mc
      obtain ⟨t, y, my, q⟩ := (Post.inside b j j' (fun b => (i1 ok' (.code p) a b (al.rest rfl)).sub sub) hv hv').cover fun _ => .merge
      exact ⟨t, y, my, q.1, q.2.1, q.2.2.mono same fun _ => id⟩

end PQ.Left
