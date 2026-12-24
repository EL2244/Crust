import Proof.Top.SoundJoin
/-! # Composing steps -/
namespace PQ.Top
open NistP.Edge
open Isa.Sym (Trie)

abbrev Step (Z : Scene) (β γ : Type) := [Z.At] → γ → Array Val → Mem → β → Array Val → Mem → List Event → Prop

/-- `Sim`, ending with `t` objects. -/
def SimT (Z : Scene) {α β γ : Type} (Pre : List Bytes → γ → Prop) (run : (α → S → Tree) → Tree) (s : S) (t : Nat)
    (Is : List Bytes → α → β → Prop) (J : Step Z β γ) : Prop :=
  ∀ p, ∃ R : List Event × α × S × Nat → Prop, Det Z.ω R ∧ ∀ [Z.At] k m0 σ v m Φ g, Pre σ g → Rel Z.E Z.P Z.Γ m0 σ s v m →
    Calm Z.M Z.ω (run k) σ p Φ → ∃ l a s' p' ρ b v' m', R (l, a, s', p') ∧ J g v m b v' m' l ∧ Is (σ ++ ρ) a b ∧
      Rel Z.E Z.P Z.Γ m0 (σ ++ ρ) s' v' m' ∧ s'.top = t ∧ Calm Z.M Z.ω (k a s') (σ ++ ρ) p' Φ

def Grows {γ : Type} (Pre : List Bytes → γ → Prop) : Prop := ∀ σ ρ g, Pre σ g → Pre (σ ++ ρ) g

variable {Z : Scene} {α α' β β' γ γ' : Type} {s : S} {t : Nat} {Pre : List Bytes → γ → Prop} {Is : List Bytes → α → β → Prop}
  {J : Step Z β γ}

theorem SimT.stuck {n} : SimT Z Pre (fun _ : α → S → Tree => .stuck n) s t Is J :=
  fun _ => ⟨fun _ => False, fun _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ h => h.elim⟩

theorem SimT.pure {a s'} (l : List Event) (top : s'.top = t) (h : ∀ [Z.At] m0 σ v m g, Pre σ g → Rel Z.E Z.P Z.Γ m0 σ s v m →
    ∃ b v' m', J g v m b v' m' l ∧ Is σ a b ∧ Rel Z.E Z.P Z.Γ m0 σ s' v' m') : SimT Z Pre (fun k => k a s') s t Is J :=
  fun p => ⟨(· = (l, a, s', p)), fun _ _ _ x y => x.trans y.symm, fun k m0 σ v m Φ g pre rel c => by
    obtain ⟨b, v', m', j, i, r⟩ := h m0 σ v m g pre rel
    exact ⟨l, a, s', p, [], b, v', m', rfl, j, by simpa using i, by simpa using r, top, by simpa using c⟩⟩

/-- The rule of consequence. -/
theorem SimT.imp {run} {Pre' : List Bytes → γ' → Prop} {J' : Step Z β' γ'} {Is' : List Bytes → α → β' → Prop}
    (h : SimT Z Pre run s t Is J) (hp : ∀ σ g', Pre' σ g' → ∃ g, Pre σ g ∧ ∀ [Z.At] τ a b v m v' m' l, Is τ a b → J g v m b v' m' l →
      ∃ b', Is' τ a b' ∧ J' g' v m b' v' m' l) : SimT Z Pre' run s t Is' J' := fun p => by
  obtain ⟨R, d, h⟩ := h p
  refine ⟨R, d, fun k m0 σ v m Φ g' pre rel c => ?_⟩
  obtain ⟨g, pg, f⟩ := hp σ g' pre
  obtain ⟨l, a, s', p', ρ, b, v', m', r, j, i, x⟩ := h k m0 σ v m Φ g pg rel c
  obtain ⟨b', i', j'⟩ := f _ _ _ _ _ _ _ _ i j
  exact ⟨l, a, s', p', ρ, b', v', m', r, j', i', x⟩

/-- What remains of `J` after `J1`. -/
def After (Z : Scene) (J1 : Step Z β' γ) (J : Step Z β γ) : Step Z β (γ × β') := fun g v1 m1 b v2 m2 l2 =>
  ∀ v m l1, J1 g.1 v m g.2 v1 m1 l1 → J g.1 v m b v2 m2 (l2 ++ l1)

theorem SimT.bind {run1 : (α' → S → Tree) → Tree} {t1} {Is1 : List Bytes → α' → β' → Prop} {J1 : Step Z β' γ}
    {run2 : α' → S → (α → S → Tree) → Tree} (grows : Grows Pre) (h1 : SimT Z Pre run1 s t1 Is1 J1)
    (h2 : ∀ a s', s'.top = t1 → SimT Z (fun σ g => Pre σ g.1 ∧ Is1 σ a g.2) (run2 a s') s' t Is (After Z J1 J)) :
    SimT Z Pre (fun k => run1 fun a s' => run2 a s' k) s t Is J := fun p => by
  obtain ⟨R1, d1, h1⟩ := h1 p
  have : ∀ (a : α') (s' : S) (p' : Nat), ∃ R : List Event × α × S × Nat → Prop, Det Z.ω R ∧ (s'.top = t1 → ∀ [Z.At] k m0 σ v m Φ (g : γ × β'),
      (Pre σ g.1 ∧ Is1 σ a g.2) → Rel Z.E Z.P Z.Γ m0 σ s' v m → Calm Z.M Z.ω (run2 a s' k) σ p' Φ →
      ∃ l a2 s2 p2 ρ b v' m', R (l, a2, s2, p2) ∧ After Z J1 J g v m b v' m' l ∧ Is (σ ++ ρ) a2 b ∧
        Rel Z.E Z.P Z.Γ m0 (σ ++ ρ) s2 v' m' ∧ s2.top = t ∧ Calm Z.M Z.ω (k a2 s2) (σ ++ ρ) p2 Φ) := fun a s' p' => by
    by_cases e : s'.top = t1
    · obtain ⟨R, d, h⟩ := h2 a s' e p'; exact ⟨R, d, fun _ => h⟩
    · exact ⟨fun _ => False, fun _ _ _ h => h.elim, fun h => absurd h e⟩
  obtain ⟨R2, h2⟩ := Classical.skolem.1 fun a => Classical.skolem.1 fun s' => Classical.skolem.1 (this a s')
  refine ⟨fun r => ∃ l1 a s' p' l2, R1 (l1, a, s', p') ∧ R2 a s' p' (l2, r.2) ∧ r.1 = l2 ++ l1, ?_, fun k m0 σ v m Φ g pre rel c => ?_⟩
  · rintro q ⟨_, r⟩ ⟨_, r'⟩ ⟨l1, a, s', p', l2, x1, x2, rfl⟩ ⟨l1', a', s'', p'', l2', y1, y2, rfl⟩
    cases d1 q _ _ x1 y1
    cases (h2 a s' p').1 q _ _ x2 y2
    rfl
  · obtain ⟨l1, a, s', p', ρ, b, v', m', r, j, i, rel', top, c'⟩ := h1 _ m0 σ v m Φ g pre rel c
    obtain ⟨l2, a2, s2, p2, ρ2, b2, v2, m2, r2, j2, x⟩ := (h2 a s' p').2 top k m0 _ v' m' Φ (g, b) ⟨grows _ _ _ pre, i⟩ rel' c'
    rw [List.append_assoc] at x
    exact ⟨l2 ++ l1, a2, s2, p2, ρ ++ ρ2, b2, v2, m2, ⟨l1, a, s', p', l2, r, r2, rfl⟩, j2 _ _ _ j, x⟩

theorem SimT.at {run t'} (h : SimT Z Pre run s t Is J) (e : t = t') : SimT Z Pre run s t' Is J := e ▸ h

/-- The same step, after some events. -/
theorem SimT.also {run} (h : SimT Z Pre run s t Is J) (e : List Event) :
    SimT Z Pre run s t Is fun g v m b v' m' l => ∃ l', l = l' ++ e ∧ J g v m b v' m' l' := fun p => by
  obtain ⟨R, d, h⟩ := h p
  refine ⟨fun r => ∃ l', R (l', r.2) ∧ r.1 = l' ++ e, ?_, fun k m0 σ v m Φ g pre rel c => ?_⟩
  · rintro q ⟨_, _⟩ ⟨_, _⟩ ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    cases d q _ _ x y; rfl
  · obtain ⟨l, a, s', p', ρ, b, v', m', r, j, x⟩ := h k m0 σ v m Φ g pre rel c
    exact ⟨_, a, s', p', ρ, b, v', m', ⟨l, r, rfl⟩, ⟨l, rfl, j⟩, x⟩

theorem SimT.tick {run x} (h : SimT Z Pre run (tick s x) t Is J) : SimT Z Pre run s t Is J := fun p => by
  obtain ⟨R, d, h⟩ := h p
  exact ⟨R, d, fun k m0 σ v m Φ g pre rel c => h k m0 σ v m Φ g pre (rel.clock _) c⟩

theorem SimT.test {c : Str} {yes no : (α → S → Tree) → Tree}
    (hy : SimT Z (fun σ g => Pre σ g ∧ c.nat σ ≠ 0) yes s t Is J) (hn : SimT Z (fun σ g => Pre σ g ∧ c.nat σ = 0) no s t Is J) :
    SimT Z Pre (fun k => .test c (yes k) (no k)) s t Is J := fun p => by
  obtain ⟨Ry, dy, hy⟩ := hy (p + 1)
  obtain ⟨Rn, dn, hn⟩ := hn (p + 1)
  refine ⟨fun r => Sees Z.ω p ([], [1]) ∧ Ry r ∨ Sees Z.ω p ([], [0]) ∧ Rn r, fun q a b x y => ?_, fun k m0 σ v m Φ g pre rel h => ?_⟩
  · obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 q
    rcases x with x | x <;> rcases y with y | y
    · exact dy q _ _ x.2 y.2
    · cases (x.1 f e).symm.trans (y.1 f e)
    · cases (x.1 f e).symm.trans (y.1 f e)
    · exact dn q _ _ x.2 y.2
  · simp only [Calm] at h
    by_cases e : c.nat σ = 0 <;> simp only [e, ite_true, ite_false] at h
    · obtain ⟨l, a, s', p', ρ, b, v', m', r, x⟩ := hn k m0 σ v m Φ g ⟨pre, e⟩ rel h.2
      exact ⟨l, a, s', p', ρ, b, v', m', .inr ⟨h.1, r⟩, x⟩
    · obtain ⟨l, a, s', p', ρ, b, v', m', r, x⟩ := hy k m0 σ v m Φ g ⟨pre, e⟩ rel h.2
      exact ⟨l, a, s', p', ρ, b, v', m', .inl ⟨h.1, r⟩, x⟩

theorem Calm.avoided {M ω} {T : Tree} {code n σ p} {Φ Ψ : Nat → List Bytes → Nat → Prop}
    (h : Calm M ω (bif T.avoids code then T else .stuck n) σ p fun c v q => if c = code then Ψ c v q else Φ c v q) : Calm M ω T σ p Φ := by
  cases av : T.avoids code <;> rw [av] at h
  · exact h.elim
  · refine h.mono' (· ≠ code) (fun c => ?_) fun c w q hc y => by simpa [hc] using y
    by_cases e : c = code
    · exact .inl (e ▸ av)
    · exact .inr e

theorem SimT.joined {site} {run : S → K → Tree} {J : Step Z End γ} (h : SimT Z Pre (run (Top.tick s 1)) (Top.tick s 1) t (Out.Is Z.Γ) J) :
    SimT Z Pre (joined Z.E site s run) s t (Out.Is Z.Γ) J := by
  unfold Top.joined
  cases Z.E.hint site s run with
  | none => exact h.tick
  | some u =>
    intro p
    obtain ⟨R, d, h⟩ := h.tick p
    refine ⟨fun r => ∃ a s', R (r.1, a, s', r.2.2.2) ∧ (r.2.1, r.2.2.1) =
      bif u.only && (match a with | Out.ok v => decide (v ≠ u.res) | _ => true) then (a, s') else (Out.ok u.res, u.state s), ?_, fun k m0 σ v m Φ g pre rel c => ?_⟩
    · rintro q ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ⟨a, s', x, e⟩ ⟨a', s'', y, e'⟩
      cases d q _ _ x y; cases e.trans e'.symm; rfl
    · cases only : u.only <;> simp only [only, Bool.cond_true, Bool.cond_false] at c <;>
        obtain ⟨l, a, s', p', ρ, b, v', m', r, j, i, rel', top, c'⟩ := h _ m0 σ v m _ g pre rel c
      · cases a with
        | ok a =>
          obtain ⟨x, rfl, i⟩ := i
          obtain ⟨vals, c2, i2, rel2, top2⟩ := cover_sound rel rel' i c'
          exact ⟨l, .ok u.res, u.state s, p', vals, _, v', m', ⟨_, s', r, by simp [only]⟩, j, ⟨x, rfl, i2⟩, rel2, top2.trans top, c2⟩
        | _ => exact c'.elim
      · cases a with
        | ok a =>
          by_cases e : a = u.res <;> simp only [e, decide_true, decide_false, Bool.cond_true, Bool.cond_false] at c'
          · obtain ⟨x, rfl, i⟩ := i
            obtain ⟨vals, c2, i2, rel2, top2⟩ := cover_sound rel rel' (e ▸ i) c'
            exact ⟨l, .ok u.res, u.state s, p', vals, _, v', m', ⟨_, s', r, by simp [e, only]⟩, j, ⟨x, rfl, i2⟩, rel2, top2.trans top, by simpa using c2⟩
          · exact ⟨l, .ok a, s', p', ρ, b, v', m', ⟨_, s', r, by simp [e, only]⟩, j, i, rel', top, c'.avoided⟩
        | _ => exact c'.elim

/-! ## Loops -/

def Turned (Γ : Ctx) (σ : List Bytes) : Option Out → Option End → Prop
  | some o, some e => o.Is Γ σ e
  | none, none => True
  | _, _ => False

/-- The loop ends, or continues from the new state. -/
def Turns (Z : Scene) (body next : Code) : Step Z (Option End) Unit := fun _ v m b v' m' l => match b with
  | some e => Ev Z.P Z.X Z.Λ (.code (.loop body next)) v m e v' m' l
  | none => ∀ e v3 m3 l3, Ev Z.P Z.X Z.Λ (.code (.loop body next)) v' m' e v3 m3 l3 →
      Ev Z.P Z.X Z.Λ (.code (.loop body next)) v m e v3 m3 (l3 ++ l)

abbrev Does (Z : Scene) (c : Code) (s : S) (run : K → Tree) : Prop :=
  SimT Z (fun _ (_ : Unit) => True) run s s.top (Out.Is Z.Γ) fun _ => Ev Z.P Z.X Z.Λ (.code c)

section
variable {b n : Code} {body next : S → K → Tree} (hb : ∀ s, Does Z b s (body s)) (hn : ∀ s, Does Z n s (next s))
include hb hn

theorem turn_sound (s : S) : SimT Z (fun _ _ => True) (fun k => turn body next s (k none) fun o => k (some o)) s s.top
    (Turned Z.Γ) (Turns Z b n) := by
  have second : ∀ (a : Out) (s' : S), s'.top = s.top → (∀ σ e, a.Is Z.Γ σ e → e.isOk ∨ e = .error .cont) →
      SimT Z (fun σ (g : Unit × End) => True ∧ a.Is Z.Γ σ g.2) (fun k => next s' fun o s => match o with
        | .ok _ => k none s
        | .brk => k (some (.ok .void)) s
        | o => k (some o) s) s' s.top (Turned Z.Γ) (After Z (fun _ => Ev Z.P Z.X Z.Λ (.code b)) (Turns Z b n)) := fun a s' top go => by
    refine SimT.imp (Pre := fun _ (e : End) => e.isOk ∨ e = .error .cont) (Is := Turned Z.Γ)
      (J := fun e => After Z (fun _ => Ev Z.P Z.X Z.Λ (.code b)) (Turns Z b n) ((), e)) ?_
      fun σ g h => ⟨g.2, go _ _ h.2, fun _ _ x _ _ _ _ _ i j => ⟨x, i, j⟩⟩
    refine SimT.bind (run2 := fun (o : Out) s k => match o with
        | .ok _ => k none s
        | .brk => k (some (Out.ok .void)) s
        | o => k (some o) s) (J1 := fun _ => Ev Z.P Z.X Z.Λ (.code n)) (fun _ _ _ h => h)
      (((hn s').at top).imp fun _ _ _ => ⟨(), trivial, fun _ _ x _ _ _ _ _ i j => ⟨x, i, j⟩⟩) fun o s2 top2 => ?_
    cases o with
    | ok a =>
      refine .pure [] top2 fun m0 σ v m g ⟨go, x, e, _⟩ rel => ⟨none, v, m, fun v1 m1 l1 j2 v0 m0 l0 j1 e3 v3 m3 l3 j3 => ?_, trivial, rel⟩
      rw [e] at j2; exact .again j1 go j2 j3
    | brk =>
      refine .pure [] top2 fun m0 σ v m g ⟨go, e⟩ rel => ⟨some (.ok [.unset]), v, m, fun v1 m1 l1 j2 v0 m0 l0 j1 => ?_, ⟨_, rfl, rfl⟩, rel⟩
      exact .leaveNext j1 go j2 (by rw [show g.2 = _ from e]; rfl)
    | cont =>
      refine .pure [] top2 fun m0 σ v m g ⟨go, e⟩ rel => ⟨some g.2, v, m, fun v1 m1 l1 j2 v0 m0 l0 j1 => ?_, e, rel⟩
      exact .leaveNext j1 go j2 (by rw [show g.2 = _ from e]; rfl)
    | ret a =>
      refine .pure [] top2 fun m0 σ v m g ⟨go, x, e, i⟩ rel => ⟨some g.2, v, m, fun v1 m1 l1 j2 v0 m0 l0 j1 => ?_, ⟨x, e, i⟩, rel⟩
      exact .leaveNext j1 go j2 (by rw [e]; rfl)
  refine SimT.bind (run2 := fun (o : Out) s k => match o with
      | .ok _ | .cont => next s fun o s => match o with
        | .ok _ => k none s
        | .brk => k (some (Out.ok .void)) s
        | o => k (some o) s
      | .brk => k (some (Out.ok .void)) s
      | o => k (some o) s) (fun _ _ _ h => h) (hb s) fun o s1 top => ?_
  cases o with
  | ok a => exact second _ _ top fun _ _ ⟨_, e, _⟩ => .inl (e ▸ rfl)
  | cont => exact second _ _ top fun _ _ e => .inr e
  | brk =>
    refine .pure [] top fun m0 σ v m g ⟨_, e⟩ rel => ⟨some (.ok [.unset]), v, m, fun v1 m1 l1 j => ?_, ⟨_, rfl, rfl⟩, rel⟩
    rw [show g.2 = _ from e] at j; exact .leave j (by simp) rfl
  | ret a =>
    refine .pure [] top fun m0 σ v m g ⟨_, x, e, i⟩ rel => ⟨some g.2, v, m, fun v1 m1 l1 j => ?_, ⟨x, e, i⟩, rel⟩
    rw [e] at j ⊢; exact .leave j (by simp) rfl

theorem repeated_sound : ∀ (c : Nat) (s : S), SimT Z (fun _ _ => True)
    (fun k => repeated body next (k none) (fun o => k (some o)) c s) s s.top (Turned Z.Γ) (Turns Z b n)
  | 0, s => .pure [] rfl fun _ _ v m _ _ rel => ⟨none, v, m, fun _ _ _ _ j => by simpa using j, trivial, rel⟩
  | c + 1, s => by
    refine SimT.bind (run2 := fun (o : Option Out) s k => match o with
      | none => repeated body next (k none) (fun o => k (some o)) c s
      | some o => k (some o) s) (fun _ _ _ h => h) (turn_sound hb hn s) fun o s1 top => ?_
    cases o with
    | some o => exact .pure [] top fun _ _ v m g h rel => ⟨g.2, v, m, fun _ _ _ j => j, h.2, rel⟩
    | none =>
      refine ((repeated_sound c s1).at top).imp fun σ g h => ⟨(), trivial, fun _ _ x _ _ _ _ _ i j => ⟨x, i, fun v0 m0 l0 j0 => ?_⟩⟩
      obtain ⟨_, _ | _⟩ := g
      · cases x with
        | some e => exact j0 _ _ _ _ j
        | none => exact fun e v3 m3 l3 j3 => by rw [← List.append_assoc]; exact j0 _ _ _ _ (j _ _ _ _ j3)
      · exact h.2.elim

omit hb hn in
/-- Some iterations, and then the rest of the loop. -/
theorem then_sound {s : S} {run : (Option Out → S → Tree) → Tree} {rest : S → K → Tree}
    (h1 : SimT Z (fun _ _ => True) run s s.top (Turned Z.Γ) (Turns Z b n)) (h2 : ∀ s, Does Z (.loop b n) s (rest s)) :
    Does Z (.loop b n) s fun k => run fun o s => match o with | none => rest s k | some o => k o s := by
  refine SimT.bind (run2 := fun (o : Option Out) s k => match o with | none => rest s k | some o => k o s)
    (fun _ _ _ h => h) h1 fun o s1 top => ?_
  cases o with
  | some o =>
    refine .pure [] top fun _ _ v m g h rel => ?_
    obtain ⟨_, _ | e⟩ := g
    · exact h.2.elim
    · exact ⟨e, v, m, fun _ _ _ j => j, h.2, rel⟩
  | none =>
    refine ((h2 s1).at top).imp fun σ g h => ⟨(), trivial, fun _ _ x _ _ _ _ _ i j => ⟨x, i, fun v0 m0 l0 j0 => ?_⟩⟩
    obtain ⟨_, _ | _⟩ := g
    · exact j0 _ _ _ _ j
    · exact h.2.elim

theorem turns_sound : ∀ (c : Nat) (s : S), Does Z (.loop b n) s (turns body next c s)
  | 0, _ => .stuck
  | c + 1, s => then_sound (turn_sound hb hn s) (turns_sound c)
end

/-- Consecutive iterations of a loop. -/
inductive Chain (R : Nat → List Event × Option Out × S × Nat → Prop) : Nat → List Event × Out × S × Nat → Prop
  | exit {p l o s q} : R p (l, some o, s, q) → Chain R p (l, o, s, q)
  | again {p l s q l' r} : R p (l, none, s, q) → Chain R q (l', r) → Chain R p (l' ++ l, r)

theorem Chain.det {ω R} (d : ∀ p, Det ω (R p)) (q : ω.isSome = true) {p a b} (x : Chain R p a) (y : Chain R p b) : a = b := by
  induction x generalizing b with
  | exit r => cases y with
    | exit r' => cases d _ q _ _ r r'; rfl
    | again r' => cases d _ q _ _ r r'
  | again r _ ih => cases y with
    | exit r' => cases d _ q _ _ r r'
    | again r' y => cases d _ q _ _ r r'; cases ih y; rfl

theorem loop_sound {b n c : Code} {body next : S → K → Tree} (hb : ∀ s, Does Z b s (body s)) (hn : ∀ s, Does Z n s (next s)) (s : S) :
    Does Z (.loop b n) s (loop Z.E c body next s) := by
  unfold loop
  dsimp only
  split
  · exact SimT.tick (turns_sound hb hn _ (Top.tick s 4))
  rename_i e _
  refine SimT.tick (x := 5) (then_sound (repeated_sound hb hn e.turns (Top.tick s 5)) (rest := fun t k =>
    orStuck 27 (Z.E.hint .again t _) fun h => match cover 0 t.next .void (h.state t) .void t with
      | .leaf _ init => .loop (t.clock + 1) init (repeated body next (cover (t.clock + 1) t.next .void (h.state t) .void)
          (fun o u => let x := k o u; bif x.avoids (t.clock + 1) then x else .stuck 41) (h.turns + 1) (h.state t))
      | _ => .stuck 26) fun t => ?_)
  cases Z.E.hint .again t _ with
  | none => exact .stuck
  | some h =>
    simp only [orStuck]
    cases ec : cover 0 t.next .void (h.state t) .void t with
    | leaf c0 init =>
      obtain ⟨R, hR⟩ := Classical.skolem.1 (repeated_sound hb hn (h.turns + 1) (h.state t))
      refine fun p => ⟨Chain R p, fun q _ _ => Chain.det (fun p => (hR p).1) q, fun k m0 σ v m Φ g _ rel calm => ?_⟩
      obtain ⟨I, k0, h0, hI⟩ := calm
      have first : Calm Z.M Z.ω (cover 0 t.next .void (h.state t) .void t) (σ ++ []) p fun _ vals q => vals = init.map (·.bytes σ) := by
        rw [ec]; simp [Calm]
      obtain ⟨φ, rfl, -, relφ, top⟩ := cover_sound (a := .void) (x := .unset) rel (by simpa using rel) rfl first
      clear first
      generalize init.map (·.bytes σ) = φ at h0 relφ
      have rel0 := rel
      generalize v = v1, m = m1 at relφ ⊢
      induction k0 using Nat.strongRecOn generalizing φ p v1 m1 with
      | _ k0 ih =>
      obtain ⟨l, a, s', p', ρ, x, v', m', r, j, i, rel', top', c'⟩ := (hR p).2 (fun o u => match o with
        | none => cover (t.clock + 1) t.next .void (h.state t) .void u
        | some o => let x := k o u; bif x.avoids (t.clock + 1) then x else .stuck 41) m0 _ v1 m1 _ () trivial relφ (hI φ k0 p h0)
      rw [List.append_assoc] at i rel' c'
      match a, x, i with
      | some o, some x, i =>
        exact ⟨l, o, s', p', _, x, v', m', .exit r, j, i, rel', top'.trans top, Calm.avoided c'⟩
      | none, none, _ =>
        obtain ⟨vals, y, -, rel2, -⟩ := cover_sound (a := .void) (x := .unset) rel0 rel' rfl c'
        obtain ⟨k', lt, hi⟩ := by simpa using y
        obtain ⟨l2, a2, s2, p2, ρ2, x2, v2, m2, r2, j2, z⟩ := ih k' lt p' vals hi v' m' rel2
        exact ⟨l2 ++ l, a2, s2, p2, ρ2, x2, v2, m2, .again r r2, j _ _ _ _ j2, z⟩
    | _ => exact .stuck

end PQ.Top
