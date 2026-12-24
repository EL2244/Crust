import Refine.SeedEngineFirm.Statement.Account
import Refine.SeedEngineFirm.Proof.Account.Forms
/-! # One ring of accounts at a time -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (overTwo IsPile ArePiles PileOn Each)

section Turns
variable {β : Type → Type} {α : Type} {M : Type → Type}
/-- What f gives in ring number i. -/
def pick (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → α) (x : Prove.Six β) (i : ℕ) : α := match i with
  | 0 => f checkK i x.k
  | 1 => f checkF i x.f
  | 2 => f checkP i x.p
  | 3 => f (overTwo 17).toChecks i x.a
  | 4 => f (overTwo 22).toChecks i x.b
  | _ => f checkLarge i x.g
/-- f replaces the value in ring number i. -/
def turn [Monad M] (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → M (β R)) (x : Prove.Six β) (i : ℕ) : M (Prove.Six β) := match i with
  | 0 => ({ x with k := · }) <$> f checkK i x.k
  | 1 => ({ x with f := · }) <$> f checkF i x.f
  | 2 => ({ x with p := · }) <$> f checkP i x.p
  | 3 => ({ x with a := · }) <$> f (overTwo 17).toChecks i x.a
  | 4 => ({ x with b := · }) <$> f (overTwo 22).toChecks i x.b
  | _ => ({ x with g := · }) <$> f checkLarge i x.g
theorem six_range : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
variable [Monad M] [LawfulMonad M]
theorem inTurn_turns (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → M (β R)) (x : Prove.Six β) :
    inTurn f x = (List.range 6).foldlM (turn f) x := by
  simp only [inTurn, six_range, List.foldlM_cons, List.foldlM_nil, turn, map_eq_pure_bind, bind_assoc, pure_bind]
theorem inTurn_picks (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → M α) (x : Prove.Six β) :
    asList <$> inTurn (γ := fun _ => α) f x = (List.range 6).mapM (pick f x) := by
  simp only [inTurn, six_range, List.mapM_cons, List.mapM_nil, pick, map_eq_pure_bind, bind_assoc, pure_bind, asList]
theorem run_foldlM {σ γ : Type} (f : α → γ → StateT σ M α) (l : List γ) (x : α) (s : σ) :
    (l.foldlM f x).run s = l.foldlM (fun (p : α × σ) a => (f p.1 a).run p.2) (x, s) := by
  induction l generalizing x s with
  | nil => rfl
  | cons a l ih => simp only [List.foldlM_cons, StateT.run_bind, ih]
theorem flatten_mapM {γ : Type} (p : γ → Prop) [DecidablePred p] (g : γ → M (List α)) (l : List γ) (a : List α) :
    (fun y => a ++ y.flatten) <$> l.mapM (fun i => if p i then g i else pure []) = (l.filter p).foldlM (fun b i => (b ++ ·) <$> g i) a := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    simp only [map_eq_pure_bind] at ih
    by_cases c : p i <;> simp only [List.mapM_cons, c, if_true, if_false, List.filter_cons, decide_true, decide_false, Bool.false_eq_true,
      List.foldlM_cons, map_eq_pure_bind, ← ih, bind_assoc, pure_bind, List.flatten_cons, List.append_assoc, List.nil_append]
omit [Monad M] [LawfulMonad M] in
theorem bytesOf_eq (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → List R) (x : Prove.Six β) :
    bytesOf f x = (List.range 6).flatMap (pick (fun C i y => encode 2 C.whole (C.wrap (f C i y))) x) := by
  simp only [six_range, List.flatMap_cons, List.flatMap_nil, pick]; rfl
end Turns

theorem bind_some {α γ : Type} {x : Tried α} {f : α → Tried γ} {y} (h : (x >>= f).run = some y) :
    (∃ e, x.run = some (.error e) ∧ y = .error e) ∨ ∃ a, x.run = some (.ok a) ∧ (f a).run = some y := by
  rw [ExceptT.run_bind] at h
  rcases e : x.run with _ | a | a <;> rw [e] at h
  · cases h
  · exact .inl ⟨a, rfl, (Option.some.inj h).symm⟩
  · exact .inr ⟨a, rfl, h⟩
theorem lift_some {α : Type} {x : Except Abort α} {y} (h : (liftM x : Tried α).run = some y) : x = y := Option.some.inj h
theorem map_some {α γ : Type} {x : Tried α} {f : α → γ} {y} (h : (f <$> x).run = some y) : ∃ z, x.run = some z ∧ y = z.map f := by
  rw [map_eq_pure_bind] at h
  obtain ⟨e, h1, rfl⟩ | ⟨a, h1, h2⟩ := bind_some h
  exacts [⟨_, h1, rfl⟩, ⟨_, h1, (Option.some.inj h2).symm⟩]
/-- A loop on the items of a list against steps that may refuse. -/
theorem tried_loop {σ τ γ α : Type} (l : List α) (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (step : τ → α → Tried τ)
    (Rel : ℕ → σ → τ → Prop) (post : Except Abort τ → γ → Prop) (n : Usize) (s : σ) (t : τ) {y} (hn : n.val = l.length) (h0 : Rel 0 s t)
    (hy : (l.foldlM step t).run = some y)
    (hs : ∀ (i : Usize) it it' s t z (hi : i.val < l.length), nextOf it = ok (some i, it') → Rel i.val s t → (step t l[i.val]).run = some z →
      body (it, s) ⦃ r => match z with
        | .ok t' => ∃ s', r = cont (it', s') ∧ Rel (i.val + 1) s' t'
        | .error e => ∃ b, r = done b ∧ post (.error e) b ⦄)
    (hd : ∀ it it' s t, nextOf it = ok (none, it') → Rel l.length s t → body (it, s) ⦃ r => ∃ b, r = done b ∧ post (.ok t) b ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ post y ⦄ := by
  refine span_loop stepsSize body (fun k s => ∃ t, Rel k s t ∧ ((l.drop k).foldlM step t).run = some y) _ _ n s ⟨t, h0, hy⟩ ?_ ?_
  · rintro i it it' s - hi e ⟨t, h1, h2⟩
    rw [List.drop_eq_getElem_cons (hn ▸ hi), List.foldlM_cons] at h2
    obtain ⟨a, c, rfl⟩ | ⟨a, c, d⟩ := bind_some h2
    · exact spec_mono (hs i it it' s t _ (hn ▸ hi) e h1 c) fun r h => .inr h
    · exact spec_mono (hs i it it' s t _ (hn ▸ hi) e h1 c) fun r ⟨s', h, h'⟩ => .inl ⟨s', h, a, h', d⟩
  · rintro it it' s e ⟨t, h1, h2⟩
    rw [show max (0#usize).val n.val = l.length by simp [hn]] at h1 h2
    rw [List.drop_length] at h2
    exact Option.some.inj h2 ▸ hd it it' s t e h1
theorem tried_range {σ τ γ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (step : τ → ℕ → Tried τ)
    (Rel : ℕ → σ → τ → Prop) (post : Except Abort τ → γ → Prop) (n : Usize) (s : σ) (t : τ) {y} (h0 : Rel 0 s t)
    (hy : ((List.range n.val).foldlM step t).run = some y)
    (hs : ∀ (i : Usize) it it' s t z, i.val < n.val → nextOf it = ok (some i, it') → Rel i.val s t → (step t i.val).run = some z →
      body (it, s) ⦃ r => match z with
        | .ok t' => ∃ s', r = cont (it', s') ∧ Rel (i.val + 1) s' t'
        | .error e => ∃ b, r = done b ∧ post (.error e) b ⦄)
    (hd : ∀ it it' s t, nextOf it = ok (none, it') → Rel n.val s t → body (it, s) ⦃ r => ∃ b, r = done b ∧ post (.ok t) b ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ post y ⦄ :=
  tried_loop _ body step Rel post n s t (by simp) h0 hy (fun i it it' s t z hi e h c => hs i it it' s t z (by simpa using hi) e h (by simpa using c))
    fun it it' s t e h => hd it it' s t e (by simpa using h)

/-- Ring number i, with its claim in the code and its place among six values. -/
structure Lane (i : Usize) {R T : Type} [CommRing R] (C : Field R T) (get : check.prove.Piles → check.prove.Pile T)
    (set : check.prove.Piles → check.prove.Pile T → check.prove.Piles) (see : ∀ {β : Type → Type}, Prove.Six β → β R)
    (put : ∀ {β : Type → Type}, Prove.Six β → β R → Prove.Six β) : Prop where
  carries : Carries C
  pile : PileOn C i get set
  ring : accountRings[i.val]! = C.whole
  pack : 0 < C.pack
  read : ∀ {c p}, ArePiles c p → IsPile C (get c) (see p)
  write : ∀ {c p u y}, ArePiles c p → IsPile C u y → ArePiles (set c u) (put p y)
  pick : ∀ {β : Type → Type} {α : Type} (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → α) x, pick f x i.val = f C.toChecks i.val (see x)
  turn : ∀ {β M : Type → Type} [Monad M] (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → M (β R)) x,
    turn f x i.val = put x <$> f C.toChecks i.val (see x)
  other : ∀ {β : Type → Type} {α : Type} (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → α) x y, ∀ j < 6, j ≠ i.val →
    Account.pick f (put x y) j = Account.pick f x j
  lens : ∀ {β : Type → Type} (x : Prove.Six β), put x (see x) = x ∧ ∀ y, see (put x y) = y
  six : ∀ v, see (sixOf v) = C.values (v i.val)
  each : ∀ (rel : ∀ {R T : Type}, Field R T → store.Data → List R → Prop) d y, Each rel d y → rel C d[i.val]! (see y)

theorem carriesTwo (W : Words64) (m : ℕ) : Carries (fieldL m 17) ∧ Carries (fieldL m 22) :=
  ⟨carriesL W m 17#usize (by simp) (by simp), carriesL W m 22#usize (by simp) (by simp)⟩
variable (W : Words64) (H : Prove.Piled)
include W H
theorem laneK : Lane 0#usize fieldK (·.k) (fun c u => { c with k := u }) (·.k) fun x y => { x with k := y } where
  carries := carriesK W
  pile := (H W).1
  ring := rfl
  pack := by decide
  read h := h.1
  write h hu := ⟨hu, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  pick _ _ := rfl
  turn _ _ := rfl
  other _ _ _ j hj ne := by interval_cases j <;> first | rfl | exact (ne rfl).elim
  lens _ := ⟨rfl, fun _ => rfl⟩
  six _ := rfl
  each _ _ _ := fun ⟨_, _, _, _, _, _, e, h⟩ => e ▸ h.1
theorem laneF : Lane 1#usize fieldF (·.f) (fun c u => { c with f := u }) (·.f) fun x y => { x with f := y } where
  carries := carriesF W
  pile := (H W).2.1
  ring := rfl
  pack := by decide
  read h := h.2.1
  write h hu := ⟨h.1, hu, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  pick _ _ := rfl
  turn _ _ := rfl
  other _ _ _ j hj ne := by interval_cases j <;> first | rfl | exact (ne rfl).elim
  lens _ := ⟨rfl, fun _ => rfl⟩
  six _ := rfl
  each _ _ _ := fun ⟨_, _, _, _, _, _, e, h⟩ => e ▸ h.2.1
theorem laneP : Lane 2#usize fieldP (·.p) (fun c u => { c with p := u }) (·.p) fun x y => { x with p := y } where
  carries := carriesP W
  pile := (H W).2.2.1
  ring := rfl
  pack := by decide
  read h := h.2.2.1
  write h hu := ⟨h.1, h.2.1, hu, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  pick _ _ := rfl
  turn _ _ := rfl
  other _ _ _ j hj ne := by interval_cases j <;> first | rfl | exact (ne rfl).elim
  lens _ := ⟨rfl, fun _ => rfl⟩
  six _ := rfl
  each _ _ _ := fun ⟨_, _, _, _, _, _, e, h⟩ => e ▸ h.2.2.1
theorem laneA : Lane 3#usize (overTwo 17) (·.a) (fun c u => { c with a := u }) (·.a) fun x y => { x with a := y } where
  carries := (carriesTwo W 2).1
  pile := (H W).2.2.2.1
  ring := (wholeL 2 17#usize).symm
  pack := by decide
  read h := h.2.2.2.1
  write h hu := ⟨h.1, h.2.1, h.2.2.1, hu, h.2.2.2.2.1, h.2.2.2.2.2⟩
  pick _ _ := rfl
  turn _ _ := rfl
  other _ _ _ j hj ne := by interval_cases j <;> first | rfl | exact (ne rfl).elim
  lens _ := ⟨rfl, fun _ => rfl⟩
  six _ := rfl
  each _ _ _ := fun ⟨_, _, _, _, _, _, e, h⟩ => e ▸ h.2.2.2.1
theorem laneB : Lane 4#usize (overTwo 22) (·.b) (fun c u => { c with b := u }) (·.b) fun x y => { x with b := y } where
  carries := (carriesTwo W 2).2
  pile := (H W).2.2.2.2.1
  ring := (wholeL 2 22#usize).symm
  pack := by decide
  read h := h.2.2.2.2.1
  write h hu := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hu, h.2.2.2.2.2⟩
  pick _ _ := rfl
  turn _ _ := rfl
  other _ _ _ j hj ne := by interval_cases j <;> first | rfl | exact (ne rfl).elim
  lens _ := ⟨rfl, fun _ => rfl⟩
  six _ := rfl
  each _ _ _ := fun ⟨_, _, _, _, _, _, e, h⟩ => e ▸ h.2.2.2.2.1
theorem laneG : Lane 5#usize fieldG (·.g) (fun c u => { c with g := u }) (·.g) fun x y => { x with g := y } where
  carries := carriesG W
  pile := (H W).2.2.2.2.2
  ring := rfl
  pack := by decide
  read h := h.2.2.2.2.2
  write h hu := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hu⟩
  pick _ _ := rfl
  turn _ _ := rfl
  other _ _ _ j hj ne := by interval_cases j <;> first | rfl | exact (ne rfl).elim
  lens _ := ⟨rfl, fun _ => rfl⟩
  six _ := rfl
  each _ _ _ := fun ⟨_, _, _, _, _, _, e, h⟩ => e ▸ h.2.2.2.2.2
theorem lanes (i : Usize) (hi : i.val < 6) : ∃ (R T : Type) (_ : CommRing R) (C : Field R T), ∃ get set see put, Lane i C get set @see @put := by
  have (k : Usize) (e : i.val = k.val) : i = k := UScalar.eq_of_val_eq e
  interval_cases e : i.val
  · exact this 0#usize rfl ▸ ⟨_, _, _, _, _, _, _, _, laneK W H⟩
  · exact this 1#usize rfl ▸ ⟨_, _, _, _, _, _, _, _, laneF W H⟩
  · exact this 2#usize rfl ▸ ⟨_, _, _, _, _, _, _, _, laneP W H⟩
  · exact this 3#usize rfl ▸ ⟨_, _, _, _, _, _, _, _, laneA W H⟩
  · exact this 4#usize rfl ▸ ⟨_, _, _, _, _, _, _, _, laneB W H⟩
  · exact this 5#usize rfl ▸ ⟨_, _, _, _, _, _, _, _, laneG W H⟩
omit H in
/-- Six vectors in the rings of accounts, or in their wider forms. -/
theorem each_given {d : List store.Data} {v : ℕ → Vec} (hl : d.length = 6) (h : ∀ i < 6, ∃ m p c ring,
    (ring = accountRings[i]! ∨ ring = widened accountRings[i]!) ∧ IsVec m p ring c d[i]! (v i)) : Each Prove.Given d (sixOf v) := by
  obtain ⟨a, b, c, e, f, g, rfl⟩ : ∃ a b c e f g, d = [a, b, c, e, f, g] := by
    match d, hl with
    | [a, b, c, e, f, g], _ => exact ⟨_, _, _, _, _, _, rfl⟩
  obtain ⟨_, _, _, _, r0, h0⟩ := h 0 (by omega)
  obtain ⟨_, _, _, _, r1, h1⟩ := h 1 (by omega)
  obtain ⟨_, _, _, _, r2, h2⟩ := h 2 (by omega)
  obtain ⟨_, _, _, _, r3, h3⟩ := h 3 (by omega)
  obtain ⟨_, _, _, _, r4, h4⟩ := h 4 (by omega)
  obtain ⟨_, _, _, _, r5, h5⟩ := h 5 (by omega)
  exact ⟨_, _, _, _, _, _, rfl, (carriesK W).given r0 h0, (carriesF W).given r1 h1, (carriesP W).given r2 h2,
    (carriesTwo W 2).1.given ((wholeL 2 17#usize).symm ▸ r3) h3, (carriesTwo W 2).2.given ((wholeL 2 22#usize).symm ▸ r4) h4, (carriesG W).given r5 h5⟩

end Refine.SeedEngineFirm.Proof.Account
