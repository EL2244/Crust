import KeyMoves.Proof.EngineWalk
import MoulinCores.Proof.Cells

/-! # The gates make allowed calls only -/
noncomputable section
namespace KeyMoves.OnEngine.Plan
open Common Common.KeyOnly Finset Function Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {v : T.V} {b : Base D g} {s : π.Gates} {k most : ℕ} {ε : ℝ}

variable (C v) in
/-- The gates and the moves agree. -/
structure Inv (s : π.Gates) (b : Base D g) : Prop where
  served : b.2 = s.served
  good : π.Good C s.named b
  born : s.born → (b.1.1.1.births g).isSome ∧ b.1.2 g = v
/-- What was named stands. -/
def Stands (N N' : π.Names) : Prop := ∀ w n, N w = some n → N' w = some n
theorem Good.names {N N' : π.Names} (h : π.Good C N b) (e : Stands N N') : π.Good C N' b := ⟨h.1, fun w hw => by
  obtain ⟨a, c, d⟩ := h.2 w hw
  refine ⟨a, c, ?_⟩
  split_ifs at d ⊢
  · obtain ⟨n, d⟩ := Option.isSome_iff_exists.1 d; rw [e _ _ d]; rfl
  · exact d⟩
theorem Inv.first : Inv C v ({} : π.Gates) ((({}, {}), 0), ∅) := ⟨rfl, ⟨⟨_, .start⟩, nofun⟩, nofun⟩
theorem born_next {z z' : State T × Named T} (n : Next D C z z') (h : (z.1.births g).isSome) : (z'.1.births g).isSome := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 h; rw [n.earlier.births _ _ e]; rfl
theorem Loads.opened {N z} {w : Serving D g} {y} (hH : Injective D.H) (r : Reach D C z.1) (h : π.Loads v N z w y) : π.Opened N z w := by
  obtain ⟨⟨x, a⟩, c, d⟩ := h
  refine ⟨c, (admits_of hH r w a).2.2.2.2.1, ?_⟩
  rcases y with ⟨j, y | y⟩
  · obtain ⟨e, pc, d, -⟩ := d; rw [if_neg e, d]; rfl
  · rw [if_pos d.1, d.2]; rfl
theorem walk_act (hH : Injective D.H) (i : Inv C v s b) {x} (hx : x.bears = false) (free : π.Free b.2 x) :
    π.Walk C v s.named ((·, s) <$> π.act x) b fun r b' => Inv C v r.2 b' ∧ Stands s.named r.2.named :=
  (Walk.call ⟨i.good, free⟩).map fun r b' ⟨e, S⟩ => by
    have n := e.next hH i.good.1
    refine ⟨⟨S.trans i.served, i.good.next n S, fun h => ⟨born_next n (i.born h).1, ?_⟩⟩, fun _ _ e => e⟩
    rcases e with e | ⟨o, -, e⟩
    · rw [show b'.1 = b.1 from congrArg Prod.snd e]; exact (i.born h).2
    · rw [show b'.1.2 = x.handed b.1.2 from congrArg (·.2.2) e, (handed_of (D := D) hx).1]; exact (i.born h).2
theorem walk_gates (hH : Injective D.H) (ok : π.Ok C k most ε) (Q : ℕ) (pub : Public) (i : Inv C v s b) (x) :
    π.Walk C v s.named (π.gates Q v pub x s) b fun r b' => Inv C v r.2 b' ∧ Stands s.named r.2.named := by
  have stay : Inv C v s b ∧ Stands s.named s.named := ⟨i, fun _ _ e => e⟩
  rcases x with (z | x) | ⟨w, x⟩
  · exact (Walk.call ⟨i.good, trivial⟩).map fun r b' e => by cases e; exact stay
  · cases hx : x.bears
    · have e : π.gates Q v pub (.inl (.inr x)) s = if π.Barred s x then pure (none, s) else (·, s) <$> π.act x := by
        cases x <;> first | rfl | cases hx
      rw [e]
      split_ifs with bar
      · exact stay
      refine walk_act hH i hx ?_
      cases x <;> try trivial
      · exact fun w hw rid U e => bar ⟨w, i.served ▸ hw, rid, U, e⟩
      · rename_i use; cases use <;> first | trivial | exact (bar trivial).elim
      · exact bar trivial
    · cases x <;> cases hx
      rename_i g' bi key
      refine (Walk.call (c := .inl (.inr (.bear g' bi _))) ⟨i.good, trivial⟩).map fun r b' ⟨e, S⟩ => ?_
      have n := e.next hH i.good.1
      refine ⟨⟨S.trans i.served, i.good.next n S, fun h => ?_⟩, fun _ _ e => e⟩
      rcases e with e | ⟨o, c, e⟩
      · obtain ⟨rfl, e'⟩ := Prod.mk.inj e
        rw [e']; exact i.born (h.resolve_right (by simp))
      · rw [ideal_other rfl, can_map] at c
        obtain ⟨⟨o, st⟩, c, rfl⟩ := c
        simp only [step, bear, can_bind, can_guard, can_pure, exists_const, Prod.mk.injEq] at c
        obtain ⟨c, -, rfl⟩ := c
        rw [show b'.1 = _ from congrArg Prod.snd e]
        by_cases a : g' = g
        · subst a; simp [outcome, Act.handed]
        · have := i.born (h.resolve_right fun d => a d.1)
          simpa [outcome, Act.handed, update_of_ne (Ne.symm a)] using this
  have order {y} (h : π.Allowed C v s.named b (.inr ⟨⟨w, x⟩, y⟩)) (hy : y = none) :
      π.Walk C v s.named ((·, s) <$> call (R := Call.Reply π) (.inr ⟨⟨w, x⟩, y⟩)) b fun r b' => Inv C v r.2 b' ∧ Stands s.named r.2.named := by
    subst hy
    exact (Walk.call h).map fun r b' ⟨n, e, S⟩ => ⟨⟨S.trans i.served, i.good.next n S, fun h => ⟨born_next n (i.born h).1, e ▸ (i.born h).2⟩⟩, stay.2⟩
  have rest (u : (π.at' w).Reply x → Finset (Serving D g × ℕ)) (e : π.gates Q v pub (.inr ⟨w, x⟩) s =
      let pass (y : Option (π.Loaded w)) : π.Gated ((π.at' w).Reply x) := call (R := Call.Reply π) (.inr ⟨⟨w, x⟩, y⟩)
      match (π.at' w).gate x with
      | none => (·, s) <$> pass none
      | some (none, no) => if w ∈ s.served then (·, s) <$> pass none else pure (no, s)
      | some (some j, no) => if s.born ∧ ∀ i a, x = .commit i a → (w, a) ∈ s.used ∨ #s.used < Q then do
          match ← π.load s w j with
          | none => pure (no, s)
          | some y => (fun r => (r, { s with served := insert w s.served, used := u r })) <$> pass (some y)
        else pure (no, s)) (free : (π.at' w).gate x = none → (∃ z, x = .hash z) ∨ ∃ z, x = .engine (.hash z)) :
      π.Walk C v s.named (π.gates Q v pub (.inr ⟨w, x⟩) s) b fun r b' => Inv C v r.2 b' ∧ Stands s.named r.2.named := by
    rw [e]
    dsimp only
    split
    · rename_i e; exact order ⟨i.good, (free e).imp_right .inl⟩ rfl
    · rename_i no e
      split_ifs with c
      exacts [order ⟨i.good, .inr (.inr ⟨i.served ▸ c, no, e⟩)⟩ rfl, stay]
    · rename_i j no e
      split_ifs with c
      swap; · exact stay
      refine (walk_load hH ok i.good (i.born c.1).2 w j).bind ?_
      rintro (_ | y) b₁ ⟨s₁, l₀⟩
      · exact ⟨⟨s₁.2.2.2.trans i.served, i.good.next s₁.2.1 s₁.2.2.2, fun h => ⟨born_next s₁.2.1 (i.born h).1, s₁.2.2.1 ▸ (i.born h).2⟩⟩, stay.2⟩
      obtain ⟨rfl, l⟩ := l₀ y rfl
      have g₁ := i.good.next s₁.2.1 s₁.2.2.2
      refine (Walk.call (c := .inr ⟨⟨w, x⟩, some y⟩) ⟨g₁, ⟨no, e⟩, l⟩).map fun r b' ⟨n, e, S⟩ => ⟨⟨?_, ⟨n.reach, fun w' hw => ?_⟩, fun h =>
        ⟨born_next (s₁.2.1.trans n) (i.born h).1, e ▸ s₁.2.2.1 ▸ (i.born h).2⟩⟩, stay.2⟩
      · rw [S, Call.next, s₁.2.2.2, i.served]
      · rw [S] at hw
        rcases hw with rfl | hw
        exacts [(l.opened hH g₁.1).next n, (g₁.2 w' hw).next n]
  cases x
  case key a c =>
    have e : Stands s.named (update s.named w (some ((s.named w).getD (a (some pub), c (some pub))))) := fun w' n e => by
      by_cases d : w' = w
      · subst d; simp [e]
      · rw [update_of_ne d, e]
    exact ⟨⟨i.served, i.good.names e, i.born⟩, e⟩
  case fix => exact stay
  case read => exact stay
  case hash z => exact rest (fun _ => ∅) rfl fun _ => .inl ⟨z, rfl⟩
  case engine z => exact rest _ rfl (by cases z <;> first | exact fun _ => .inr ⟨_, rfl⟩ | nofun)
  all_goals exact rest _ rfl nofun

section Run
open MoulinCores (coupled_binds coupled_seq)
variable {σ τ α : Type} {h : (c : π.Call) → σ → PMF (Call.Reply π c × σ)} {h' : (c : π.Call) → τ → PMF (Call.Reply π c × τ)} (base : σ → Base D g)
  (M : π.Names → σ → τ → Prop)
  (step : ∀ N c s t, π.Allowed C v N (base s) c → M N s t →
    Coupled (fun r r' => r.1 = r'.1 ∧ π.After C (base s) c r.1 (base r.2) ∧ M N r.2 r'.2) 1 0 (h c s) (h' c t))
include step
theorem Walk.coupled {N P} {p : π.Gated α} {s t} (W : π.Walk C v N p (base s) P) (m : M N s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ P r.1 (base r.2) ∧ M N r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure ⟨rfl, W, m⟩
  | draw l k ih => exact coupled_binds l fun a _ => ih a (W a) m
  | ask c k ih =>
    refine coupled_seq (step N c s t W.1 m) ?_
    rintro ⟨r, s'⟩ ⟨_, t'⟩ ⟨rfl, a, m'⟩
    exact ih r (W.2 r _ a) m'
/-- Two hosts that agree on allowed calls agree behind the gates. -/
theorem gates_coupled (hH : Injective D.H) (ok : π.Ok C k most ε) (Q : ℕ) (pub : Public)
    (names : ∀ N N' s t, π.Good C N (base s) → Stands N N' → M N s t → M N' s t) (A : π.Player α) {gs s t} (i : Inv C v gs (base s)) (m : M gs.named s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ ∃ N, M N r.2 r'.2) 1 0 (lawWith h (A.serve (π.gates Q v pub) gs) s) (lawWith h' (A.serve (π.gates Q v pub) gs) t) := by
  induction A generalizing gs s t with
  | ret a => exact .pure ⟨rfl, _, m⟩
  | draw l k ih => exact coupled_binds l fun a _ => ih a i m
  | ask x k ih =>
    show Coupled _ _ _ (lawWith h (_ >>= _) s) (lawWith h' (_ >>= _) t)
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (Walk.coupled base (fun N s t => π.Good C N (base s) ∧ M N s t) (fun N c s t a m => (step N c s t a m.2).mono
      (fun r r' e => ⟨e.1, e.2.1, ?_, e.2.2⟩) le_rfl le_rfl) (walk_gates hH ok Q pub i x) ⟨i.good, m⟩) ?_
    · rcases c with (z | x) | ⟨⟨w, x⟩, _ | y⟩
      · exact e.2.1 ▸ m.1
      · exact m.1.next (e.2.1.1.next hH m.1.1) e.2.1.2
      · exact m.1.next e.2.1.1 e.2.1.2.2
      · refine ⟨e.2.1.1.reach, fun w' hw => ?_⟩
        rw [e.2.1.2.2] at hw
        rcases hw with rfl | hw
        exacts [(a.2.2.opened hH m.1.1).next e.2.1.1, (m.1.2 w' hw).next e.2.1.1]
    · rintro ⟨⟨r, gs'⟩, s'⟩ ⟨_, t'⟩ ⟨rfl, ⟨i', st⟩, gd, m'⟩
      exact ih r i' (names _ _ _ _ gd st m')
end Run

end KeyMoves.OnEngine.Plan
