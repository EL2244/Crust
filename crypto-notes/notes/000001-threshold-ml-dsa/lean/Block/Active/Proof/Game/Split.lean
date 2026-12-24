import Block.Active.Proof.Game.Judged
/-! # One table by side and input is two tables, for the engine's rounds and the later rounds -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.Engine (Crs Top Piece Tossed Rules Face)
open MoulinBlock.EngineWire (Limits Handle Read Wider naming compileParts)
open Block.Wire (Name Part Functions readView)
open Block.Joined.Layout (opened coinOf)
open IdealSigner (Oracle)
open MoulinUnaided.Active (within beneath read_serve read_draw read_then read_calls)
open Suite
set_option linter.unusedSectionVars false
variable [p : Params]
open MoulinBlock.EngineWire.Apart (Sides Cut marking)
open MoulinUnaided.Crossed (Side)
open MoulinUnaided.KeyChain (lookup_half keeps_inr setAt_apply)
open MoulinUnaided.Exchanges (setAt setAt_self setAt_ne)

theorem half_serve {Q Q' α σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q') → σ → Prog Q R (R' x × σ)}
    {h' : (x : Q') → σ' → Prog Q R (R' x × σ')} {Rel : σ → σ' → Prop} {bad : Q' → Bool}
    (step : ∀ x s s', bad x = false → Rel s s' → MoulinUnaided.Many.Half (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x s')) (q : Prog Q' R' α)
    (c : q.Calls bad 0) {s s'} (e : Rel s s') : MoulinUnaided.Many.Half (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (q.serve h s) (q.serve h' s') := by
  induction q generalizing s s' with
  | ret => exact .ret ⟨rfl, e⟩
  | draw d k ih => exact .draw d fun b => ih b (c b) e
  | ask x k ih =>
    have l : bad x = false := by cases l : bad x; exacts [rfl, absurd c.1 (by simp [l])]
    exact (step x s s' l e).bind fun r r' t => by rw [← t.1]; exact ih _ (by simpa [l] using c.2 r.1) t.2
theorem map_fst {A B : Type} (i : Fintype (A × B)) (j : Fintype A) [Fintype B] [Nonempty A] [Nonempty B] (k) :
    (@unif (A × B) i k).map (·.1) = @unif A j _ := by
  cases Subsingleton.elim i (@instFintypeProd A B j _); exact Ladder.unif_fst
theorem map_snd {A B : Type} (i : Fintype (A × B)) (j : Fintype B) [Fintype A] [Nonempty A] [Nonempty B] (k) :
    (@unif (A × B) i k).map (·.2) = @unif B j _ := by
  cases Subsingleton.elim i (@instFintypeProd A B _ j); exact Ladder.unif_snd
section
variable {G : Engine.Setup}
abbrev Broad := (Octets 32 × Engine.Dealt) × EngineWire.Pad
abbrev Marks (G : Engine.Setup) := Sides G × (Read G → Option Broad)
/-- What answers the calls of the engine's network. -/
def early' : (y : Ora G) → Marks G → Prog Oracle Oracle.Answer (Ora.Ans G y × Marks G)
  | .inl z, u => .ask z fun r => .ret (r, u)
  | .inr (.inl (.inl p)), u => pure ((), ⟨u.1.cut ⊔ p, u.1.read, u.1.late ∨ ∃ i h, p i h ∧ u.1.read i h⟩, u.2)
  | .inr (.inl (.inr _)), u => pure (u.1.late, u)
  | .inr (.inr (i, x)), u => (fun r => (r.1, { u.1 with read := fun j h => u.1.read j h ∨ i = some j ∧ h = x.handle }, r.2)) <$>
      lookup u.2 (i.filter (u.1.cut · x.handle), x)
def env (G : Engine.Setup) : Env (Ora G) (Ora.Ans G) := (Env.random Oracle.law).served early' (.init, fun _ => none)
theorem env_pr (p : Prog (Ora G) (Ora.Ans G) Prop) : (env G).Pr p = (Env.random Oracle.law).Pr (Prod.fst <$> p.serve early' (.init, fun _ => none)) := by
  rw [Env.Pr, Env.Pr, Env.law_serve]; rfl
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ}
theorem env_timely (D : Prog (Oracle ⊕ Cut (Z.setup C R) ⊕ Read (Z.setup C R)) (Two Oracle.Answer (Two (fun _ => Unit) fun _ => Broad)) Prop) :
    (env _).Pr (timely (D.via widen)) = (Env.random Oracle.law).Pr (aside (fun _ => unif _)
      ((fun r => r.1 ∧ ¬ r.2.late) <$> D.serve (marking (Γ := T.engine)) .init)) := by
  rw [env_pr, aside, serve_map, serve_serve_pair, timely, serve_seq, serve_via, _root_.map_bind]
  simp only [Functor.map_map]
  refine congrArg (Env.Pr _) ((bind_pure_comp _ _).trans (congrArg (_ <$> D.serve · _) (funext₂ ?_)))
  rintro (z | p | ⟨i, x⟩) u
  · rfl
  · rfl
  · simp only [widen, marking, Prog.serve, early', keeps_inr, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]

abbrev Left (T : Tools (Z.setup C R)) := MoulinUnaided.Crossed.Sides (plan T) × (Option Bool × Plain T → Option Stream)
abbrev Right (T : Tools (Z.setup C R)) := Apart.Cut (τ := τ) T.suite × (Point (τ := τ) T.suite → Option T.suite.Stream) × Marks (Z.setup C R)
abbrev Call (T : Tools (Z.setup C R)) := (Ora (Z.setup C R) ⊕ Side (plan T)) ⊕ Point (τ := τ) T.suite
abbrev Call.Ans : Call T → Type := Two (Two (Ora.Ans _) fun _ => Unit) fun _ => T.suite.Stream
def left (y : Call T) (u : Left T) : Prog Oracle Oracle.Answer (y.Ans × Left T) :=
  (sides y).serve (fun x (u : Left T) => (fun r => (r.1.1, r.1.2, r.2)) <$> (MoulinUnaided.Crossed.marking x u.1).serve (keeps fun _ => unif Stream) u.2) u
def lower' : (y : (Ora (Z.setup C R) ⊕ Apart.Cut (τ := τ) T.suite) ⊕ Point (τ := τ) T.suite) → Right T →
    Prog Oracle Oracle.Answer (Two (Two (Ora.Ans _) fun _ => Unit) (fun _ => T.suite.Stream) y × Right T)
  | .inl (.inl y), u => (fun r => (r.1, u.1, u.2.1, r.2)) <$> early' y u.2.2
  | .inl (.inr p), u => pure ((), u.1 ⊔ p, u.2)
  | .inr y, u => (fun r => (r.1, u.1, r.2, u.2.2)) <$> lookup u.2.1 (y.1.filter (u.1 · y.2.1), y.2)
def right (y : Call T) (u : Right T) : Prog Oracle Oracle.Answer (y.Ans × Right T) :=
  (fun r => (r.1.1, r.2)) <$> (beneath (τ := τ) doubled y ()).serve lower' u
theorem left_eq (N : Prog (Call T) Call.Ans Prop) : aside (fun _ => unif Stream) (MoulinUnaided.Crossed.apart (N.via sides)) =
    (N.serve left (⟨fun _ => False, fun _ => False, False⟩, fun _ => none)).bind fun r => .ret (r.1 ∧ ¬ r.2.1.late) := by
  rw [aside, MoulinUnaided.Crossed.apart, serve_map, serve_serve_pair, serve_via]
  simp only [Functor.map_map]; rfl
theorem lower_eq {β : Type} (p : Reading (τ := τ) (Ora.Ans (Z.setup C R)) (fun _ : Apart.Cut (τ := τ) T.suite => Unit) T.suite β) (u : Right T) :
    ((p.serve Apart.cutting u.1).serve (keeps fun _ => unif T.suite.Stream) u.2.1).serve early' u.2.2 =
      (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> p.serve lower' u := by
  induction p using Prog.induction_do generalizing u with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    rcases x with (y | p) | y
    · simp only [serve_seq, serve_call, lower', bind_map_left, _root_.map_bind]
      exact (LawfulMonad.bind_assoc ..).trans (congrArg _ (funext fun r => ih r.1 (u.1, u.2.1, r.2)))
    · exact ih () (u.1 ⊔ p, u.2)
    · simp only [serve_seq, serve_call, lower', bind_map_left, _root_.map_bind, Apart.cutting, Prog.serve, keeps_inr, Prog.bind_eq,
        Prog.serve_bind, lookup_serve, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
      exact congrArg _ (funext fun r => ih r.1 (u.1, r.2, u.2.2))
theorem right_eq (B : Beside (heard Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ)) :
    Prod.fst <$> (aside (fun _ => unif T.suite.Stream) (Channels.Apart.game (board Q T L n) C (watched Q T L n)
      fun x => Prod.fst <$> (B x).serve (within (τ := τ) doubled) ())).serve early' (.init, fun _ => none) =
    ((readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B).serve right (⊥, fun _ => none, .init, fun _ => none)).bind
      fun r => .ret (r.1 ∧ ¬ r.2.2.2.1.late) := by
  unfold aside Channels.Apart.game
  rw [serve_map, serve_map, serve_map, lower_eq _ (⊥, fun _ => none, .init, fun _ => none),
    show watched Q T L n = fun a w => logged ((board Q T L n).bearing.unanswered 4) a w >>= _ from rfl, read_then (τ := τ), ← read_serve (τ := τ), serve_seq, serve_map,
    serve_serve_pair]
  generalize readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B = N
  simp only [Functor.map_map, bind_map_left, _root_.map_bind]
  rw [← serve_abs (fun u : Right T => ((), u)) (h := right) (fun _ _ => by rw [right, Functor.map_map]) N (⊥, fun _ => none, .init, fun _ => none), bind_map_left]
  rfl

/-! ## The two tables -/
def fitE (y : Read (Z.setup C R)) : Prop := y.2.handle.2.1 < y.2.handle.2.2 ∧ ∀ i ∈ y.1, i = y.2.handle.2.1 ∨ i = y.2.handle.2.2
def fitL (y : Point (τ := τ) T.suite) : Prop := y.2.1 = T.suite.handle y.2.2.2.1 y.2.2.2.2.1 y.2.2 ∧ y.2.2.2.1 ≠ y.2.2.2.2.1 ∧
  ∀ i ∈ y.1, (i = y.2.2.2.1 ∨ i = y.2.2.2.2.1) ∧ ∃ k, keyFor T y.2.1 = .inl k
def atE (y : Read (Z.setup C R)) : Option Bool × Plain T := (y.1.map (· = y.2.handle.2.2), .inl y.2)
def atL (y : Point (τ := τ) T.suite) : Option Bool × Plain T := (y.1.map fun i => second T (some i) y.2.1, .inr y.2.2)
theorem atE_inj {y y' : Read (Z.setup C R)} (f : fitE y) (f' : fitE y') (e : atE (T := T) y = atE y') : y = y' := by
  obtain ⟨i, x⟩ := y; obtain ⟨i', x'⟩ := y'
  obtain ⟨e, ⟨⟩⟩ := Prod.mk.inj e
  have ne := f.1.ne
  rcases i with _ | i <;> rcases i' with _ | i' <;> first | rfl | cases e | skip
  have e : (i = x.handle.2.2) = (i' = x.handle.2.2) := by simpa using e
  have a : i = x.handle.2.1 ∨ i = x.handle.2.2 := f.2 i rfl
  have a' : i' = x.handle.2.1 ∨ i' = x.handle.2.2 := f'.2 i' rfl
  replace ne : x.handle.2.1 ≠ x.handle.2.2 := ne
  clear f f'
  rcases a with rfl | rfl <;> rcases a' with rfl | rfl <;> simp_all
theorem seat_card {t a i} (h : seat (Z := Z) (C := C) (R := R) t a = some i) : Z.card i = a := by
  have {S : Finset (Fin Z.n)} (h : Z.member S a = some i) : Z.card i = a := (Finset.mem_filter.1 (Finset.mem_of_min (s := S.filter (Z.card · = a)) h)).2
  exact this h
theorem second_ne {h : T.suite.Handle} {k} (e : keyFor T h = .inl k) (ne : h.2.1 ≠ h.2.2) : second T h.2.1 h ≠ second T h.2.2 h := by
  unfold second; rw [e]
  unfold keyFor at e
  rcases e₁ : seat (C := C) (R := R) (Z := Z) h.1.2 h.2.1 with _ | i <;> rcases e₂ : seat (C := C) (R := R) (Z := Z) h.1.2 h.2.2 with _ | j <;>
    simp only [e₁, e₂, reduceCtorEq, Sum.inl.injEq] at e
  have ij : i ≠ j := fun c => ne ((seat_card e₁).symm.trans (c ▸ seat_card e₂))
  subst e
  simp only [Sum.elim_inl, Option.bind_some, e₁, e₂, Option.some.injEq]
  rcases lt_or_gt_of_ne ij with c | c
  · simp [max_eq_right c.le, ij]
  · simp [max_eq_left c.le, ij.symm]
theorem atL_inj {y y' : Point (τ := τ) T.suite} (f : fitL y) (f' : fitL y') (e : atL y = atL y') : y = y' := by
  obtain ⟨i, h, x⟩ := y; obtain ⟨i', h', x'⟩ := y'
  obtain ⟨e, ⟨⟩⟩ := Prod.mk.inj e
  obtain rfl : h = h' := f.1.trans f'.1.symm
  rcases i with _ | i <;> rcases i' with _ | i' <;> first | rfl | cases e | skip
  obtain ⟨a, k, hk⟩ : (i = x.2.1 ∨ i = x.2.2.1) ∧ ∃ k, keyFor T h = .inl k := f.2.2 i rfl
  have a' : i' = x.2.1 ∨ i' = x.2.2.1 := (f'.2.2 i' rfl).1
  have e : second T (some i) h = second T (some i') h := Option.some.inj e
  have ne : x.2.1 ≠ x.2.2.1 := f.2.1
  have ends : h.2.1 = min x.2.1 x.2.2.1 ∧ h.2.2 = max x.2.1 x.2.2.1 := by rw [show h = _ from f.1]; exact ⟨rfl, rfl⟩
  have s := second_ne hk (by rw [ends.1, ends.2]; exact fun q => ne (by rcases le_total x.2.1 x.2.2.1 with c | c <;> simp_all))
  rw [ends.1, ends.2] at s
  clear f f'
  rcases a with rfl | rfl <;> rcases a' with rfl | rfl <;> first | rfl | skip
  all_goals rcases le_total x.2.1 x.2.2.1 with c | c <;> simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, c] at s <;>
    first | exact absurd e s | exact absurd e.symm s
structure Tied (u : Left T) (v : Right T) : Prop where
  cutL : ∀ i h, v.1 i h ↔ ∃ s, u.1.cut s ∧ later s i h
  cutE : ∀ i h, v.2.2.1.cut i h ↔ ∃ s, u.1.cut s ∧ early s i h
  read : ∀ i h, v.2.2.1.read i h → ∀ s, early s i h → u.1.read s
  late : v.2.2.1.late → u.1.late
  tabE : ∀ y, fitE y → (u.2 (atE y)).map (·.1) = v.2.2.2 y
  tabL : ∀ y, fitL y → (u.2 (atL y)).map (·.2) = v.2.1 y
def stray : Call T → Bool
  | .inl (.inl (.inr (.inl _))) => true
  | .inl (.inl (.inr (.inr y))) => decide ¬ (y.2.handle.2.1 < y.2.handle.2.2 ∧ (y.1 = some y.2.handle.2.1 ∨ y.1 = some y.2.handle.2.2))
  | .inr y => decide ¬ y.Fits
  | _ => false
theorem step (y : Call T) (u : Left T) (v : Right T) (ok : stray y = false) (g : Tied u v) :
    MoulinUnaided.Many.Half (fun r r' => r.1 = r'.1 ∧ Tied r.2 r'.2) (left y u) (right y v) := by
  obtain ⟨S, W⟩ := u; obtain ⟨c, TL, SE, TE⟩ := v
  rcases y with ((z | y | ⟨o, x⟩) | s) | ⟨o, h, x⟩
  · exact .ask z fun _ => .ret ⟨rfl, g⟩
  · cases ok
  · obtain ⟨lt, ho⟩ : x.handle.2.1 < x.handle.2.2 ∧ (o = some x.handle.2.1 ∨ o = some x.handle.2.2) := not_not.1 (of_decide_eq_false ok)
    obtain ⟨i, rfl, hi⟩ : ∃ i, o = some i ∧ (i = x.handle.2.1 ∨ i = x.handle.2.2) := ho.elim (fun e => ⟨_, e, .inl rfl⟩) fun e => ⟨_, e, .inr rfl⟩
    have fit : fitE ((some i).filter (SE.cut · x.handle), x) := ⟨lt, fun j hj => by
      dsimp only at hj; cases (Option.mem_filter_iff.1 hj).1; exact hi⟩
    have e : atE (T := T) ((some i).filter (SE.cut · x.handle), x) = (if ∃ k ∈ (plan T).root (.inl x), S.cut (k.1, decide (some i = some x.handle.2.2))
        then some (decide (some i = some x.handle.2.2)) else none, .inl x) := by
      have := g.cutE i x.handle
      simp only [early] at this
      simp only [atE, Option.filter, this, Option.some.injEq, decide_eq_true_eq]
      refine Prod.ext ?_ rfl
      by_cases q : ∃ k ∈ (plan T).root (.inl x), S.cut (k.1, decide (i = x.handle.2.2))
      · obtain ⟨k, hk, q'⟩ := q
        rw [if_pos ⟨_, q', k, hk, rfl⟩, if_pos ⟨k, hk, q'⟩]; rfl
      · rw [if_neg q, if_neg fun ⟨_, a, k, hk, b⟩ => q ⟨k, hk, b ▸ a⟩]; rfl
    simp only [left, right, sides, beneath, lower', early', MoulinUnaided.Crossed.marking, Prog.serve, keeps_inr, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left, ← e]
    refine MoulinUnaided.Many.Half.bind (lookup_half (B := Stream) (B' := Broad) (·.1) (by exact map_fst (A := Broad) (B := T.suite.Stream) _ _ _) (g.tabE _ fit)) ?_
    rintro _ _ ⟨y, rfl, rfl⟩
    refine .ret ⟨rfl, g.cutL, g.cutE, fun j h q s hs => q.elim (fun q => .inl (g.read j h q s hs)) fun ⟨a, b⟩ => .inr ?_, g.late,
      fun z fz => ?_, fun z fz => (congrArg _ (setAt_ne fun q => by cases (Prod.mk.inj q).2)).trans (g.tabL z fz)⟩
    · cases a; subst b; obtain ⟨k, hk, rfl⟩ := hs; exact ⟨k, hk, by simp⟩
    · by_cases q : z = ((some i).filter (SE.cut · x.handle), x)
      · subst q; dsimp only; rw [setAt_self, setAt_self]; rfl
      · dsimp only; rw [setAt_ne q, setAt_ne fun a => q (atE_inj fz fit a)]; exact g.tabE z fz
  · refine .ret ⟨rfl, fun i h => ?_, fun i h => ?_, g.read, fun q => q.elim (fun q => .inl (g.late q)) fun ⟨i, h, a, b⟩ => .inr (g.read i h b s a),
      g.tabE, g.tabL⟩
    · exact (or_congr_left (g.cutL i h)).trans ⟨fun q => q.elim (fun ⟨t, a, b⟩ => ⟨t, .inl a, b⟩) fun b => ⟨s, .inr rfl, b⟩,
        fun ⟨t, a, b⟩ => a.imp (⟨t, ·, b⟩) fun (e : t = s) => e ▸ b⟩
    · exact (or_congr_left (g.cutE i h)).trans ⟨fun q => q.elim (fun ⟨t, a, b⟩ => ⟨t, .inl a, b⟩) fun b => ⟨s, .inr rfl, b⟩,
        fun ⟨t, a, b⟩ => a.imp (⟨t, ·, b⟩) fun (e : t = s) => e ▸ b⟩
  · obtain ⟨eh, ne, ho⟩ : Point.Fits (τ := τ) (o, h, x) := not_not.1 (of_decide_eq_false ok)
    obtain ⟨i, rfl, hi⟩ : ∃ i, o = some i ∧ (i = x.2.1 ∨ i = x.2.2.1) := ho.elim (fun e => ⟨_, e, .inl rfl⟩) fun e => ⟨_, e, .inr rfl⟩
    have root : (plan T).root (.inr x) = (sessions T).root (keyFor T h) := by rw [show h = _ from eh]; rfl
    have fit : fitL ((some i).filter (c · h), h, x) := ⟨eh, ne, fun j hj => by
      dsimp only at hj
      obtain ⟨a, b⟩ := Option.mem_filter_iff.1 hj
      cases a
      obtain ⟨_, -, k, hk, -⟩ := (g.cutL i h).1 (of_decide_eq_true b)
      refine ⟨hi, ?_⟩
      rcases q : keyFor T h with k | k
      exacts [⟨k, rfl⟩, by rw [q] at hk; cases hk]⟩
    have e : atL ((some i).filter (c · h), h, x) = (if ∃ k ∈ (plan T).root (.inr x), S.cut (k.1, second T i h) then some (second T i h) else none, .inr x) := by
      have := g.cutL i h
      simp only [later] at this
      rw [root]
      simp only [atL, Option.filter, this, decide_eq_true_eq]
      refine Prod.ext ?_ rfl
      by_cases q : ∃ k ∈ (sessions T).root (keyFor T h), S.cut (k.1, second T i h)
      · obtain ⟨k, hk, q'⟩ := q
        rw [if_pos ⟨_, q', k, hk, rfl⟩, if_pos ⟨k, hk, q'⟩]; rfl
      · rw [if_neg q, if_neg fun ⟨_, a, k, hk, b⟩ => q ⟨k, hk, b ▸ a⟩]; rfl
    simp only [left, right, sides, beneath, lower', MoulinUnaided.Crossed.marking, Prog.serve, keeps_inr, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left, ← e]
    refine MoulinUnaided.Many.Half.bind (lookup_half (B := Stream) (B' := T.suite.Stream) (·.2) (by exact map_snd (A := Broad) (B := T.suite.Stream) _ _ _) (g.tabL _ fit)) ?_
    rintro _ _ ⟨y, rfl, rfl⟩
    refine .ret ⟨rfl, g.cutL, g.cutE, fun j h q s hs => .inl (g.read j h q s hs), g.late,
      fun z fz => (congrArg _ (setAt_ne fun q => by cases (Prod.mk.inj q).2)).trans (g.tabE z fz), fun z fz => ?_⟩
    by_cases q : z = ((some i).filter (c · h), h, x)
    · subst q; dsimp only; rw [setAt_self, setAt_self]; rfl
    · dsimp only; rw [setAt_ne q, setAt_ne fun a => q (atL_inj fz fit a)]; exact g.tabL z fz
theorem split_le (B : Beside (heard Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ))
    (hB : (readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B).Calls stray 0) :
    (Env.random Oracle.law).Pr (aside (fun _ => unif Stream) (MoulinUnaided.Crossed.apart
      ((readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B).via sides))) ≤
    (env _).Pr (aside (fun _ => unif T.suite.Stream) (Channels.Apart.game (board Q T L n) C (watched Q T L n)
      fun x => Prod.fst <$> (B x).serve (within (τ := τ) doubled) ())) := by
  rw [env_pr, left_eq, right_eq]
  generalize readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B = N at hB ⊢
  exact Prog.Le.pr _ (half_serve (Rel := Tied) step _ hB ⟨fun _ _ => by simp, fun _ _ => by simp [Sides.init], fun _ _ => False.elim, id, fun _ _ => rfl, fun _ _ => rfl⟩
    _ _ fun r r' e => .ret fun w => ⟨e.1 ▸ w.1, fun l => w.2 (e.2.late l)⟩)
end MoulinBlock.Active
