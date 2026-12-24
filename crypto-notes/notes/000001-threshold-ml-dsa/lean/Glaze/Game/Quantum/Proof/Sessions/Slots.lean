import Glaze.Game.Quantum.Proof.Sessions.Prices
/-! # Sessions against quantum calls: what one slot of a solver calls -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Paid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Function Classical JointTest _root_.Quantum _root_.Quantum.Lifting

section
variable {I Q α I' Q' α' I'' Q'' α'' Z β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {o : Q' → Bool}
/-- A routine that weighs less than a call below calls private oracles alone. -/
theorem private_of_weigh {k m : ℕ} {f : Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh o k f m) (l : m < k) : Law.Plain Sum.isRight f m := by
  induction f generalizing m with
  | ret a => trivial
  | draw p c ih => exact h
  | ask y c ih =>
    rcases y with x | z
    · exact absurd h.2.1 (by omega)
    · exact ⟨rfl, h.1, fun r => ih r (h.2 r) (by omega)⟩
theorem split_of_weigh {f : Prog (Q' ⊕ Z) (Two R' V) β} (h : Weigh o 2 f 2) : Law.Plain Sum.isLeft f 1 ∨ Law.Plain Sum.isRight f 2 := by
  rcases f with a | _ | ⟨x | z, c⟩
  · exact .inl trivial
  · exact h.elim
  · refine .inl ⟨rfl, one_pos, fun r => ?_⟩
    have := private_of_weigh (h.2.2 r) two_pos
    generalize c r = g at this
    rcases g with a | _ | _
    exacts [trivial, this, absurd this.2.1 (lt_irrefl _)]
  · exact .inr ⟨rfl, two_pos, fun r => private_of_weigh (h.2 r) one_lt_two⟩
theorem fixed_of_private (g : (z : Z) → V z) {m : ℕ} {f : Prog (Q' ⊕ Z) (Two R' V) β} (h : Law.Plain Sum.isRight f m) :
    ∃ v, fixSide g f = .ret v := by
  induction f generalizing m with
  | ret a => exact ⟨a, rfl⟩
  | draw p c ih => exact h.elim
  | ask y c ih =>
    rcases y with x | z
    · exact absurd h.1 (by simp)
    · exact ih _ (h.2.2 _)
theorem fixed_of_left (g : (z : Z) → V z) {m : ℕ} {f : Prog (Q' ⊕ Z) (Two R' V) β} (h : Law.Plain Sum.isLeft f m) :
    Law.Plain (fun _ => true) (fixSide g f) m := by
  induction f generalizing m with
  | ret a => trivial
  | draw p c ih => exact h.elim
  | ask y c ih =>
    rcases y with x | z
    · exact ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩
    · exact absurd h.1 (by simp)
theorem fixed_of_oneHash (g : (z : Z) → V z) {f : Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) β} (h : OneHash f) :
    Law.Plain (fun _ => true) (fixSide g f) 1 := by
  rcases h.2 with u | u
  · exact fixed_of_left _ u
  · obtain ⟨v, e⟩ := fixed_of_private g u
    rw [e]; trivial
/-- The circuit with keyed tables keeps slots and layers. -/
theorem keyed_meets {κ : Type} (A : Attacker I Q R α) (L : Layer I R α I' R' α') {a ok q d h} {ok' : Prog Q' R' A.S.V → Prop} (u : A.Meets a ok q d h)
    (hok : ∀ f s g, ok f → ok' (fixSide g (Prod.fst <$> f.serve L.host s))) (ω : PMF κ) (tab) :
    ((A.through L).keyed ω tab).Meets (fun _ => false) ok' q d 0 :=
  ⟨u.1, fun _ k _ => caps_fixSide (c' := fun _ => false) (ok := fun f => ok' (fixSide (tab k) f)) (fun _ => rfl) (tab k) (fun _ v => v)
    (caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => hok f s _ v) _)⟩
/-- The layer answers `x` by a value, or by the one call `y` below. -/
def Hands (L : Layer I R α I' R' α') (x : Q) (y : Q') (m : R' y → R x) : Prop := ∀ s, (∃ r, L.host x s = pure (r, s)) ∨
  L.host x s = (fun v => (m v, s)) <$> call (R := Two R' L.V) (.inl y)
theorem Hands.comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {x y z m m'} (u : Hands L x y m) (v : Hands L' y z m') :
    Hands (L.comp L') x z (m ∘ m') := fun s => by
  rcases u s.1 with ⟨r, e⟩ | e
  · exact .inl ⟨r, by simp only [Layer.comp, Law.nest, e]; rfl⟩
  · rcases v s.2 with ⟨r, e'⟩ | e'
    · refine .inl ⟨m r, ?_⟩
      simp only [Layer.comp, Law.nest, e]
      show _ <$> (right (L'.host y s.2)).bind _ = _
      rw [e']; rfl
    · refine .inr ?_
      simp only [Layer.comp, Law.nest, e]
      show _ <$> (right (L'.host y s.2)).bind _ = _
      rw [e']; rfl
end

variable {Γ : Setting} (n : Numbers) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (j : Party Γ.ρ) {J β γ : Type}
  (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β)
theorem profile_solver : (solver n C U j pre last).Profile Move.isOracle (fun _ => true) (max · 2) :=
  Pass.profile_comp (profile_filler n C) (Pass.profile_comp (profile_translator U.1 _)
    (Pass.profile_comp (profile_simulator n U j) (profile_ending (T := Γ.test U n.Z) n.counts pre last)))
theorem pointwise_solver : Law.Pointwise Move.isOracle (Sum.elim (fun _ => true) fun _ => true) 2 (solver n C U j pre last).host := fun x s hx =>
  let ⟨f, e, w⟩ := profile_solver n C U j pre last x s hx; ⟨f, Pass.weigh_plain (w 1), e⟩
/-- A routine of one call becomes one call of `H`, or at most two private calls. -/
theorem oneHash_solver (f : Prog (Move (scheme Γ)) Move.Reply γ) (s) (u : Law.Plain Move.isOracle f 1) :
    OneHash (Prod.fst <$> f.serve (solver n C U j pre last).host s) := by
  refine ⟨(congrArg (Law.Plain · _ _) (funext fun y => by cases y <;> rfl)).mp (plain_served (pointwise_solver n C U j pre last) u s), ?_⟩
  rcases f with a | _ | ⟨x, c⟩
  · exact .inl trivial
  · exact u.elim
  · obtain ⟨g, e, w⟩ := profile_solver n C U j pre last x s u.1
    have one (r) : ∃ v, c r = .ret v := by
      have := u.2.2 r
      generalize c r = p at this
      rcases p with v | _ | _
      exacts [⟨v, rfl⟩, this.elim, absurd this.2.1 (lt_irrefl _)]
    choose v hv using one
    have eq : Prod.fst <$> (Prog.ask x c).serve (solver n C U j pre last).host s = v <$> g := by
      simp only [Prog.serve, e, hv, Law.map_eq, Law.bind_assoc]; rfl
    rw [eq, plain_map, plain_map]
    exact split_of_weigh (w 2)
theorem hands_solver (x : Bytes) : Hands (solver n C U j pre last) (.oracle (.inl x)) x id := by
  have a : Hands (plain (filler (α := Forgery (types Γ)) n C)) (.oracle (.inl x)) (.oracle (.inl x)) id := fun _ => .inr rfl
  have b : Hands (translator U.1 (Forgery (types Γ))) (.oracle (.inl x)) (.oracle (.inl x)) id := fun _ => .inr rfl
  have c : Hands (plain (simulator n U j)) (.oracle (.inl x)) (.inl x) id := fun _ => .inr rfl
  have d : Hands (plain (ending (T := Γ.test U n.Z) n.counts pre last)) (.inl x) x id := fun s => by
    cases e : s.2.2.2 x with
    | none => exact .inr (by simp only [plain, ending, simHost, KeyOnly.read, e]; rfl)
    | some z => exact .inl ⟨z, by simp only [plain, ending, simHost, KeyOnly.read, e]; rfl⟩
  exact a.comp (b.comp (c.comp d))
/-- Marks the typed calls. -/
def isTyped : Move (scheme Γ) → Bool | .oracle (.inr _) => true | _ => false
theorem typed_solver : (solver n C U j pre last).Profile isTyped (fun _ => true) fun _ => 2 := by
  have a : (plain (filler (α := Forgery (types Γ)) n C)).Profile isTyped isTyped id := JointTest.Quantum.Proof.profile_plain <| by
    rintro ((_ | z) | _ | _ | _) s hx
    · cases hx
    · exact .inr ⟨.oracle (.inr z), id, rfl, rfl⟩
    all_goals cases hx
  have b : (translator U.1 (Forgery (types Γ))).Profile isTyped isHash fun _ => 2 := by
    rintro ((_ | z) | _ | _ | _) s hx
    · cases hx
    · exact ⟨Notes.read s z, rfl, weigh_read z⟩
    all_goals cases hx
  exact Pass.profile_comp a (Pass.profile_comp b
    (Pass.profile_comp (profile_simulator n U j) (profile_ending (T := Γ.test U n.Z) n.counts pre last)))
/-- With the private tables fixed, a slot that adds one answer or a known value still does. -/
theorem known_solver (enc) (f : Prog (Move (scheme Γ)) Move.Reply γ) (s) (u : Known Move.isOracle enc f) (g) :
    Known (fun _ => true) (fun x => enc (.oracle (.inl x))) (fixSide g (Prod.fst <$> f.serve (solver n C U j pre last).host s)) := by
  rcases u with ⟨(x | z) | _ | _ | _, hx, rfl⟩ | ⟨v, rfl⟩
  · rcases hands_solver n C U j pre last x s with ⟨r, e⟩ | e
    · exact .inr ⟨_, by rw [Prog.serve, e]; rfl⟩
    · exact .inl ⟨x, rfl, by rw [Prog.serve, e]; rfl⟩
  · obtain ⟨p, e, w⟩ := typed_solver n C U j pre last (.oracle (.inr z)) s rfl
    refine .inr (fixed_of_private (m := 2) g ?_)
    rw [Prog.serve, e, plain_map]
    simp only [Law.map_eq, Law.bind_assoc]
    exact (plain_map _).2 (private_of_weigh (w 3) (by norm_num))
  · cases hx
  · cases hx
  · cases hx
  · exact .inr ⟨v, rfl⟩
end Glaze.Game.Quantum.Sessions.Paid
