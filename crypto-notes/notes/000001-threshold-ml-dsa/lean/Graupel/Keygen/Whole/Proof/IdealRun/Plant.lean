import Graupel.Keygen.Whole.Proof.Plan
/-! # Key generation: planted streams, and the calls of the reduction under the ideal game -/
noncomputable section
namespace Graupel.Keygen.Whole.Bridge
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Entry)
open scoped ENNReal

/-! ## Couplings that may give up -/
section
variable {Q α β σ τ : Type} {R : Q → Type}
theorem coupled_of_left {Rel : α → β → Prop} {p : PMF α} (p' : PMF β) (h : ∀ a ∈ p.support, ∀ b, Rel a b) :
    Coupled Rel 1 0 p p' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  exact le_mean _ fun b _ => mean_le p fun a ha => hF a b (h a ha b)
/-- Two hosts give equal answers on related states until the first reaches a state that is lost for good. -/
theorem coupled_until {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Lost : σ → Prop}
    (stays : ∀ x s, Lost s → ∀ r ∈ (h x s).support, Lost r.2)
    (hh : ∀ x s t, Inv s t → Coupled (fun r r' => Lost r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Coupled (fun r r' => Lost r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih =>
    have := (Coupled.refl l).bind (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t)
      fun b b' e => by subst e; exact ih b hs
    rwa [one_mul, add_zero] at this
  | ask x k ih =>
    have := (hh x s t hs).bind (Rel₂ := fun r r' => Lost r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) (k₂ := 1) (ε₂ := 0)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with e | ⟨e, i⟩
        · exact coupled_of_left _ fun a ha _ => .inl (lawWith_inv stays _ e a ha)
        · rw [← e]; exact ih r.1 i
    rwa [one_mul, add_zero] at this
end

/-! ## Planted streams -/
variable (P : Public)
/-- The table with the three answers on the last three coins. -/
def sow (t : Answers) : Answers :=
  update (update (update t (.inr (.projection (P.coin 1))) (some P.bits)) (.inr (.claims (P.coin 2))) (some P.weights))
    (.inr (.forms (P.coin 3))) (some P.factors)
/-- The three answers are given with no call. -/
def plant : (z : Oracle ⊕ Stream) → Code (Two Oracle.Ans Stream.Ans z)
  | .inl z => call (Sum.inl z)
  | .inr (.projection ω) => if ω = P.coin 1 then pure P.bits else call (Sum.inr (Stream.projection ω))
  | .inr (.claims ω) => if ω = P.coin 2 then pure P.weights else call (Sum.inr (Stream.claims ω))
  | .inr (.forms ω) => if ω = P.coin 3 then pure P.factors else call (Sum.inr (Stream.forms ω))
theorem ro_update {Z : Type} [d : DecidableEq Z] {V : Z → Type} (ν : (z : Z) → PMF (V z)) {y z : Z} (h : z ≠ y) (a : Option (V y))
    (t : Tab V) : (ro ν z t).map (fun r => (r.1, update r.2 y a)) = ro ν z (update t y a) := by
  obtain rfl : d = fun _ _ => propDecidable _ := Subsingleton.elim ..
  rcases e : t z with _ | v
  · rw [ro_none ν e, ro_none ν ((update_of_ne h ..).trans e), PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (update_comm h ..))
  · rw [ro_some ν e, ro_some ν ((update_of_ne h ..).trans e), PMF.pure_map]
theorem ro_sow {z : Oracle ⊕ Stream} (h1 : z ≠ .inr (.projection (P.coin 1))) (h2 : z ≠ .inr (.claims (P.coin 2)))
    (h3 : z ≠ .inr (.forms (P.coin 3))) (t : Answers) : (ro dist z t).map (fun r => (r.1, sow P r.2)) = ro dist z (sow P t) := by
  rw [sow, ← ro_update dist h3, ← ro_update dist h2, ← ro_update dist h1, PMF.map_comp, PMF.map_comp]; rfl
theorem plant_sow (z : Oracle ⊕ Stream) (t : Answers) :
    (lawWith (ro dist) (plant P z) t).map (fun r => (r.1, sow P r.2)) = ro dist z (sow P t) := by
  rcases z with z | ω | ω | ω
  · rw [plant, lawWith_call]; exact ro_sow P (z := .inl z) nofun nofun nofun t
  all_goals
    rw [plant]
    split_ifs with h
    · subst h; rw [lawWith_pure, PMF.pure_map]; exact (ro_some dist (by simp [sow])).symm
    · rw [lawWith_call]; exact ro_sow P (by simp [h]) (by simp [h]) (by simp [h]) t
theorem law_sow {α : Type} (p : Code α) (t : Answers) :
    (lawWith (ro dist) (p.via (plant P)) t).map (fun r => (r.1, sow P r.2)) = lawWith (ro dist) p (sow P t) := by
  rw [lawWith_via]; exact lawWith_abs (sow P) (plant_sow P) p t
theorem plant_onOracle {α : Type} (p : Prog Oracle Oracle.Ans α) : (onOracle p).via (plant P) = onOracle p := by
  rw [onOracle, via_via]; exact congrArg (Prog.via · p) (funext fun x => via_call _ _)
/-- Two programs that read one program, on the table with the three answers and with the answers given at once. -/
theorem coupled_code {α β γ : Type} {Rel : β × Answers → γ × Answers → Prop} (p : Code α) (f : α → β) (g : α → γ) (t : Answers)
    (h : ∀ a t', (a, sow P t') ∈ (lawWith (ro dist) p (sow P t)).support → Rel (f a, sow P t') (g a, t')) :
    Coupled Rel 1 0 (lawWith (ro dist) (f <$> p) (sow P t)) (lawWith (ro dist) (g <$> p.via (plant P)) t) := by
  refine .of_joint ((lawWith (ro dist) (p.via (plant P)) t).map fun r => ((f r.1, sow P r.2), (g r.1, r.2))) ?_ ?_ fun c hc => ?_
  · rw [lawWith_map, ← law_sow, PMF.map_comp, PMF.map_comp]; rfl
  · rw [lawWith_map, PMF.map_comp]; rfl
  · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
    exact h r.1 r.2 (law_sow P p t ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)

/-! ## One step of signing -/
section
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In)
/-- What a step computes from the log, the party's state and the shared state. -/
def alone (w : Log S) (s : S.State) (z : S.Shared) : Prog O RO (Option (((S.Out × List (Note τ)) × S.State) × S.Shared)) :=
  if ¬ w.Corrupt i ∧ M.allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then
    sample S.coins >>= fun c => some <$> (S.step i run x c s).serve (S.link w.Corrupt i) z
  else pure none
/-- The state after a step. -/
def put (g : Config S) (o : Option (((S.Out × List (Note τ)) × S.State) × S.Shared)) : Config S :=
  o.elim g fun y => ⟨g.log.add (.step i run x y.1.1.1 y.1.1.2), update g.state i y.1.2, y.2⟩
theorem put_self (g : Config S) (y) : (put i run x g (some y)).state i = y.1.2 := by simp [put]
theorem put_other (g : Config S) (o) {j : τ.Id} (h : j ≠ i) : (put i run x g o).state j = g.state j := by
  cases o
  exacts [rfl, update_of_ne h ..]
theorem answer_step (g : Config S) : M.answer (.step i run x) g =
    (fun o => (o.map (·.1.1), put i run x g o)) <$> alone M i run x g.log (g.state i) g.shared := by
  rw [Model.answer, alone]
  split_ifs
  · rw [_root_.map_bind]
    refine congrArg _ (funext fun c => ?_)
    rw [Functor.map_map, ← bind_pure_comp]; rfl
  · rfl
end

/-! ## The calls of the reduction -/
variable (T N : ℕ) (C : Finset Party) {E : Evaluator} (F : Primitives E)
/-- The state of the ideal game. -/
abbrev Under := Bool × (Bool × Keys × Config (scheme F T N)) × List Entry
theorem onOracle_map {α β : Type} (f : α → β) (p : Prog Oracle Oracle.Ans α) : onOracle (f <$> p) = f <$> onOracle p := via_map ..
theorem below_oracle (z : Oracle) (u : Under T N F) :
    below T N C F (.inl (.inl (.inl (.oracle z)))) u = (·, u) <$> (call (Sum.inl z) : Code _) := by
  obtain ⟨a, ⟨b, k, g⟩, l⟩ := u
  rw [below, IdealKeygen.answer, if_pos (.inr rfl), Tamper.Release.answer, Tamper.answer, if_pos (.inr rfl)]
  rfl
theorem below_relay (z : Oracle ⊕ Stream) (u : Under T N F) :
    (relay T N F P z).serve (below T N C F) u = (·, u) <$> plant P z := by
  rcases z with z | ω | ω | ω
  · rw [relay, serve_call, below_oracle]; rfl
  all_goals
    rw [relay, plant]
    split_ifs
    · rfl
    · rw [serve_call]; rfl
theorem below_via {α : Type} (p : Code α) (u : Under T N F) :
    (p.via (relay T N F P)).serve (below T N C F) u = (·, u) <$> p.via (plant P) := by
  rw [serve_via, ← serve_still]
  exact congrArg (Prog.serve · p u) (funext₂ (below_relay P T N C F))
theorem below_change (d : Tamper.Change) (k : Keys) (g : Config (scheme F T N)) (l : List Entry) :
    below T N C F (.inl (.inl (.inr d))) (true, (false, k, g), l) =
      pure ((), true, (true, d.moved k, d.config F T N C k g), l) := by
  rw [below, IdealKeygen.answer, if_pos (.inl rfl)]; rfl
theorem below_move (x : Move (scheme F T N)) (k : Keys) (g : Config (scheme F T N)) (l : List Entry) :
    below T N C F (.inl (.inl (.inl x))) (true, (true, k, g), l) =
      (fun r => (r.1, true, (true, k, r.2), Tamper.Release.entries F T N (fun _ _ _ _ _ => True) k g x r.1 ++ l)) <$>
        onOracle ((model F T N).answer x g) := by
  rw [below, IdealKeygen.answer, if_pos (.inl rfl), Tamper.Release.answer, Tamper.answer, if_pos (.inl rfl)]
  simp only [onOracle_map, Functor.map_map]
end Graupel.Keygen.Whole.Bridge
