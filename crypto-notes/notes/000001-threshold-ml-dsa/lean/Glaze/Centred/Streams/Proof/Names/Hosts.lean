import Glaze.Centred.Streams.Proof.Names.Late
import Glaze.Centred.Streams.Proof.Names.Steps
/-! # The parts of a step on both sides -/
noncomputable section
namespace Glaze.Game.Streams.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host Named Named.Early
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}
abbrev Up (N : Tapes P.draws) := Prog (Hash₈ Γ ⊕ Ask₃ Γ) (Two (Hashes₈ N) fun x : Ask₃ Γ => x.1.Ans)
abbrev Low (N : Tapes P.draws) := Prog (Move (scheme N) ⊕ Ora₇) (Two Move.Reply Ora₇.Ans)
def upAsk (y : Hash₈ Γ ⊕ Ask₃ Γ) := call (R := Two (Hashes₈ N) fun x : Ask₃ Γ => x.1.Ans) y
def lowAsk (y : Move (scheme N) ⊕ Ora₇) := call (R := Two Move.Reply Ora₇.Ans) y
def upCall : (y : Hash₅ Γ ⊕ Ask₃ Γ) → Up N (Two (Hashes₅ N) (fun x : Ask₃ Γ => x.1.Ans) y)
  | .inl z => upAsk (.inl (.inl z)) | .inr ⟨.take id S B, _⟩ => upAsk (.inr ⟨.take id S (Named.bare B), rfl⟩) | .inr x => upAsk (.inr x)
def upPub {β : Type} (p : Public₇ β) : Up N β := p.via fun | .inl y => upAsk (.inl (.inl (.inl (.inl y)))) | .inr z => upAsk (.inl (.inr z))
def lowPub {β : Type} (p : Public₇ β) : Low N β := p.via fun | .inl y => lowAsk (.inl (.oracle (.inl (.inl y)))) | .inr z => lowAsk (.inr z)
def upBelow (i : Party Γ.ρ) (run : ℕ) (seed : B32) (s : (scheme N).State) (y : Command (types Γ) ⊕ (scheme₃ Γ).In) : Up N ((scheme₃ Γ).Out × (scheme N).State) :=
  (fun r => (r.1.1, r.2)) <$> ((scheme N).step i run y seed s).via upCall
def lowBelow (i : Party Γ.ρ) (run : ℕ) (y : Command (types Γ) ⊕ (scheme₃ Γ).In) : Low N ((scheme₃ Γ).Out × Unit) :=
  (fun r => (r.elim (.inner .refused, none) (·.1), ())) <$> lowAsk (.inl (.step i run y))
def own (z : Ora₇) (T : Table₇) : Prog (Move (scheme N)) Move.Reply (z.Ans × Table₇) :=
  (T z).elim ((fun v => (v, update T z (some v))) <$> sample z.law) fun v => pure (v, T)
def keeper : (y : Move (scheme N) ⊕ Ora₇) → Table₇ → Prog (Move (scheme N)) Move.Reply (Two Move.Reply Ora₇.Ans y × Table₇)
  | .inl y, T => (·, T) <$> call y | .inr z, T => own z T
theorem up_step (i run x seed s) : (scheme₈ N).step i run x seed s =
    (fun r => ((r.1, []), r.2)) <$> wrapped s.1.1.1.1.1.1 upPub (upBelow i run seed s.1) s.1 s.2 x := by
  refine congrArg (fun f => (fun r => ((r.1, []), r.2)) <$> wrapped s.1.1.1.1.1.1 upPub
    (fun y => (fun r => (r.1.1, r.2)) <$> ((scheme N).step i run y seed s.1).via f) s.1 s.2 x) (funext fun y => ?_)
  rcases y with y | ⟨y, h⟩
  · rfl
  · cases y <;> first | rfl | cases h
theorem clerk_step (n Qr a i run x w) (g : Clerk Γ) : clerk₈ (N := N) C n Qr a (.step i run x) (w, g) =
    if i ∉ C ∧ (model₈ N n Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then
      passing₈ g (x.getRight?.bind (g.shelf i).inward) >>= fun passed => (wrapped a lowPub (lowBelow i run) () (g.shelf i) x).serve keeper g.table >>= fun r =>
        pure (some (r.1.1, []), w.add (.step i run x r.1.1 []), { g with table := r.2, shelf := update g.shelf i r.1.2.2, passed })
    else pure (none, w, g) := rfl
theorem law_step {κ : Types} {S : Scheme κ O RO} (H : (z : O) → σ → PMF (RO z × σ)) (M : Model S) {i run x} {g : Config S}
    (may : ¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)) (s : σ) :
    under H M.answer (.step i run x) (g, s) = (S.coins.bind fun c => lawWith (under H (S.link g.log.Corrupt i)) (S.step i run x c (g.state i)) (g.shared, s)).map
      fun r => (some r.1.1, ⟨g.log.add (.step i run x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2.1⟩, r.2.2) := by
  simp only [under, Model.answer, if_pos may, lawWith_sample, PMF.pure_bind, lawWith_seq, lawWith_serve, PMF.bind_map, PMF.map_bind,
    comp_def, lawWith_pure, PMF.pure_map]
  rfl
/-- The step below, with a seed of its own. -/
def upDrawn (i : Party Γ.ρ) (run : ℕ) (s : (scheme N).State) (y : Command (types Γ) ⊕ (scheme₃ Γ).In) : Up N ((scheme₃ Γ).Out × (scheme N).State) :=
  sample (Common.unif B32) >>= fun seed => upBelow i run seed s y
/-- The seed of a step may be drawn when the step below begins. -/
theorem seed_late (G : (y : Hash₈ Γ ⊕ Ask₃ Γ) → τ → PMF (Two (Hashes₈ N) (fun x : Ask₃ Γ => x.1.Ans) y × τ)) (a i run) (s : (scheme N).State) (shelf x u) :
    ((Common.unif B32).bind fun seed => lawWith G (wrapped a upPub (upBelow i run seed s) s shelf x) u) =
      lawWith G (wrapped a upPub (upDrawn i run s) s shelf x) u := by
  rcases x with t | x
  · simp only [wrapped, upDrawn, lawWith_map, lawWith_sample_seq, PMF.map_bind]
  cases x <;> simp only [wrapped]
  · exact PMF.bind_const ..
  all_goals
    generalize Shelf.inward _ _ = o
    cases o
    · exact PMF.bind_const ..
    · simp only [Option.elim_some, upDrawn, LawfulMonad.bind_assoc, lawWith_sample_seq]
theorem step_seed (G : (y : Hash₈ Γ ⊕ Ask₃ Γ) → τ → PMF (Two (Hashes₈ N) (fun x : Ask₃ Γ => x.1.Ans) y × τ)) (i run x) (s : (scheme₈ N).State) (u) :
    ((scheme₈ N).coins.bind fun c => lawWith G ((scheme₈ N).step i run x c s) u) =
      (lawWith G (wrapped s.1.1.1.1.1.1 upPub (upDrawn i run s.1) s.1 s.2 x) u).map fun r => (((r.1.1, []), r.1.2), r.2) := by
  rw [← seed_late, PMF.map_bind]
  exact congrArg _ (funext fun c => by rw [up_step, lawWith_map])
theorem law_own (G : (x : Move (scheme N)) → τ → PMF (x.Reply × τ)) (z T u) : lawWith G (own z T) u = (ro Ora₇.law z T).map (·, u) := by
  unfold own
  cases e : T z with
  | none => rw [ro_none _ e, Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
  | some v => rw [ro_some _ e, PMF.pure_map]; rfl

variable (H : (z : Hash₅ Γ) → σ → PMF (Hashes₅ N z × σ)) (M : Model (scheme N)) {i : Party Γ.ρ} {run : ℕ} {bad : Party Γ.ρ → Prop}
  {T : Table₇} {a : Rho × Mat} {z c : Ideal Γ} {passed : Set B32} {g : Config (scheme N)} {s : σ}
variable (N bad i) in
/-- What answers a step of the game with names, and what answers the clerk. -/
abbrev hostUp := under (Named.beside (RO := Hashes₅ N) H) ((scheme₈ N).link bad i)
abbrev hostLow := under (under H M.answer) keeper
/-- The host of public programs. -/
abbrev hostPub := Named.beside (RO := fun _ => Out) fun y => H (.inl (.inl y))
theorem pub_up (p : Public₇ β) (u) : lawWith (hostUp N H i bad) (upPub p) (z, u) = (lawWith (hostPub H) p u).map fun r => (r.1, z, r.2) := by
  rw [upPub, lawWith_via, ← lawWith_abs (h := hostPub H) (z, ·)]
  rintro (y | y) u <;> simp only [upAsk, lawWith_call, under, Scheme.link, lawWith_map, PMF.map_comp, Named.beside] <;> rfl
theorem pub_low (p : Public₇ β) : lawWith (hostLow H M) (lowPub p) (T, g, s) =
    (lawWith (hostPub H) p (T, s)).map fun r => (r.1, r.2.1, g, r.2.2) := by
  rw [lowPub, lawWith_via]
  refine (lawWith_abs (h := hostPub H) (fun u => (u.1, g, u.2)) ?_ p (T, s)).symm
  rintro (y | y) u <;> simp only [lowAsk, lawWith_call, under, keeper, Model.answer, lawWith_map, PMF.map_comp, Named.beside, law_own] <;> rfl
/-- The step below, on both sides. -/
theorem below_tied (hi : i ∉ C) (nc : ¬ Collides T) (coined : Coined C T a z c passed g.shared) {y}
    (may : ¬ g.log.Corrupt i ∧ M.allows g.log i run y ∧ (y.isLeft → ∀ t, ¬ g.log.Started i run t))
    (ready : ∀ id S B os, y = .inr (.pool1 id S B, os) → Known T a B ∧ Passed c passed id S B) :
    Tied (fun r r' => r.2.2.1 = T ∧ r.1.2.1.1.1.1 = (g.state i).1.1.1.1 ∧ ∃ z', Coined C T a r.2.1 c passed z' ∧
        r' = ((r.1.1, ()), T, ⟨g.log.add (.step i run y r.1.1 []), update g.state i r.1.2, z'⟩, r.2.2.2))
      (lawWith (hostUp N H i bad) (upDrawn i run (g.state i) y) (z, T, s)) (lawWith (hostLow H M) (lowBelow i run y) (T, g, s)) := by
  have e : lawWith (hostLow H M) (lowBelow i run y) (T, g, s) = ((Common.unif B32).bind fun seed =>
      lawWith (under H ((scheme N).link g.log.Corrupt i)) ((scheme N).step i run y seed (g.state i)) (g.shared, s)).map fun r => ((r.1.1.1, ()), T, ⟨g.log.add (.step i run y r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2.1⟩, r.2.2) := by
    rw [lowBelow, lowAsk, lawWith_map, lawWith_call, hostLow, under, keeper, lawWith_map, lawWith_call, law_step H M may, PMF.map_comp,
      PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun r => by dsimp only [comp_def]; congr!)
  rw [e, upDrawn, lawWith_sample_seq, PMF.map_bind]
  refine Tied.both _ fun seed _ => ?_
  rw [upBelow, lawWith_map, lawWith_via]
  refine Coupled.map (Tied.imp (Tied.left (tied_only (Inv := fun u v => u.2 = (T, v.2) ∧ Coined C T a u.1 c passed v.1) (fun x u v ok inv => ?_)
    (step_takes i run y seed (g.state i)) ⟨rfl, coined⟩)) ?_)
  · obtain ⟨z₁, u⟩ := u; obtain ⟨z₁', s₁⟩ := v; obtain ⟨rfl, k⟩ := inv
    rcases x with x | ⟨x, hx⟩
    · simp only [upCall, upAsk, lawWith_call, under, Scheme.link, lawWith_map, PMF.map_comp, Named.beside]
      exact Tied.maps _ fun _ _ => ⟨rfl, rfl, k⟩
    cases x <;> try cases hx
    · simp only [upCall, upAsk, lawWith_call, under, Scheme.link, lawWith_sample, PMF.map_comp, make_eq, reduceCtorEq, false_and, if_false, PMF.pure_map]
      exact Coupled.pure ⟨trivial, rfl, k⟩
    · obtain ⟨os, e⟩ := ok _ _ _ _ rfl
      simp only [upCall, upAsk, lawWith_call, under, Scheme.link, lawWith_sample, PMF.map_comp]
      exact Coupled.map (Tied.imp (k.honest hi nc (ready _ _ _ _ e).1 (ready _ _ _ _ e).2) fun _ _ e => ⟨e.1, rfl, e.2⟩)
  · rintro ⟨r, z₁, u⟩ ⟨r', z₁', s₁⟩ ⟨⟨e₁, e₂, k⟩, m⟩
    dsimp only at e₁ e₂; subst e₁ e₂
    have := lawWith_leaves (step_keeps i run y seed (g.state i)) _ _ m
    exact ⟨rfl, this.2, z₁', k, by dsimp only at this ⊢; rw [this.1]⟩
/-- The clerk names coins below. -/
theorem law_pass (k : Clerk Γ) (bad' : g.log.Corrupt = (· ∈ C)) (coined : Coined C T a z k.ideal k.passed g.shared) {o}
    (known : ∀ id S B os, o = some (.pool1 id S B, os) → Known T a B) : ∃ passed z',
    lawWith (under H M.answer) (passing₈ k o) (g, s) = .pure (passed, { g with shared := z' }, s) ∧ Coined C T a z k.ideal passed z' ∧
      ∀ id S B os, o = some (.pool1 id S B, os) → Passed k.ideal passed id S B := by
  by_cases h : ∃ id S B os, o = some (.pool1 id S B, os)
  swap
  · refine ⟨k.passed, g.shared, ?_, coined, fun _ _ _ _ e => absurd ⟨_, _, _, _, e⟩ h⟩
    unfold passing₈; split
    · exact absurd ⟨_, _, _, _, rfl⟩ h
    · rfl
  obtain ⟨id, S, B, os, rfl⟩ := h
  cases e : k.ideal.coins id with
  | none => exact ⟨k.passed, g.shared, by rw [passing₈, e]; rfl, coined, fun _ _ _ _ m q hq => by cases m; cases e.symm.trans hq⟩
  | some q =>
    by_cases m : id ∉ k.passed ∧ q.set = S ∧ q.order = Named.bare B
    · obtain ⟨z', e', k'⟩ := coined.pass (known _ _ _ _ rfl) e m
      refine ⟨_, z', ?_, k', fun _ _ _ _ m _ _ _ _ => by cases m; exact Set.mem_insert ..⟩
      simp only [passing₈, e, Option.elim_some, if_pos m, lawWith_map, lawWith_call, under, Model.answer]
      rw [if_pos nofun, bad', lawWith_map, lawWith_sample, e']
      simp only [PMF.pure_map]
    · refine ⟨k.passed, g.shared, by rw [passing₈, e, Option.elim_some, if_neg m]; rfl, coined, fun _ _ _ _ n q' hq e₁ e₂ => ?_⟩
      cases n; cases e.symm.trans hq
      exact not_not.1 fun n => m ⟨n, e₁, e₂⟩

end Glaze.Game.Streams.Naming
