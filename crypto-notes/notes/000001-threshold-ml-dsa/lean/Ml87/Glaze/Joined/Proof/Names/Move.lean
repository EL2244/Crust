import Ml87.Glaze.Joined.Proof.Names.Logs
-- A copy of `Glaze.Joined.Proof.Names.Move` at the constants of ML-DSA-87.
/-! # One move in both games -/
noncomputable section
namespace Glaze.Game.Joined.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Argument.Host
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {P : Below Γ} {C : Finset (Party Γ.ρ)} {σ τ α β : Type}
abbrev Up (P : Below Γ) := Prog (Hash₇ P ⊕ P.Ask) (Two (Hashes₇ P) P.Ans)
abbrev Low (P : Below Γ) := Prog (Move P.scheme ⊕ Ora₇) (Two Move.Reply Ora₇.Ans)
def upAsk (y : Hash₇ P ⊕ P.Ask) := call (R := Two (Hashes₇ P) P.Ans) y
def lowAsk (y : Move P.scheme ⊕ Ora₇) := call (R := Two Move.Reply Ora₇.Ans) y
def upPub {β : Type} (p : Public₇ β) : Up P β := p.via fun | .inl y => upAsk (.inl (.inl (.inl y))) | .inr z => upAsk (.inl (.inr z))
def lowPub {β : Type} (p : Public₇ β) : Low P β := p.via fun | .inl y => lowAsk (.inl (.oracle (.inl y))) | .inr z => lowAsk (.inr z)
def upBelow (i : Party Γ.ρ) (run : ℕ) (s : P.State) (y : Command (types Γ) ⊕ P.In) : Up P ((P.Out × List (Note (types Γ))) × P.State) :=
  (P.step i run y () s).via fun | .inl z => upAsk (.inl (.inl z)) | .inr x => upAsk (.inr x)
def lowBelow (i : Party Γ.ρ) (run : ℕ) (y : Command (types Γ) ⊕ P.In) : Low P ((P.Out × List (Note (types Γ))) × Unit) :=
  (fun r => (r.getD (P.refused, []), ())) <$> lowAsk (.inl (.step i run y))
def own (z : Ora₇) (T : Table₇) : Prog (Move P.scheme) Move.Reply (z.Ans × Table₇) :=
  (T z).elim ((fun v => (v, update T z (some v))) <$> sample z.law) fun v => pure (v, T)
def keeper : (y : Move P.scheme ⊕ Ora₇) → Table₇ → Prog (Move P.scheme) Move.Reply (Two Move.Reply Ora₇.Ans y × Table₇)
  | .inl y, T => (·, T) <$> call y | .inr z, T => own z T
theorem up_step (i run x s) : (scheme₇ P).step i run x () s =
    (fun r => (r.1, r.2.1, s.2.1, r.2.2)) <$> wrapped s.2.1 upPub (upBelow i run s.1) s.1 s.2.2 x := rfl
theorem clerk_step (Qa Qs a i run x w T s) : clerk (P := P) C Qa Qs a (.step i run x) (w, T, s) =
    if i ∉ C ∧ (model₇ P Qa Qs).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then
      (wrapped a lowPub (lowBelow i run) () (s i) x).serve keeper T >>= fun r => pure (some r.1.1, w.add (.step i run x r.1.1.1 r.1.1.2), r.2, update s i r.1.2.2)
    else pure (none, w, T, s) := rfl
theorem law_own (G : (x : Move P.scheme) → τ → PMF (x.Reply × τ)) (z T u) : lawWith G (own z T) u = (ro Ora₇.law z T).map (·, u) := by
  unfold own
  cases e : T z with
  | none => rw [ro_none _ e, Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
  | some v => rw [ro_some _ e, PMF.pure_map]; rfl

variable (H : (z : Bytes ⊕ P.O) → σ → PMF (Two (fun _ => Out) P.RO z × σ)) (M : Model P.scheme) {i : Party Γ.ρ} {run : ℕ} {bad : Party Γ.ρ → Prop}
  {T : Table₇} {a : Rho × Mat} {z : P.Shared} {g : Config P.scheme} {s : σ}
variable (bad i) in
/-- What answers a step of the game with names, and what answers the clerk. -/
abbrev hostUp := under (beside (RO := Two (fun _ => Out) P.RO) H) ((scheme₇ P).link bad i)
abbrev hostLow := under (under H M.answer) keeper
/-- The host of public programs. -/
abbrev hostPub := beside (RO := fun _ => Out) fun y => H (.inl y)
theorem side {γ : Type} (q : Prog _ (Two (fun _ => Out) P.RO) γ) (T s) : lawWith (beside H) (onOracles q) (T, s) = (lawWith H q s).map fun r => (r.1, T, r.2) := by
  rw [onOracles, lawWith_via]
  exact (lawWith_abs (T, ·) (fun x s => by rw [lawWith_call]; rfl) q s).symm
theorem pub_up (p : Public₇ β) (u) : lawWith (hostUp H i bad) (upPub p) (z, u) = (lawWith (hostPub H) p u).map fun r => (r.1, z, r.2) := by
  rw [upPub, lawWith_via, ← lawWith_abs (h := hostPub H) (z, ·)]
  rintro (y | y) u <;> simp only [upAsk, lawWith_call, under, Scheme.link, lawWith_map, PMF.map_comp, beside] <;> rfl
theorem pub_low (p : Public₇ β) : lawWith (hostLow H M) (lowPub p) (T, g, s) =
    (lawWith (hostPub H) p (T, s)).map fun r => (r.1, r.2.1, g, r.2.2) := by
  rw [lowPub, lawWith_via]
  refine (lawWith_abs (h := hostPub H) (fun u => (u.1, g, u.2)) ?_ p (T, s)).symm
  rintro (y | y) u <;> simp only [lowAsk, lawWith_call, under, keeper, Model.answer, lawWith_map, PMF.map_comp, beside, law_own] <;> rfl
theorem below_up (u y) : lawWith (hostUp H i bad) (upBelow i run u y) (z, T, s) =
    (lawWith (under H (P.scheme.link bad i)) (P.step i run y () u) (z, s)).map fun r => (r.1, r.2.1, T, r.2.2) := by
  rw [upBelow, lawWith_via]
  refine (lawWith_abs (h := under H (P.scheme.link bad i)) (fun u => (u.1, T, u.2)) ?_ _ (z, s)).symm
  rintro (y | y) u <;> simp only [upAsk, lawWith_call, under, Scheme.link, lawWith_map, PMF.map_comp, beside, side] <;> rfl
theorem below_low {y} (may : ¬ g.log.Corrupt i ∧ M.allows g.log i run y ∧ (y.isLeft → ∀ t, ¬ g.log.Started i run t)) :
    lawWith (hostLow H M) (lowBelow i run y) (T, g, s) = (lawWith (under H (P.scheme.link g.log.Corrupt i)) (P.step i run y () (g.state i))
      (g.shared, s)).map fun r => ((r.1.1, ()), T, ⟨g.log.add (.step i run y r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2.1⟩, r.2.2) := by
  rw [lowBelow, lowAsk, lawWith_map, lawWith_call, hostLow, under, keeper, lawWith_map, lawWith_call, Named.law_step H M (c := ()) rfl may, PMF.map_comp,
    PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun r => by dsimp only [comp_def]; congr!)

variable {Qa Qs : ℕ} {w : Log (scheme₇ P)} {shelf : Shelf}
variable (C a w g i run T) in
/-- The end of a step on both sides. -/
def Ends (x : Command (types Γ) ⊕ In₇ P) (r : ((Said₇ P × List (Note (types Γ))) × P.State × Shelf) × P.Shared × Table₇ × σ)
    (r' : ((Said₇ P × List (Note (types Γ))) × Unit × Shelf) × Table₇ × Config P.scheme × σ) : Prop :=
  r'.1 = (r.1.1, (), r.1.2.2) ∧ r'.2.1 = r.2.2.1 ∧ r'.2.2.2 = r.2.2.2 ∧ Grows T r.2.2.1 ∧ Logs C r.2.2.1 a (w.add (.step i run x r.1.1.1 r.1.1.2)) r'.2.2.1.log ∧
    r'.2.2.1.state = update g.state i r.1.2.1 ∧ Shelved Γ r.2.2.1 a r.1.2.2 ∧ r'.2.2.1.shared = r.2.1
theorem wrapped_tied (hi : i ∉ C) (nc : ¬ Collides T) (logs : Logs C T a w g.log) (hs : Shelved Γ T a shelf)
    {x} (al : (model₇ P Qa Qs).allows w i run x) (new : x.isLeft → ∀ t, ¬ w.Started i run t) :
    Tied (Ends C i run T a g w x) (lawWith (hostUp H i g.log.Corrupt) (wrapped a upPub (upBelow i run (g.state i)) (g.state i) shelf x) (g.shared, T, s))
      (lawWith (hostLow H (P.model Qa Qs)) (wrapped a lowPub (lowBelow i run) () shelf x) (T, g, s)) := by
  have honest : ¬ g.log.Corrupt i := by rwa [logs.bad']
  rcases x with t | x
  · simp only [wrapped, lawWith_map]
    rw [below_up, below_low H _ ⟨honest, trivial, fun _ t m => new rfl t (logs.started ▸ m)⟩, PMF.map_comp, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨rfl, rfl, rfl, fun _ _ => id, logs.command .., rfl, hs, rfl⟩
  by_cases ins : ∃ r f k, x = .install r f k
  · obtain ⟨r, f, k, rfl⟩ := ins
    simp only [wrapped, lawWith_map]
    rw [pub_up, pub_low, PMF.map_comp, PMF.map_comp]
    refine Tied.maps _ fun y hy => ?_
    have gr := beside_grows _ _ _ y hy
    refine ⟨rfl, rfl, rfl, gr, (logs.grow gr).skip .., (update_eq_self ..).symm, ?_, rfl⟩
    have := install_filed _ a r f k _ y hy
    show Shelved Γ y.2.1 a (Option.elim y.1 _ _)
    cases e : y.1 with
    | none => exact hs.grow gr
    | some n =>
      intro n' f' (m : update shelf n (some f) n' = some f')
      by_cases e' : n' = n
      · subst e'; rw [update_self] at m; cases m; exact this _ e
      · rw [update_of_ne e'] at m; exact hs.grow gr n' f' m
  have e {Q σ' : Type} {R : Q → Type} (pub : {β : Type} → Public₇ β → Prog Q R β) (below) (same : σ') : wrapped a pub below same shelf (.inr x) =
      (shelf.inward x).elim (pure ((.inner P.refused, []), same, shelf)) fun y => (fun r => ((.inner r.1.1, r.1.2), r.2, shelf)) <$> below (.inr y) := by
    cases x; exacts [absurd ⟨_, _, _, rfl⟩ ins, rfl, rfl]
  rw [e, e]
  cases m : shelf.inward x with
  | none => exact Coupled.pure ⟨rfl, rfl, rfl, fun _ _ => id, logs.skip .., (update_eq_self ..).symm, hs, rfl⟩
  | some y =>
    simp only [Option.elim_some, lawWith_map]
    rw [below_up, below_low H _ ⟨honest, logs.allows nc hs m al, nofun⟩, PMF.map_comp, PMF.map_comp]
    exact Tied.maps _ fun r _ => ⟨rfl, rfl, rfl, fun _ _ => id, logs.step hs m .., rfl, hs, rfl⟩

variable (C a) in
/-- The game with names beside the clerk and the game below. -/
structure Rel (u : Config (scheme₇ P) × Table₇ × σ) (v : Clerk P × Config P.scheme × σ) : Prop where
  base : v.2.2 = u.2.2
  table : v.1.2.1 = u.2.1
  log : v.1.1 = u.1.log
  logs : Logs C u.2.1 a u.1.log v.2.1.log
  state : ∀ i ∉ C, u.1.state i = (v.2.1.state i, a, v.1.2.2 i) ∧ Shelved Γ u.2.1 a (v.1.2.2 i)
  shared : u.1.shared = v.2.1.shared
theorem move_tied (x u v) (rel : Rel C a u v) (nc : ¬ Collides u.2.1) : Tied (fun r r' => r.1 = r'.1 ∧ Rel C a r.2 r'.2)
    (under (beside H) (model₇ P Qa Qs).answer x u) (under (under H (P.model Qa Qs).answer) (clerk C Qa Qs a) x v) := by
  obtain ⟨g₇, T, s⟩ := u
  obtain ⟨⟨w, T', k⟩, g, s'⟩ := v
  have e₁ := rel.base; have e₂ := rel.table; have e₃ := rel.log
  dsimp only at e₁ e₂ e₃ nc; subst e₁ e₂ e₃
  have bad : g₇.log.Corrupt = (· ∈ C) := rel.logs.bad
  have bad' : g.log.Corrupt = (· ∈ C) := rel.logs.bad'
  have sh : g₇.shared = g.shared := rel.shared
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · simp only [under, Model.answer, clerk, lawWith_map, lawWith_call, beside, PMF.map_comp]
    exact Tied.maps _ fun _ _ => ⟨rfl, { rel with base := rfl }⟩
  · have : clerk C Qa Qs a (.oracle (.inr y)) (g₇.log, T', k) = (fun r => (r.1, g₇.log, r.2, k)) <$> own (P := P) y T' := rfl
    simp only [under, Model.answer, this, lawWith_map, lawWith_call, beside, PMF.map_comp, law_own]
    refine Tied.maps _ fun r hr => ?_
    have gr : Grows T' r.2 := beside_grows H (call (.inr y)) (T', s') (r.1, r.2, s') (by
      rw [lawWith_call]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
    exact ⟨rfl, rfl, rfl, rfl, rel.logs.grow gr, fun i hi => let h := rel.state i hi; ⟨h.1, h.2.grow gr⟩, rel.shared⟩
  · show Tied _ _ (PMF.map _ (lawWith _ (clerk C Qa Qs a (.step i run x) (g₇.log, T', k)) (g, s')))
    rw [clerk_step]
    by_cases may : i ∉ C ∧ (model₇ P Qa Qs).allows g₇.log i run x ∧ (x.isLeft → ∀ t, ¬ g₇.log.Started i run t)
    swap
    · rw [if_neg may, under, Model.answer, bad, if_neg may]
      simp only [lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, rel⟩
    obtain ⟨st, hs⟩ : g₇.state i = (g.state i, a, k i) ∧ Shelved Γ T' a (k i) := rel.state i may.1
    rw [if_pos may, Named.law_step (beside H) _ (c := ()) rfl (bad ▸ may), lawWith_seq, lawWith_serve, up_step,
      lawWith_map, PMF.map_comp, PMF.bind_map, PMF.map_bind, st, sh, bad, ← bad', PMF.map]
    refine Tied.seq (wrapped_tied H may.1 nc rel.logs hs may.2.1 may.2.2) ?_
    rintro ⟨r, z₁, T₁, s₁⟩ ⟨r', T₂, g₁, s₂⟩ ⟨e₃, e₄, e₅, gr, lg, e₂, hs₁, co₁⟩
    dsimp only at e₃ e₄ e₅; subst e₃ e₄ e₅
    simp only [comp_def, lawWith_pure, PMF.pure_map]
    refine Coupled.pure ⟨rfl, rfl, rfl, rfl, lg, fun j hj => ?_, co₁.symm⟩
    dsimp only at e₂ ⊢
    rw [e₂]
    by_cases e : j = i
    · subst e; simp only [update_self]; exact ⟨trivial, hs₁⟩
    · simp only [update_of_ne e]; exact let h := rel.state j hj; ⟨(@update_of_ne _ _ (_) _ _ e ..).trans h.1, h.2.grow gr⟩
  · simp only [under, Model.answer, clerk, model₇, Model.static, false_and, if_false, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rel⟩
  · simp only [under, Model.answer, clerk, lawWith_map, lawWith_call, bad, bad', sh]
    split
    · simp only [lawWith_map, side, PMF.map_comp]
      exact Tied.maps _ fun _ _ => ⟨rfl, { rel with base := rfl, shared := rfl }⟩
    · simp only [lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, rel⟩

end Glaze.Game.Joined.Naming
