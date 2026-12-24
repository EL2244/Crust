import Common.Hops.Proof.LawVia
import MoulinHelped.Live.Coordinator
/-! # Liveness of helped Moulin: the copy is the coordinator

With cheaters that ignore the commands, the summary that the copy gives is the summary of the coordinator of
Model/Coordinator, so the claims on identifiable abort hold for it. -/
open MoulinMajority
open Common Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
variable {G : Setup} {α β γ : Type}

def dropQ : (x : Move G ⊕ Question G) → Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) (Two Move.Reply (fun _ => CorruptReply G) x)
  | .inl x => call (R := Two Move.Reply fun _ => CorruptReply G) (Sum.inl x)
  | .inr x => call (R := Two Move.Reply fun _ => CorruptReply G) (Sum.inr (x.1, x.2.1))
def forgetCommands (p : Recording G α) : Coordinator G α := fun s => (p s).via dropQ

theorem drop_bind (p : Recording G α) (f : α → Recording G β) : forgetCommands (p >>= f) = forgetCommands p >>= fun a => forgetCommands (f a) := by
  funext s
  exact Hop.via_bind dropQ (p s) _
theorem drop_pure (a : α) : forgetCommands (pure a : Recording G α) = pure a := rfl
theorem drop_map (p : Recording G α) (f : α → β) : forgetCommands (f <$> p) = f <$> forgetCommands p := by
  funext s
  exact Hop.via_bind dropQ (p s) _
theorem drop_moveS (x : Move G) : forgetCommands (Recording.move x) = move x := by
  funext s
  exact Hop.via_bind dropQ _ _
theorem drop_hearS (v : View G) (c : Option (Command G)) : forgetCommands (Recording.askCorrupt v c) = askCorrupt v := by
  funext s
  exact Hop.via_bind dropQ _ _
theorem drop_drawnS (p : PMF α) : forgetCommands (Recording.drawn (G := G) p) = drawn p := by
  funext s
  exact Hop.via_bind dropQ _ _
theorem drop_modify (f : CoordRuns G → CoordRuns G) : forgetCommands (modify f : Recording G Unit) = modify f := rfl
theorem drop_get : forgetCommands (get : Recording G (CoordRuns G)) = get := rfl
theorem drop_each (n : ℕ) (f : Fin n → Recording G α) : forgetCommands (each n f) = each n fun i => forgetCommands (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, drop_bind, drop_pure, ih]

theorem drop_oraclesS (p : X α) : forgetCommands (Recording.oracles (G := G) p) = oracles p := by
  funext s
  show ((fun r => (r, s)) <$> p.via _).via dropQ = (fun r => (r, s)) <$> p.via _
  rw [Hop.via_map]
  congr 1
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (Hop.via_bind dropQ _ _).trans (congrArg _ (funext ih))
theorem drop_ite {c : Prop} [Decidable c] (p q : Recording G α) : forgetCommands (if c then p else q) = if c then forgetCommands p else forgetCommands q := by
  split_ifs <;> rfl
theorem drop_look : (forgetCommands (Recording.move (G := G) .look) : Coordinator G (List (Tag G) × ℕ)) = move .look := drop_moveS _
theorem drop_afterLook : (forgetCommands (Recording.move (G := G) (.online .look)) : Coordinator G (List (Tag G) × List Step × List (Party G × KeyInfo))) = move (.online .look) := drop_moveS _
theorem drop_stop' (c : ℕ) : (forgetCommands (Recording.move (G := G) (.abort c)) : Coordinator G (Response G)) = move (.abort c) := drop_moveS _
theorem drop_start (j : Party G) (t : Task G) : forgetCommands (Recording.move (.start j t)) = move (.start j t) := drop_moveS _
theorem drop_reply (c : ℕ) (r : Broadcast G) (p : Private G) : forgetCommands (Recording.move (.reply c r p)) = move (.reply c r p) := drop_moveS _
theorem drop_stop (c : ℕ) : forgetCommands (Recording.move (G := G) (.abort c)) = move (.abort c) := drop_moveS _
theorem drop_start' (j : Party G) (t : Task G) : (forgetCommands (Recording.move (.start j t)) : Coordinator G (Response G)) = move (.start j t) := drop_moveS _
theorem drop_reply' (c : ℕ) (r : Broadcast G) (p : Private G) : (forgetCommands (Recording.move (.reply c r p)) : Coordinator G (Response G)) = move (.reply c r p) := drop_moveS _
theorem drop_next' (c : ℕ) (r : Broadcast G) (p : Private G) : (forgetCommands (Recording.move (.online (.next c r p))) : Coordinator G (Response G)) = move (.online (.next c r p)) := drop_moveS _
theorem drop_wave' (c : ℕ) (ts : List ℕ) (m : Bytes) : (forgetCommands (Recording.move (G := G) (.online (.sign c ts m))) : Coordinator G (Response G)) = move (.online (.sign c ts m)) := drop_moveS _
variable (t : Task G)
theorem drop_gather (v : View G) (cmd : Option (Command G)) (opens : Bool) (x : Party G → Recording G (Response G)) :
    forgetCommands (Recording.gather t v cmd opens x) = gather t v opens fun j => forgetCommands (x j) := by
  simp only [Recording.gather, gather, drop_bind, drop_pure, drop_each, drop_look, drop_afterLook, drop_hearS, drop_modify, drop_get, drop_ite]
  rfl
theorem drop_ending (h : RoundLog G) (c : Party G → ℕ) : forgetCommands (Recording.discloseAndReplay t h c) = h.discloseAndReplay t c := by
  simp only [Recording.discloseAndReplay, RoundLog.discloseAndReplay, drop_bind, drop_pure, drop_gather, drop_stop, drop_stop', drop_ite]
  rfl

theorem drop_oraclesA (key : KeyInfo) : (forgetCommands (Recording.oracles (G := G) (call (Ora.a key.rho))) : Coordinator G Mat) = oracles (call (Ora.a key.rho)) :=
  drop_oraclesS _
theorem drop_early (key : KeyInfo) (p : PreCommit G (PrepResult G)) (h : RoundLog G) (v : View G) (c : Party G → ℕ) :
    forgetCommands (Recording.beforeCommit t key p h v c) = coordBeforeCommit t key p h v c := by
  induction p generalizing h v c with
  | done κ => rfl
  | fail => exact drop_map _ _ |>.trans (congrArg _ (drop_ending t h c))
  | ask z k ih => exact drop_map _ _ |>.trans (congrArg _ (drop_ending t h c))
  | send s k ih =>
    simp only [Recording.beforeCommit, coordBeforeCommit]
    rcases hn : h.rounds.length with _ | _ | _ | _ | n <;>
    simp only [hn, drop_bind, drop_pure, drop_map, drop_gather, drop_start, drop_reply, drop_start', drop_reply', drop_ite,
      drop_drawnS, drop_oraclesS, drop_oraclesA, drop_ending, ih, Nat.succ_ne_zero, if_false, if_true] <;> rfl

theorem map_ite' {M : Type → Type _} [Functor M] {c : Prop} [Decidable c] (f : α → β) (p q : M α) :
    f <$> (if c then p else q) = if c then f <$> p else f <$> q := by split_ifs <;> rfl
theorem fuse (r : Finding G ⊕ Option β × (Party G → ℕ) × List (RoundSeen G)) (sn : RoundSeen G) :
    Sum.map id (fun q => (q.1, q.2.1)) (r.map id fun q => (q.1, q.2.1, sn :: q.2.2)) = Sum.map id (fun q => (q.1, q.2.1)) r := by
  cases r <;> rfl
theorem fuse_bind (p : Coordinator G (Finding G ⊕ Option β × (Party G → ℕ) × List (RoundSeen G))) (sn : RoundSeen G) :
    (do let a ← (do let r ← p; pure (r.map id fun q => (q.1, q.2.1, sn :: q.2.2))); pure (Sum.map id (fun q => (q.1, q.2.1)) a)) =
      (Sum.map id fun q => (q.1, q.2.1)) <$> p := by
  simp only [Common.bind_assoc, pure_bind, fuse, bind_pure_comp, Functor.map_map]
theorem drop_late (i : Party G) (S : Finset (Party G)) (p : PostCommit G β) (v : View G) (cmd : Option (Command G)) (x : Party G → Recording G (Response G))
    (new opens : Bool) (c : Party G → ℕ) (due : Option Vals) (x' : Party G → Coordinator G (Response G)) (hx : ∀ j, forgetCommands (x j) = x' j) :
    (Sum.map id fun q => (q.1, q.2.1)) <$> forgetCommands (Recording.afterCommit t i S p v cmd x new opens c due) = coordAfterCommit t i S p v x' new opens c due := by
  have hx' : (fun j => forgetCommands (x j)) = x' := funext hx
  induction p generalizing v cmd x new opens c due x' with
  | done b =>
    simp only [Recording.afterCommit, coordAfterCommit, drop_bind, drop_pure, drop_gather, hx', _root_.map_bind, map_pure]
    congr 1; funext a; congr 1; exact (apply_ite _ _ _ _).trans rfl
  | fail =>
    simp only [Recording.afterCommit, coordAfterCommit, drop_bind, drop_pure, drop_gather, hx', _root_.map_bind, map_pure]
    congr 1; funext a; congr 1; exact (apply_ite _ _ _ _).trans rfl
  | ask z k ih =>
    simp only [Recording.afterCommit, coordAfterCommit, drop_bind, drop_oraclesS, _root_.map_bind]
    congr 1; funext y; exact ih y.1 v cmd x new opens c due x' hx hx'
  | send s k ih =>
    simp only [Recording.afterCommit, coordAfterCommit, drop_bind, drop_pure, drop_gather, hx', _root_.map_bind, map_pure]
    congr 1; funext a
    simp only [drop_ite, drop_pure, map_ite', map_pure, Sum.map_inl, Sum.map_inr]
    split_ifs with h1 h2 h3
    all_goals try rfl
    all_goals try contradiction
    all_goals try (exact absurd h1 (by assumption))
    all_goals (split <;> rename_i o f hf <;> simp only [hf, drop_bind, drop_pure, map_ite', map_pure, Sum.map_inl, Sum.map_inr,
      _root_.map_bind, fuse, ← bind_pure_comp] <;> try rfl)
    all_goals (try (split <;> rename_i o' f' hf' <;> first | (exact absurd hf' (by assumption)) | rfl | skip))
    all_goals (try (refine Eq.trans ?_ (if_neg ?_).symm; rotate_left; exact h1))
    all_goals (try (injection hf with hf; subst hf))
    all_goals (try (rw [fuse_bind]; exact ih _ _ _ _ _ _ _ _ _ _ (fun j => drop_next' _ _ _) rfl))
    all_goals done

theorem drop_onward' (c : ℕ) (r : Broadcast G) (x : Vals) :
    (forgetCommands (Recording.move (.online (.fastNext c r x))) : Coordinator G (Response G)) = move (.online (.fastNext c r x)) := drop_moveS _
theorem drop_brief' (c : ℕ) (ts : List ℕ) (m : Bytes) (x : Vals) :
    (forgetCommands (Recording.move (G := G) (.online (.fastSign c ts m x))) : Coordinator G (Response G)) = move (.online (.fastSign c ts m x)) := drop_moveS _
theorem drop_fast (i : Party G) (S : Finset (Party G)) (hub) (p : PostCommit G β) (v : View G) (x : Party G → Recording G (Response G))
    (new : Bool) (c : Party G → ℕ) (named) (x' : Party G → Coordinator G (Response G)) (hx : ∀ j, forgetCommands (x j) = x' j) :
    Prod.fst <$> forgetCommands (Recording.fastSession t i S hub p v x new c named) = fastSession t i S p v x' new c := by
  have hx' : (fun j => forgetCommands (x j)) = x' := funext hx
  induction p generalizing v x new c named x' with
  | done b => simp only [Recording.fastSession, fastSession, drop_bind, drop_pure, drop_gather, hx', _root_.map_bind, map_pure]
  | fail => simp only [Recording.fastSession, fastSession, drop_bind, drop_pure, drop_gather, hx', _root_.map_bind, map_pure]
  | ask z k ih =>
    simp only [Recording.fastSession, fastSession, drop_bind, drop_oraclesS, _root_.map_bind]
    congr 1; funext y; exact ih y.1 v x new c named x' hx hx'
  | send s k ih =>
    simp only [Recording.fastSession, fastSession, drop_bind, drop_gather, hx', _root_.map_bind]
    congr 1; funext a
    have e := fun r l v new c named (f : Party G → ℕ) (y : Party G → Vals) =>
      ih r l v (fun j => Recording.move (.online (.fastNext (f j) r (y j)))) new c named _ (fun j => drop_onward' _ _ _) rfl
    simp only [drop_ite, drop_pure, map_ite', map_pure, bind_pure_comp, drop_map, Functor.map_map, e]
    rfl
theorem drop_either (i : Party G) (S : Finset (Party G)) (hub) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) (c : Party G → ℕ) (a : CorruptReply G) :
    (Sum.map id fun q => (q.1, q.2.1)) <$> forgetCommands (if a.fast then (fun r => r.1.elim (.inr (none, c, r.2)) .inl) <$>
        Recording.fastSession t i S hub (fastSigning t i p ts m) {} (fun j => Recording.move (.online (.fastSign (c j) ts m (a.plus j)))) true c a.plus
      else Recording.afterCommit t i S (signing t i p ts m) {} (some (.sign ts m)) (fun j => Recording.move (.online (.sign (c j) ts m))) true true c none) =
    if a.fast then (·.elim (.inr (none, c)) .inl) <$>
        fastSession t i S (fastSigning t i p ts m) {} (fun j => move (.online (.fastSign (c j) ts m (a.plus j)))) true c
      else coordAfterCommit t i S (signing t i p ts m) {} (fun j => move (.online (.sign (c j) ts m))) true true c none := by
  split_ifs
  · rw [drop_map, ← drop_fast t i S hub _ {} _ true c a.plus _ (fun j => drop_brief' _ _ _ _), Functor.map_map, Functor.map_map]
    congr 1; funext ⟨r, _⟩; cases r <;> rfl
  · exact drop_late t i S _ {} _ _ true true c none _ fun j => drop_wave' _ _ _
theorem drop_waves (br : BatchRecord G) (i : Party G) (S : Finset (Party G)) (c : Party G → ℕ) (n : ℕ) (p : ReadyBatch) (signed : Bool) :
    Prod.fst <$> forgetCommands (Recording.sessions t br i S c n p signed) = signingSessions t i S c n p signed := by
  induction n generalizing p signed with
  | zero => rfl
  | succ n ih =>
    simp only [Recording.sessions, signingSessions, drop_bind, drop_hearS, _root_.map_bind]
    congr 1; funext a
    rcases hw : a.request.filter (fun y => decide (y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none)) with _ | ⟨ts, m⟩
    · simp only [hw]; rfl
    · simp only [hw, drop_bind, _root_.map_bind]
      rw [← drop_either t i S br.hub, bind_map_left]
      congr 1; funext r
      cases r with
      | inl y => rfl
      | inr r => simp only [drop_bind, drop_hearS, _root_.map_bind, drop_pure, map_pure, ← ih]; rfl

theorem drop_batch (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) :
    Prod.fst <$> forgetCommands (Recording.batch S i key K n) = batch S i key K n := by
  simp only [Recording.batch, batch, drop_bind, drop_early, _root_.map_bind]
  congr 1; funext y
  rcases y with y | ⟨κ, h, c⟩
  · rfl
  · simp only [drop_bind, _root_.map_bind]
    rw [← drop_late _ i _ _ _ (some .reply) _ true false c none _ (fun j => drop_reply' _ _ _), bind_map_left]
    congr 1; funext r
    rcases r with y | ⟨_ | p, c', l⟩
    · rfl
    · rfl
    · exact drop_waves _ _ _ _ _ _ _ _
theorem drop_life (key : KeyInfo) (K : ℕ) (n : ℕ) (p : Selector G) :
    Prod.fst <$> forgetCommands (Recording.lifetime key K n p) = lifetime key K n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Recording.lifetime, lifetime, drop_bind, drop_hearS, _root_.map_bind]
    congr 1; funext a
    rcases hp : p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · simp only [hp]; rfl
    · simp only [hp]; rfl
    · simp only [hp, drop_bind, _root_.map_bind, drop_pure, map_pure]
      rw [← drop_batch, bind_map_left]
      congr 1; funext y
      rw [← ih, bind_map_left]

section
variable {Q Q' Z σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem serve_map' (f : α → β) (H : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    (f <$> p).serve H s = (fun r => (f r.1, r.2)) <$> p.serve H s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask z k ih => exact (congrArg (H z s >>= ·) (funext fun r => ih r.1 r.2)).trans (LawfulMonad.bind_assoc ..).symm
theorem serve_bind'' (H : (z : Q') → σ → Prog Z V (R' z × σ)) (p : Prog Q' R' β) (f : β → Prog Q' R' γ) (t : σ) :
    (p >>= f).serve H t = p.serve H t >>= fun r => (f r.1).serve H r.2 := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b t)
  | ask z k ih => exact (congrArg (H z t >>= ·) (funext fun r => ih r.1 r.2)).trans (LawfulMonad.bind_assoc ..).symm
theorem serve_via' (r : (z : Q) → Prog Q' R' (R z)) (H : (z : Q') → σ → Prog Z V (R' z × σ)) (p : Prog Q R β) (t : σ) :
    (p.via r).serve H t = p.serve (fun z t => (r z).serve H t) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b t)
  | ask z k ih => exact (serve_bind'' H (r z) _ t).trans (congrArg _ (funext fun y => ih y.1 y.2))
end

/-- With cheaters that ignore the commands, the copy's summary is the coordinator's summary. -/
theorem beside_lift (B : MoulinHelped.Cheaters G) (n : ℕ) : (fun y => y.1) <$> (B.lift).withCoordinator n () = B.withCoordinator n () := by
  let K (a : CorruptReply G) : ℕ := if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4
  have hp : (do let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (K a) n {}) : Coordinator G _) =
      (fun y => (y.1, y.2.1)) <$> forgetCommands (do let a ← Recording.askCorrupt {} none; pure (a.key, ← Recording.lifetime a.key (K a) n {})) := by
    simp only [drop_bind, drop_hearS, drop_pure, _root_.map_bind, map_pure, ← drop_life, bind_map_left]
  simp only [Cheaters.withCoordinator, MoulinHelped.Cheaters.withCoordinator, Functor.map_map]
  rw [hp, StateT.run_map, serve_map', Functor.map_map]
  have hd : ∀ {γ : Type} (q : Recording G γ), StateT.run (forgetCommands q) {} = (StateT.run q {}).via dropQ := fun _ => rfl
  rw [hd, serve_via']
  congr 1
  congr 1
  funext z s
  rcases z with x | x
  · simp only [dropQ, call, Prog.serve]
    exact (bind_pure _).symm
  · simp only [dropQ, call, Prog.serve]
    exact (bind_pure _).symm
end MoulinHelped.Live
