import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Plan
/-! # The scheme's game is the machines over keys, oracles and the KEM -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinMajority.Threshold
open scoped ENNReal
variable {G : Setup} {α β : Type} {K : MoulinMajority.Kem} {W : Wire G}

/-- How undress answers a move. -/
def bare (y : View G) : (x : Threshold.Move (real K W)) → Prog (Threshold.Move (layered W)) Threshold.Move.Reply x.Reply
  | .oracle z => .ask (.oracle z) .ret
  | .step i run x => .ask (.step i run x) .ret
  | .corrupt _ => pure none
  | .ideal c j => pure (if ∀ i ∈ c, i ∈ G.corrupt then some (y.1 j) else none)
theorem undress_run (y : View G) (A : Threshold.Adversary (real K W) α) (s) : (undress K W α y).run A s = (A (dressed K y.1 y.2 s)).via (bare y) := by
  have e : Hop.play (pure (dressed K y.1 y.2 s, ())) (fun x u => (·, u) <$> bare y x) (fun a _ => pure a) A = (A (dressed K y.1 y.2 s)).via (bare y) := by
    rw [Hop.play, pure_bind, serve_plain, bind_map_left]; exact bind_pure _
  rw [← e, ← aside_alone (undress K W α y).ν (Hop.play ..), alone, via_play]
  refine congrArg (fun h => aside _ (Hop.play _ h _ A)) (funext fun x => funext fun _ => ?_)
  cases x <;> rfl
def start'' (K : MoulinMajority.Kem) (W : Wire G) : Prog (Oracle G) (Oracle.Ans G) (Start' K W × Config (real K W)) := (fun r =>
  ((r.1, fun i => if i ∈ G.corrupt then some (r.2.1 i) else none), ⟨⟨r.1, G.corrupt.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$> (real K W).setup
theorem reach_eq (win : Goal (layered W) α) (A) : reach K W win A =
    (Game.on (Oracle.law G) (start'' K W) (Model.static fun c => c.T - 1 : Model (real K W)).answer fun f c => (fun b => decide b) <$> (· ∨ Twice K W c) <$> win f (plain c)).chance A := by
  rw [reach, Model.adv, pr_lazy, chance_on]
  refine congrArg (fun p => (lazy (Oracle.law G) p (fun _ => none) true).toReal) ?_
  simp only [Model.game, Model.play, Hop.play, start'', _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc]
abbrev Purses (G : Setup) := Keys G × (Party G → Purse G)
theorem purses_aside (s : Purses G) (p : X α) : (aside' p).serve (withPurses K) s = (·, s) <$> lifted (G := G) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inl (Sum.inl x))) (funext ih)
theorem purses_keys (s : Purses G) (l : List (Party G × Party G)) (h : ∀ p ∈ l, Open p) :
    Prog.serve (withPurses K) (l.mapM fun p => (.ask (.key p) fun k => .ret (p, k) : Served G ((Party G × Party G) × Dig))) s =
      pure (l.map fun p => (p, s.1.1 p), s) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.mapM_cons]
    show Prog.serve (withPurses K) (List.mapM _ l >>= _) s = _
    refine (Law.serve_bind ..).trans ?_
    rw [ih fun q m => h q (.tail _ m), if_neg fun u => shut_iff.1 u (h p (.head _))]; rfl
theorem purses_hedges (s : Purses G) {n : ℕ} (e : Fin n → Party G) :
    Prog.serve (withPurses K) (each n fun i => (.ask (.hedge (e i)) .ret : Served G Dig)) s = pure (fun i => if e i ∈ G.corrupt then s.1.2 (e i) else 0, s) := by
  induction n with
  | zero => exact congrArg (fun u => Prog.ret (u, s)) (funext fun i => i.elim0)
  | succ n ih =>
    show Prog.serve (withPurses K) (each n _ >>= _) s = _
    refine (Law.serve_bind ..).trans ?_
    rw [ih fun i => e i.succ]
    exact congrArg (fun u => Prog.ret (u, s)) (funext fun i => by refine Fin.cases rfl (fun _ => rfl) i)
theorem purses_opening (s : Purses G) : (opening' W).serve (withPurses K) s = pure (((([], ()), fun i => if i ∈ G.corrupt then some ((fun j => s.1.1 (pairOf i j), s.1.2 i), {}) else none),
    ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩), s) := by
  rw [opening']
  refine (Law.serve_bind ..).trans ?_
  rw [purses_keys s _ fun p m => (mem_opened.1 m).2]
  refine (Law.serve_bind ..).trans ?_
  rw [purses_hedges s fun i => i]
  refine congrArg (fun u => Prog.ret (((_, u), _), s)) (funext fun i => ?_)
  split_ifs with c
  · simp only [lookup_keys s.1.1 (pair_opened c _), Option.getD_some, if_pos c]
  · rfl
theorem purses_wishes (k : Keys G) (i : Party G) (p : Acts G α) : ∀ u, (p.via fun w => (.ask (.wish i w) .ret : Served G _)).serve (withPurses K) (k, u) =
    (fun y => (y.1, k, update u i y.2)) <$> (p.via (Wish.real i (fun j => k.1 (pairOf i j)) (k.2 i))).serve (Purse.use K i) (u i) := by
  induction p with
  | ret a => exact fun u => congrArg (fun v => Prog.ret (a, k, v)) (update_eq_self ..).symm
  | draw q f ih => exact fun z => congrArg (Prog.draw q) (funext fun b => ih b z)
  | ask x f ih =>
    intro z
    show withPurses K (.wish i x) (k, z) >>= _ = _ <$> Prog.serve _ (Wish.real i _ _ x >>= _) (z i)
    rw [withPurses, bind_map_left, serve_bind', _root_.map_bind]
    refine congrArg _ (funext fun y => (ih y.1 _).trans ?_)
    simp only [update_self, update_idem]
/-- The right side, with the view in its state. -/
def viewed (x : Threshold.Move (real K W)) (s : View G × Seats W × Purses G) : Prog (Oracle G) (Oracle.Ans G) (x.Reply × View G × Seats W × Purses G) :=
  (fun r => (r.1, s.1, r.2)) <$> (bare s.1 x).serve (Law.nest moving' (withPurses K)) s.2
theorem serve_viewed (y : View G) (p : Prog (Threshold.Move (real K W)) Threshold.Move.Reply α) (s : Seats W × Purses G) :
    p.serve viewed (y, s) = (fun r => (r.1, y, r.2)) <$> (p.via (bare y)).serve (Law.nest moving' (withPurses K)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x f ih =>
    show viewed x (y, s) >>= _ = _ <$> Prog.serve _ (bare y x >>= _) s
    rw [viewed, bind_map_left, serve_bind', _root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem keyed_eq (fin : α → Seats W → X Bool) (A) : (keyed K G).chance (served K fin A) = (Game.on (Oracle.law G)
    (do let k ← sample (unif (Keys G)); let x ← sample (unif (Party G → Dig))
        pure (dressed K (publicKeys K x) (masked x) (([], ()), fun i => if i ∈ G.corrupt then some ((fun j => k.1 (pairOf i j), k.2 i), {}) else none),
          view K x, ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩, k, fun i => { seed := x i, pk := publicKeys K x }))
    viewed fun a s => (· || decide (Doubled s.2.2.2)) <$> lifted (fin a s.2.1)).chance A := by
  rw [keyed, chance_on, chance_on]
  refine congrArg (fun p => (lazy (Oracle.law G) p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, LawfulMonad.bind_assoc, pure_bind]
  refine congrArg _ (funext fun k => congrArg _ (funext fun x => ?_))
  rw [served, world_run', Hop.play, serve_bind', purses_opening, pure_bind, serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left, serve_viewed, bind_map_left, undress_run]
  refine congrArg _ (funext fun r => ?_)
  rw [purses_aside, bind_map_left]; rfl
theorem plain_corrupt {c : Config (real K W)} {i} : (plain c).log.Corrupt i ↔ c.log.Corrupt i := by
  refine ⟨fun m => ?_, fun m => List.mem_map.2 ⟨_, m, rfl⟩⟩
  obtain ⟨e, m, u⟩ := List.mem_map.1 m
  cases e <;> cases u; exact m
theorem plain_started {c : Config (real K W)} {i run t} : (plain c).log.Started i run t ↔ c.log.Started i run t := by
  refine ⟨fun ⟨o, n, m⟩ => ?_, fun ⟨o, n, m⟩ => ⟨o, n, List.mem_map.2 ⟨_, m, rfl⟩⟩⟩
  obtain ⟨e, m, u⟩ := List.mem_map.1 m
  cases e <;> cases u; exact ⟨_, _, m⟩
theorem serve_link (bad) (i : Party G) (p : Prog (Oracle G) (Oracle.Ans G) α) (z) : (onOracles p).serve ((real K W).link bad i) z = (·, z) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem opens : Opens := fun G K W α win fin A same => by
  have := countable_oracle (G := G)
  rw [reach_eq, keyed_eq]
  refine on_le _ (fun _ c s => (plain c).log = s.2.1.log ∧ c.state = (fun i => (((fun j => s.2.2.1.1 (pairOf i j), s.2.2.1.2 i), s.2.1.desk i), s.2.2.2 i)) ∧
      c.shared = s.1.1 ∧ ∀ i, c.log.Corrupt i ↔ i ∈ G.corrupt) (fun g F F' h => ?_) (fun g x c s F F' e h => ?_) (fun g f c s e => ?_) A
  · simp only [start'', Sessions.mean_map, Sessions.mean_bind, mean_ret, mean_sample, avg_pair]
    refine avg_le_avg fun k _ => avg_le_avg fun H _ => avg_le_avg fun x _ => (h _ _ (view K x, ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩, (k, H),
      fun i => { seed := x i, pk := publicKeys K x }) ⟨?_, rfl, rfl, fun i => by simp [Log.Corrupt]⟩).trans_eq (congrArg F' (Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl))
    · simp only [plain, List.map_map]; rfl
    · simp only [dressed, masked]; split_ifs <;> rfl
  · obtain ⟨w, st, z⟩ := c
    obtain ⟨y, ⟨w', d⟩, k, u⟩ := s
    obtain ⟨e, rfl, rfl, bad⟩ : (plain ⟨w, st, z⟩).log = w' ∧ st = (fun i => (((fun j => k.1 (pairOf i j), k.2 i), d i), u i)) ∧ z = y.1 ∧
      ∀ i, w.Corrupt i ↔ i ∈ G.corrupt := e
    subst e
    cases x with
    | oracle y => rcases y with (y | y) | y <;> exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl, bad⟩).trans_eq (avg_pure ..).symm)
    | corrupt i =>
      rw [Model.answer, if_neg fun u => u.1]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl, bad⟩).trans_eq (avg_pure ..).symm)
    | ideal c j =>
      rw [Model.answer, viewed, bare]
      by_cases v : ∀ i ∈ c, i ∈ G.corrupt
      · rw [if_pos v, if_pos fun i m => (bad i).2 (v i m)]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl, bad⟩).trans_eq (avg_pure ..).symm)
      · rw [if_neg v, if_neg fun a => v fun i m => (bad i).1 (a i m)]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl, bad⟩).trans_eq (avg_pure ..).symm)
    | step i run x =>
      have right (S : Seats W) (s : Purses G) : viewed (K := K) (.step i run x) (y, S, s) =
          (fun r => (r.1.1, y, r.1.2, r.2)) <$> (moving' (.step i run x) S).serve (withPurses K) s := by
        show _ <$> (Law.nest moving' (withPurses K) _ _ >>= _) = _
        rw [Law.nest, bind_map_left, _root_.map_bind]; rfl
      rw [Model.answer, right, moving']
      by_cases v : ¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
      swap
      · rw [if_neg fun a => v ⟨a.1, a.2.2⟩, if_neg fun a => v ⟨fun b => a.1 (plain_corrupt.2 b), fun l t b => a.2 l t (plain_started.2 b)⟩]
        exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl, bad⟩).trans_eq (avg_pure ..).symm)
      rw [if_pos ⟨v.1, trivial, v.2⟩, if_pos ⟨fun b => v.1 (plain_corrupt.1 b), fun l t b => v.2 l t (plain_started.1 b)⟩]
      refine (avg_bind ..).trans_le (le_of_eq_of_le (avg_pure ..) ?_)
      show avg (fixed g (Prog.serve ((real K W).link w.Corrupt i) (onOracles _) y.1 >>= _)) F ≤ _
      rw [serve_link, serve_map', purses_wishes]
      simp only [Sessions.mean_map, Sessions.mean_bind]
      refine avg_le_avg fun r _ => (avg_pure ..).trans_le (h _ _ _ ⟨rfl, funext fun j => ?_, rfl, fun j => ?_⟩)
      · by_cases e : j = i
        · subst e; simp only [update_self]
        · simp only [update_of_ne e]; exact @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ _
      · exact ⟨fun m => (bad j).1 ((List.mem_cons.1 m).resolve_left nofun), fun m => .tail _ ((bad j).2 m)⟩
  · have tw : Twice K W c ↔ Doubled s.2.2.2 := by unfold Twice Doubled; rw [e.2.1]
    have := same g f (plain c) s.2.1 e.1 fun i => congrArg (fun u => (u i).1.2) e.2.1
    rw [fixed_map g _ (lifted _), ← this, ← fixed_map, Functor.map_map, Functor.map_map]
    refine le_of_eq (congrArg (fun h => fixed g (h <$> win f (plain c)) true) (funext fun b => ?_))
    simp [tw]
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
