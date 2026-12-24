import MoulinMajority.Sealed.OnBytes.Proof.Plan
import MoulinMajority.Sessions.Proof.World
import Common.Threshold.Proof.Hierarchy
/-! # The scheme's game is the machines over keys and oracles -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinMajority.Threshold
open scoped ENNReal
variable {G : Setup} {V α β : Type}
variable {D : Form G V}

theorem aside_alone {Q : Type} {R : Q → Type} (ν) (p : Prog Q R α) : aside ν (alone p) = p := by
  have : ∀ t, Prod.fst <$> (alone p).serve (Common.keeps ν) t = p := by
    intro t
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  exact this _
variable {fin : α → Seats D → X Bool}
theorem world_run' (A) : (worldBy D fin).run A () = Hop.play (opening' D) moving' (fun f s => aside' (fin f s)) A := by
  rw [← aside_alone (worldBy D fin).ν (Hop.play ..), alone, via_play]; rfl
theorem world_on' {Z τ : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (f : Prog Z W (Unit × τ)) (h : (x : Svc G) → τ → Prog Z W (x.Ans × τ))
    (l : Bool → τ → Prog Z W Bool) (A) : (Game.on ν f h l).chance ((worldBy D fin).run A) =
      (Game.on ν (f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (opening' D).serve h y.2) (Law.nest moving' h)
        fun a s => (aside' (fin a s.1)).serve h s.2 >>= fun r => l r.1 r.2).chance A := by
  rw [chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [world_run', Hop.play, serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left]
def goal (D : Form G V) (level : Fin 5) : Goal (layered D) (Forgery (types G V)) := fun f g => do
  pure ((← (model D).unapproved level f g) ∧ Budget g.log ∧ Fed g.log)
theorem level_up (level : Fin 5) (A) : forgery D level A ≤ forgery D 4 A := by
  refine Prog.Le.pr _ ((model D).game_le (win := goal D level) (win' := goal D 4) (fun f g => ?_) A)
  have hT : ∀ c B, (model D).tolerates c B → Finset.card B < c.T := fun _ _ h => h.1
  simp only [goal, Model.unapproved, Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨⟨hv, hp⟩, h⟩, b⟩ => ⟨⟨⟨hv, Model.Protects.up _ _ hT (Fin.le_last level) hp⟩,
    Model.New.up _ _ hT (Fin.le_last level) (fun _ _ => .inl rfl) hp h⟩, b⟩
def lifted (p : X α) : Prog (Oracle G) (Oracle.Ans G) α := p.via fun z => .ask (.inl z) .ret
def start' (D : Form G V) : Prog (Oracle G) (Oracle.Ans G) (Start D × Config (layered D)) := (fun r =>
  ((r.1, fun i => if i ∈ G.corrupt then some (r.2.1 i) else none), ⟨⟨r.1, G.corrupt.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$> (layered D).setup
theorem adv_eq' (win : Goal (layered D) α) (A) : (model D).adv (.random (Oracle.law G)) G.corrupt win A =
    (Game.on (Oracle.law G) (start' D) (model D).answer fun f c => (fun b => decide b) <$> win f c).chance A := by
  rw [Model.adv, pr_lazy, chance_on]
  refine congrArg (fun p => (lazy (Oracle.law G) p (fun _ => none) true).toReal) ?_
  simp only [Model.game, Model.play, Hop.play, start', _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc]
theorem judged_eq' (f c) : (fun b => decide b) <$> goal D 4 f c = lifted (judged' c.log f) := by
  show _ <$> (((lifted _ >>= _) >>= _) >>= _) = _
  simp only [judged', lifted, Hop.via_bind, Hop.via_map, _root_.map_bind, LawfulMonad.bind_assoc, Functor.map_map, pure_bind, map_pure,
    show strictAt 4 = true by decide]
  congr!
  exact congrArg Prog.ret (decide_eq_decide.2 Iff.rfl)
theorem serve_aside (K) (p : X α) : (aside' p).serve withKeys K = (·, K) <$> lifted (G := G) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inl x)) (funext ih)
theorem shut_iff {p : Party G × Party G} : Shut p ↔ ¬ Open p := by simp [Shut, Open]
theorem serve_keys' (K : Keys G) (l : List (Party G × Party G)) (h : ∀ p ∈ l, Open p) :
    Prog.serve withKeys (l.mapM fun p => (.ask (.key p) fun k => .ret (p, k) : Serving G ((Party G × Party G) × Dig))) K =
      pure (l.map fun p => (p, K.1 p), K) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.mapM_cons]
    show Prog.serve withKeys (List.mapM _ l >>= _) K = _
    refine (Law.serve_bind ..).trans ?_
    rw [ih fun q m => h q (.tail _ m), if_neg fun u => shut_iff.1 u (h p (.head _))]; rfl
theorem serve_hedges (K : Keys G) {n : ℕ} (e : Fin n → Party G) : Prog.serve withKeys (each n fun i => (.ask (.hedge (e i)) .ret : Serving G Dig)) K =
    pure (fun i => if e i ∈ G.corrupt then K.2 (e i) else 0, K) := by
  induction n with
  | zero => exact congrArg (fun u => Prog.ret (u, K)) (funext fun i => i.elim0)
  | succ n ih =>
    show Prog.serve withKeys (each n _ >>= _) K = _
    refine (Law.serve_bind ..).trans ?_
    rw [ih fun i => e i.succ]
    exact congrArg (fun u => Prog.ret (u, K)) (funext fun i => by refine Fin.cases rfl (fun _ => rfl) i)
theorem serve_wants (K : Keys G) (i : Party G) (p : Steps G α) : (p.via fun w => (.ask (.want i w) .ret : Serving G _)).serve withKeys K =
    (·, K) <$> p.via (Want.real i (fun j => K.1 (pairOf i j)) (K.2 i)) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show (_ <$> Want.real i _ _ x) >>= _ = _ <$> (Want.real i _ _ x >>= _)
    rw [bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
theorem avg_pair {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (Φ : X × Y → ℝ≥0∞) :
    avg (unif (X × Y)) Φ = avg (unif X) fun x => avg (unif Y) fun y => Φ (x, y) := by
  simp only [avg, unif, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left, Fintype.card_prod, Nat.cast_mul]
  refine tsum_congr fun x => tsum_congr fun y => ?_
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_assoc]
theorem countable_oracle : ∀ z, Countable (Oracle.Ans G z) := fun z => by
  rcases z with z | (_ | ⟨_, z⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)
  · cases z <;> infer_instance
  · infer_instance
  · cases z <;> infer_instance
  all_goals infer_instance
theorem opens_by (win : Goal (layered D) α) (same : ∀ (g : (z : Oracle G) → Oracle.Ans G z) f (c : Config (layered D)) (s : Seats D), c.log = s.log →
    (∀ i, (c.state i).1.1 = mine s.recs i ∧ (c.state i).2 = s.desk i) → fixed g ((fun b => decide b) <$> win f c) true ≤ fixed g (lifted (fin f s)) true) (A) :
    (model D).adv (.random (Oracle.law G)) G.corrupt win A ≤ (keyed G).chance ((worldBy D fin).run A) := by
  have := countable_oracle (G := G)
  rw [adv_eq' win A, keyed, world_on']
  refine on_le _ (fun _ c s => c.log = s.1.log ∧ c.state = fun i => ((mine s.1.recs i, fun j => s.2.1 (pairOf i j), s.2.2 i), s.1.desk i))
    (fun g F F' h => ?_) (fun g x c s F F' e h => ?_) (fun g f c s e => ?_) A
  · have (K : Keys G) : (opening' D).serve withKeys K = lifted (D.driver.serve Sessions.core GameState.init) >>= fun y => pure (let l := y.2.2.stored.filter (y.1.2 ·.2.1)
        (((l.map (·.2.1), y.1.1), fun i => if i ∈ G.corrupt then some ((mine l i, fun j => K.1 (pairOf i j), K.2 i), {}) else none),
        ⟨⟨(l.map (·.2.1), y.1.1), G.corrupt.toList.map .corrupt⟩, l, fun _ => {}⟩), K) := by
      rw [opening', serve_bind', serve_aside, bind_map_left]
      refine congrArg _ (funext fun y => (Law.serve_bind ..).trans ?_)
      rw [serve_keys' K _ fun p m => (mem_opened.1 m).2]
      refine (Law.serve_bind ..).trans ?_
      rw [serve_hedges K fun i => i]
      refine congrArg (fun u => Prog.ret (((_, u), _), K)) (funext fun i => ?_)
      split_ifs with c
      · simp only [lookup_keys K.1 (pair_opened c _), Option.getD_some, if_pos c]
      · rfl
    simp only [this, start', Sessions.mean_map, Sessions.mean_bind, mean_ret, mean_sample, avg_pair]
    rw [avg_swap]
    refine avg_le_avg fun K _ => ?_
    rw [avg_swap]
    exact avg_le_avg fun H _ => avg_le_avg fun y _ => h _ _ _ ⟨rfl, rfl⟩
  · obtain ⟨w, st, ⟨⟩⟩ := c
    obtain ⟨⟨w', l, d⟩, K⟩ := s
    obtain ⟨rfl, rfl⟩ : w = w' ∧ st = _ := e
    cases x with
    | oracle z => rcases z with z | z <;> exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl⟩).trans_eq (avg_pure ..).symm)
    | corrupt i =>
      rw [Model.answer, if_neg fun u => u.1]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl⟩).trans_eq (avg_pure ..).symm)
    | ideal _ x => exact x.elim
    | step i run x =>
      rw [Model.answer, Law.nest, moving']
      by_cases u : ¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
      swap
      · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.2⟩]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl⟩).trans_eq (avg_pure ..).symm)
      rw [if_pos u, if_pos ⟨u.1, trivial, u.2⟩]
      refine (avg_bind ..).trans_le (le_of_eq_of_le (avg_pure ..) ?_)
      have := serve_wants K i ((d i).step i D (mine l i) x)
      show avg (fixed g (Prog.serve _ (onOracles (_ <$> Prog.via _ _)) () >>= _)) F ≤ avg (fixed g (_ <$> Prog.serve withKeys (_ <$> _) K)) F'
      rw [serve_map', this, onOracles, via_serve']
      erw [serve_plain (fun x => call x)]
      simp only [Sessions.mean_map, Sessions.mean_bind, via_call']
      refine avg_le_avg fun y _ => (avg_pure ..).trans_le (h _ _ _ ⟨rfl, funext fun j => ?_⟩)
      by_cases e : j = i
      · subst e; simp only [update_self]
      · simp only [update_of_ne e]; exact @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ _
  · rw [serve_aside, bind_map_left]
    exact (same g f c s.1 e.1 fun i => by rw [e.2]; exact ⟨rfl, rfl⟩).trans_eq (congrArg (fun p => fixed g p true) (bind_pure _).symm)
theorem opens : Opens := fun _ _ D level A =>
  (level_up level A).trans (opens_by (goal D 4) (fun _ f c _ e _ => by rw [judged_eq', e]) A)
end MoulinMajority.Sealed.OnBytes
