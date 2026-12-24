import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.Plan
import MoulinMajority.Sealed.OnBytes.Proof.World
/-! # The scheme's game is the machines over keys, oracles and the vault -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinMajority.Threshold
open scoped ENNReal
variable {G : Setup} {α β : Type}
variable {W : Wire G}

def aside' (p : X α) : Served G α := p.via fun z => .ask (.side z) .ret
variable {fin : α → Seats W → X Bool}
theorem world_run' (A) : (worldBy W fin).run A () = Hop.play (opening' W) moving' (fun f s => aside' (fin f s)) A := by
  rw [← aside_alone (worldBy W fin).ν (Hop.play ..), alone, via_play]; rfl
theorem world_on' {Z τ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (Unit × τ)) (h : (x : Svc G) → τ → Prog Z V (x.Ans × τ))
    (l : Bool → τ → Prog Z V Bool) (A) : (Game.on ν f h l).chance ((worldBy W fin).run A) =
      (Game.on ν (f >>= fun y => (fun r => (r.1.1, r.1.2, r.2)) <$> (opening' W).serve h y.2) (Law.nest moving' h)
        fun a s => (aside' (fin a s.1)).serve h s.2 >>= fun r => l r.1 r.2).chance A := by
  rw [chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [world_run', Hop.play, serve_bind', LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left]
def lifted (p : X α) : Prog (Oracle G) (Oracle.Ans G) α := p.via fun z => .ask (.inl (.inl z)) .ret
def start' (W : Wire G) : Prog (Oracle G) (Oracle.Ans G) (Start W × Config (layered W)) := (fun r =>
  ((r.1, fun i => if i ∈ G.corrupt then some (r.2.1 i) else none), ⟨⟨r.1, G.corrupt.toList.map .corrupt⟩, r.2.1, r.2.2⟩)) <$> (layered W).setup
theorem adv_eq' (win : Goal (layered W) α) (A) : (model W).adv (.random (Oracle.law G)) G.corrupt win A =
    (Game.on (Oracle.law G) (start' W) (model W).answer fun f c => (fun b => decide b) <$> win f c).chance A := by
  rw [Model.adv, pr_lazy, chance_on]
  refine congrArg (fun p => (lazy (Oracle.law G) p (fun _ => none) true).toReal) ?_
  simp only [Model.game, Model.play, Hop.play, start', _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc]
theorem judged_eq' (f) (c : Config (layered W)) : (fun b => decide b) <$> forged f c = lifted (judged' c.log f) := by
  show _ <$> (lifted _ >>= _) = _
  simp only [judged', lifted, Hop.via_bind, Hop.via_map, _root_.map_bind, LawfulMonad.bind_assoc, Functor.map_map, pure_bind, map_pure]
  congr!
  exact congrArg Prog.ret (decide_eq_decide.2 Iff.rfl)
theorem serve_aside (K) (p : X α) : (aside' p).serve withKeys K = (·, K) <$> lifted (G := G) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inl (Sum.inl x))) (funext ih)
theorem serve_keys' (K : Keys G × Vault G) (l : List (Party G × Party G)) (h : ∀ p ∈ l, Open p) :
    Prog.serve withKeys (l.mapM fun p => (.ask (.key p) fun k => .ret (p, k) : Served G ((Party G × Party G) × Dig))) K =
      pure (l.map fun p => (p, K.1.1 p), K) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.mapM_cons]
    show Prog.serve withKeys (List.mapM _ l >>= _) K = _
    refine (Law.serve_bind ..).trans ?_
    rw [ih fun q m => h q (.tail _ m), if_neg fun u => shut_iff.1 u (h p (.head _))]; rfl
theorem serve_hedges (K : Keys G × Vault G) {n : ℕ} (e : Fin n → Party G) :
    Prog.serve withKeys (each n fun i => (.ask (.hedge (e i)) .ret : Served G Dig)) K = pure (fun i => if e i ∈ G.corrupt then K.1.2 (e i) else 0, K) := by
  induction n with
  | zero => exact congrArg (fun u => Prog.ret (u, K)) (funext fun i => i.elim0)
  | succ n ih =>
    show Prog.serve withKeys (each n _ >>= _) K = _
    refine (Law.serve_bind ..).trans ?_
    rw [ih fun i => e i.succ]
    exact congrArg (fun u => Prog.ret (u, K)) (funext fun i => by refine Fin.cases rfl (fun _ => rfl) i)
/-- The oracles and the vault, as machine i calls them. -/
def linked (i : Party G) : (x : Oracle G ⊕ Kem G) → Vault G → Prog (Oracle G) (Oracle.Ans G) (Two (Oracle.Ans G) Kem.Ans x × Vault G)
  | .inl z, u => .ask z fun y => .ret (y, u) | .inr x, u => x.serve (some i) u
theorem withKeys_wish (i : Party G) (x : Wish G) (K : Keys G × Vault G) : withKeys (.wish i x) K =
    (fun y => (y.1, K.1, y.2)) <$> (x.real i (fun j => K.1.1 (pairOf i j)) (K.1.2 i)).serve (linked i) K.2 := by
  rw [withKeys]; congr 2
theorem serve_wishes (K : Keys G) (i : Party G) (p : Acts G α) : ∀ z, (p.via fun w => (.ask (.wish i w) .ret : Served G _)).serve withKeys (K, z) =
    (fun y => (y.1, K, y.2)) <$> (p.via (Wish.real i (fun j => K.1 (pairOf i j)) (K.2 i))).serve (linked i) z := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun z => congrArg (Prog.draw q) (funext fun b => ih b z)
  | ask x k ih =>
    intro z
    show withKeys (.wish i x) (K, z) >>= _ = _ <$> Prog.serve _ (Wish.real i _ _ x >>= _) z
    rw [withKeys_wish, bind_map_left, serve_bind', _root_.map_bind]; exact congrArg _ (funext fun y => ih y.1 y.2)
theorem countable_oracle : ∀ z, Countable (Oracle.Ans G z) := fun z => by
  rcases z with (z | z) | z
  · cases z <;> infer_instance
  · rcases z with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> infer_instance
  · cases z <;> infer_instance
theorem opens_by (win : Goal (layered W) α) (same : ∀ (g : (z : Oracle G) → Oracle.Ans G z) f (c : Config (layered W)) (s : Seats W), c.log = s.log →
    (∀ i, (c.state i).2 = s.desk i) → fixed g ((fun b => decide b) <$> win f c) true ≤ fixed g (lifted (fin f s)) true) (A) :
    (model W).adv (.random (Oracle.law G)) G.corrupt win A ≤ (keyed G).chance ((worldBy W fin).run A) := by
  have := countable_oracle (G := G)
  rw [adv_eq' win A, keyed, world_on']
  refine on_le _ (fun _ c s => c.log = s.1.log ∧ c.state = (fun i => ((fun j => s.2.1.1 (pairOf i j), s.2.1.2 i), s.1.desk i)) ∧ c.shared = s.2.2)
    (fun g F F' h => ?_) (fun g x c s F F' e h => ?_) (fun g f c s e => ?_) A
  · have (K : Keys G × Vault G) : (opening' W).serve withKeys K = pure (((([], ()), fun i => if i ∈ G.corrupt then some ((fun j => K.1.1 (pairOf i j), K.1.2 i), {}) else none),
        ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩), K) := by
      rw [opening']
      refine (Law.serve_bind ..).trans ?_
      rw [serve_keys' K _ fun p m => (mem_opened.1 m).2]
      refine (Law.serve_bind ..).trans ?_
      rw [serve_hedges K fun i => i]
      refine congrArg (fun u => Prog.ret (((_, u), _), K)) (funext fun i => ?_)
      split_ifs with c
      · simp only [lookup_keys K.1.1 (pair_opened c _), Option.getD_some, if_pos c]
      · rfl
    simp only [this, start', Sessions.mean_map, Sessions.mean_bind, mean_ret, mean_sample, avg_pair]
    exact avg_le_avg fun K _ => avg_le_avg fun H _ => h _ _ _ ⟨rfl, rfl, rfl⟩
  · obtain ⟨w, st, z⟩ := c
    obtain ⟨⟨w', d⟩, K, z'⟩ := s
    obtain ⟨rfl, rfl, rfl⟩ : w = w' ∧ st = _ ∧ z = z' := e
    cases x with
    | oracle y => rcases y with (y | y) | y <;> exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl⟩).trans_eq (avg_pure ..).symm)
    | corrupt i =>
      rw [Model.answer, if_neg fun u => u.1]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl⟩).trans_eq (avg_pure ..).symm)
    | ideal c x =>
      rw [Model.answer, Law.nest, moving']
      by_cases u : ∀ i ∈ c, w.Corrupt i
      swap
      · rw [if_neg u, if_neg u]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl⟩).trans_eq (avg_pure ..).symm)
      rw [if_pos u, if_pos u]
      show avg (fixed g (_ <$> x.serve c z)) F ≤ avg (fixed g (_ <$> ((_ <$> x.serve c z) >>= _))) F'
      rw [bind_map_left]
      simp only [Sessions.mean_map, Sessions.mean_bind]
      exact avg_le_avg fun y _ => (h _ _ (⟨w, d⟩, K, y.2) ⟨rfl, rfl, rfl⟩).trans_eq
        (avg_pure ((some y.1, (⟨w, d⟩ : Seats W)), K, y.2) fun a => F' (a.1.1, a.1.2, a.2)).symm
    | step i run x =>
      rw [Model.answer, Law.nest, moving']
      by_cases u : ¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
      swap
      · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.2⟩]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, rfl, rfl⟩).trans_eq (avg_pure ..).symm)
      rw [if_pos u, if_pos ⟨u.1, trivial, u.2⟩]
      refine (avg_bind ..).trans_le (le_of_eq_of_le (avg_pure ..) ?_)
      have e : (layered W).link w.Corrupt i = linked i := funext fun y => funext fun u => by cases y <;> rfl
      show avg (fixed g (Prog.serve ((layered W).link w.Corrupt i) (_ <$> Prog.via _ _) z >>= _)) F ≤ avg (fixed g (_ <$> Prog.serve withKeys (_ <$> _) (K, z))) F'
      rw [e, serve_map', serve_map', serve_wishes]
      simp only [Sessions.mean_map, Sessions.mean_bind]
      refine avg_le_avg fun y _ => (avg_pure ..).trans_le (h _ _ _ ⟨rfl, funext fun j => ?_, rfl⟩)
      by_cases e : j = i
      · subst e; simp only [update_self]
      · simp only [update_of_ne e]; exact @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ _
  · rw [serve_aside, bind_map_left]
    exact (same g f c s.1 e.1 fun i => congrArg (fun u => (u i).2) e.2.1).trans_eq (congrArg (fun p => fixed g p true) (bind_pure _).symm)
theorem opens : Opens := fun G W A => opens_by forged (fun g f c s e _ => by rw [judged_eq', e]) A
end MoulinMajority.Sealed.OnBytes.ChosenMoves
