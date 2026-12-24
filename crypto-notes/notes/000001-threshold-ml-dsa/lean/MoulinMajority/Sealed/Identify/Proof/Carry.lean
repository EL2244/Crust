import MoulinMajority.Sealed.Identify.Proof.CarryEnd
import MoulinMajority.Sealed.Identify.Proof.CarryReports
import MoulinMajority.Sealed.Proof.Secret
/-! # The chain carries the event on honest points to the game over ideal channels -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (Room types)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}

def keptKeys (D : Form G V) : Pick D α (List KeyInfo) := fun _ _ b => b.log.pub.1
abbrev Under' (G : Setup) := Prog (Move G ⊕ Cell G) (Two Move.Reply Cell.Ans)
abbrev floor (G : Setup) := Hop.under (Q' := Move G) (Cell.Ans (G := G)) Sessions.core
theorem fixed_second' (g : (z : Cell G ⊕ Ora) → Below G z) (p : X β) : fixed g (second p) = fixed (fun z => g (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact ih _
theorem told_serve (g : (z : Cell G ⊕ Ora) → Below G z) (p : Under' G β) (z : GameState G) : Linking.Mch.At g (fun r => z.2.reports ⊆ r.2.2.reports) (p.serve (floor G) z) := by
  induction p generalizing z with
  | ret a => exact at_pure (List.Subset.refl _)
  | draw q k ih => exact fun r m => let ⟨b, _, v⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b z r v
  | ask x k ih =>
    refine at_bind (P := fun r => z.2.reports ⊆ r.2.2.reports) ?_ fun r u => (ih r.1 r.2).mono fun _ v => List.Subset.trans u v
    rcases x with x | c
    · intro r m
      rw [show floor G (.inl x) z = second (Sessions.core x z) from rfl, fixed_second'] at m
      exact told_step x (y := r.1) (z' := r.2) m
    · exact fun r m => by rewrite [(PMF.mem_support_pure_iff ..).1 m]; exact List.Subset.refl _
theorem front_pub (x) (b : Books D) : Pay (fun _ => 0) (front x b) 0 fun r => r.2.log.pub = b.log.pub := by
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact .map _ ((Pay.free _).mono le_rfl fun _ _ => rfl)
  · exact .map _ ((Pay.free _).mono le_rfl fun _ _ => rfl)
  · rw [front]; split_ifs
    exacts [.map _ ((Pay.free _).mono le_rfl fun _ _ => rfl), .ret rfl]
  · exact .ret rfl
  · exact x.elim
theorem serve_moves (p : Sessions.Moves G β) (u : Shelf G) (z : GameState G) : ((p.via (Sealed.move ·) : Calls G β).serve route u).serve (floor G) z =
    (fun r => ((r.1, u), r.2)) <$> second (p.serve Sessions.core z) := by
  induction p generalizing z with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b z)
  | ask x k ih =>
    show second (Sessions.core x z) >>= _ = _ <$> second (Sessions.core x z >>= _)
    rw [second, second, Common.via_bind, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem serve_look (k : (OnlineMove.look (G := G)).Reply → Calls G β) (u : Shelf G) (z : GameState G) :
    ((Sealed.move (.online .look) >>= k).serve route u).serve (floor G) z = ((k (z.2.tags, z.2.runs.map (·.log.head?.elim .other (·.1.step)),
      z.2.stored.map fun y => (y.1, y.2.1))).serve route u).serve (floor G) z := rfl
/-- Each kept key has a report. -/
def Told (s : (Books D × Shelf G) × GameState G) : Prop := ∀ key ∈ s.1.1.log.pub.1, ∃ j, (j, key) ∈ s.2.2.reports
theorem told_first (rep : Reported D) (g : (z : Cell G ⊕ Ora) → Below G z) : Linking.Mch.At g (fun r => ∀ key ∈ r.1.1.2.log.pub.1, ∃ j, (j, key) ∈ r.2.2.reports)
    (((first D).serve route {}).serve (floor G) GameState.init) := by
  rw [first, Settle.serve_then, Settle.serve_then, serve_moves, bind_map_left]
  refine at_bind (P := fun y => ∀ x ∈ y.2.2.stored, y.1.2 x.2.1 → ∃ j, (j, x.2.1) ∈ y.2.2.reports) (fun y m => rep _ y (by rwa [fixed_second'] at m)) fun ⟨⟨v, keep⟩, z⟩ u => ?_
  intro r m
  have grow := told_serve g _ z r m
  have pub : r.1.1.2.log.pub.1 = ((z.2.stored.map fun y => (y.1, y.2.1)).filter (keep ·.2)).map (·.2) := by
    refine Pay.support (w := fun _ => 0) (n := 0) (P := fun r : ((Start D × Books D) × Shelf G) × GameState G =>
      r.1.1.2.log.pub.1 = ((z.2.stored.map fun y => (y.1, y.2.1)).filter (keep ·.2)).map (·.2)) ?_ g r m
    dsimp only
    rw [serve_look]
    refine Pay.serve (w := fun _ => 0) (P := fun r : (Start D × Books D) × Shelf G => r.1.2.log.pub.1 = _) (Pay.serve (w := fun _ => 0)
      (P := fun r : Start D × Books D => r.2.log.pub.1 = _) ?_ (fun _ _ => Pay.free _) _) (fun _ _ => Pay.free _) _
    exact Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => Pay.bind (n := 0) (m := 0) (Pay.free _) fun _ _ => .ret rfl
  intro key mk
  rw [pub] at mk
  simp only [List.mem_map, List.mem_filter] at mk
  obtain ⟨_, ⟨⟨y, my, rfl⟩, ky⟩, rfl⟩ := mk
  exact (u y my ky).imp fun _ v => grow v
theorem told_start (rep : Reported D) (g : (z : Cell G ⊕ Ora) → Below G z) : Linking.Mch.At g (fun y : Start D × (Books D × Shelf G) × GameState G => Told y.2)
    ((fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> (first D).serve route {}).serve (floor G) GameState.init) := by
  rw [Common.serve_map]; exact at_map (at_map (told_first rep g))
theorem told_host (g : (z : Cell G ⊕ Ora) → Below G z) (x) (s : (Books D × Shelf G) × GameState G) (t : Told s) :
    Linking.Mch.At g (fun y : Threshold.Move.Reply x × (Books D × Shelf G) × GameState G => Told y.2) ((fun r => (r.1.1, r.1.2, r.2)) <$>
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (front x s.1.1).serve route s.1.2).serve (floor G) s.2) := by
  have b : Pay (fun _ => 0) ((fun r => (r.1.1, r.1.2, r.2)) <$> (front x s.1.1).serve route s.1.2) 0
      fun r : Threshold.Move.Reply x × Books D × Shelf G => r.2.1.log.pub = s.1.1.log.pub :=
    Pay.map _ ((front_pub x s.1.1).serve (w' := fun _ => 0) (fun _ _ => Pay.free _) _)
  exact at_map fun r m key mk => (t key ((b.serve (w' := fun _ => 0) (fun _ _ => Pay.free _) s.2).support g r m ▸ mk)).imp fun _ v => told_serve g _ _ r m v
theorem reported_le (rep : Reported D) (P : KeyInfo → State G → Prop) (A : Threshold.Adversary (layered D) α) :
    (game fun l s => pure (decide (∃ key ∈ l, P key s))).chance ((unlayerBy D (keptKeys D)).run A) ≤
      (game fun l s => pure (decide (∃ key ∈ l, P key s ∧ ∃ j, (j, key) ∈ s.reports))).chance ((unlayerBy D (keptKeys D)).run A) := by
  have : ∀ z : (unlayerBy D (keptKeys (α := α) D)).Z ⊕ Ora, Countable (Two (unlayerBy D (keptKeys (α := α) D)).V Ora.Ans z) := Core.countable_below (G := G)
  have := Core.countable_below (G := G)
  rw [game, game, comp_on, comp_on]
  refine on_le _ (fun _ s s' => s = s' ∧ Told s) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, told_start rep g y m⟩)
    (fun g x s s' F F' ⟨e, t⟩ h => e ▸ avg_le_avg fun y m => h _ _ _ ⟨rfl, told_host g x s t y m⟩) (fun g a s s' ⟨e, t⟩ => ?_) A
  subst e
  exact pure_le (a := ∃ key ∈ s.1.1.log.pub.1, P key s.2.2) (b := ∃ key ∈ s.1.1.log.pub.1, P key s.2.2 ∧ ∃ j, (j, key) ∈ s.2.2.reports)
    fun ⟨key, m, u⟩ => ⟨key, m, u, t key m⟩
def offLine : α → Seats D → X Bool := fun _ s => pure (decide ((Unlined s.log.pub.1 s.desk ∧ Budget s.log) ∧ Marked s.log s.desk))
def offBelow : List KeyInfo → State G → X Bool := fun l s => pure (decide (∃ key ∈ l, UnlinedAt key s))
theorem carries : Carries := fun below' G V α D A n₀ M₀ S₀ M v hG room rep grows hv hM => by
  intro c
  have k : Ends ((model D).adv (.random (Oracle.law G)) G.corrupt (fun _ g => pure (Unlined g.log.pub.1 (fun i => (g.state i).2) ∧ Budget g.log)) A)
      offLine (keptKeys D) offBelow A :=
    ⟨(marked_le (fun g => Unlined g.log.pub.1 (fun i => (g.state i).2) ∧ Budget g.log) A).trans (opens_by (fin := offLine) _ (fun g a c s e st => by
        have : s.desk = fun i => (c.state i).2 := funext fun i => (st i).2.symm
        exact pure_le (b := (Unlined s.log.pub.1 s.desk ∧ Budget s.log) ∧ Marked s.log s.desk) fun u => by rw [this, ← e]; exact u) A), guarded_by _ A,
      Core.books_by (fin := offLine) (pick := keptKeys D) (ver := offBelow) (fun o f s b => PMF.pure_apply_of_ne _ _ (by simp [b]))
        (fun o a w m J ap _ => pure_le (a := (Unlined w.S.log.pub.1 w.S.desk ∧ Budget w.S.log) ∧ Marked w.S.log w.S.desk) fun u => J.unlined hG ap u.1.1 u.1.2 u.2)
        Core.all_steps (fun _ _ h => h.mono (Nat.le_succ _)) hG room hM, Naming.names_by G _, game_by _ _ A⟩
  exact near_up (near_by (eight Core.toBooks) hG room ⟨grows.1, grows.2.1, fun n n' μ l p => (grows.2.2 n n' μ l p).1⟩
    (grows.2.2 _ _ _ le_rfl (by positivity)).2 hv hM k) le_rfl (add_le_add ((reported_le rep _ A).trans (below' G _ _ id hG)) le_rfl)
end MoulinMajority.Sealed.Identify
