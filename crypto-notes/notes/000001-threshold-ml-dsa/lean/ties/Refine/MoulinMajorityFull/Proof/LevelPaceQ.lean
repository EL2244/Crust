import Refine.MoulinMajorityFull.Proof.CoordinatorClaim
import MoulinMajority.Proof.KemSeedCount
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Asks
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.KemSeed (calls_bind_le)
universe u
variable {G : Setup} {α β S O : Type} {m : Type → Type u} {a b n : ℕ}

def question : ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G) → Bool | .inr (some _) => true | _ => false
structure AtCoordinator (p : ByteBlame.Coordinator G α) (n : ℕ) : Prop where (le : ∀ s, Law.Calls question (p.run s) n)
def AtHost (p : Host G α) (n : ℕ) : Prop := AtCoordinator p.run n
theorem AtCoordinator.bind {p : ByteBlame.Coordinator G α} {f : α → ByteBlame.Coordinator G β} (h : AtCoordinator p a) (u : ∀ x, AtCoordinator (f x) b) : AtCoordinator (p >>= f) (a + b) :=
  ⟨fun s => calls_bind_le (h.le s) (fun x => by rw [Nat.add_sub_cancel_left]; exact (u x.1).le x.2) (Nat.le_add_right ..)⟩
theorem AtCoordinator.mono {p : ByteBlame.Coordinator G α} (h : AtCoordinator p a) (l : a ≤ b) : AtCoordinator p b := ⟨fun s => Law.calls_mono (h.le s) l⟩
theorem coordinator_pure (x : α) : AtCoordinator (pure x : ByteBlame.Coordinator G α) n := ⟨fun _ => trivial⟩
theorem coordinator_move (x : ByteMove G) : AtCoordinator (ByteBlame.move x) 0 := ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem coordinator_count : AtCoordinator (count (G := G)) 0 := ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem coordinator_hear (v) : AtCoordinator (ByteBlame.askCorrupt (G := G) v) 1 := ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem coordinator_modify (f) : AtCoordinator (modify f : ByteBlame.Coordinator G Unit) 0 := ⟨fun _ => trivial⟩
theorem coordinator_drawn (k) : AtCoordinator (ByteBlame.drawn (G := G) k) 0 := ⟨fun _ _ _ => trivial⟩
theorem coordinator_hash (w y) : AtCoordinator (ByteBlame.hashAt (G := G) w y) 0 := ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem coordinator_each : ∀ (k : ℕ) (f : Fin k → ByteBlame.Coordinator G α), (∀ i, AtCoordinator (f i) 0) → AtCoordinator (each k f) 0
  | 0, _, _ => coordinator_pure _
  | k + 1, f, h => by rw [each]; exact (h 0).bind (b := 0) fun _ => (coordinator_each k _ fun i => h i.succ).bind (b := 0) fun _ => coordinator_pure _
theorem coordinator_gather (l : Link G) (v opens x) : AtCoordinator (ByteBlame.gather l v opens x) 1 := by
  unfold ByteBlame.gather
  refine AtCoordinator.bind (a := 0) (b := 1) (coordinator_each _ _ fun j => ?_) fun _ => (coordinator_hear _).bind (b := 0) fun _ => (coordinator_modify _).bind (b := 0) fun _ => coordinator_pure _
  split_ifs
  · refine coordinator_count.bind (b := 0) fun _ => ?_
    have rest (w : Option Bytes) (c : ℕ) : AtCoordinator (do
        let c' ← count (G := G); modify fun s => (s.1 ++ List.Ico c c', s.2); pure (w, c)) 0 :=
      coordinator_count.bind (b := 0) fun _ => (coordinator_modify _).bind (b := 0) fun _ => coordinator_pure _
    dsimp only
    split <;> first | exact (coordinator_move _).bind (b := 0) fun _ => rest _ _ | exact (coordinator_pure (n := 0) _).bind (b := 0) fun _ => rest _ _
  · exact coordinator_pure _
theorem AtHost.bind {p : Host G α} {f : α → Host G β} (h : AtHost p a) (u : ∀ x, AtHost (f x) b) : AtHost (p >>= f) (a + b) :=
  AtCoordinator.bind h fun x => by cases x; exacts [coordinator_pure _, u _]
theorem AtHost.mono {p : Host G α} (h : AtHost p a) (l : a ≤ b) : AtHost p b := AtCoordinator.mono h l
theorem AtHost.then {p : Host G α} {f : α → Host G β} (h : AtHost p 0) (u : ∀ x, AtHost (f x) b) : AtHost (p >>= f) b :=
  (h.bind u).mono (by omega)
theorem host_pure (x : α) : AtHost (pure x : Host G α) n := coordinator_pure _
theorem host_throw (e : Quit) : AtHost (throw e : Host G α) n := coordinator_pure _
theorem AtHost.map {p : Host G α} (f : α → β) (h : AtHost p a) : AtHost (f <$> p) a := by
  rw [map_eq_pure_bind]; exact h.bind (b := 0) fun _ => host_pure _
theorem host_game {p : ByteBlame.Coordinator G α} (h : AtCoordinator p a) : AtHost (game p) a := by
  show AtCoordinator (Except.ok <$> p) a
  rw [map_eq_pure_bind]; exact h.bind (b := 0) fun _ => coordinator_pure _
theorem elim_le (o : Option β) {p : Host G α} {f : β → Host G α} (h : AtHost p a) (u : ∀ x, AtHost (f x) a) : AtHost (o.elim p f) a := by
  cases o; exacts [h, u _]
theorem ite_le {c : Prop} [Decidable c] {p q : Host G α} (h : AtHost p a) (u : AtHost q a) : AtHost (if c then p else q) a := by
  split_ifs; exacts [h, u]
theorem play_quiet : ∀ p : Orc α, Law.Calls question (Orc.play (G := G) p) 0
  | .ret _ => trivial
  | .draw _ k => play_quiet (k _)
  | .ask (.inl _) k | .ask (.inr _) k => ⟨le_rfl, fun y => play_quiet (k y)⟩
theorem model_quiet (p : Mo α) : AtHost (ofModel p : Host G α) 0 :=
  (host_game ⟨fun _ => Law.calls_map.2 (play_quiet _)⟩).then fun y => by cases y; exacts [host_throw _, host_pure _]
variable {lift : {α : Type} → m α → Host G α} (hl : ∀ {α} (p : m α), AtHost (lift p) 0) (t : MoulinMajority.Task G) (i : Party G)
include hl
theorem feed_quiet (call : S → ℕ → Bytes → m (α × S)) : ∀ l s, AtHost (feed lift call l s) 0
  | [], _ => host_pure _
  | (_, _) :: l, _ => (hl _).then fun _ => (feed_quiet call l _).then fun _ => host_pure _
omit hl in
theorem words_one (v opens x) : AtHost (words t i v opens x) 1 :=
  (host_game (coordinator_gather ..)).bind (b := 0) fun _ => by dsimp only; split_ifs; exacts [host_throw _, host_pure _]
theorem ended_one (C : Calls m S O) (s c) : AtHost (ended lift t i C s c) 1 := by
  unfold ended
  refine (hl _).then fun b => ?_
  dsimp only
  split_ifs
  · exact (words_one t i ..).bind (b := 0) fun _ => ((feed_quiet hl _ _ _).map _).then fun _ => (hl _).map _
  · exact ((host_pure _).then fun _ => (hl _).map _).mono (Nat.zero_le _)
theorem rounds_le (C : Calls m S O) : ∀ k s v x opens c past, AtHost (rounds lift t i C k s v x opens c past) (k + 1)
  | 0, _, _, _, _, _, _ => host_throw _
  | k + 1, s, v, x, opens, c, past => by
    rw [rounds, Nat.add_comm (k + 1)]
    refine (hl _).then fun _ => (words_one _ i _ _ _).bind fun _ => ?_
    dsimp only
    split_ifs <;> first | exact host_throw _ | skip
    all_goals
      refine (feed_quiet hl _ _ _).then fun _ => (feed_quiet hl _ _ _).then fun _ => ?_
      unfold onward
      split
      · refine (hl _).then fun _ => ?_
        dsimp only
        repeat' split
        all_goals first | exact host_throw _ | exact host_pure _ | exact rounds_le C k ..
      · exact ((ended_one hl _ i ..).map _).mono (by omega)
variable (C : Code G m)
theorem closing_one (r v c) : AtHost (closing lift t i C r v c) 1 :=
  (words_one t.afterCommit i _ _ _).bind (b := 0) fun _ => (feed_quiet hl _ _ _).then fun _ => by dsimp only; split_ifs <;> first | exact host_throw _ | exact host_pure _
theorem phases_le (c) : ∀ k r signed, AtHost (signingSessions lift t i C c k r signed) (10 * k)
  | 0, _, _ => host_pure _
  | k + 1, r, signed => by
    rw [signingSessions, show 10 * (k + 1) = 1 + (7 + (1 + (1 + 10 * k))) by omega]
    refine (host_game (coordinator_hear _)).bind fun _ => ?_
    split
    swap; · exact host_pure _
    refine (hl _).then fun _ => ?_
    split_ifs
    swap; · exact host_throw _
    refine (hl _).then fun _ => ?_
    split
    swap; · exact host_throw _
    refine (rounds_le hl t.afterCommit i _ 6 ..).bind fun _ => ?_
    split
    split
    swap; · exact host_pure _
    refine AtHost.bind (elim_le _ (host_pure _) fun _ => closing_one hl t i ..) fun _ => ?_
    dsimp only
    split_ifs
    · exact host_pure _
    · exact (host_game (coordinator_hear _)).bind fun _ => phases_le c k ..
theorem batch_le (a files S K k) : AtHost (batch lift i C a files S K k) (22 + 10 * k) := by
  unfold batch
  dsimp only
  refine ite_le (host_throw _) ?_
  refine (host_game (coordinator_drawn _)).then fun _ => (host_game (coordinator_drawn _)).then fun _ => (hl _).then fun _ => ?_
  split
  swap; · exact host_throw _
  refine ((rounds_le hl _ i _ 20 ..).bind (b := 1 + 10 * k + 0) fun y => AtHost.bind ?_ fun _ => ?_).mono (by omega)
  · unfold beyond
    split
    exacts [host_pure _, host_throw _, (closing_one hl _ i ..).bind fun _ => by dsimp only; split_ifs; exacts [host_pure _, phases_le hl _ i ..]]
  · exact ite_le ((host_pure _).then fun _ => host_pure _) (((host_game (coordinator_hash _ _)).map _).then fun _ => host_pure _)
theorem life_le (a files) : ∀ k p, AtHost (lifetime lift C (fun _ _ _ => throw Quit.broke) a files k p) (k * (23 + 10 * k))
  | 0, _ => host_pure _
  | k + 1, p => by
    rw [lifetime]
    refine ((host_game (coordinator_hear _)).bind (b := 22 + 10 * k + k * (23 + 10 * k)) fun _ => ?_).mono (by nlinarith)
    unfold round
    refine (hl _).then fun _ => ?_
    dsimp only
    split_ifs <;> first | exact host_throw _ | skip
    split
    swap; · exact host_pure _
    refine (hl _).then fun _ => ite_le (host_throw _) ?_
    refine (batch_le hl _ C ..).bind fun y => ?_
    have rest (z : List (List (Party G) × Told)) (q) : AtHost (do
        let q ← y.1.elim (pure q) fun z => lift (C.note q z)
        let (p', l, r') ← lifetime lift C (fun _ _ _ => throw Quit.broke) a files k q
        pure (p', z ++ l, y.2.2 ++ r')) (k * (23 + 10 * k)) :=
      AtHost.then (by cases y.1; exacts [host_pure _, hl _]) fun _ => (life_le a files k _).bind (b := 0) fun _ => host_pure _
    split_ifs
    exacts [(hl _).then (rest _), (host_pure _).then (rest _)]
omit hl in
theorem questions (k : Kit G) (n : ℕ) : Law.Calls question (modelled k n) (32 * (n + 1) ^ 2) := by
  refine AtCoordinator.le (?_ : AtHost _ _) _
  refine AtHost.mono (a := 1 + n * (23 + 10 * n)) ?_ (by nlinarith)
  unfold drive
  refine (host_game (coordinator_hear _)).bind fun _ => ?_
  split
  swap; · exact host_throw _
  refine (host_game (coordinator_hash _ _)).then fun _ => ?_
  split_ifs <;> first | exact host_throw _ | exact (model_quiet _).then fun _ => (life_le model_quiet ..).map _
end Refine.MoulinMajorityFull.Coordinator.Asks
