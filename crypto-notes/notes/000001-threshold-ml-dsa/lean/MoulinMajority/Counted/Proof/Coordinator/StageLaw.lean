import MoulinMajority.Counted.Proof.Coordinator.Stage
open Common MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority MoulinMajority.Counted.Programs
variable {G : Setup} {α γ : Type} (b : Turn G)

theorem ite_bind {m : Type → Type 1} [Monad m] (P : Prop) (d : Decidable P) (x y : m α) (f : α → m γ) :
    @ite _ P d x y >>= f = @ite _ P d (x >>= f) (y >>= f) := by split_ifs <;> rfl
theorem three_bind {m : Type → Type 1} [Monad m] [LawfulMonad m] {P Q : Prop} {d : Decidable P} {d' : Decidable Q} {ι : Type} {x y z : m ι}
    {f : ι → m α} {g : ι → m γ} {u : α → m γ} (e : ∀ a, f a >>= u = g a) :
    (if P then (x >>= f) >>= u else if Q then (y >>= f) >>= u else (z >>= f) >>= u) = if P then x >>= g else if Q then y >>= g else z >>= g := by
  simp only [LawfulMonad.bind_assoc, e]
theorem elim_ite {ι : Type 1} (P : Prop) (d : Decidable P) (x y : α ⊕ γ) (f : α → ι) (g : γ → ι) :
    Sum.elim f g (@ite _ P d x y) = @ite _ P d (Sum.elim f g x) (Sum.elim f g y) := by split_ifs <;> rfl
theorem ite_same {ι : Type 1} {P : Prop} {d d' : Decidable P} {x y x' y' : ι} (e : P → x = x') (e' : ¬ P → y = y') :
    @ite _ P d x y = @ite _ P d' x' y' := by split_ifs with h; exacts [e h, e' h]
theorem post_entry (rid : Bytes) (o : Post G) (y : Ended G) : o.rest b rid y = (o.entry b rid y).rest := by
  rcases o with _ | _ <;> rcases y with _ | ⟨_ | _ | _, _⟩ <;> rfl
theorem late_map (S) (f : α → γ) (p : PostCommit G α) : ∀ l v x new opens c due, ByteBlame.coordAfterCommit S (f <$> p) l v x new opens c due =
    Sum.map id (fun y => (y.1.map f, y.2)) <$> ByteBlame.coordAfterCommit S p l v x new opens c due := by
  induction p with
  | done a =>
    intros; change ByteBlame.coordAfterCommit S (.done (f a)) _ _ _ _ _ _ _ = _
    simp only [ByteBlame.coordAfterCommit, _root_.map_bind, map_pure]; congr; funext y; split_ifs <;> rfl
  | fail =>
    intros; change ByteBlame.coordAfterCommit S .fail _ _ _ _ _ _ _ = _
    simp only [ByteBlame.coordAfterCommit, _root_.map_bind, map_pure]; congr; funext y; split_ifs <;> rfl
  | ask z k ih =>
    intros; change ByteBlame.coordAfterCommit S (.ask z fun r => f <$> k r) _ _ _ _ _ _ _ = _
    simp only [ByteBlame.coordAfterCommit, _root_.map_bind, ih]
  | send s k ih =>
    intros; change ByteBlame.coordAfterCommit S (.send s fun r l => f <$> k r l) _ _ _ _ _ _ _ = _
    simp only [ByteBlame.coordAfterCommit, _root_.map_bind, ih]
    congr; funext y
    split_ifs <;> try rfl
    all_goals split <;> simp
theorem gathered_eq (l v opens) (x : Hand G) (o : After G) {K : (Party G → Option Bytes) × At G → ByteBlame.Coordinator G (Out G)}
    (e : ∀ w a, K (w, a) = onLow (o.step b l w a) >>= Entry.rest) :
    ByteBlame.gather l v opens x.move >>= K = (Next.gather b l v opens x o).rest := by
  simp only [gather_eq, LawfulMonad.bind_assoc, pure_bind, e]; rfl
theorem late_at (rid o) (p : PostCommit G (Option ReadyBatch)) : ∀ l v (x : Hand G) new c due,
    ByteBlame.coordAfterCommit b.task.partyList p l v x.move new new c due >>= Post.rest b rid o = onLow (lateAt b rid o l v x new c due p) >>= Next.rest := by
  induction p with
  | done a =>
    intros; simp only [ByteBlame.coordAfterCommit, lateAt, onLow_pure, pure_bind, LawfulMonad.bind_assoc]
    refine gathered_eq b _ _ _ _ _ fun w a => ?_
    exact post_entry ..
  | fail =>
    intros; simp only [ByteBlame.coordAfterCommit, lateAt, onLow_pure, pure_bind, LawfulMonad.bind_assoc]
    refine gathered_eq b _ _ _ _ _ fun w a => ?_
    exact post_entry ..
  | ask z k ih =>
    intros; simp only [ByteBlame.coordAfterCommit, lateAt, onLow_bind, LawfulMonad.bind_assoc, ih, serveLow, oracles_eq, bind_map_left]
  | send s k ih =>
    intro l v x new c due
    simp only [lateAt, onLow_pure, pure_bind]
    rw [show ByteBlame.coordAfterCommit b.task.partyList (.send s k) l v x.move new new c due = ByteBlame.coordAfterCommit b.task.partyList (.send { s with step := .other } k)
      (alive l s.step) v x.move new new c due from by obtain ⟨_, _, _, _, st⟩ := s; cases st <;> rw [ByteBlame.coordAfterCommit, ByteBlame.coordAfterCommit] <;> rfl]
    generalize alive l s.step = l
    rw [ByteBlame.coordAfterCommit, LawfulMonad.bind_assoc]
    refine gathered_eq b _ _ _ _ _ fun w a => ?_
    have e₁ : ∀ P m, points l P m = fun j => if P then (m j).toCoordinator else (m j).values fun f => some (f.entry l.task j) := fun _ _ => rfl
    have e₂ : messages l w = fun j => ((w j).bind fun a => ByteBlame.parts l j a).getD [] := rfl
    simp only [After.step, flightStep, tested', e₁, heard, e₂, _root_.Cost.ite_classical, elim_ite, onLow_ite, ite_bind]
    refine ite_same (fun _ => post_entry ..) fun _ => ite_same (fun _ => post_entry ..) fun _ => ?_
    generalize @ite (Option (ℕ → Vals)) _ (propDecidable _) _ _ = o
    cases o
    · exact post_entry ..
    · simp only [Option.elim, Sum.elim_inr, onLow_ite, ite_bind, onLow_map, ← taking_eq, bind_map_left, LawfulMonad.bind_assoc]
      exact ite_same (fun _ => post_entry ..) fun _ => bind_congr fun x => by simp only [Entry.rest]; congr
theorem ending_at (l h c) : (ByteBlame.RoundLog.discloseAndReplay l h c >>= fun y => b.over (some y) false []) = (endingAt b l h c).rest := by
  rw [Ending.ending_eq, LawfulMonad.bind_assoc]
  exact gathered_eq b l {} false (.stop c) (.ending h) fun w a => by simp only [After.step, onLow_map, bind_map_left]; rfl
theorem early_fly (task s k l h v r c) : ByteBlame.coordBeforeCommit b.c.a.key task (.send s k) l h v r c >>= b.locked =
    (Next.gather b l v (l.n = 0) (if l.n = 0 then .start task else .reply c v) (.early task s k h r c)).rest := by
  rw [ByteBlame.coordBeforeCommit, LawfulMonad.bind_assoc, show (fun j => if l.n = 0 then ByteMove.start j task else .reply (c j) v.common (v.own j)) =
    (if l.n = 0 then Hand.start task else .reply c v).move from by split_ifs <;> rfl]
  refine gathered_eq b _ _ _ _ _ fun w a => ?_
  simp only [After.step, earlyStep]
  rw [onLow_ite, ite_bind (heard l w).1.Nonempty]
  refine (ite_bind ..).trans (ite_same (fun _ => rfl) fun _ => ?_)
  rw [onLow_bind, ← word_eq, LawfulMonad.bind_assoc, ite_bind, ite_bind, ite_bind, ite_bind]
  refine three_bind fun word => ?_
  rw [onLow_bind, ← taking_eq, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine bind_congr fun x => ?_
  rw [onLow_ite, ite_bind, ite_bind, ite_bind]
  refine ite_same (fun _ => ?_) fun _ => ?_
  · rw [LawfulMonad.bind_assoc]; rfl
  rw [onLow_ite, ite_bind]
  refine ite_same (fun _ => ?_) fun _ => rfl
  rw [onLow_bind, ← Ending.seedNames_eq, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  refine bind_congr fun names => ?_
  rw [onLow_ite, ite_bind, ite_bind, onLow_map, ← Ending.seedDithers_eq, bind_map_left, LawfulMonad.bind_assoc]
  refine ite_same (fun _ => rfl) fun _ => bind_congr fun d => ?_
  rw [ite_bind, apply_ite Entry.rest, LawfulMonad.bind_assoc]
  rfl
theorem opens_eq : (ByteBlame.batch b.c.a b.S b.i b.size b.n >>= fun y => b.over y.1 y.2.1 y.2.2) = onLow b.opens >>= Entry.rest := by
  simp only [ByteBlame.batch, Turn.opens, keyLow, onLow_map, onLow_bind, bind_map_left, LawfulMonad.bind_assoc, oracles_eq, hashAt_eq, Entry.rest]
  refine bind_congr fun A => bind_congr fun x => bind_congr fun y => bind_congr fun e => ?_
  rcases e with y | ⟨κ, l, h, c⟩
  · rfl
  · simp only [Turn.locked, loads, Start.flow, late_map, bind_map_left, LawfulMonad.bind_assoc]
    refine bind_congr fun y => ?_
    conv_rhs => rw [show l.sid = (b.passed l).sid from by unfold Turn.passed; split_ifs <;> rfl]
    rcases y with y | ⟨_ | p, l, c⟩ <;> rfl
theorem life_at (c : Life G) (n p) : c.rest n p = (lifeAt c n p).rest := by
  cases n
  · simp [Life.rest, ByteBlame.lifetime, lifeAt, Stage.rest]
  · simp only [Life.rest, ByteBlame.lifetime, lifeAt, Stage.rest, Stage.view, Stage.mark, Stage.step, _root_.map_bind]
    refine bind_congr fun a => ?_
    rcases p.pick c.a.key.committee a.search with ⟨q, _ | _ | ⟨i, S⟩⟩
    any_goals exact (map_pure ..).trans (by simp only [List.append_nil]; rfl)
    refine Eq.trans ?_ (opens_eq ⟨c, _, q, i, S⟩)
    simp only [_root_.map_bind, Turn.over, Life.rest, Turn.life, List.append_assoc, map_pure]
    simp only [← bind_pure_comp]; rfl
theorem waves_at (rid l c n p s) : b.waves rid l c (n + 1) p s = (Stage.wave b rid l c n p s).rest := by
  simp only [Turn.waves, ByteBlame.signingSessions, Stage.rest, Stage.view, Stage.mark, Stage.step, LawfulMonad.bind_assoc]
  refine bind_congr fun a => ?_
  change _ = onLow _ >>= Entry.rest
  rw [show a.request.filter (Opens p ·) = a.request.filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none from by
    congr; funext; unfold Opens; congr]
  generalize Option.filter _ a.request = o
  rcases o with _ | ⟨ts, m⟩
  · rfl
  · simp only [Option.elim, waveStep, onLow_map, bind_map_left, LawfulMonad.bind_assoc, hashAt_eq, Entry.rest, Start.flow, late_map]
    refine bind_congr fun d => bind_congr fun y => ?_
    rcases y with y | y
    · rfl
    · exact LawfulMonad.bind_assoc ..
theorem enter_eq (e : Entry G) : e.rest = onLow e.enter >>= Next.rest := by
  cases e with
  | shut b y s r => exact life_at ..
  | early b task p l h v r c =>
    cases p with
    | send s k => exact early_fly ..
    | done κ => exact late_at b l.sid .loading _ (b.passed l) _ (.reply c _) false c none
    | fail => exact (bind_map_left ..).trans (ending_at ..)
    | ask x => exact x.elim
  | ending b l h c => exact ending_at ..
  | late b rid o p l v x new c due => exact late_at ..
  | life c n p => exact life_at ..
  | done o => rfl
  | waves b rid l c n p s => cases n; exacts [life_at .., waves_at ..]
  | asks b rid l c n p s => rfl
end MoulinMajority.Counted.Cheaters.Coordinator
