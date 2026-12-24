-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.HandShift`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.Settle
import MoulinMajority.Adaptive.Static.Proof.Simulation.ShapeDigest
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call)
variable {G : Setup} (g : Oracles) (ε ε' : ℕ → Vals) (w : World G) (s : State G)

def bump (t : Task G) (j : Party G) (e : Vals) : OutputShares := Pi.single .checkCoin (vanishing t.committee j • e)
def lump (t : Task G) (j : Party G) (e : Vals) : OutputShares := if j ∈ t.parties then bump t j e else 0
def shiftW : World G := { w with committed := w.committed.mapIdx fun n y => (y.1, y.2 + fun j => bump y.1.1 j (ε n)) }
def shiftRun (a : OnlineRun G) : OnlineRun G := { a with own := (a.own.1, a.own.2 + lump a.transcript.task a.party (ε a.own.1)) }
def shiftS : State G := { s with runs := s.runs.map (shiftRun ε) }
theorem bump_zero (t : Task G) (j : Party G) : bump t j 0 = 0 := by simp [bump]
theorem lump_zero (t : Task G) (j : Party G) : lump t j 0 = 0 := by simp [lump, bump]
theorem bump_add (t : Task G) (j : Party G) (e e' : Vals) : bump t j (e + e') = bump t j e + bump t j e' := by
  simp [bump, Pi.single_add]
theorem lump_add (t : Task G) (j : Party G) (e e' : Vals) : lump t j (e + e') = lump t j e + lump t j e' := by
  unfold lump; split_ifs <;> simp [bump_add]
theorem lump_ne (t : Task G) (j : Party G) (e : Vals) (o : OutputShares) {x : Output} (h : x ≠ .checkCoin) : (o + lump t j e) x = o x := by
  unfold lump bump; split_ifs <;> simp [h]
theorem shiftW_add : shiftW (ε + ε') w = shiftW ε' (shiftW ε w) := by
  simp only [shiftW, List.mapIdx_mapIdx, World.mk.injEq, true_and]
  congr 1; funext n y
  refine Prod.ext rfl (funext fun j => ?_)
  simp [bump_add, add_assoc]
theorem shiftS_add : shiftS (ε + ε') s = shiftS ε' (shiftS ε s) := by
  simp only [shiftS, List.map_map, State.mk.injEq, and_true]
  congr 1; funext a
  simp [shiftRun, lump_add, add_assoc]
theorem shiftW_get (n : ℕ) : (shiftW ε w).committed[n]? = w.committed[n]?.map fun y => (y.1, y.2 + fun j => bump y.1.1 j (ε n)) :=
  List.getElem?_mapIdx ..
theorem shiftW_rids : (shiftW ε w).committed.map (·.1) = w.committed.map (·.1) :=
  List.ext_getElem? fun n => by rw [List.getElem?_map, List.getElem?_map, shiftW_get]; cases w.committed[n]? <;> rfl
theorem shiftW_of (n : ℕ) : (shiftW ε w).of n = w.of n := by
  have e (w : World G) : w.of n = ((w.committed.map (·.1)).take n).countP (·.1 matches .keygen _) := by
    rw [← List.map_take, List.countP_map]; rfl
  rw [e, e, shiftW_rids]
theorem shiftW_with {I : SessionId G} {v : Party G → OutputShares} :
    shiftW ε (w.with I v) = (shiftW ε w).with I (v + fun j => bump I.1 j (ε w.committed.length)) := by
  simp [shiftW, World.with, List.mapIdx_concat]

theorem called_shift {β : Type} {a a' : OnlineRun G} (p : PostCommit G β) (seat : a'.party = a.party) (dg : a'.transcript = a.transcript)
    (h : ∀ key share, Ask.store key share ∈ p.asks g → share a'.own.2 = share a.own.2) :
    (shiftS ε s).called g a' p = shiftS ε (s.called g a p) := by
  unfold State.called
  generalize p.asks g = l at h
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    have e : (shiftS ε s).did g a' x = shiftS ε (s.did g a x) := by
      cases x with
      | store key share => simp only [State.did, seat, h key share List.mem_cons_self]; rfl
      | spend key A m => simp only [State.did, dg]; rfl
      | report key => simp only [State.did, seat]; rfl
      | _ => rfl
    rw [List.foldl_cons, List.foldl_cons, e]
    exact ih _ fun key share hx => h key share (List.mem_cons_of_mem _ hx)
def Blind (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) : Prop :=
  (∀ key share, Ask.store key share ∈ p.asks g → share (shiftRun ε a).own.2 = share a.own.2) ∧
    ∀ f k, p.head g = .send f k → f.body (shiftRun ε a).own.2 = f.body a.own.2
theorem blind_of {a : OnlineRun G} (h : lump a.transcript.task a.party (ε a.own.1) = 0) (p) : Blind g ε a p := by
  have : (shiftRun ε a).own.2 = a.own.2 := by simp [shiftRun, h]
  exact ⟨fun _ _ _ => by rw [this], fun _ _ _ => by rw [this]⟩
theorem blind_fail (a : OnlineRun G) : Blind g ε a .fail := ⟨nofun, nofun⟩
theorem ends_shift {c : ℕ} {a : OnlineRun G} {p} (h : Blind g ε a p) :
    (shiftS ε s).ends g c (shiftRun ε a) p = ((s.ends g c a p).1, shiftS ε (s.ends g c a p).2) := by
  unfold State.ends
  rw [called_shift g ε s (a := a) (a' := shiftRun ε a) p rfl rfl h.1]
  rcases e : p.head g with b | _ | ⟨f, k⟩ | _
  · refine Prod.ext rfl ?_
    simp only [shiftS, State.mk.injEq, and_true]
    refine List.ext_getElem? fun n => ?_
    simp only [List.getElem?_modify, List.getElem?_map]
    cases (s.called g a p).runs[n]? with
    | none => rfl
    | some x => by_cases hc : c = n <;> simp [hc, shiftRun]
  · rfl
  · simp only [State.sends, h.2 f k e, shiftS, List.map_set]; rfl
  · rfl
theorem foldl_tags (a : OnlineRun G) : ∀ (l : List Ask) (s : State G), (l.foldl (State.did g a) s).tags = s.tags
  | [], _ => rfl
  | x :: l, s => (foldl_tags a l _).trans (by cases x <;> rfl)
theorem ends_tags (c : ℕ) (a : OnlineRun G) (p) : (s.ends g c a p).2.tags = s.tags ∨
    ∃ f k, p.head g = .send f k ∧ a.party ∈ f.echo ∧ (s.ends g c a p).2.tags = (a.party, a.transcript, (f.body a.own.2).entry) :: s.tags := by
  have e : (s.called g a p).tags = s.tags := foldl_tags g a _ s
  unfold State.ends
  rcases p.head g with b | _ | ⟨f, k⟩ | _
  exacts [.inl e, .inl e, by
    by_cases h : a.party ∈ f.echo
    · exact .inr ⟨f, k, rfl, h, by simp only [State.sends, Run.send, if_pos h, e]⟩
    · exact .inl (by simp only [State.sends, Run.send, if_neg h, e]), .inl e]

def heard (a : OnlineRun G) (r : Broadcast G) : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
def nextOf (c : ℕ) (r : Broadcast G) (p : Private G) : Response G × State G := match s.runs[c]? with
  | none => (.quiet, s)
  | some a => match a.take s.tags (fun _ => False) r p with
    | none => (.quiet, s)
    | some y => let s' := { s with runs := s.runs.set c (heard a r) }; y.elim (·, s') (s'.ends g c (heard a r))
def waveRun (a : OnlineRun G) (ts : List ℕ) (msg : Bytes) : OnlineRun G :=
  ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
def waveOf (c : ℕ) (ts : List ℕ) (msg : Bytes) : Response G × State G := match s.runs[c]? with
  | some a => match a.result with
    | some (some pool) => let met := s.attemptsSpent + if a.transcript.task.IsLeader a.party then ts.length else 0
      if ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧ met ≤ G.maxAttempts then
        State.ends g { s with attemptsSpent := met, runs := s.runs.set c { a with result := some (some
          { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } ++ [waveRun a ts msg] }
          s.runs.length (waveRun a ts msg) ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)
      else (.quiet, s)
    | _ => (.quiet, s)
  | none => (.quiet, s)
variable (wide : Bool → X Vals)
theorem fixed_next (c r p) : fixed g (State.answer (plainHooks wide) (.next c r p) s) = PMF.pure (nextOf g s c r p) := by
  unfold nextOf State.answer
  dsimp only
  rcases h : s.runs[c]? with _ | a
  · rfl
  dsimp only
  rcases a.take s.tags (fun _ => False) r p with _ | x | P
  · rfl
  · rfl
  · exact fixed_settle g wide P _ (by simp [(List.getElem?_eq_some_iff.1 h).1, heard])
theorem fixed_wave (c ts msg) : fixed g (State.answer (plainHooks wide) (.sign c ts msg) s) = PMF.pure (waveOf g s c ts msg) := by
  unfold waveOf State.answer
  dsimp only
  rcases h : s.runs[c]? with _ | a
  · rfl
  dsimp only
  rcases a.result with _ | _ | pool
  · rfl
  · rfl
  · dsimp only
    split_ifs
    all_goals first | rfl | exact fixed_settle g wide _ _ (by simp [waveRun])
theorem next_shift {c r p} (h : ∀ a P, s.runs[c]? = some a → a.take s.tags (fun _ => False) r p = some (.inr P) →
    Blind g ε (heard a r) P) : nextOf g (shiftS ε s) c r p = ((nextOf g s c r p).1, shiftS ε (nextOf g s c r p).2) := by
  unfold nextOf
  rw [show (shiftS ε s).runs[c]? = s.runs[c]?.map (shiftRun ε) from List.getElem?_map ..]
  rcases e : s.runs[c]? with _ | a
  · rfl
  have t : (shiftRun ε a).take (shiftS ε s).tags (fun _ => False) r p = a.take s.tags (fun _ => False) r p := rfl
  have u : ({ shiftS ε s with runs := (shiftS ε s).runs.set c (heard (shiftRun ε a) r) } : State G) =
      shiftS ε { s with runs := s.runs.set c (heard a r) } := by simp only [shiftS, List.map_set]; rfl
  simp only [Option.map_some, t, u]
  rcases e' : a.take s.tags (fun _ => False) r p with _ | x | P
  · rfl
  · rfl
  · exact ends_shift g ε _ (h a P e e')
theorem wave_shift {c ts msg} (h : ∀ a pool, s.runs[c]? = some a → a.result = some (some pool) → ε a.own.1 = 0) :
    waveOf g (shiftS ε s) c ts msg = ((waveOf g s c ts msg).1, shiftS ε (waveOf g s c ts msg).2) := by
  unfold waveOf
  rw [show (shiftS ε s).runs[c]? = s.runs[c]?.map (shiftRun ε) from List.getElem?_map ..]
  rcases e : s.runs[c]? with _ | a
  · rfl
  simp only [Option.map_some, show (shiftRun ε a).result = a.result from rfl]
  rcases e' : a.result with _ | _ | pool
  · rfl
  · rfl
  simp only [show (shiftRun ε a).transcript = a.transcript from rfl, show (shiftRun ε a).party = a.party from rfl,
    show (shiftS ε s).attemptsSpent = s.attemptsSpent from rfl]
  split_ifs
  all_goals first
    | rfl
    | refine Eq.trans ?_ (ends_shift g ε _ (blind_of g ε (a := waveRun a ts msg) (by
        show lump _ _ (ε a.own.1) = 0; rw [h a pool e e', lump_zero]) _))
      simp only [shiftS, List.map_set, List.map_append, List.map_cons, List.map_nil, List.length_map]; rfl
end MoulinMajority.Adaptive.Hand
