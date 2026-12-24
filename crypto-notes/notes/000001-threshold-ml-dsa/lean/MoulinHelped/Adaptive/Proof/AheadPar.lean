import MoulinHelped.Adaptive.Proof.AheadLaw
import MoulinHelped.Adaptive.Static.Proof.Simulation.Moves
/-! # The steps after the commit point read neither the draws nor the numbers in the records -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
variable {G : Setup} {β γ : Type} (g : Oracles)

/-- The notes with the draws and masks c, and with new numbers in the records. -/
def Notes.recast (c : AllDraws G) (κ : ℕ → ℕ) (n : Notes G) : Notes G :=
  { n with coins := c.1, moved := n.moved.map fun y => { y with k := κ y.k }, masks := c.2 }
/-- Equal draws and equal numbers. -/
def Notes.Alike (n n' : Notes G) : Prop := n'.coins = n.coins ∧ n'.moved.map (·.k) = n.moved.map (·.k)
/-- The program commutes with the change of notes, and it keeps draws and numbers. -/
def NotesPar (p : Sims G β) : Prop := ∀ n l,
  (∀ c κ, onBox G g (p (n.recast c κ)) l = (onBox G g (p n) l).map fun r => ((r.1.1, r.1.2.recast c κ), r.2)) ∧
  ∀ r ∈ (onBox G g (p n) l).support, n.Alike r.1.2
variable [Bad] (D : Finset (Party G))

variable {g} in
theorem NotesPar.lift (p : OverIdeal β) : NotesPar g (fun n : Notes G => (·, n) <$> p) := fun n l => by
  refine ⟨fun c κ => ?_, fun r hr => ?_⟩
  · rw [onBox_map, onBox_map, PMF.map_comp]; rfl
  · rw [onBox_map] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨rfl, rfl⟩
variable {g} in
theorem NotesPar.pure (b : β) : NotesPar g (pure b : Sims G β) := fun n l => by
  refine ⟨fun c κ => ?_, fun r hr => ?_⟩
  · exact (PMF.pure_map (fun r : (β × Notes G) × List KeyState => ((r.1.1, r.1.2.recast c κ), r.2)) ((b, n), l)).symm
  · obtain rfl : r = ((b, n), l) := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨rfl, rfl⟩
theorem ahead_sims_bind (p : Sims G β) (f : β → Sims G γ) (n : Notes G) (l : List KeyState) :
    onBox G g ((p >>= f) n) l = (onBox G g (p n) l).bind fun r => onBox G g (f r.1.1 r.1.2) r.2 :=
  onBox_bind g l (p n) fun r => f r.1 r.2
variable {g} in
theorem NotesPar.bind {p : Sims G β} {f : β → Sims G γ} (hp : NotesPar g p) (hf : ∀ b, NotesPar g (f b)) : NotesPar g (p >>= f) := fun n l => by
  refine ⟨fun c κ => ?_, fun r hr => ?_⟩
  · rw [ahead_sims_bind, ahead_sims_bind, (hp n l).1, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => (hf r.1.1 r.1.2 r.2).1 c κ)
  · rw [ahead_sims_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have h₁ := (hp n l).2 y hy; have h₂ := (hf y.1.1 y.1.2 y.2).2 r hr
    exact ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩
variable {g} in
theorem NotesPar.map {p : Sims G β} (f : β → γ) (hp : NotesPar g p) : NotesPar g (f <$> p) := by
  rw [map_eq_pure_bind]; exact hp.bind fun _ => .pure _

/-- The part of the move before a step that calls the ideal signer. -/
def Sim.callsAhead (key : KeyInfo) (a : OnlineRun G) (request : List ℕ × Bytes) (x : Step) (secret : OutputShares) : OverIdeal OutputShares := do
  let M ← if x matches .accept _ then viaIdeal (call (Moulin.Proof.Box.Ora.a key.rho)) else pure 0
  Sim.step key a request secret x M
theorem recast_ahead_some {a : OnlineRun G} {S key K} (ht : a.transcript.task = .batch S key K) (x : Step) (s : State G) {n : Notes G} {y : Moved G}
    (hy : n.moved[a.own.1]? = some y) : Sim.ahead a x s n = (fun v => ({ s with runs := s.runs.map fun b =>
      if b.own.1 = a.own.1 then { b with own := (b.own.1, b.own.2 + vanishing key.committee b.party • v) } else b },
      ({ n with moved := n.moved.set a.own.1 { y with total := y.total + v, secret := y.secret + v } } : Notes G))) <$>
        Sim.callsAhead key a (a.transcript.past.getD 1 {}).request x y.secret := by
  simp only [Sim.ahead, ht, hy, Sim.callsAhead, map_eq_pure_bind]
  cases x <;> simp only [Bool.false_eq_true, if_false, if_true, LawfulMonad.bind_assoc]
theorem recast_ahead_none {a : OnlineRun G} (x : Step) (s : State G) {n : Notes G}
    (hy : (∀ S key K, a.transcript.task ≠ .batch S key K) ∨ n.moved[a.own.1]? = none) : Sim.ahead a x s n = pure (s, n) := by
  unfold Sim.ahead
  rcases ht : a.transcript.task with _ | ⟨S, key, K⟩ | _
  · rfl
  · rcases hy with hy | hy
    · exact absurd ht (hy _ _ _)
    · simp only [hy]
  · rfl
theorem notesPar_ahead (a : OnlineRun G) (x : Step) (s : State G) : NotesPar g (Sim.ahead a x s) := fun n l => by
  have get (c κ) : (n.recast c κ).moved[a.own.1]? = (n.moved[a.own.1]?).map fun y => { y with k := κ y.k } := List.getElem?_map
  by_cases h : (∀ S key K, a.transcript.task ≠ .batch S key K) ∨ n.moved[a.own.1]? = none
  · have h' (c κ) : (∀ S key K, a.transcript.task ≠ .batch S key K) ∨ (n.recast c κ).moved[a.own.1]? = none :=
      h.imp_right fun e => by rw [get, e]; rfl
    simp only [recast_ahead_none x s h, recast_ahead_none x s (h' _ _)]
    exact NotesPar.pure s n l
  · push Not at h
    obtain ⟨⟨S, key, K, ht⟩, hy⟩ := h
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hy
    refine ⟨fun c κ => ?_, fun r hr => ?_⟩
    · rw [recast_ahead_some ht x s hy, recast_ahead_some ht x s ((get c κ).trans (by rw [hy]; rfl)), onBox_map, onBox_map, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun r => ?_)
      simp only [comp, Notes.recast, List.map_set]
    · rw [recast_ahead_some ht x s hy, onBox_map] at hr
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨rfl, ?_⟩
      show (n.moved.set a.own.1 _).map _ = _
      rw [List.map_set]
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hy
      refine List.ext_getElem? fun i => ?_
      by_cases hi : a.own.1 = i
      · subst hi; simp [lt, e]
      · rw [List.getElem?_set_ne hi]
theorem notesPar_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, NotesPar g (State.settle (Sim.hooksAt D) c p s) := by
  induction p with
  | done b => intro s; exact .pure _
  | fail => intro s; exact .pure _
  | send f k _ =>
    intro s
    rcases h : s.runs[c]? with _ | a
    · simp only [State.settle, h, Option.elim]; exact .pure _
    · simp only [State.settle, h, Option.elim]
      exact (@notesPar_ahead G g (Bad.of D) a f.step s).bind fun _ => .pure _
  | ask x k ih =>
    intro s
    rcases h : s.runs[c]? with _ | a
    · simp only [State.settle, h, Option.elim]; exact .pure _
    · simp only [State.settle, h, Option.elim]
      exact (NotesPar.lift (viaIdeal (s.serve a x))).bind fun y => ih y.1 y.2
theorem notesPar_enter (e : Entry G) (s : State G) : NotesPar g (State.enter (Sim.hooksAt D) e s) := by
  unfold State.enter
  rcases e.transcript.task with _ | _ | _
  · exact ((NotesPar.pure _).map _).bind fun _ => notesPar_settle g D _ _ _
  · exact (NotesPar.pure _).bind fun _ => notesPar_settle g D _ _ _
  · exact (NotesPar.pure _).bind fun _ => notesPar_settle g D _ _ _
theorem notesPar_peek (a : OnlineRun G) (s : State G) (p : PostCommit G Unit) : NotesPar g (State.peek (Sim.hooksAt D) a s p) := by
  induction p with
  | ask z k ih => exact (NotesPar.lift (viaIdeal (s.serve a z))).bind fun y => ih y.1
  | _ => exact .pure _
theorem notesPar_answer (x : OnlineMove G) (h₂ : ∀ c ts m y, x ≠ .fastSign c ts m y) (h₃ : ∀ c r y, x ≠ .fastNext c r y)
    (s : State G) : NotesPar g (State.answer (Sim.hooksAt D) x s) := by
  cases x with
  | fastSign c ts m y => exact absurd rfl (h₂ c ts m y)
  | fastNext c r y => exact absurd rfl (h₃ c r y)
  | peek c r =>
    rw [answer_peek]
    split
    · exact (notesPar_peek g D _ _ _).map _
    · exact .pure _
  | ora z => exact (NotesPar.lift (viaIdeal (call z))).map _
  | look => exact .pure _
  | next c r p =>
    simp only [State.answer]
    split
    · split
      · rename_i y _
        cases y
        · exact .pure _
        · exact notesPar_settle g D _ _ _
      · exact .pure _
    · exact .pure _
  | sign c ts msg =>
    simp only [State.answer]
    split
    · split
      · split_ifs
        all_goals first | exact .pure _ | exact notesPar_settle g D _ _ _
      · exact .pure _
    · exact .pure _
theorem notesPar_open (c : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) : NotesPar g (State.open (Sim.hooksAt D) c ts msg s) := by
  simp only [State.open]
  split
  · split
    · split_ifs
      · exact (notesPar_settle g D _ _ _).map _
      · exact .pure _
    · exact .pure _
  · exact .pure _

theorem recast_close_some {a : OnlineRun G} {S key K} (ht : a.transcript.task = .batch S key K) (f : Outgoing G OutputShares) (s : State G) {n : Notes G}
    {y : Moved G} (hy : n.moved[a.own.1]? = some y) : Sim.close a f s n = (fun v =>
      let d := a.transcript; let no := a.own.1; let extra := n.extra no + v; let mask := n.mask d (y.secret + extra) f.step
      (∑ i ∈ d.task.signers \ G.corrupt, (f.body (additiveShares d.task i (s.sharesOf no i + vanishing d.task.committee i • extra))).sum + mask,
        ({ n with extra := update n.extra no extra, sums := update n.sums d ((f.body (update (y.secret + extra) .part 0)).sum + mask) } : Notes G))) <$>
      Sim.callsAhead key a (a.transcript.past.headD {}).request f.step (y.secret + n.extra a.own.1) := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, res⟩ := a
  obtain rfl : t = _ := ht
  simp only [Sim.close, hy, Sim.callsAhead, map_eq_pure_bind]
  cases f.step <;> simp only [Bool.false_eq_true, if_false, if_true, LawfulMonad.bind_assoc]
theorem recast_close_none {a : OnlineRun G} (f : Outgoing G OutputShares) (s : State G) {n : Notes G}
    (hy : (∀ S key K, a.transcript.task ≠ .batch S key K) ∨ n.moved[a.own.1]? = none) : Sim.close a f s n = pure (0, n) := by
  unfold Sim.close
  dsimp only
  rcases ht : a.transcript.task with _ | ⟨S, key, K⟩ | _
  · rfl
  · rcases hy with hy | hy
    · exact absurd ht (hy _ _ _)
    · simp only [hy]
  · rfl
/-- The closing of a round reads the mask of its own transcript alone. -/
theorem recast_close (a : OnlineRun G) (f : Outgoing G OutputShares) (s : State G) (n : Notes G) (l : List KeyState) :
    (∀ c κ, c.2 a.transcript = n.masks a.transcript → onBox G g (Sim.close a f s (n.recast c κ)) l =
      (onBox G g (Sim.close a f s n) l).map fun r => ((r.1.1, r.1.2.recast c κ), r.2)) ∧
    ∀ r ∈ (onBox G g (Sim.close a f s n) l).support, n.Alike r.1.2 := by
  have get (c κ) : (n.recast c κ).moved[a.own.1]? = (n.moved[a.own.1]?).map fun y => { y with k := κ y.k } := List.getElem?_map
  by_cases h : (∀ S key K, a.transcript.task ≠ .batch S key K) ∨ n.moved[a.own.1]? = none
  · have h' (c κ) : (∀ S key K, a.transcript.task ≠ .batch S key K) ∨ (n.recast c κ).moved[a.own.1]? = none :=
      h.imp_right fun e => by rw [get, e]; rfl
    simp only [recast_close_none f s h, recast_close_none f s (h' _ _)]
    exact ⟨fun c κ _ => (NotesPar.pure (0 : Vals) n l).1 c κ, (NotesPar.pure (0 : Vals) n l).2⟩
  · push Not at h
    obtain ⟨⟨S, key, K, ht⟩, hy⟩ := h
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hy
    refine ⟨fun c κ e => ?_, fun r hr => ?_⟩
    · have m (z x) : (n.recast c κ).mask a.transcript z x = n.mask a.transcript z x := by
        unfold Notes.mask
        rw [show (n.recast c κ).masks a.transcript = n.masks a.transcript from e]
        rfl
      rw [recast_close_some ht f s hy, recast_close_some ht f s ((get c κ).trans (by rw [hy]; rfl)), onBox_map, onBox_map, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun r => ?_)
      simp only [comp, m]
      rfl
    · rw [recast_close_some ht f s hy, onBox_map] at hr
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨rfl, rfl⟩
/-- The notes after a message y. -/
def Notes.said (n : Notes G) (a : OnlineRun G) (y : Vals) : Notes G :=
  { n with sent := update n.sent a.transcript (update (n.sent a.transcript) a.party y) }
theorem say_last {u : Vals} {a : OnlineRun G} {f x} {s : State G} (h : s.Last a) (n : Notes G) (l : List KeyState) :
    onBox G g (Sim.say u a f x s n) l = (onBox G g (Sim.close a f s n) l).map fun r =>
      let y := r.1.1 - ∑ i ∈ (a.transcript.task.signers \ G.corrupt).erase a.party, r.1.2.sent a.transcript i
      ((s.formed a f (y + x), r.1.2.said a y), r.2) := by
  unfold Sim.say
  dsimp only
  rw [if_pos h, ahead_sims_bind, ahead_sims_bind, PMF.bind_bind, PMF.map]
  refine congrArg _ (funext fun r => ?_)
  exact PMF.pure_bind ..
theorem say_early {u : Vals} {a : OnlineRun G} {f x} {s : State G} (h : ¬ s.Last a) (n : Notes G) (l : List KeyState) :
    onBox G g (Sim.say u a f x s n) l = PMF.pure ((s.formed a f (u + x), n.said a u), l) := by
  unfold Sim.say
  dsimp only
  rw [if_neg h]
  rfl
end MoulinHelped.Adaptive
