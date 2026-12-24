import MoulinMajority.Adaptive.Proof.MoreCalm
/-! # A move reads the streams of a new session first, or not at all -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {α β : Type}

/-- A source of the streams of a new session. -/
abbrev Tabler (G : Setup) := World G → StateT (State G) (Sims G) (Table G)
/-- The surroundings of the steps with this source. -/
def modeBy (tb : Tabler G) (F D : Finset (Party G)) : Mode G (StateT (State G) (Sims G)) := { Sim.modeAt F D with table := tb }
/-- A move in them. -/
def moveBy (tb : Tabler G) (D : Finset (Party G)) (x : Move G) (z : Stand G) : Sims G (x.Reply × Stand G) :=
  z.move (Sim.hooksAt D) (modeBy tb z.fallen D) x
/-- Calm in each state after the commit point. -/
def Calms (U : α → Prop) (q : StateT (State G) (Sims G) α) : Prop := ∀ s, Calm (fun r => U r.1) (q s)
section
variable {U : α → Prop} {V : β → Prop} {q : StateT (State G) (Sims G) α}
theorem Calms.pure {a : α} (h : U a) : Calms U (pure a : StateT (State G) (Sims G) α) := fun _ => Calm.pure h
theorem Calms.seq {f : α → StateT (State G) (Sims G) β} (h : Calms U q) (hf : ∀ a, Calms V (f a)) : Calms V (q >>= f) :=
  fun s => Calm.seq (p := q s) (f := fun r => f r.1 r.2) (h s) fun r => hf r.1 r.2
theorem Calms.bind {f : α → StateT (State G) (Sims G) β} (h : Calms U q) (hf : ∀ a, U a → Calms V (f a)) (hn : ∀ a, Calms (fun _ => True) (f a)) :
    Calms V (q >>= f) := fun s => Calm.bind (p := q s) (f := fun r => f r.1 r.2) (h s) (fun r e => hf r.1 e r.2) fun r n => (hn r.1 r.2 n).1
theorem Calms.map {f : α → β} (h : Calms U q) (hf : ∀ a, U a → V (f a)) : Calms V (f <$> q) := by
  rw [map_eq_pure_bind]; exact h.bind (fun a e => .pure (hf a e)) fun _ => .pure trivial
end
theorem calms_first (w : World G) (a : PrepRun G) (κ : PrepResult G) : Calms (fun _ => True) ((Sim.modeAt F D).firstCommit w a κ) := by
  intro s n
  simp only [Sim.modeAt]
  cases (w.index a.transcript).bind fun k => n.coins[k]?.map (k, ·) with
  | none => exact ⟨trivial, trivial, rfl⟩
  | some y => exact ⟨Hop.noDraw_map _ (@noDraw_opening G (Bad.of D) ..), leaves_map (leaves_any _) fun _ _ => ⟨trivial, rfl⟩⟩
theorem calms_enter (e : Entry G) : Calms (fun _ => True) ((Sim.modeAt F D).enter e) := fun s n => @calm_enter G D (Bad.of F) _ s n
theorem calms_online (x : OnlineMove G) : Calms (fun _ => True) ((Sim.modeAt F D).online x) := fun s => @calm_answer G D (Bad.of F) x s
section
variable [Bad]
theorem calms_settle (c : ℕ) (a : PrepRun G) (q : PreCommit G (PrepResult G)) :
    Calms (fun r => r.2.tables = w.tables) (w.settle (Sim.modeAt F D) c a q) := by
  cases q with
  | send s k => rw [settle_fly]; exact .pure rfl
  | fail => rw [settle_fail]; exact .pure rfl
  | ask x _ => exact x.elim
  | done κ =>
    rw [settle_done]
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact .pure rfl
    · rw [pass_eq (h := hI)]
      refine Calms.bind (U := fun w' => w'.tables = w.tables) ?_ (fun w' e => (calms_enter _).map fun _ _ => e) fun _ => (calms_enter _).map fun _ _ => trivial
      unfold World.firstAt
      split_ifs
      exacts [.pure rfl, (calms_first _ _ _).map fun _ _ => rfl]
theorem settle_by (tb : Tabler G) (c : ℕ) (a : PrepRun G) (q : PreCommit G (PrepResult G)) :
    w.settle (modeBy tb F D) c a q = w.settle (Sim.modeAt F D) c a q := by cases q <;> rfl
/-- The rest of a reply, once the streams are there. -/
def replied (F D : Finset (Party G)) (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G) (k : PreCommit G (PrepResult G)) (w : World G) :
    StateT (State G) (Sims G) (Response G × World G) :=
  (if Draws a then (Sim.modeAt F D).dither w (took a r) else pure a.own.2) >>= fun v => w.settle (Sim.modeAt F D) c (heard a r p v) k
theorem calms_replied (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G) (k : PreCommit G (PrepResult G)) :
    Calms (fun y => y.2.tables = w.tables) (replied F D c a r p k w) := by
  refine Calms.seq (U := fun _ => True) ?_ fun v => calms_settle c _ k
  split_ifs
  exacts [fun _ _ => ⟨trivial, trivial, rfl⟩, .pure trivial]
theorem answer_form (x : Move G) (w : World G) :
    (∃ q, (∀ tb, answer Task.plan (modeBy tb F D) x w = q) ∧ Calms (fun r => r.2.tables = w.tables) q) ∨
    ∃ rest : Table G → StateT (State G) (Sims G) (x.Reply × World G), (∀ tb, answer Task.plan (modeBy tb F D) x w = tb w >>= rest) ∧
      ∀ T, Calms (fun r => r.2.tables.length = w.tables.length + 1) (rest T) := by
  cases x with
  | start i t =>
    refine .inl ⟨_, fun tb => answer_start _ (modeBy tb F D) w |>.trans (b := (Sim.modeAt F D).takes t i >>= _) rfl, ?_⟩
    refine Calms.seq (U := fun _ => True) (fun _ => Calm.pure trivial) fun b => .pure ?_
    split_ifs <;> rfl
  | abort c =>
    refine .inl ⟨_, fun tb => answer_stop _ (modeBy tb F D) w, .pure ?_⟩
    cases w.runs[c]? <;> rfl
  | look => exact .inl ⟨_, fun tb => rfl, .pure rfl⟩
  | online x => exact .inl ⟨(·, w) <$> (Sim.modeAt F D).online x, fun tb => rfl, (calms_online x).map fun _ _ => rfl⟩
  | reply c r p =>
    rcases hh : w.hears c r p with _ | (x | q)
    · exact .inl ⟨_, fun tb => answer_reply_none _ _ w hh, .pure rfl⟩
    · obtain ⟨a, ha⟩ := hears_inl hh
      exact .inl ⟨_, fun tb => answer_reply_word _ _ w ha hh, .pure rfl⟩
    · obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
      have e (tb : Tabler G) : answer Task.plan (modeBy tb F D) (.reply c r p) w =
          w.drawn (modeBy tb F D) ⟨a.transcript.task, r :: a.transcript.past⟩ >>= replied F D c a r p q := by
        rw [answer_reply _ _ w ha hh]; simp only [settle_by]; rfl
      rcases hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact .inl ⟨_, fun tb => by rw [e, World.drawn, hI, pure_bind], calms_replied c a r p q⟩
      by_cases hl : (w.tables.lookup I).isSome = true
      · exact .inl ⟨replied F D c a r p q w, fun tb => by rw [e, World.drawn, hI]; simp only [if_pos hl, pure_bind], calms_replied c a r p q⟩
      · refine .inr ⟨fun T => replied F D c a r p q { w with tables := (I, T) :: w.tables }, fun tb => ?_, fun T s n => ?_⟩
        · rw [e, World.drawn, hI]; simp only [if_neg hl, bind_map_left]; rfl
        · have := calms_replied (F := F) (D := D) (w := { w with tables := (I, T) :: w.tables }) c a r p q s n
          exact ⟨this.1, leaves_mono this.2 fun y h => ⟨congrArg List.length h.1, h.2⟩⟩
end
theorem move_form (x : Move G) (z : Stand G) :
    (∃ p, (∀ tb, moveBy tb D x z = p) ∧ Calm (fun r => r.2.falls = z.falls ∧ r.2.w.tables = z.w.tables) p) ∨
    ∃ rest : Table G → State G → Sims G (x.Reply × Stand G), (∀ tb, moveBy tb D x z = tb z.w z.s >>= fun r => rest r.1 r.2) ∧
      ∀ T s, Calm (fun r => r.2.falls = z.falls ∧ r.2.w.tables.length = z.w.tables.length + 1) (rest T s) := by
  let _ := Bad.of z.fallen
  have plain (y : Move G) : let m (tb : Tabler G) : Sims G (y.Reply × Stand G) :=
        (fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host (modeBy tb z.fallen D) y (z.w, z.s)
      (∃ p, (∀ tb, m tb = p) ∧ Calm (fun r => r.2.falls = z.falls ∧ r.2.w.tables = z.w.tables) p) ∨
      ∃ rest : Table G → State G → Sims G (y.Reply × Stand G), (∀ tb, m tb = tb z.w z.s >>= fun r => rest r.1 r.2) ∧
        ∀ T s, Calm (fun r => r.2.falls = z.falls ∧ r.2.w.tables.length = z.w.tables.length + 1) (rest T s) := by
    intro m
    rcases answer_form (F := z.fallen) (D := D) y z.w with ⟨q, e, h⟩ | ⟨rest, e, h⟩
    · refine .inl ⟨(fun r => (r.1.1, { z with w := r.1.2, s := r.2 })) <$> q z.s, fun tb => ?_, (h z.s).map fun _ e => ⟨rfl, e⟩⟩
      simp only [m, host, e, Functor.map_map]; rfl
    · refine .inr ⟨fun T s => (fun r => (r.1.1, { z with w := r.1.2, s := r.2 })) <$> rest T s, fun tb => ?_, fun T s => (h T s).map fun _ e => ⟨rfl, e⟩⟩
      simp only [m, host, e, Functor.map_map, StateT.run_bind, _root_.map_bind]; rfl
  match x with
  | .start i t =>
    refine .inl ⟨(fun r => (r.1.1, { z with w := r.1.2, s := r.2 })) <$> (begin (Sim.modeAt z.fallen D) i t z.w).run z.s, fun tb => ?_, ?_⟩
    · simp only [moveBy, Stand.move, begin_eq]; rfl
    · refine Calm.map (U := fun r => r.1.2.tables = z.w.tables) ?_ fun _ e => ⟨rfl, e⟩
      rw [begin_eq]
      refine Calms.seq (U := fun _ => True) (V := fun r : Response G × World G => r.2.tables = z.w.tables) (fun _ => Calm.pure trivial) (fun b => .pure ?_) z.s
      split_ifs <;> rfl
  | .online (.sign c ts msg) => exact .inl ⟨(fun r => (r.1.1, { z with s := r.2, opened := z.opened ++ r.1.2 })) <$>
      State.open (Sim.hooksAt D) c ts msg z.s, fun tb => rfl, (calm_open c ts msg z.s).map fun _ _ => ⟨rfl, rfl⟩⟩
  | .reply c r p => exact plain (.reply c r (z.names c p))
  | .abort c => exact plain (.abort c)
  | .look => exact plain .look
  | .online (.ora y) => exact plain (.online (.ora y))
  | .online (.next c r p) => exact plain (.online (.next c r p))
  | .online .look => exact plain (.online .look)
end MoulinMajority.Adaptive.More
