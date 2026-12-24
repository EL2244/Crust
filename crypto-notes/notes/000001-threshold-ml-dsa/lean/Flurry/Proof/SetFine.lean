import Flurry.Proof.SetTrack
import Flurry.Proof.BaseFrame
import Common.OracleGames.Proof.Count
import Common.MLDSA
import Common.Oracle
import Common.Prog
import Common.Basic
import Common.Laws
import Common.Dist
/-! # The step Sets: acts that run alike above the game of reprogramming and below it

Fine joins what the step needs of an act of the relay: it runs as the act of the game before or after the step, it
makes few calls of the game, and each distribution that it names has small masses. Calm acts do not call H and keep the
table of set points. -/
noncomputable section
namespace Flurry.Planting
open Classical Finset Function
open Common hiding map_bind bind_assoc
open scoped ENNReal
variable {G : Setting} {α β : Type} {ε : ℝ≥0∞}

abbrev UpAct (G : Setting) := Act (Mid G) (Above G Pair)
/-- The table of set points in the state after an act. -/
abbrev after (r : Option α × Mid G) : Seen := r.2.set
/-- From the state K, p runs above the game as p' new runs below it. -/
def Along (K : Mid G) (p : UpAct G α) (p' : Bool → MidAct G α) : Prop :=
  ∀ g new, Tracks g new K.set after (p.run K) ((p' new).run K)
theorem Along.bind {K : Mid G} {p : UpAct G α} {p' : Bool → MidAct G α} {f : α → UpAct G β} {f' : Bool → α → MidAct G β}
    {I : Mid G → Prop} (h : Along K p p') (keep : ∀ new, Leaves (fun r => I r.2) ((p' new).run K))
    (hf : ∀ a K', I K' → Along K' (f a) fun new => f' new a) : Along K (p >>= f) fun new => p' new >>= f' new := by
  intro g new
  rw [act_run_bind, act_run_bind]
  refine (h g new).bind ?_
  rintro ⟨_ | a, K'⟩ hr
  · exact .pure rfl
  · exact hf a K' (fx_leaves g (keep new) _ hr) g new
structure Fine (ε : ℝ≥0∞) (a n : ℕ) (p : UpAct G α) (p' : Bool → MidAct G α) : Prop where
  along : ∀ K, Along K p p'
  asks : ACalls isAsk p a
  sets : ACalls isSet p n
  small : ∀ K, (p.run K).Only (Small ε)
theorem only_bind {ok : SetCall Pair ⊕ Own G → Prop} {p : UpAct G α} {f : α → UpAct G β} (h : ∀ K, (p.run K).Only ok)
    (hf : ∀ a K, ((f a).run K).Only ok) (K : Mid G) : ((p >>= f).run K).Only ok := by
  rw [act_run_bind]
  refine Only.bind (h K) ?_
  rintro ⟨_ | a, K'⟩; exacts [trivial, hf a K']
section
variable {a n a' n' : ℕ} {p : UpAct G α} {p' : Bool → MidAct G α} {f : α → UpAct G β} {f' : Bool → α → MidAct G β}
theorem Fine.bind (h : Fine ε a n p p') (hf : ∀ x, Fine ε a' n' (f x) fun new => f' new x) :
    Fine ε (a + a') (n + n') (p >>= f) fun new => p' new >>= f' new :=
  ⟨fun K => (h.along K).bind (I := fun _ => True) (fun _ => leaves_true' _) fun x K' _ => (hf x).along K',
    h.asks.bind fun x => (hf x).asks, h.sets.bind fun x => (hf x).sets, only_bind h.small fun x => (hf x).small⟩
theorem Fine.mono (h : Fine ε a n p p') (l : a ≤ a') (l' : n ≤ n') : Fine ε a' n' p p' :=
  ⟨h.along, h.asks.mono l, h.sets.mono l', h.small⟩
theorem Fine.need (o : Option α) : Fine (G := G) ε 0 0 (need o) fun _ => need o :=
  ⟨fun _ _ _ => .pure rfl, .need o, .need o, fun _ => trivial⟩
theorem Fine.pure (x : α) : Fine (G := G) ε 0 0 (pure x) fun _ => pure x := .need (some x)
theorem Fine.front (h : Fine ε 0 0 p p') (hf : ∀ x, Fine ε a n (f x) fun new => f' new x) :
    Fine ε a n (p >>= f) fun new => p' new >>= f' new := (h.bind hf).mono (by omega) (by omega)
theorem Fine.back (h : Fine ε a n p p') (e : α → β) :
    Fine ε a n (p >>= fun x => Pure.pure (e x)) fun new => p' new >>= fun x => Pure.pure (e x) :=
  h.bind (f' := fun _ x => Pure.pure (e x)) fun _ => .pure _
theorem Fine.map (h : Fine ε a n p p') (e : α → β) : Fine ε a n (e <$> p) fun new => e <$> p' new := by
  simp only [map_eq_pure_bind]; exact h.back e
/-- A test in front, whose fact the rest may use. -/
theorem Fine.test (c : Prop) {f : Unit → UpAct G β} {f' : Bool → Unit → MidAct G β}
    (hf : c → Fine ε a n (f ()) fun new => f' new ()) : Fine ε a n (test c >>= f) fun new => test c >>= f' new := by
  by_cases hc : c
  · simp only [Flurry.test, if_pos hc]; exact hf hc
  · simp only [Flurry.test, if_neg hc]; exact (Fine.need none).mono (Nat.zero_le _) (Nat.zero_le _)
theorem Fine.each {k : ℕ} {f : Fin k → UpAct G α} {f' : Bool → Fin k → MidAct G α}
    (h : ∀ i, Fine ε 0 0 (f i) fun new => f' new i) : Fine ε 0 0 (each k f) fun new => each k (f' new) := by
  induction k with
  | zero => exact .pure _
  | succ k ih => exact (h 0).front fun _ => (ih (f' := fun new i => f' new i.succ) fun i => h i.succ).back _
theorem Fine.ite (c : Prop) [Decidable c] {q : UpAct G α} {q' : Bool → MidAct G α} (h : Fine ε a n p p') (h' : Fine ε a n q q') :
    Fine ε a n (if c then p else q) fun new => if c then p' new else q' new := by split_ifs <;> assumption
end

/-! ## Calm acts -/
structure Calm (p : MidAct G α) : Prop where still : ∀ K, Still after K.set (p.run K)
theorem calls_none {c : SetCall Pair ⊕ Own G → Bool} (hc : ∀ z, c (.inr z) = false) {p : Up G Pair α}
    (h : p.Only (·.isRight)) : Law.Calls c p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih =>
    rcases x with y | z
    · exact absurd h.1 (by simp)
    · exact ⟨by rw [hc]; rfl, fun r => by simpa using ih r (h.2 r)⟩
theorem Calm.fine {p : MidAct G α} (h : Calm p) : Fine ε 0 0 (p.via route) fun _ => p :=
  ⟨fun K _ _ => (h.1 K).tracks, fun K => calls_none (fun _ => rfl) (h.1 K).only,
    fun K => calls_none (fun _ => rfl) (h.1 K).only,
    fun K => Only.mono (h.1 K).only fun x hx => by rcases x with y | z; exacts [absurd hx (by simp), trivial]⟩
theorem Calm.bind {p : MidAct G α} {f : α → MidAct G β} (h : Calm p) (hf : ∀ a, Calm (f a)) : Calm (p >>= f) := by
  refine ⟨fun K => ?_⟩
  rw [act_run_bind]
  refine (h.1 K).bind ?_
  rintro ⟨_ | a, K'⟩ e
  · exact e
  · exact (show K'.set = K.set from e) ▸ (hf a).1 K'
theorem Calm.need (o : Option α) : Calm (G := G) (need o) := ⟨fun _ => rfl⟩
theorem Calm.pure (a : α) : Calm (G := G) (pure a) := ⟨fun _ => rfl⟩
theorem Calm.sample (p : PMF α) : Calm (G := G) (up (sample p)) := ⟨fun _ _ => rfl⟩
theorem Calm.own (x : Own G) : Calm (G := G) (up (own x)) := ⟨fun _ _ => rfl⟩
theorem Calm.modify {f : Mid G → Mid G} (h : ∀ K, (f K).set = K.set) : Calm (modify f : MidAct G PUnit) := ⟨h⟩
theorem Calm.map {p : MidAct G α} (h : Calm p) (e : α → β) : Calm (e <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => .pure _
theorem Calm.ite (c : Prop) [Decidable c] {p q : MidAct G α} (h : Calm p) (h' : Calm q) : Calm (if c then p else q) := by
  split_ifs <;> assumption
theorem Calm.each {k : ℕ} {f : Fin k → MidAct G α} (h : ∀ i, Calm (f i)) : Calm (each k f) := by
  induction k with
  | zero => exact .pure _
  | succ k ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
/-- get in front, where the rest is asked from the state that it read. -/
theorem Calm.get {f : Mid G → MidAct G α} (h : ∀ K, Still after K.set ((f K).run K)) : Calm (get >>= f) :=
  ⟨fun K => by rw [act_run_bind]; exact h K⟩
theorem Calm.byPair (m : Mem G) (i j x) : Calm (byPair m i j x : MidAct G _) := by
  unfold Flurry.byPair; split_ifs <;> exact .own _
theorem Calm.turnsOf (k : Key G) : Calm (turnsOf k : MidAct G _) := (Calm.own _).map _
theorem Calm.spinsOf (ct : Request G) : Calm (spinsOf ct : MidAct G _) := (Calm.own _).map _
theorem Calm.baseOf (m : Mem G) (k w sum) : Calm (baseOf m k w sum : MidAct G _) := by
  unfold Flurry.baseOf
  exact Calm.bind (.each fun _ => .ite _ (.byPair ..) (.pure _)) fun _ => .pure _
theorem still_readH (x : GIn G) (K : Kept G) (T : Seen) : Still (fun _ => T) T (readG x K : Down G _) := by
  cases x with
  | commit st sd =>
    show Still _ T ((K.cells (st, sd)).elim _ Pure.pure)
    cases K.cells (st, sd) with
    | none => exact fun _ _ => rfl
    | some v => rfl
  | _ => exact fun _ => rfl

/-! ## The hooks that the step leaves as they are -/
variable (A : Mat) (new : Bool) (m : Mem G)
theorem calm_shut : Calm (shutBare : MidAct G _) := by
  refine (Calm.sample _).bind fun _ => Calm.bind ?_ fun _ => .pure _
  exact .modify fun _ => rfl
theorem calm_offer (grp i) : Calm ((ahead A new).offer m grp i) := by
  dsimp only [ahead, gaussian, redrawn, pointsOf]
  refine calm_shut.bind fun _ => Calm.bind ?_ fun _ => .pure _
  refine Calm.bind (.each fun _ => .ite _ (.byPair ..) (.sample _)) fun _ => Calm.bind ?_ fun _ => .pure _
  exact .modify fun _ => rfl
theorem calm_open (o k) : Calm ((ahead A new).open m o k) := by
  dsimp only [ahead, gaussian, redrawn]
  refine .ite _ ?_ ?_
  · refine (Calm.sample _).bind fun _ => (Calm.turnsOf _).bind fun _ => (Calm.sample _).bind fun _ =>
      Calm.bind ?_ fun _ => .pure _
    exact .modify fun _ => rfl
  · refine (Calm.sample _).bind fun _ => (Calm.sample _).bind fun _ => Calm.bind ?_ fun _ => .pure _
    exact .modify fun _ => rfl
theorem calm_keep (κ k r w sum) : Calm ((ahead A new).keep m κ k r w sum) := by
  dsimp only [ahead, gaussian, redrawn, masked, dealing, based]
  refine (Calm.baseOf ..).bind fun _ => Calm.bind ?_ fun _ => .byPair ..
  exact .modify fun _ => rfl
theorem calm_enter (κ k r w sum v) : Calm ((ahead A new).enter m κ k r w sum v) := by
  dsimp only [ahead, gaussian, redrawn, masked, dealing, based]
  refine (Calm.baseOf ..).bind fun _ => .get fun K => Calm.still ?_ K
  refine (Calm.byPair ..).bind fun _ => (Calm.need _).bind fun _ => Calm.bind ?_ fun _ => .sample _
  exact .modify fun _ => rfl
theorem calm_commit (k) : Calm ((ahead A new).commit m k) := calm_shut
theorem calm_answer (τ k a ct w e β) : Calm ((ahead A new).answer m τ k a ct w e β) := by
  dsimp only [ahead, settle, masksBy]
  refine .get fun K₀ => Calm.still ((Calm.need _).bind fun _ => ?_) K₀
  refine Calm.bind (.each fun _ => .ite _ (.byPair ..) (.pure _)) fun _ => (Calm.turnsOf _).bind fun _ => .get fun K => ?_
  split_ifs
  · rfl
  · exact fun _ => rfl
theorem calm_give (k j x) : Calm ((ahead A new).give m k j x) := .byPair ..
theorem calm_take (k j x tag) : Calm ((ahead A new).take m k j x tag) := by
  dsimp only [ahead, gaussian, redrawn, masked, dealing, based]
  exact (Calm.byPair ..).bind fun _ => .pure _
end Flurry.Planting
