import Refine.GyreHelpedBatch.Proof.Play.Hashed.ModelBack
import Common.OracleGames.Proof.WholeTop
/-! # With fresh values the game between is the model's game -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open MeasureTheory
open scoped ENNReal
variable {c : Scene} {α β : Type}

abbrev OnSpots (c : Scene) := Prog (Spot c) Spot.V
def split (x : Use c) : OnSpots c x.V := if x.2 then sample x.1.law else call x.1
theorem lazy_peek (p : OnSpots c α) : lazy Spot.law p (fun _ => none) = (lawOf (p.serve (peek Spot.law) fun _ => none)).map Prod.fst :=
  (lazy_eq_lawWith ..).trans (congrArg _ (lawOf_serve_peek ..).symm)
theorem lazyTwo_eq (p : Reads c α) (φ : α → ℝ≥0∞) : mean (lawOf (lazyTwo p)) φ = mean (lazy Spot.law (p.via split) fun _ => none) φ := by
  have e : p.serve (fun (x : Use c) (T : Common.Tab Spot.V) => if x.2 then (·, T) <$> sample x.1.law else (peek Spot.law x.1 T : Pg _)) (fun _ => none) =
      (p.via split).serve (peek Spot.law) fun _ => none := by
    rw [serve_via]
    refine congrArg (p.serve · _) (funext fun x => funext fun T => ?_)
    obtain ⟨s, _ | _⟩ := x
    · exact (serve_call (peek Spot.law) s T).symm
    · rfl
  rw [lazy_peek, ← e, lazyTwo, lawOf, Env.law_map]
theorem fixed_split (u) (p : Reads c α) : Common.fixed u (p.via split) = lawOf (p.via (loose u)) := by
  rw [← lawOf_via, via_via]
  refine congrArg (fun g => lawOf (p.via g)) (funext fun x => ?_)
  obtain ⟨s, _ | _⟩ := x <;> rfl
instance spotSpace (s : Spot c) : MeasurableSpace s.V := ⊤
instance (s : Spot c) : DiscreteMeasurableSpace s.V := ⟨fun _ => trivial⟩
instance (s : Spot c) : Countable s.V := by
  rcases s with _ | _ | _ | _ | ⟨_, _ | _ | _⟩ <;> exact Finite.to_countable
theorem lazy_le {p : OnSpots c α} {q : OnSpots c β} {φ ψ} (h : ∀ u, mean (Common.fixed u p) φ ≤ mean (Common.fixed u q) ψ) :
    mean (lazy Spot.law p fun _ => none) φ ≤ mean (lazy Spot.law q fun _ => none) ψ :=
  (drawn _ _ _ Spot.law p φ).trans_le ((lintegral_mono h).trans (drawn _ _ _ Spot.law q ψ).ge)

/-- The reduction's tables on spots, and the model's game with them. -/
def ownOn : (x : Point ⊕ Run c.p × Point) → OnSpots c (Own c x)
  | .inl (.dig z) => call (R := Spot.V) (.dig z)
  | .inl (.mac z) => call (R := Spot.V) (.mac z)
  | .inl (.val z) => call (R := Spot.V) (.back z) >>= fun s => (fun v => lead v s) <$> call (R := Spot.V) (.front z)
  | .inr x => call (R := Spot.V) (.hid x.1 x.2)
def hostOn (ω : Table c.p lock) : (x : Call c) → Rec c × Cooked c → OnSpots c (Two Move.Reply (Own c) x × Rec c × Cooked c)
  | .inl mv, z => (whole ω mv z).via fun x => x.elim
  | .inr x, z => (·, z) <$> ownOn x
def gameOn (P : Steps c α) (F : Table c.p lock → α → Rec c → Prop) : OnSpots c Prop :=
  sample (tables c.p lock) >>= fun ω => (fun y => F ω y.1 y.2.1) <$> P.serve (hostOn ω) (.empty, fun _ => none)
theorem via_closed {Z : Type} {V : Z → Type} (p : Pg α) (g : (z : Z) → Pg (V z)) : (p.via fun x => (x.elim : Prog Z V _)).via g = p := by
  rw [via_via]; exact (congrArg p.via (funext fun x => x.elim)).trans (via_self p)
theorem serve_closed {Z σ : Type} {V : Z → Type} (p : Pg α) (g : (z : Z) → σ → Pg (V z × σ)) (s) :
    (p.via fun x => (x.elim : Prog Z V _)).serve g s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x => exact x.elim
theorem fixed_game (u) (P : Steps c α) (F) : mean (Common.fixed u (gameOn P F)) ind = mean (tables c.p lock) fun ω =>
    mean (lawOf ((P.via (movesAt u)).serve (whole ω) (.empty, fun _ => none))) fun y => ind (F ω y.1 y.2.1) := by
  rw [← lawOf_via, gameOn, via_bind, via_sample, lawOf, Env.law_sample_seq, mean_bind]
  refine mean_congr _ fun ω _ => ?_
  rw [via_map, Env.law_map, mean_map, via_serve, serve_via]
  refine congrArg (fun g => mean (lawOf (P.serve g _)) _) (funext fun x => funext fun z => ?_)
  rcases x with mv | (z | z | z) | x
  · exact (via_closed ..).trans (serve_call ..).symm
  all_goals rfl

variable (named : Keys c) (count n : ℕ) (B : Forger c)
theorem wins_same {ω ω' : Table c.p lock} (h : KeySame ω ω') : Wins ω count n = Wins ω' count n := by
  funext out s; simp only [Wins, (h _).keyOf_eq]
theorem mid_fixed (u) : mean (Common.fixed u ((mid named count n B).via split)) (fun a => ind a.1) ≤
    mean (Common.fixed u (gameOn (B.serve (shim (keysOf named 0)) .empty) fun ω y => Wins ω count n y.1)) ind := by
  rw [fixed_game, ← late_whole (α := (Run c.p × Bytes × Bytes) × Notes c) (fun ω y => ind (Wins ω count n y.1.1 y.2))
    fun ω ω' h => by rw [wins_same count n h], fixed_split, mid, via_bind,
    via_sample, lawOf, Env.law_sample_seq, mean_bind]
  refine mean_mono _ fun ω _ => ?_
  have g := Gives.serveT (u := u) (step_gives ω (keysOf named 0)) B (.empty, .empty)
  unfold Gives at g
  have e := serve_serve_pair (shim (keysOf named 0)) (plainly ω u) B .empty .empty
  have s := paired_late ω ((B.serve (shim (keysOf named 0)) .empty).via (movesAt u))
    (fun r => ind (Wins ω count n r.1.1 r.2.s)) (fun r => ind (Wins ω count n r.1.1 r.2.1.1)) (fun _ => ind_le_one _)
    fun r r' h => by rw [h.1, h.2]
  rw [one_mul, add_zero, ← plainly_eq, e, Env.law_map, mean_map] at s
  refine le_trans (le_of_eq ?_) s
  rw [via_bind, law_seq, mean_bind, ← show _ = Env.closed.law _ from g .empty, mean_map]
  exact mean_congr _ fun r _ => (congrArg (mean · _) (Env.law_pure _ (Wins ω count n r.1.1 r.1.2.2.s, r.2))).trans (mean_pure ..)

/-- The reduction's tables against the table of spots. -/
def Tied (S : Common.Tab (Spot.V (c := c))) (T : Common.Tab (Own c)) : Prop :=
  (∀ z, S (.dig z) = T (.inl (.dig z))) ∧ (∀ z, S (.mac z) = T (.inl (.mac z))) ∧ (∀ r z, S (.hid r z) = T (.inr (r, z))) ∧
    ∀ z, (S (.back z) = none ∧ S (.front z) = none ∧ T (.inl (.val z)) = none) ∨
      ∃ s f, S (.back z) = some s ∧ S (.front z) = some f ∧ T (.inl (.val z)) = some (lead f s)
theorem own_tied (x) {S T} (h : Tied S T) : Sim (fun r r' => r.1 = r'.1 ∧ Tied r.2 r'.2) ((ownOn (c := c) x).serve (peek Spot.law) S)
    (peek Own.law x T) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases x with (z | z | z) | ⟨r, z⟩
  · rw [ownOn, serve_call]
    cases e : S (.dig z) with
    | some v => rw [peek_some _ e, peek_some _ ((h1 z).symm.trans e)]; exact .pure ⟨rfl, h1, h2, h3, h4⟩
    | none =>
      rw [peek_none _ e, peek_none _ ((h1 z).symm.trans e)]
      refine Sim.same _ fun v => .pure ⟨rfl, fun y => ?_, by simpa using h2, by simpa using h3, by simpa using h4⟩
      by_cases t : y = z
      · subst t; simp
      · simpa [update_of_ne, t] using h1 y
  · rw [ownOn, serve_call]
    cases e : S (.mac z) with
    | some v => rw [peek_some _ e, peek_some _ ((h2 z).symm.trans e)]; exact .pure ⟨rfl, h1, h2, h3, h4⟩
    | none =>
      rw [peek_none _ e, peek_none _ ((h2 z).symm.trans e)]
      refine Sim.same _ fun v => .pure ⟨rfl, by simpa using h1, fun y => ?_, by simpa using h3, by simpa using h4⟩
      by_cases t : y = z
      · subst t; simp
      · simpa [update_of_ne, t] using h2 y
  · rw [ownOn, serve_seq, serve_call]
    rcases h4 z with ⟨e1, e2, e3⟩ | ⟨s, f, e1, e2, e3⟩
    · rw [peek_none _ e1, peek_none _ e3]
      have l : lawOf ((sample (Spot.law (c := c) (.back z)) >>= fun v => (pure (v, update S (.back z) (some v)) : Pg _)) >>= fun r =>
          Prog.serve (peek Spot.law) ((fun v => lead v r.1) <$> call (R := Spot.V) (.front z)) r.2) =
          lawOf (sample (unif ((Fin (cut z) → Fq) × Stream)) >>= fun y =>
            pure (lead y.1 y.2, update (update S (.back z) (some y.2)) (.front z) (some y.1))) := by
        have this (v) : update S (.back z) (some v) (.front z) = none := by simpa using e2
        simp only [LawfulMonad.bind_assoc, pure_bind, serve_map, serve_call, peek_none _ (this _), lawOf, Env.law_sample_seq, map_bind, map_pure, Common.unif_prod,
          PMF.bind_bind, PMF.bind_map]
        exact Eq.trans (congrArg _ (funext fun a => Env.law_sample_seq ..)) (PMF.bind_comm ..)
      unfold Sim
      rw [show Env.closed.law _ = _ from l, show Own.law (c := c) (.inl (.val z)) = _ from (lead_law (cut z)).symm]
      refine (Sim.image _ _).bind ?_
      rintro ⟨f, s⟩ _ rfl
      refine .pure ⟨rfl, by simpa using h1, by simpa using h2, by simpa using h3, fun y => ?_⟩
      by_cases t : y = z
      · subst t; exact .inr ⟨s, f, by simp, by simp, by simp⟩
      · simpa [update_of_ne, t] using h4 y
    · rw [peek_some _ e1, pure_bind, serve_map, serve_call, peek_some _ e2, peek_some _ e3]
      exact .pure ⟨rfl, h1, h2, h3, h4⟩
  · rw [ownOn, serve_call]
    cases e : S (.hid r z) with
    | some v => rw [peek_some _ e, peek_some _ ((h3 r z).symm.trans e)]; exact .pure ⟨rfl, h1, h2, h3, h4⟩
    | none =>
      rw [peek_none _ e, peek_none _ ((h3 r z).symm.trans e)]
      refine Sim.same _ fun v => .pure ⟨rfl, by simpa using h1, by simpa using h2, fun r' y => ?_, by simpa using h4⟩
      by_cases t : (r', y) = (r, z)
      · cases t; simp
      · have a : Spot.hid r' y ≠ Spot.hid r z := fun e => t (by cases e; rfl)
        have b : (Sum.inr (r', y) : Point ⊕ Run c.p × Point) ≠ .inr (r, z) := fun e => t (Sum.inr.inj e)
        simpa [update_of_ne a, update_of_ne b, update_of_ne t] using h3 r' y
abbrev keepOwn : (x : Call c) → Common.Tab (Own c) → Moves c (Two Move.Reply (Own c) x × Common.Tab (Own c)) := keeps Own.law
theorem flat_sim (ω : Table c.p lock) (P : Steps c α) {s U S T} (h : Tied S T) : Sim (fun r r' => r.1.1 = r'.1.1.1 ∧ r.1.2.1 = r'.1.2)
    ((P.serve (hostOn ω) (s, U)).serve (peek Spot.law) S) (cooked ((P.serve keepOwn T).serve (model ω) s) U) := by
  induction P generalizing s U S T with
  | ret a => exact .pure ⟨rfl, rfl⟩
  | draw l k ih => exact Sim.same (sample l) fun b => ih b h
  | ask x k ih =>
    have e1 : ((Prog.ask x k).serve (hostOn ω) (s, U)).serve (peek Spot.law) S = ((hostOn ω x (s, U)).serve (peek Spot.law) S : Pg _) >>= fun r =>
        ((k r.1.1).serve (hostOn ω) r.1.2).serve (peek Spot.law) r.2 := serve_seq ..
    have e2 : cooked (((Prog.ask x k).serve keepOwn T).serve (model ω) s) U = cooked ((keepOwn x T).serve (model ω) s) U >>= fun r =>
        cooked (((k r.1.1.1).serve keepOwn r.1.1.2).serve (model ω) r.1.2) r.2 :=
      (congrArg (cooked · U) (serve_seq ..)).trans (cooked_seq ..)
    rw [e1, e2]
    refine Sim.bind (Rel := fun r r' => r.1.1 = r'.1.1.1 ∧ r.1.2 = (r'.1.2, r'.2) ∧ Tied r.2 r'.1.1.2) ?_ ?_
    · rcases x with mv | x
      · have : cooked ((keepOwn (.inl mv) T).serve (model ω) s) U = (fun y => (((y.1.1, T), y.1.2), y.2)) <$> cooked (model ω mv s) U := by
          simp only [keepOwn, keeps, serve_map, serve_call, cooked]
        rw [hostOn, serve_closed, this, whole]
        generalize cooked (model ω mv s) U = q
        rw [Functor.map_map, ← bind_pure_comp, ← bind_pure_comp]
        exact Sim.same q fun y => .pure ⟨rfl, rfl, h⟩
      · have : cooked ((keepOwn (.inr x) T).serve (model ω) s) U = (fun y => ((y, s), U)) <$> peek Own.law x T := by
          simp only [keepOwn, keeps, peek]
          cases T x <;> rfl
        rw [hostOn, serve_map, this, ← bind_pure_comp, ← bind_pure_comp]
        exact (own_tied x h).bind fun r r' t => .pure ⟨t.1, rfl, t.2⟩
    · rintro ⟨⟨v, z⟩, S'⟩ ⟨⟨⟨v', T'⟩, s'⟩, U'⟩ ⟨e, e', t⟩
      dsimp only at e e' t ⊢
      subst e e'
      exact ih v t
theorem game_lazy : mean (lazy Spot.law (gameOn (B.serve (shim (keysOf named 0)) .empty) fun ω y => Wins ω count n y.1) fun _ => none) ind ≤
    odds (Engine.game H GyreHelped.expand slots count n (toModel named B)) id := by
  rw [lazy_peek, mean_map]
  have : Sim (fun a b => a.1 → b) ((gameOn (B.serve (shim (keysOf named 0)) .empty) fun ω y => Wins ω count n y.1).serve (peek Spot.law) fun _ => none)
      (Engine.game H GyreHelped.expand slots count n (toModel named B)) := by
    let dec (y : Run c.p × Bytes × Bytes) : Run c.p × Bytes × Sig := let x := Fips204.sigDecode Fips204.ml65 y.2.2
      (y.1, y.2.1, Fips204.toSig x.1 x.2.1 (x.2.2.getD (.replicate _ (.replicate _ false))))
    have e1 : toModel named B = (fun y => dec y.1.1) <$> (B.serve (shim (keysOf named 0)) .empty).serve keepOwn fun _ => none := by
      rw [toModel, aside, bind_map_left, ← bind_pure_comp]; rfl
    have e2 (ω : Table c.p lock) : aside Oracle.law ((toModel named B).serve (model ω) .empty) = (fun r => (dec r.1.1.1.1, r.1.2)) <$>
        cooked (((B.serve (shim (keysOf named 0)) .empty).serve keepOwn fun _ => none).serve (model ω) .empty) fun _ => none := by
      rw [e1, serve_map, aside, serve_map, Functor.map_map]; rfl
    unfold gameOn Engine.game Engine.play
    erw [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    refine Sim.same (sample (tables c.p lock)) fun ω => ?_
    erw [serve_map, ← bind_pure_comp, e2, LawfulMonad.bind_assoc, bind_map_left]
    refine (flat_sim ω _ ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩).bind ?_
    rintro ⟨⟨⟨y, k⟩, s, U⟩, S⟩ ⟨⟨⟨_, T⟩, _⟩, U'⟩ ⟨rfl, rfl⟩
    by_cases win : Wins ω count n y s
    · exact Sim.congr_right (congrArg (fun x : Pg Prop => x >>= _) win.1) (Sim.pure fun _ => ⟨trivial, win.2⟩)
    · refine .of_forall _ ?_
      rintro _ t
      exact absurd t win
  have := this (fun a => ind a.1) (fun b => ind b) (fun _ => ind_le_one _) fun _ _ => ind_mono
  rwa [one_mul, add_zero] at this
theorem midModel : MidModel := fun _ named count n B =>
  (lazyTwo_eq _ _).trans_le ((lazy_le (mid_fixed named count n B)).trans (game_lazy named count n B))
end Refine.GyreHelpedBatch.Play.Hashed
