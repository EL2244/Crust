import Graupel.Keygen.Links.Witness.Plants
/-! # The relay ends well, and the forger wins after it -/
noncomputable section
namespace Graupel.Keygen.Links.Relay
open Classical Finset Function Common Common.Threshold Whole Store
open Graupel.Control (Sure sure_bind sure_map)
open _root_.Graupel.Keygen.Links.Control
open Whole.Control (rate)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} {E : Evaluator} {F : Primitives E} {β : Type}

theorem seeds_eq (cut) (p : Player Λ T N F β) (test) : .ofReal (trial Λ T N F cut p test) = overSeeds fun x =>
    worth law ((fun r => test x.d r.1 r.2.2.1) <$> p.serve (answers T N F cut x.d.whole) (first T N F)) (x.table T N) :=
  (trial_eq F cut p test).trans (worth_seeds _)
theorem trial_nonneg (cut) (p : Player Λ T N F β) (test) : 0 ≤ trial Λ T N F cut p test := Env.pr_nonneg ..
theorem trial_ge {mark pads} {p : Player Λ T N F β} {test} (h : ∀ x : Seed, x.d ∈ Whole.Drawn.law.support → ∀ g, Agrees g (x.table T N) →
      x.Good T N (·.bit = 1) → (x.walk T N g mark pads).Plays F x.d.whole p (first T N F) fun a u => test x.d a u.2.1) :
    rate T N ∅ (·.bit = 1) ≤ trial Λ T N F (cutting mark pads) p test := by
  refine (ENNReal.ofReal_le_ofReal_iff (trial_nonneg ..)).1 ?_
  rw [rate_eq, seeds_eq]
  exact overSeeds_mono fun x m => le_worth _ _ fun g e c => sure_map.2 (h x m g e c)
theorem plays_name {K : Store Λ} {w p} {P : β → _} (h : K.Plays F w p (true, (fun i => { Seat.blank i with held := handed K.N ∅ 0 w i, round := 22 },
      firstConfig T K.N ∅ F, []), ⟨default, 0, fun _ => none⟩) P) :
    K.Plays F w ((.ask (.inr 0) .ret : Player Λ T K.N F Unit) >>= fun _ => p) (first T K.N F) P := h
/-- The relay of the claims is the run from round 22, after the naming of the shares. -/
theorem plays_upTo (x : Seed) {g mark pads k} (h : (x.walk (Λ := Λ) T N g mark pads).Tied) (hk : k ≤ 9)
    (fine : ∀ ι, 23 ≤ ι → ι < 23 + k → (x.walk T N g mark pads).Fine ι) : let W := x.walk T N g mark pads
    W.Plays F x.d.whole (upTo Λ T N F k) (first T N F) fun y u => y = (W.parts k, W.said (23 + k)) ∧ W.At (W.log F) (W.spot (23 + k)) u :=
  plays_name (Walk.plays_begun (keys := 0) h hk fine (Walk.waits true))
theorem plays_good (x : Seed) {g mark pads k} (h : (x.walk (Λ := Λ) T N g mark pads).Tied) (hk : k ≤ 9) (good : x.Good T N (·.bit = 1)) :
    let W := x.walk T N g mark pads
    W.Plays F x.d.whole (upTo Λ T N F k) (first T N F) fun y u => y = (W.parts k, W.said (23 + k)) ∧ W.At (W.log F) (W.spot (23 + k)) u :=
  plays_upTo x h hk fun _ a _ => Walk.fine h good.1 good.2 a (by omega)

/-! ## Counts -/
theorem upTo_calls {o : Call Λ T N F ⊕ Names → Bool} {a : ℕ} (name : ∀ σ, (o (.inr σ)).toNat ≤ a)
    (step : ∀ x, (o (.inl (.inr (.inr (.inr x))))).toNat ≤ a) (k) : (upTo Λ T N F k).Calls o (a + (128 * a + k * (128 * a))) := by
  have round (f : Party → Order Λ) : (each 128 fun i => order Λ T N F i (f i)).Calls o (128 * a) :=
    Prog.Calls.each fun i => ⟨step (i, f i), fun _ => trivial⟩
  have rounds (l : List ℕ) (y) : (l.foldlM (fun y ι => common Λ T N F (sums ι) y) y).Calls o (l.length * (128 * a)) := by
    induction l generalizing y with
    | nil => trivial
    | cons ι l ih => exact ((round _).map.bind fun y => ih y).mono (by rw [List.length_cons, add_mul, one_mul, add_comm])
  exact ((Prog.Calls.call _).mono (name 0)).bind fun _ => (round _).bind fun m => (rounds _ _).mono (by rw [List.length_range'])

/-! ## The claims -/
theorem same : Same := fun Λ T N E F A test => by
  have e := Trials.chance_eq { wire Λ T N ∅ (fun _ => True) F with last := fun _ s => pure (test s.1) } N ∅ A
  refine (ENNReal.ofReal_eq_ofReal_iff (trial_nonneg ..) (show 0 ≤ ending A test from Env.pr_nonneg ..)).1 ?_
  refine (trial_eq (β := Forgery types) F prim (A ()) fun _ _ => test).trans
    (Eq.trans (congrArg (mean Whole.Drawn.law) (funext fun d => ?_)) (show _ = ENNReal.ofReal (ending A test) from e.symm))
  rw [answers_prim, show Early.known N ∅ { wire Λ T N ∅ (fun _ => True) F with last := fun _ s => pure (test s.1) } d.whole =
    Early.known N ∅ (wire Λ T N ∅ (fun _ => True) F) d.whole from funext fun x => funext fun _ => by cases x <;> rfl]
  rfl
theorem ends : Ends := fun Λ T N E F two room most => by
  refine ⟨⟨(upTo_calls (a := 0) (fun _ => le_rfl) (fun _ => le_rfl) 9).map.law, (upTo_calls (a := 0) (fun _ => le_rfl) (fun _ => le_rfl) 9).map.law,
    (upTo_calls (a := 1) (fun _ => le_rfl) (fun _ => le_rfl) 9).map.law⟩, ?_⟩
  rw [← cutting_none]
  refine trial_ge fun x _ g e good => ?_
  have h := x.tied (by omega) room most e (fun _ => False) True
  exact (plays_good x h le_rfl good).mono fun _ _ hu => Walk.stored h good.2 hu.2
theorem Walk.plays_won {W : Walk Λ} (h : W.Tied) (sizes : Whole.Control.Sizes W.T W.N ∅ W.d.made W.f W.P) (hd : W.d ∈ Whole.Drawn.law.support)
    {w} {u : Stage Λ W.T W.N F} (msg)
    (run : W.Plays F w (upTo Λ W.T W.N F 9) u fun y u => y = (W.parts 9, W.said 32) ∧ W.At (W.log F) (W.spot 32) u) :
    W.Plays F w (Links.Control.forging Λ W.T W.N F msg ()) u fun f u' => Sure W.g ((wire Λ W.T W.N ∅ (fun _ => True) F).last f u'.2) id := by
  refine run.bind ?_
  rintro _ _ ⟨rfl, hu⟩
  exact plays_breaking h sizes hd hu msg
theorem won : Won := fun Λ T N E F two room most msg => by
  refine (ENNReal.ofReal_le_ofReal_iff (Env.pr_nonneg ..)).1
    (le_of_le_of_eq ?_ (Trials.chance_eq (wire Λ T N ∅ (fun _ => True) F) N ∅ (Links.Control.forging Λ T N F msg)).symm)
  refine (rate_eq _).trans_le (le_of_le_of_eq (overSeeds_mono fun x m => le_worth _ _ fun g e good => sure_bind.2 ?_)
    (worth_seeds (T := T) (N := N) fun d => (Links.Control.forging Λ T N F msg ()).serve (Early.known N ∅ (wire Λ T N ∅ (fun _ => True) F) d.whole)
      (first T N F) >>= fun r => (wire Λ T N ∅ (fun _ => True) F).last r.1 r.2.2).symm)
  have h := x.tied (by omega) room most e (fun _ => False) True
  rw [← answers_prim, ← cutting_none]
  have := Walk.plays_won h good.2 m msg (plays_good (F := F) x h le_rfl good)
  exact this
end Graupel.Keygen.Links.Relay
