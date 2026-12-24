import GyreHelped.Engine.Proof.Carry.Middle
import GyreHelped.Engine.Proof.Carry.Relabel
import GyreHelped.Engine.Proof.Carry.Counts
import GyreHelped.Engine.Proof.Carry.Tools
/-! # The middle game's host where the simulator runs the game's own host

Where the simulator answers a move by the game's host on its own table (`simHost`), the middle game runs that host over no outer
world: with an empty table of `G`, the simulator's answers of its host's calls pass them on (one call of `G` at most, in round 3),
and the bare layer is never called (`midAnswer_host`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common
variable {p : Setup} {L : Layer.LockField} {α β : Type}

/-! ## Twins of one program -/

theorem TwinD.refl' {Z β : Type} {V : Z → Type} (c : Prog Z V β) : TwinD (· = ·) c c := by
  induction c with
  | ret a => exact .ret rfl
  | draw l k ih => exact .draw ih
  | ask x k ih => exact .ask ih

section Host
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The calls of `G` among the simulator's host's calls. -/
def isG : BareQ H expandA p L ⊕ Oracle p L → Bool
  | .inr (.g _) => true
  | _ => false

/-- With no call of `G`, the simulator's answers pass every call on and keep its table. -/
theorem serve_simCall_noG (c : Act p L (BareQ H expandA p L) (BareR H expandA p L) α) (hc : c.Calls (isG H expandA) 0)
    (T : GCache p L) : c.serve (simCall H expandA) T = (·, T) <$> c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hc b))
  | ask x k ih =>
    have hx : isG H expandA x = false := by
      have := hc.1; cases h : isG H expandA x <;> simp_all
    have hk : ∀ r, (k r).Calls (isG H expandA) 0 := fun r => by simpa [hx] using hc.2 r
    have e : simCall H expandA x T = (·, T) <$> call x := by
      rcases x with x | x
      · rfl
      · cases x with
        | g y => simp [isG] at hx
        | _ => rfl
    show (simCall H expandA x T).bind (fun r => (k r.1).serve (simCall H expandA) r.2) = _
    rw [e]
    simp only [Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
    show (call x).bind (fun r => (k r).serve (simCall H expandA) T) = (call x).bind fun r => (·, T) <$> k r
    congr 1; funext r; exact ih r (hk r)

/-- With one call of `G` at most, from an empty table, the simulator's answers pass every call on. -/
theorem serve_simCall_oneG (c : Act p L (BareQ H expandA p L) (BareR H expandA p L) α) (hc : c.Calls (isG H expandA) 1) :
    Prod.fst <$> c.serve (simCall H expandA) (fun _ => none) = c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hc b))
  | ask x k ih =>
    show Prod.fst <$> (simCall H expandA x (fun _ => none)).bind (fun r => (k r.1).serve (simCall H expandA) r.2) = _
    rcases x with x | x
    · have hk : ∀ r, (k r).Calls (isG H expandA) 1 := fun r => by simpa [isG] using hc.2 r
      simp only [simCall, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
      exact congrArg (Prog.ask _) (funext fun r => by rw [Prog.bind_ret_left]; simpa only [Prog.map_eq] using ih r (hk r))
    · cases x with
      | g y =>
        have hk : ∀ r, (k r).Calls (isG H expandA) 0 := fun r => by simpa [isG] using hc.2 r
        simp only [simCall, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left, ask]
        refine congrArg (Prog.ask _) (funext fun r => ?_)
        rw [Prog.bind_ret_left, serve_simCall_noG H expandA _ (hk r)]
        simp only [Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
        exact bind_pure (k r)
      | _ =>
        have hk : ∀ r, (k r).Calls (isG H expandA) 1 := fun r => by simpa [isG] using hc.2 r
        simp only [simCall, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
        exact congrArg (Prog.ask _) (funext fun r => by rw [Prog.bind_ret_left]; simpa only [Prog.map_eq] using ih r (hk r))
end Host

section Counts
variable {Q₀ : Type} {R₀ : Q₀ → Type} {α β : Type} {o : Q₀ → Bool} in
theorem z_each {n : ℕ} {f : Fin n → Prog Q₀ R₀ α} (hf : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := by
  simpa using Prog.Calls.each (a := 0) hf
variable {Q₀ : Type} {R₀ : Q₀ → Type} {α β : Type} {o : Q₀ → Bool} in
theorem z_mapM (l : List α) {f : α → Prog Q₀ R₀ β} (hf : ∀ a, (f a).Calls o 0) : (l.mapM f).Calls o 0 := by
  induction l with
  | nil => exact z_pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact z_bind (hf a) fun _ => z_bind ih fun _ => z_pure _
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L)
theorem shareOf_isG (a : Name p) (j : Fin p.N) (named : ℕ → Fin p.M → Layer.Share L p.N) :
    (shareOf (Q := BareQ H expandA p L) (R := BareR H expandA p L) a j named).Calls (isG H expandA) 0 := by
  unfold shareOf
  refine z_bind (z_each fun b => ?_) fun _ => z_pure _
  split
  · split
    · exact z_pure _
    · exact Prog.Calls.call_zero rfl 0
  · exact z_pure _
theorem digest_isG (pk : PK) (m : Bytes) :
    (digest (fun x => (pure (H x) : Act p L (BareQ H expandA p L) (BareR H expandA p L) Out)) pk m).Calls (isG H expandA) 0 := by
  simpa using Prog.Calls.digest (o := isG H expandA) (k := 0) (fun x => z_pure (H x)) pk m
/-- The game's host calls `G` once at most, but at the adversary's own call. -/
theorem answerWith_isG (ω : Table p L) (mv : Move p L) (s : State p L) (hmv : ¬ mv matches .oracle _) :
    (answerWith (Q := BareQ H expandA p L) (R := BareR H expandA p L) H expandA sl plant ω mv s).Calls (isG H expandA) 1 := by
  cases mv with
  | oracle x => exact absurd rfl hmv
  | round3 a j psi psi' =>
    simp only [answerWith]
    split
    · split
      · refine Prog.Calls.bind_le (a := 0) (b := 1) (digest_isG H expandA _ _) (fun mu => ?_) (by omega)
        split
        · refine Prog.Calls.bind_le (a := 0) (b := 1) (Prog.Calls.sample _ _) (fun g => ?_) (by omega)
          refine Prog.Calls.bind_le (a := 1) (b := 0) (Prog.Calls.call _) (fun _ => ?_) (by omega)
          repeat' (first
            | exact z_pure _
            | exact Prog.Calls.call_zero rfl 0
            | exact shareOf_isG H expandA _ _ _
            | refine z_bind ?_ fun _ => ?_)
        · trivial
      · trivial
    · trivial
  | _ =>
    refine Prog.Calls.mono ?_ (Nat.zero_le 1)
    simp only [answerWith, procStep, stepPlan]
    all_goals
      repeat' (first
        | exact z_pure _
        | exact Prog.Calls.call_zero rfl 0
        | exact Prog.Calls.sample _ 0
        | exact digest_isG H expandA _ _
        | exact shareOf_isG H expandA _ _ _
        | refine z_map ?_
        | refine z_bind ?_ fun _ => ?_
        | refine z_mapM _ fun _ => ?_
        | refine z_each fun _ => ?_
        | split)
end Counts

section Mid
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The middle game's answers of the simulator's calls, on a program that calls no outer world, pass them on. -/
theorem serve_midCall (A : Mat) (sec : Pair) (pk : PK) (K₀ : Fin p.N → Fin L.ℓ → L.F) {n : ℕ} (hs : Fin n → Bare.Draw)
    (c : Act p L (BareQ H expandA p L) (BareR H expandA p L) α) (hc : c.Calls Sum.isLeft 0) (u : Bare.State (Name p) L p.N) :
    c.serve (midCall H expandA A sec pk K₀ hs) u =
      (·, u) <$> c.via (relabel fun q => Prod.fst <$> midCall H expandA A sec pk K₀ hs (.inl q) u) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hc b))
  | ask x k ih =>
    rcases x with x | z
    · exact absurd hc.1 (by simp)
    · have hk : ∀ r, (k r).Calls Sum.isLeft 0 := fun r => by simpa using hc.2 r
      show (midCall H expandA A sec pk K₀ hs (.inr z) u).bind (fun r => (k r.1).serve _ r.2) =
        (·, u) <$> (relabel _ (.inr z)).bind fun r => (k r).via _
      simp only [midCall, relabel, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left, ask]
      exact congrArg (Prog.ask _) (funext fun r => by rw [Prog.bind_ret_left, Prog.bind_ret_left, ih r (hk r)]; rfl)

/-- **Where the simulator runs the game's host**, with an empty table of `G`, the middle game's answer is the game's host on the
simulator's table, over no outer world. -/
theorem midAnswer_host (g n : ℕ) (a : Rho × Mat) (sec : Pair) (K₀ : Fin p.N → Fin L.ℓ → L.F) (hs : Fin n → Bare.Draw)
    (ω : Table p L) (mv : Move p L) (w : MidState p L) (hmv : ¬ mv matches .oracle _)
    (hsim : simAnswer H expandA sl g n (a, image a.2 sec) ω mv w.1 = simHost H expandA sl g (a, image a.2 sec) ω mv w.1)
    (hc : w.1.gcache = fun _ => none) :
    midAnswer H expandA sl g n a sec K₀ hs ω mv w =
      (fun y => (y.1, ({ w.1 with s := y.2, gcache := fun _ => none } : SimState p L), w.2)) <$>
        answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl (planting g (a, image a.2 sec) ω) ω mv w.1.s := by
  unfold midAnswer
  rw [hsim]
  unfold simHost
  rw [hc, serve_map]
  have h1 : ((answerWith (Q := BareQ H expandA p L) (R := BareR H expandA p L) H expandA sl
      (planting g (a, image a.2 sec) ω) ω mv w.1.s).serve (simCall H expandA) fun _ => none).Calls Sum.isLeft 0 := by
    have := Prog.Calls.serve (o := Sum.isLeft) (o' := Sum.isLeft) (k := 1) (h := simCall H expandA) (fun x c => ?_)
      (answerWith_noOuter H expandA sl (planting g (a, image a.2 sec) ω) ω mv w.1.s) (fun _ => none)
    · simpa using this
    rcases x with x | x
    · simp only [simCall]
      simpa using (Prog.Calls.call (o := Sum.isLeft) (R := Two (BareR H expandA p L) Oracle.Reply) (.inl x)).map
    · cases x with
      | g y =>
        simp only [simCall]
        split
        · exact z_pure _
        · exact z_map (NoOuter.ask' _)
      | _ => simp only [simCall]; exact z_map (Prog.Calls.call_zero rfl 0)
  rw [serve_midCall H expandA _ _ _ _ _ _ h1]
  have h2 := serve_simCall_oneG H expandA _ (answerWith_isG H expandA sl (planting g (a, image a.2 sec) ω) ω mv w.1.s hmv)
  rw [← answerWith_relabel H expandA sl (planting g (a, image a.2 sec) ω)
    (fun q => Prod.fst <$> midCall H expandA a.2 sec (PK.of a (image a.2 sec)) K₀ hs (.inl q) w.2)]
  conv_rhs => rw [← h2]
  simp only [via_map, Functor.map_map]
end Mid
end GyreHelped.Engine
