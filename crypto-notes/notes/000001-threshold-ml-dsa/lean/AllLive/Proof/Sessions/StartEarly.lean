import AllLive.Proof.Plan.Stored
import AllLive.Proof.Tools.Early
import Common.Hops.Main
/-! # The dealer's draws at the start, and the matrix planted at its seed

In the game with a drawing dealer, the seed, the pieces and the keys may be drawn at the start, and the matrix may be
drawn beside them and stand at the seed, with no change of distribution. -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
open Rime (Key)
variable {G : Setting} {Z α β : Type} {V : Z → Type}

/-- The dealer's draws: the seed, the pieces (none where 32 draws fail) and the table of keys. -/
structure Vals (G : Setting) where (rho : Rho) (x : G.Party → Option Pair) (table : G.Party → G.Party → Key)
def valsLaw (G : Setting) : PMF (Vals G) := do
  let rho ← unif Rho; let x ← each G.r.N fun i => G.r.dealtLaw i 32; let table ← unif (G.Party → G.Party → Key)
  pure ⟨rho, x, table⟩
/-- The dealer of `drawn true` on drawn values. -/
def dealVals (v : Vals G) (ek : G.Party → G.κ.EK) : G.Code (Option (Dealt G.r G.κ)) :=
  if G.κ.Fit ek then
    if ∀ i, (v.x i).isSome then do
      let x (i : G.Party) := (v.x i).getD 0
      let keys (i j : G.Party) := v.table (min i j) (max i j)
      let t := image (← H (.expandA v.rho)) (∑ i, x i); let head : Head := ⟨v.rho, high t, low t⟩
      let parcels ← each G.r.N fun i => do
        let c := G.κ.enc (ek i) (← sample (unif Key))
        if i ∈ G.C then wrap head i (pack (x i), keys i) c else (c.1, ·) <$> sample (unif (Share G.r × Key))
      pure (some ⟨⟨head, ← each G.r.N fun i => H (.parcel (parcels i))⟩, parcels, x, keys⟩)
    else pure none
  else pure none
theorem dealDrawn_same (ek : G.Party → G.κ.EK) :
    (dealDrawn true ek).Same (sample (valsLaw G) >>= fun v => dealVals v ek) := by
  by_cases f : G.κ.Fit ek
  · simp only [dealDrawn, dealVals, f, if_true, valsLaw]
    refine .trans ?_ (Prog.Same.sample_bind _ _ _).symm
    refine Prog.Same.right _ fun rho => ?_
    refine .trans ?_ (Prog.Same.sample_bind _ _ _).symm
    refine Prog.Same.right _ fun x => ?_
    refine .trans ?_ (Prog.Same.sample_bind _ _ _).symm
    refine .trans ?_ (Prog.Same.right _ fun table => (Prog.Same.sample_pure _ _).symm)
    dsimp only
    by_cases a : ∀ i, (x i).isSome
    · rw [if_pos a]
      exact Prog.Same.right _ fun table => by rw [if_pos a]
    · rw [if_neg a]
      exact .trans (Prog.Same.sample_const _ _).symm (Prog.Same.right _ fun _ => by rw [if_neg a])
  · simp only [dealDrawn, dealVals, f, if_false]
    exact .trans (Prog.Same.sample_const _ _).symm (Prog.Same.right _ fun _ => .refl _)

/-! ## The hosts -/
/-- The host of `drawn true`, with a way to deal. -/
def hostWith (dealer : (G.Party → G.κ.EK) → G.Code (Option (Dealt G.r G.κ))) :
    (x : Ora G.r G.κ ⊕ Req G) → (G.Party → Dig) × State G → G.Code (Reply G x × ((G.Party → Dig) × State G))
  | .inl z, s => (·, s) <$> call z
  | .inr x, (seeds, s) => (fun y => (y.1, seeds, y.2)) <$> answer (eks seeds) dealer loadDealt x s
def Trig : Ora G.r G.κ ⊕ Req G → (G.Party → Dig) × State G → Prop
  | .inr (.deal _), s => ¬ s.2.asked
  | _, _ => False
theorem answer_dealer (ek : G.Party → G.κ.EK) (d d') (x : Req G) (s : State G) (h : ∀ ek', x ≠ .deal ek') :
    answer ek d loadDealt x s = answer ek d' loadDealt x s := by
  cases x with
  | deal ek' => exact absurd rfl (h ek')
  | _ => rfl
theorem answer_asked (ek : G.Party → G.κ.EK) (d) (x : Req G) (s : State G) (hs : s.asked) :
    Leaves (fun r : x.Rep × State G => r.2.asked) (answer ek d loadDealt x s) := by
  cases x with
  | deal ek' => simp only [answer, hs, if_true]; exact hs
  | load i p =>
    simp only [answer]; split
    · split_ifs
      · exact leaves_map' _ fun _ => hs
      · exact hs
    · exact hs
  | commit i =>
    simp only [answer]; split
    · split_ifs
      · exact leaves_bind' fun _ => leaves_map' _ fun _ => hs
      · exact hs
    · exact hs
  | reveal n ctx msg cms sum =>
    simp only [answer]; split
    · split_ifs
      · exact leaves_map' _ fun r => by cases r <;> exact hs
      · exact hs
    · exact hs
  | flag n sds => simp only [answer]; split <;> [exact leaves_map' _ fun _ => hs; exact hs]
  | respond n want => simp only [answer]; split <;> [exact leaves_map' _ fun _ => hs; exact hs]
theorem answer_fresh (ek : G.Party → G.κ.EK) (d) (x : Req G) (s : State G) (hs : ¬ s.asked) (h : ∀ ek', x ≠ .deal ek') :
    Leaves (fun r : x.Rep × State G => ¬ r.2.asked) (answer ek d loadDealt x s) := by
  cases x with
  | deal ek' => exact absurd rfl (h ek')
  | load i p =>
    simp only [answer]; split
    · split_ifs
      · exact leaves_map' _ fun _ => hs
      · exact hs
    · exact hs
  | commit i =>
    simp only [answer]; split
    · split_ifs
      · exact leaves_bind' fun _ => leaves_map' _ fun _ => hs
      · exact hs
    · exact hs
  | reveal n ctx msg cms sum =>
    simp only [answer]; split
    · split_ifs
      · exact leaves_map' _ fun r => by cases r <;> exact hs
      · exact hs
    · exact hs
  | flag n sds => simp only [answer]; split <;> [exact leaves_map' _ fun _ => hs; exact hs]
  | respond n want => simp only [answer]; split <;> [exact leaves_map' _ fun _ => hs; exact hs]
theorem early_late : EarlyLate (valsLaw G) (fun v => hostWith (dealVals v)) (hostWith (dealDrawn true)) Trig (fun s => s.2.asked) where
  done x s d := by
    refine ⟨fun v => ?_, ?_⟩
    · rcases x with z | x
      · rfl
      · cases x with
        | deal ek' => simp only [hostWith, answer, d, if_true]
        | _ => rfl
    · rcases x with z | x
      · exact leaves_map' _ fun _ => d
      · exact leaves_then (answer_asked _ _ x s.2 d) fun r hr => leaves_ret' hr
  quiet x s d t := by
    rcases x with z | x
    · exact ⟨fun _ => rfl, leaves_map' _ fun _ => d⟩
    · have h : ∀ ek', x ≠ .deal ek' := by rintro ek' rfl; exact t d
      refine ⟨fun v => ?_, leaves_then (answer_fresh _ _ x s.2 d h) fun r hr => leaves_ret' hr⟩
      obtain ⟨seeds, st⟩ := s
      show (fun y => (y.1, seeds, y.2)) <$> answer (eks seeds) (dealVals v) loadDealt x st =
        (fun y => (y.1, seeds, y.2)) <$> answer (eks seeds) (dealDrawn true) loadDealt x st
      rw [answer_dealer _ _ _ x st h]
  trig x s d t := by
    rcases x with z | (ek' | _ | _ | _ | _ | _) <;> try exact absurd t id
    obtain ⟨seeds, st⟩ := s
    have d' : st.asked = false := by simpa using d
    refine ⟨?_, fun v => ?_⟩
    · show ((fun y => (y.1, seeds, y.2)) <$> answer (eks seeds) (dealDrawn true) loadDealt (.deal ek') st).Same
        (sample (valsLaw G) >>= fun v => (fun y => (y.1, seeds, y.2)) <$> answer (eks seeds) (dealVals v) loadDealt (.deal ek') st)
      simp only [answer, d', Bool.false_eq_true, if_false]
      refine (Prog.Same.map (Prog.Same.map (dealDrawn_same _) _) _).trans ?_
      simp only [map_eq_bind, bind_assoc]
      exact .refl _
    · show Leaves _ ((fun y => (y.1, seeds, y.2)) <$> answer (eks seeds) (dealVals v) loadDealt (.deal ek') st)
      simp only [answer, d', Bool.false_eq_true, if_false]
      exact leaves_then (leaves_map' (P := fun y : Reply G (.inr (.deal ek')) × State G => y.2.asked) _ fun _ => rfl) fun a h => leaves_ret' h

/-! ## A cell at the start -/
/-- A call at `z₀` is answered by `v`. -/
def plant (z₀ : Z) (v : V z₀) (z : Z) : Prog Z V (V z) := if h : z₀ = z then pure (cast (congrArg V h) v) else call z
theorem lazy_early (ν : (z : Z) → PMF (V z)) (z₀ : Z) (p : Prog Z V α) (T : Tab V) (h : T z₀ = none) :
    lazy ν p T = (ν z₀).bind fun v => lazy ν p (update T z₀ (some v)) := by
  induction p generalizing T with
  | ret a => rw [lazy_ret]; simp only [lazy_ret, PMF.bind_const]
  | draw q k ih =>
    rw [lazy_draw]; simp only [lazy_draw]
    rw [PMF.bind_comm]; exact congrArg _ (funext fun b => ih b T h)
  | ask z k ih =>
    by_cases e : z = z₀
    · subst e; rw [lazy_ask_none k h]
      exact congrArg _ (funext fun v => by rw [lazy_ask_some k (update_self ..)])
    · cases hz : T z with
      | some w =>
        rw [lazy_ask_some k hz, ih w T h]
        exact congrArg _ (funext fun v => by rw [lazy_ask_some k (by rw [update_of_ne e]; exact hz)])
      | none =>
        rw [lazy_ask_none k hz]
        simp only [fun w => ih w (update T z (some w)) (by rw [update_of_ne (Ne.symm e)]; exact h)]
        rw [PMF.bind_comm]
        refine congrArg _ (funext fun v => ?_)
        rw [lazy_ask_none k (by rw [update_of_ne e]; exact hz)]
        exact congrArg _ (funext fun w => by rw [update_comm e])
theorem lazy_set (ν : (z : Z) → PMF (V z)) (z₀ : Z) (v : V z₀) (p : Prog Z V α) (T : Tab V) (h : T z₀ = some v) :
    lazy ν p T = lazy ν (p.via (plant z₀ v)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => rw [via_draw', lazy_draw, lazy_draw]; exact congrArg _ (funext fun b => ih b T h)
  | ask z k ih =>
    rw [via_ask']
    by_cases e : z₀ = z
    · subst e
      simp only [plant, dif_pos rfl, cast_eq]
      rw [lazy_ask_some k h]; exact ih v T h
    · simp only [plant, dif_neg e]
      cases hz : T z with
      | some w => rw [lazy_ask_some k hz, call_bind', lazy_ask_some _ hz]; exact ih w T h
      | none =>
        rw [lazy_ask_none k hz, call_bind', lazy_ask_none _ hz]
        exact congrArg _ (funext fun w => ih w _ (by rw [update_of_ne e]; exact h))
where
  via_draw' {β : Type} (q : PMF β) (k : β → Prog Z V α) (r : (z : Z) → Prog Z V (V z)) :
    (Prog.draw q k).via r = .draw q fun b => (k b).via r := rfl
  via_ask' (z : Z) (k : V z → Prog Z V α) (r : (z : Z) → Prog Z V (V z)) :
    (Prog.ask z k).via r = r z >>= fun y => (k y).via r := rfl
  call_bind' (z : Z) (f : V z → Prog Z V α) : (call z >>= f) = .ask z f := rfl
theorem lazy_unset (ν : (z : Z) → PMF (V z)) (z₀ : Z) (v : V z₀) (p : Prog Z V α) (T : Tab V) (h : T z₀ = none) :
    lazy ν (p.via (plant z₀ v)) (update T z₀ (some v)) = lazy ν (p.via (plant z₀ v)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => rw [lazy_set.via_draw', lazy_draw, lazy_draw]; exact congrArg _ (funext fun b => ih b T h)
  | ask z k ih =>
    rw [lazy_set.via_ask']
    by_cases e : z₀ = z
    · subst e; simp only [plant, dif_pos rfl, cast_eq]; exact ih v T h
    · simp only [plant, dif_neg e]
      rw [lazy_set.call_bind']
      cases hz : T z with
      | some w =>
        rw [lazy_ask_some _ hz, lazy_ask_some _ (by rw [update_of_ne (Ne.symm e)]; exact hz)]; exact ih w T h
      | none =>
        rw [lazy_ask_none _ hz, lazy_ask_none _ (by rw [update_of_ne (Ne.symm e)]; exact hz)]
        refine congrArg _ (funext fun w => ?_)
        rw [update_comm e]
        exact ih w _ (by rw [update_of_ne e]; exact h)
/-- A cell that is not set yet may be drawn at the start and planted. -/
theorem lazy_plant (ν : (z : Z) → PMF (V z)) (z₀ : Z) (p : Prog Z V α) (T : Tab V) (h : T z₀ = none) :
    lazy ν p T = (ν z₀).bind fun v => lazy ν (p.via (plant z₀ v)) T := by
  rw [lazy_early ν z₀ p T h]
  exact congrArg _ (funext fun v => (lazy_set ν z₀ v p _ (update_self ..)).trans (lazy_unset ν z₀ v p T h))

/-! ## The game with a drawing dealer -/
/-- The run of `drawn true` on drawn values and a planted matrix. -/
def earlyRun (A : Adversary G) (seeds : G.Party → Dig) (v : Vals G) (M : Mat) : G.Code Bool :=
  ((A (shown (eks seeds))).serve (hostWith (dealVals v)) (seeds, State.start) >>= fun r => verdict r.1 r.2.2).via
    (plant (.inr (.expandA v.rho)) M)
theorem drawn_chance (A : Adversary G) : ENNReal.ofReal ((drawn G true).chance A) =
    avg (unif (G.Party → Dig)) fun seeds => avg (valsLaw G) fun v => avg (unif Mat) fun M =>
      lazy Ora.law (earlyRun A seeds v M) (fun _ => none) true := by
  rw [drawn, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp only [play, bind_eq, Law.bind_assoc]
  rw [show ∀ (f : (G.Party → Dig) → G.Code Bool), (sample (unif (G.Party → Dig))).bind f = Prog.draw _ f from fun _ => rfl,
    lazy_draw, PMF.bind_apply]
  refine tsum_congr fun seeds => congrArg _ ?_
  simp only [pure, Prog.bind]
  have e := Prog.Same.lazy_eq (Prog.Same.left (serve_early early_late (A (shown (eks seeds))) (seeds, State.start)
    (by simp [State.start])) fun r => verdict r.1 r.2.2) Ora.law (fun _ => none)
  change lazy Ora.law ((Prog.serve (hostWith (dealDrawn true)) (A (shown (eks seeds))) (seeds, State.start)).bind
    fun r => verdict r.1 r.2.2) _ true = _
  rw [← bind_eq, ← e]
  simp only [bind_eq, Law.bind_assoc]
  rw [show ∀ (f : Vals G → G.Code Bool), (sample (valsLaw G)).bind f = Prog.draw _ f from fun _ => rfl, lazy_draw,
    PMF.bind_apply]
  refine tsum_congr fun v => congrArg _ ?_
  rw [lazy_plant Ora.law (.inr (.expandA v.rho)) _ _ rfl, PMF.bind_apply]
  rfl
end AllLive.Proof
