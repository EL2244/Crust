import Ml87.Glaze.Moulin.Proof.Engine.RunShape
-- A copy of `Moulin.Proof.Engine.RunCapFours`, cut to what is used here, with no constant changed.
open Common.Coin
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {α β : Type}
inductive Fours : PartyProg G α → ℕ → Prop
  | ret (a : α) (n) : Fours (.ret a) n
  | coin {m k n} : (∀ i, Fours (k i) n) → Fours (.coin m k) n
  | draw {l k n} : (∀ z, Fours (k z) n) → Fours (.ask (.draw l) k) n
  | fly {m k n} : m.echo ≠ some .four → (∀ got, Fours (k got) n) → Fours (.ask (.send m) k) n
  | four {m k n} : (∀ got, Fours (k got) n) → Fours (.ask (.send m) k) (n + 1)
variable {a b n : ℕ}
theorem Fours.succ {p : PartyProg G α} (h : Fours p n) : Fours p (n + 1) := by
  induction h with
  | ret a n => exact .ret a _
  | coin _ ih => exact .coin ih
  | draw _ ih => exact .draw ih
  | fly h _ ih => exact .fly h ih
  | four _ ih => exact .four ih
theorem Fours.weaken {p : PartyProg G α} (h : Fours p a) (hab : a ≤ b) : Fours p b := by
  induction hab with
  | refl => exact h
  | step _ ih => exact ih.succ
theorem Fours.bind {p : PartyProg G α} {f : α → PartyProg G β} (h : Fours p a) (hf : ∀ x, Fours (f x) b) : Fours (p >>= f) (a + b) := by
  induction h with
  | ret x n => exact (hf x).weaken (by omega)
  | coin _ ih => exact .coin ih
  | draw _ ih => exact .draw ih
  | fly h _ ih => exact .fly h ih
  | @four _ _ n _ ih => exact (show n + b + 1 = n + 1 + b by omega) ▸ .four ih
theorem Quiet.fours {p : PartyProg G α} (hp : Quiet p) : Fours p 0 := by
  induction p with
  | ret a => exact .ret a _
  | coin n k ih => exact .coin fun i => ih i (hp i)
  | ask x k ih =>
    cases x with
    | draw l => exact .draw fun z => ih z (hp.2 z)
    | send m => exact absurd hp.1 (by simp)
theorem fours_bind {p : Steps G α} {f : α → Steps G β} (hp : Fours p.run a) (hf : ∀ x, Fours (f x).run b) :
    Fours (p >>= f).run (a + b) := hp.bind fun o => by cases o with | none => exact .ret _ _ | some x => exact hf x
theorem fours_then {p : Steps G α} {f : α → Steps G β} (hp : Fours p.run 0) (hf : ∀ x, Fours (f x).run n) :
    Fours (p >>= f).run n := (fours_bind hp hf).weaken (by omega)
theorem fours_quiet {q : PartyProg G α} (hq : Quiet q) : Fours (OptionT.lift q).run 0 := hq.fours.bind (b := 0) fun _ => .ret _ _
theorem fours_guard (c : Prop) [Decidable c] : Fours (guard c : Steps G Unit).run 0 := by
  unfold guard; split <;> exact .ret _ _
theorem fours_call (m : Sent G) : Fours (OptionT.lift (call (Port.send m)) : Steps G _).run (if m.echo = some .four then 1 else 0) := by
  split
  · exact .four fun _ => .ret _ _
  next h => exact .fly h fun _ => .ret _ _
theorem fours_fly (D : Scene G) (j : Party G) (k : ℕ) (m : Sent G) {f : Got G × Scene G → Steps G β}
    (hf : ∀ r, Fours (f (r, D.took k r)).run n) : Fours (D.exchange j k m >>= f).run ((if m.echo = some .four then 1 else 0) + n) := by
  rw [fly_eq, bind_assoc]
  refine fours_bind (fours_call m) fun r => ?_
  rw [bind_assoc]
  exact fours_then (fours_guard _) fun _ => by rw [pure_bind]; exact hf r
theorem fours_fly0 (D : Scene G) (j : Party G) (k : ℕ) {m : Sent G} (hm : m.echo ≠ some .four) {f : Got G × Scene G → Steps G β}
    (hf : ∀ r, Fours (f (r, D.took k r)).run n) : Fours (D.exchange j k m >>= f).run n :=
  (fours_fly D j k m hf).weaken (by simp [hm])
theorem fours_opening {e : Echo} (he : e ≠ .four) (c : Coins G) : Fours (opening e c).run 0 :=
  .fly (fun h => he (Option.some.inj h)) fun _ => .ret _ _
theorem fours_shows (D : Scene G) (j : Party G) (σ given) {p : Rounds G (Option β)} {say} (hp : p.Lists say) (h seen) :
    Fours (D.shows j σ given p h seen).run 0 := by
  induction p generalizing h seen say with
  | done b => exact .ret _ _
  | step toss y v k ih =>
    unfold Scene.shows
    obtain ⟨rfl, -, hk⟩ := hp
    exact (fours_bind (fours_call _) fun r => fours_then (fours_guard _) fun _ => ih _ (hk _) _ _).weaken (by simp)
variable (D : Scene G) (j : Party G) (x : FirstDraws G)
theorem fours_middle (h : D.L.Fits D.t) (σ given lo r) : Fours (D.middle j σ given lo r).run 0 := by
  unfold Scene.middle
  refine fours_bind (b := 0) (fours_shows D j _ _ (h.lists _ _) _ _) fun o => ?_
  obtain ⟨_ | out, h, seen⟩ := o
  · exact .ret _ _
  · exact fours_then (fours_quiet (Quiet.unif _)) fun c => fours_then (fours_opening (by nofun) _) fun _ => .ret _ _
theorem fours_finish (γ B z pr) : Fours (D.finish j γ B z pr).run 0 := by
  unfold Scene.finish
  exact fours_then (fours_guard _) fun _ => fours_fly0 _ _ _ (by nofun) fun _ => fours_guard _
attribute [local irreducible] family elt in
theorem fours_member (h : D.L.Fits D.t) : Fours (D.party j x).run (if D.t.to.isSome then 1 else 0) := by
  unfold Scene.party Scene.front Front.back Scene.products
  simp only [bind_assoc, pure_bind]
  refine fours_fly0 _ _ _ (by nofun) fun _ => ?_
  refine fours_then (fours_quiet (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _))) fun _ => ?_
  refine fours_then (fours_quiet (Quiet.unif _)) fun _ => fours_fly0 _ _ _ (by nofun) fun _ => ?_
  refine fours_then (fours_guard _) fun _ => fours_then (fours_quiet (Quiet.unif _)) fun _ => ?_
  refine fours_then (fours_quiet (Quiet.family fun _ => Quiet.elt _ (Quiet.draw _))) fun _ => ?_
  refine fours_then (fours_guard _) fun _ => (fours_fly (n := 0) _ _ _ _ fun _ => ?_).weaken ?_
  · refine fours_then (fours_guard _) fun _ => fours_bind (b := 0) (fours_middle _ j (by exact h) _ _ _ _) fun _ => ?_
    refine fours_then (fours_quiet (Quiet.secrets _ _)) fun _ => fours_then (fours_guard _) fun _ => ?_
    refine fours_then (fours_quiet (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.cube _))) fun _ => ?_
    refine fours_then (fours_quiet (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt _ (Quiet.draw _))) fun _ => ?_
    refine fours_fly0 _ _ _ (by nofun) fun _ => fours_then (fours_quiet (Quiet.unif _)) fun _ => ?_
    refine fours_then (fours_opening (by nofun) _) fun _ => fours_then (fours_guard _) fun _ => ?_
    exact fours_then (fours_finish _ _ _ _ _ _) fun _ => .ret _ _
  · simp only [Scene.took]
    by_cases h1 : D.t.to.isSome <;> simp [h1]
theorem fours_newcomer (r : ℕ) : Fours (newcomer j r).run 1 := by
  have z {m : Sent G} (h : m.echo ≠ some .four) : Fours (OptionT.lift (call (Port.send m)) : Steps G _).run 0 :=
    .fly h fun _ => .ret _ _
  unfold newcomer
  refine fours_then (z nofun) fun _ => fours_then (z nofun) fun _ => ?_
  refine fours_bind (a := 1) (b := 0) (.four fun _ => .ret _ _) fun _ => fours_then (z nofun) fun _ => ?_
  refine fours_then (fours_guard _) fun _ => fours_then ?_ fun _ => .ret _ _
  iterate 5 refine .fly nofun fun _ => ?_
  exact .ret _ _
end Moulin.Engine
