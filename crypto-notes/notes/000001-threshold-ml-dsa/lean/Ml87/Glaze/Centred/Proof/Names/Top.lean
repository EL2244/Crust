import Ml87.Glaze.Centred.Proof.Names.Move
import Ml87.Glaze.Centred.Proof.Names.Counts
-- A copy of `Glaze.Centred.Proof.Names.Top` at the constants of ML-DSA-87.
/-! # Lemma N3 of proofs/glaze-centred.md, for a dealt key and under a shifted key -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}
variable (H : (z : Hash₃ Γ) → σ → PMF (Hashes₃ Γ z × σ)) {Qa Qs Qr : ℕ} {a : Rho × Mat}

/-- One program under two hosts that agree until a bad state, which stays. -/
theorem tied_until {Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : σ → Prop}
    (step : ∀ x s t, Inv s t → ¬ Bad s → Tied (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (h x s) (h' x t))
    (stay : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (p : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Tied (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih => exact Tied.both l fun b _ => ih b hs
  | ask x k ih =>
    by_cases b : Bad s
    · exact Tied.imp (Tied.left (Coupled.of_forall (Rel := fun _ _ => True) _ fun _ _ _ => trivial)) fun r _ e =>
        .inl (lawWith_inv stay (.ask x k) b r e.2)
    · exact Tied.seq (step x s t hs b) fun r r' e => by rw [← e.1]; exact ih r.1 e.2
/-- **From any start and any tables**, the game with names wins as the game below does, or names collide. -/
theorem run_tied (p : Prog (Move (scheme₇ D)) Move.Reply (Forgery (types Γ))) {u v} (rel : Rel C a u v) :
    Tied (fun r r' => r.1 → Collides r.2.1 ∨ r'.1)
      (lawWith (beside H) (p.serve (model₇ D Qa Qs Qr).answer u.1 >>= fun r => (model₇ D Qa Qs Qr).unapproved 0 r.1 r.2) u.2)
      (lawWith H ((p.serve (clerk C Qa Qs Qr a) v.1).serve (D.model Qa Qs Qr).answer v.2.1 >>= fun r => (D.model Qa Qs Qr).unapproved 0 r.1.1 r.2) v.2.2) := by
  let M := model₇ D Qa Qs Qr
  have e := late_same M (fun f w => do pure ((← M.valid w 0 f) ∧ M.New w w.Approved false 0 f)) p u.1 _ (beside H) u.2
  refine (congrArg (Tied _ · _) e).mpr ?_
  rw [lawWith_seq, lawWith_seq, lawWith_serve, lawWith_serve, lawWith_serve, PMF.map_comp, PMF.bind_map, PMF.bind_map]
  refine Tied.seq (tied_until (Bad := fun u => Collides u.2.1) (move_tied H) (fun x s b r hr => ?_) p rel) fun r r' e => ?_
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact b.grow (beside_grows _ _ _ y hy)
  obtain b | ⟨e, rel⟩ := e
  · exact Tied.imp (Tied.left (Coupled.of_forall (Rel := fun _ _ => True) _ fun _ _ _ => trivial)) fun y _ m _ =>
      .inl (b.grow (beside_grows _ _ _ y m.2))
  have side (q : Prog _ (Hashes₃ Γ) Prop) (T s) : lawWith (beside H) (onOracles q) (T, s) = (lawWith H q s).map fun r => (r.1, T, r.2) := by
    rw [onOracles, lawWith_via]
    exact (lawWith_abs (T, ·) (fun x s => by rw [lawWith_call]; rfl) q s).symm
  obtain ⟨f, g₇, T, s⟩ := r
  obtain ⟨f', w, g, s'⟩ := r'
  have e' := rel.base
  dsimp only at e e'; subst e e'
  simp only [comp_def, Model.unapproved, Model.forged, Model.valid, bind_pure_comp, lawWith_map, side, PMF.map_comp]
  exact Tied.maps _ fun y _ m => .inr ⟨⟨m.1.1, (rel.logs.won ⟨m.1.2, m.2⟩).1⟩, (rel.logs.won ⟨m.1.2, m.2⟩).2⟩
/-- The same from a start with the key in all states, no coins and any table. -/
theorem start_tied (pub : (types Γ).Pub) (st : Party Γ.ρ → D.scheme.State) (key : ∀ i, (st i).1.1.1.1.1 = pub.1.1) (T : Table₇) (s : σ)
    (p : Prog (Move (scheme₇ D)) Move.Reply (Forgery (types Γ))) : Tied (fun r r' => r.1 → Collides r.2.1 ∨ r'.1)
      (lawWith (beside H) (p.serve (model₇ D Qa Qs Qr).answer ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, {}), {}⟩ >>= fun r =>
        (model₇ D Qa Qs Qr).unapproved 0 r.1 r.2) (T, s))
      (lawWith H ((p.serve (clerk C Qa Qs Qr pub.1.1) (⟨pub, C.toList.map .corrupt⟩, { table := T })).serve (D.model Qa Qs Qr).answer
        ⟨⟨pub, C.toList.map .corrupt⟩, st, {}⟩ >>= fun r => (D.model Qa Qs Qr).unapproved 0 r.1.1 r.2) s) :=
  run_tied H p (u := (_, T, s)) (v := (_, _, s)) ⟨rfl, rfl, rfl, .start _, fun i _ => ⟨rfl, key i, nofun⟩, .start⟩
theorem env₃ : (world₃ Γ).env = Env.random (glaze Γ).ν := congrArg Env.random (funext fun
  | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)

theorem names : Names := fun Γ D C n Qr A h => by
  refine ⟨?_, unnamed_counted h Qr⟩
  have e : D.advantage C n.unnamed Qr (unnamed C n.Qa n.Qs Qr A) = (Env.random (glaze Γ).ν).Pr ((D.model n.Qa n.Qs Qr).game C
    ((D.model n.Qa n.Qs Qr).unapproved 0) (unnamed C n.Qa n.Qs Qr A)) := congrArg (Env.Pr · _) env₃
  rw [e]
  refine pr_le n (game_marked h _) ?_
  simp only [Model.game, Model.play, onOracles, via_bind, via_sample, via_pure, _root_.map_bind, map_pure, LawfulMonad.bind_assoc,
    LawfulMonad.pure_bind, lawWith_sample_seq, unnamed, serve_map, bind_map_left]
  refine Tied.both _ fun a _ => Tied.both _ fun d _ => Tied.both _ fun K _ => ?_
  simp only [apply_ite (Option.map _), Option.map_some, Option.map_none]
  exact start_tied _ ((a, image a.2 d.secret), d.estimate ∅) (fun i => (((dealt _ d K i, fun _ => none), 0, fun _ => none), {})) (fun _ => rfl) _ _ _

/-! ## Under a shifted key -/
open Generated
section After
variable {O' : Type} {RO' : O' → Type} {S : Scheme (types Γ) O RO} {S' : Scheme (types Γ) O' RO'}
/-- After the shift, a further shift is refused. -/
def after : (x : Late S) → Prog (Move S) Move.Reply (Late.Reply S x) | .inl x => call x | .inr _ => pure none
theorem shifting_some (M : Model S) (start) (p : Prog (Late S) (Late.Reply S) α) (g) :
    p.serve (shifting M C start) (some g) = (fun r => (r.1, some r.2)) <$> (p.via after).serve M.answer g := by
  rw [serve_via, serve_abs some]
  rintro (x | x) s
  exacts [by rw [after, serve_call]; rfl, rfl]
theorem carry_some (host up enter) (p : Prog (Late S) (Late.Reply S) α) (y : Input S') (s : σ) : p.serve (Generated.carry host up enter) (some y, s) =
    ((fun r => (r.1, some y, r.2)) <$> (p.via after).serve (host y) s).via fun z => call (R := Late.Reply S') (.inl z) := by
  rw [via_map, serve_via, via_serve, serve_abs fun s => (some y, s)]
  rintro (x | x) s
  exacts [by rw [after, serve_call]; rfl, rfl]
end After
theorem late_tied (x : Drawn Γ.ρ) (test) (p : Prog (Late (scheme₇ D)) (Late.Reply _) (Forgery (types Γ))) (T : Table₇) (s : σ) :
    Tied (fun r r' => r.1 → Collides r.2.1 ∨ r'.1)
      (lawWith (beside H) (p.serve (shifting (model₇ D Qa Qs Qr) C ((signing D).begun x)) none >>= fun r =>
        (signing D).verdict (model₇ D Qa Qs Qr) test C x.2.1 r.1 r.2) (T, s))
      (lawWith H ((p.serve (Generated.carry (fun y => clerk C Qa Qs Qr y.1.1.1) (fun y => (y.1, fun i => (y.2 i).map (·, {})))
          fun y g => (⟨y.1, C.toList.map .corrupt⟩, g.2)) (none, ⟨0, []⟩, { table := T })).serve (shifting (D.model Qa Qs Qr) C ((drawnBy D).begun x)) none >>=
        fun r => (drawnBy D).verdict (D.model Qa Qs Qr) test C x.2.1 r.1.1 r.2) s) := by
  induction p using Prog.induction_do generalizing T s with
  | hp f => exact Coupled.pure nofun
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, serve_map, LawfulMonad.bind_assoc, lawWith_sample_seq]
    exact Tied.both l fun b _ => ih b T s
  | hc y k ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    rcases y with ((y | y) | _ | _ | _) | w
    · simp only [shifting, Generated.carry, idle, clerk, via_map, via_call, serve_map, serve_call, bind_map_left, Functor.map_map, lawWith_call_seq, beside,
        PMF.bind_map]
      exact Tied.both _ fun r _ => ih r.1 T r.2
    · have e : clerk C Qa Qs Qr (0 : (types Γ).Pub).1.1 (.oracle (.inr y)) (⟨0, []⟩, { table := T }) =
          (fun r => (r.1, ⟨0, []⟩, { table := r.2 })) <$> own (D := D) y T := rfl
      simp only [shifting, Generated.carry, idle, e, via_map, serve_map, bind_map_left, Functor.map_map, lawWith_call_seq, beside, PMF.bind_map, own]
      cases m : T y with
      | none => rw [ro_none _ m, PMF.bind_map]; exact Tied.both _ fun v _ => ih v _ s
      | some v => rw [ro_some _ m, PMF.pure_bind]; exact ih v T s
    iterate 3 exact ih none T s
    have e (host up enter s) : Generated.carry (S := scheme₇ D) (S' := D.scheme) (σ := Log (scheme₇ D) × Clerk Γ) host up enter (.inr w) (none, s) =
      (fun y => (y.map up, y, y.elim s (enter · s))) <$> call (R := Late.Reply D.scheme) (.inr w) := rfl
    simp only [e, shifting, serve_map, serve_call, map_pure, pure_bind, Option.map_some, Option.elim_some, shifting_some, carry_some, via_via, via_call,
      after, via_self, bind_map_left, Keyed.verdict, bind_pure_comp, ← _root_.map_bind, lawWith_map, apply_ite (Option.map _), Option.map_none]
    exact Coupled.map (Tied.imp (start_tied H (begun₃ x w).1 (fun i => ((begun₃ x w).2.1 i, {})) (fun _ => rfl) T s _) fun _ _ e m => (e m.1).imp_right (⟨·, m.2⟩))

theorem _root_.Glaze.Game.Generated.namesShifted : NamesShifted := fun Γ D test C U n Qr A h => by
  refine ⟨pr_le n (fun x _ => shifted_marked h ..) ?_, unnamed'_counted h Qr⟩
  simp only [lawWith_sample_seq, unnamed', serve_map, bind_map_left]
  exact Tied.both _ fun x _ => late_tied _ x test _ _ _

end Glaze.Game.Named
