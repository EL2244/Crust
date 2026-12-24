import Glaze.Centred.Streams.Proof.Names.Move
import Glaze.Centred.Streams.Proof.Names.Counts
/-! # Lemma N3 of proofs/glaze-centred.md on streams -/
noncomputable section
namespace Glaze.Game.Streams.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host Named Named.Early
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}
variable (H : (z : Hash₅ Γ) → σ → PMF (Hashes₅ N z × σ)) {n : Numbers} {Qr : ℕ} {a : Rho × Mat}

/-- **From any start and any tables**, the game with names wins as the game below does, or names collide. -/
theorem run_tied (p : Prog (Move (scheme₈ N)) Move.Reply (Forgery (types Γ))) {u v} (rel : Rel C a u v) :
    Tied (fun r r' => r.1 → Collides r.2.1 ∨ r'.1)
      (lawWith (Named.beside H) (p.serve (model₈ N n Qr).answer u.1 >>= fun r => (model₈ N n Qr).unapproved 0 r.1 r.2) u.2)
      (lawWith H ((p.serve (clerk₈ C n Qr a) v.1).serve (model N n.unnamed Qr).answer v.2.1 >>= fun r => (model N n.unnamed Qr).unapproved 0 r.1.1 r.2) v.2.2) := by
  let M := model₈ N n Qr
  have e := late_same M (fun f w => do pure ((← M.valid w 0 f) ∧ M.New w w.Approved false 0 f)) p u.1 _ (Named.beside H) u.2
  refine (congrArg (Tied _ · _) e).mpr ?_
  rw [lawWith_seq, lawWith_seq, lawWith_serve, lawWith_serve, lawWith_serve, PMF.map_comp, PMF.bind_map, PMF.bind_map]
  refine Tied.seq (tied_until (Bad := fun u => Collides u.2.1) (move_tied H) (fun x s b r hr => ?_) p rel) fun r r' e => ?_
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact b.grow (beside_grows _ _ _ y hy)
  obtain b | ⟨e, rel⟩ := e
  · exact Tied.imp (Tied.left (Coupled.of_forall (Rel := fun _ _ => True) _ fun _ _ _ => trivial)) fun y _ m _ =>
      .inl (b.grow (beside_grows _ _ _ y m.2))
  have side (q : Prog _ (Hashes₅ N) Prop) (T s) : lawWith (Named.beside H) (onOracles q) (T, s) = (lawWith H q s).map fun r => (r.1, T, r.2) := by
    rw [onOracles, lawWith_via]
    exact (lawWith_abs (T, ·) (fun x s => by rw [lawWith_call]; rfl) q s).symm
  obtain ⟨f, g₇, T, s⟩ := r
  obtain ⟨f', w, g, s'⟩ := r'
  have e' := rel.base
  dsimp only at e e'; subst e e'
  simp only [comp_def, Model.unapproved, Model.forged, Model.valid, bind_pure_comp, lawWith_map, side, PMF.map_comp]
  exact Tied.maps _ fun y _ m => .inr ⟨⟨m.1.1, (rel.logs.won ⟨m.1.2, m.2⟩).1⟩, (rel.logs.won ⟨m.1.2, m.2⟩).2⟩
/-- The same from a start with the key in all states, no coins and any table. -/
theorem start_tied (pub : (types Γ).Pub) (st : Party Γ.ρ → (scheme N).State) (key : ∀ i, (st i).1.1.1.1.1 = pub.1.1) (T : Table₇) (s : σ)
    (p : Prog (Move (scheme₈ N)) Move.Reply (Forgery (types Γ))) : Tied (fun r r' => r.1 → Collides r.2.1 ∨ r'.1)
      (lawWith (Named.beside H) (p.serve (model₈ N n Qr).answer ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (st i, {}), {}⟩ >>= fun r =>
        (model₈ N n Qr).unapproved 0 r.1 r.2) (T, s))
      (lawWith H ((p.serve (clerk₈ C n Qr pub.1.1) (⟨pub, C.toList.map .corrupt⟩, { table := T })).serve (model N n.unnamed Qr).answer
        ⟨⟨pub, C.toList.map .corrupt⟩, st, {}⟩ >>= fun r => (model N n.unnamed Qr).unapproved 0 r.1.1 r.2) s) :=
  run_tied H p (u := (_, T, s)) (v := (_, _, s)) ⟨rfl, rfl, rfl, .start _, fun i _ => ⟨rfl, key i, nofun⟩, .start⟩

theorem _root_.Glaze.Game.Streams.namesOn : NamesOn := fun Γ P N C n Qr A h => by
  refine ⟨?_, unnamed_counted h Qr⟩
  refine pr_le n (game_marked h _) ?_
  simp only [Model.game, Model.play, onOracles, via_bind, via_sample, via_pure, _root_.map_bind, map_pure, LawfulMonad.bind_assoc,
    LawfulMonad.pure_bind, lawWith_sample_seq, unnamed₈, serve_map, bind_map_left]
  refine Tied.both _ fun a _ => Tied.both _ fun d _ => Tied.both _ fun K _ => ?_
  simp only [apply_ite (Option.map _), Option.map_some, Option.map_none]
  exact start_tied _ ((a, image a.2 d.secret), d.estimate ∅) (fun i => (((dealt _ d K i, fun _ => none), 0, fun _ => none), {})) (fun _ => rfl) _ _ _

end Glaze.Game.Streams.Naming
