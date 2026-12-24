import Glaze.Game.Proof.Spools.Drawn
/-! # From the hybrid to direct draws -/
noncomputable section
namespace Glaze.Game.Spools
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Streams
open Finset hiding image
open Fixed.Factor (Took Grows ideal_grows)
open Prog (Same)
open scoped ENNReal
variable {Γ : Setting} {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws} {α : Type} (g : Fix Γ) (n : Numbers) (Qr : ℕ)

def hostDrawn (x : Move (Streams.scheme N)) (c : Config (Streams.scheme N)) : Open N (x.Reply × Config (Streams.scheme N)) :=
  (drawing n Qr x c).via (fixing N g)
theorem link_fixing (bad i) : (fun y z => ((Streams.scheme N).link bad i y z).via (fixing N g)) = link₀ N g bad i := by
  funext y z; rcases y with y | y
  · exact (via_map ..).trans (congrArg _ (via_call ..))
  · rfl
theorem rest_via (u : Supply N) (bad i run x s z) : ((rest u i run x s).serve ((Streams.scheme N).link bad i) z).via (fixing N g) =
    shaped <$> body₀ g bad i (x.elim (fun _ _ => none) (·.2)) u run (x.map id (·.1)) s.1.1 (s.2, (s.1.2, none), z) := by
  rw [via_serve, link_fixing, rest_body]
theorem sim_drawn (fair : N.Fair) (x : Move (Streams.scheme N)) (o : ¬ x.isOracle) (c) (h : Sound c) :
    Sims N (Used c) (hostDrawn g n Qr x c) (host₁ g n Qr x c) fun r S => Sound r.2 ∧ S ⊆ Used r.2 := by
  by_cases st : Starts x
  swap
  · rw [hostDrawn, drawing_other n Qr st]
    exact sim_move g n Qr (matches_all fair g) (stays N g) x o c h
  obtain ⟨i, run, id, S, B, os, rfl⟩ := st.form
  rw [hostDrawn, drawing, via_ite, host₁]
  split
  swap
  · exact .pure ⟨h, subset_rfl⟩
  refine .eqv (.refl _) (.of_same (.sample_const _ _)) ?_
  simp only [Common.via_bind, via_sample, Common.via_map]
  rw [← _root_.map_bind, funext fun a => rest_via g (values (B + 1) a) c.log.Corrupt i run _ (c.state i) c.shared, ← _root_.map_bind]
  rw [direct_body _ _ _ _ _ (by exact fun e => nomatch e)]
  refine .map (.map (((sims_drawn _ _ (Used c) fun κ m q => q ▸ m).ends (stays N g _ i _ run _ _ _ (h i))).mono
    fun r U ⟨⟨held, grows, stay⟩, new⟩ => ⟨fun j => ?_, fun κ m => ?_⟩))
  · rw [stepped_state]; split
    · next q => exact q ▸ held
    · exact (h j).grows grows
  · show Spent _ _ _
    rw [stepped_state]; split
    · next q => exact (new κ m).elim (fun m => stay κ (q ▸ m)) (·.2)
    · next q => exact Spent.grows ((new κ m).resolve_right fun m => q m.1) grows
theorem near_drawn (fair : N.Fair) {V : α → Config (Streams.scheme N) → Open N Prop} (calm : ∀ a c, Calm (V a c))
    (p : Prog (Move (Streams.scheme N)) Move.Reply α) {q : ℕ} (hp : Law.Calls Move.isOracle p q) (c) (h : Sound c) :
    Near (law N) key ((2 : ℝ≥0∞) ^ 256)⁻¹ (Used c) q
      (p.serve (hostDrawn g n Qr) c >>= fun r => V r.1 r.2) (p.serve (host₁ g n Qr) c >>= fun r => V r.1 r.2) := by
  induction p generalizing q c with
  | ret a => exact (Near.calm (calm a c) fun a => .pure a).congr (congrArg _ (bind_pure (V a c)).symm) (congrArg _ (bind_pure (V a c)).symm)
  | draw l k ih => exact .draw l fun b hb => ih b (hp b hb) c h
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    by_cases o : x.isOracle
    · rcases x with (y | z) | _ | _ | _ <;> try cases o
      · exact (ih _ (hp.2 _) c h).mono subset_rfl (Nat.sub_le ..)
      · have l : 1 ≤ q := hp.1
        simp only [host₁, host₀, hostDrawn, drawing, Model.answer, Common.via_map, Common.via_call, fixing, bind_map_left]
        refine (Near.read (n := q - 1) z fun v => ?_).mono subset_rfl (Nat.sub_add_cancel l).le
        exact ih v (hp.2 v) c h
    · exact sim_drawn g n Qr fair x o c h q _ _ fun r S m => (ih r.1 (hp.2 _) r.2 m.1).mono m.2 (Nat.sub_le ..)
theorem hybrid_le (fair : N.Fair) (C) {win : Goal (Streams.scheme N) α} {win' : Goal P.draws.scheme α}
    (e : ∀ a c, (win a c).via (fixing N g) = (win' a (unlogged c)).via (fixed₃ g N)) {A : Adversary (Streams.scheme N) α} {q : ℕ}
    (hA : ∀ x, Law.Calls Move.isOracle (A x) q) : fixed g (aside (law N) (hybrid n Qr C win A)) True ≤
      fixed g ((P.draws.model n.Qa n.Qs Qr).game C win' (unstreamed A)) True + q * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have draw {β : Type} (l : PMF β) (f : β → Prog _ (Hashes₃ Γ) Prop) : fixed g (sample l >>= f) True = mean l fun b => fixed g (f b) True := by
    rw [KeyOnly.fixed_bind, fixed_sample, PMF.bind_apply, mean]
  rw [aside, fixed_aside (law N) g (h := fixing N g) (fun _ => rfl) fun _ => rfl, ← val_eq_lazy]
  simp only [hybrid, Model.game, Model.play, onOracles, Common.via_bind, via_sample, Common.via_pure, _root_.map_bind, map_pure,
    LawfulMonad.bind_assoc, LawfulMonad.pure_bind, draw, val_sample, via_serve, unstreamed_eq, fixed_run, e, ← mean_add_const]
  refine mean_mono _ fun a _ => mean_mono _ fun d _ => mean_mono _ fun K _ => ?_
  refine (near_drawn g n Qr fair (V := fun a c => (win' a (unlogged c)).via (fixed₃ g N))
    (fun _ _ => .via (H := fixed₃ g N) (fun _ => trivial) _) _ (hA _) _ fun i id h => (h rfl).elim).start.trans_eq (congrArg (fun p => val _ p _ + _) ?_)
  rw [← bind_map_left (f := fun r : α × Config (Streams.scheme N) => (r.1, unlogged r.2)) (g := fun r => (win' r.1 r.2).via (fixed₃ g N)),
    serve_abs unlogged (host₁_abs g n Qr)]
  simp only [unlogged, Streams.plain, List.map_map]; rfl

end Glaze.Game.Spools
