import Graupel.Reshare.Strong.Witness.Runs
open Common.Hop Graupel.Proof
/-! # Graupel across resharing from a dealt key: the controls with no release -/
noncomputable section
namespace Graupel.Reshare.Strong.Control.Dealt
open Classical Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_skip sure_serve_bind chance_one within_round)
open Graupel.Luck.Tie (Only)
open Graupel.Reshare.Control (Conf Steady Ordered dealtThen dealer shares start shown sure_dealer steady_start signedAt_eq
  asks_reaching asks_played named_first)
open Graupel.Reshare.Release (Entry)
open Strong.Dealt (Rule course)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {g : (z : Oracles) → z.Ans} {α : Type}
  (e : Rule F)
attribute [local irreducible] rings pointGoal
set_option maxRecDepth 100000
/-- The answers with the record, for the dealer's keys κ. -/
def host (κ : Keys) (x : Move (scheme F)) (w : Conf F × List (Entry L)) : Prog Oracles Oracles.Ans (x.Reply × Conf F × List (Entry L)) :=
  (fun r => (r.1, r.2, e κ (fun s => (w.1.state s).1) x r.1 ++ w.2)) <$> (model F).answer x w.1
theorem success_eq (win : Win E L kem α) (A) : (course F C e).success win A = (Env.random Oracles.dist).Pr (dealtThen fun k κ a =>
    (A ((κ.table, k.1), shown C (start F C k κ a).state)).serve (host e κ) (start F C k κ a, []) >>= fun r => win F r.2.2 r.1 r.2.1.log) := by
  have deal : (AfterKeygen.dealing L).via baseOracle = dealer >>= fun κ => sample (unif _) >>= fun a =>
      (pure (κ, shares κ a) : Prog Oracles Oracles.Ans _) := Hop.via_bind ..
  have same (f : Seat L → (scheme F).State) : shown C f = fun i => if i ∈ C then some (f i) else none :=
    funext fun i => by unfold Reshare.Control.shown; split_ifs <;> rfl
  simp only [same, Course.success, deal, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine congrArg _ (bind_congr fun k => bind_congr fun κ => bind_congr fun a => ?_)
  exact (congrArg (· >>= _) (Text.serve_along (h := host e κ) (Prod.mk κ) (fun _ _ => Eq.symm (Text.map_twice ..)) _ _)).trans (Text.map_then ..)
theorem same : Same := fun _ L _ F C e A => by
  have same (f : Seat L → (scheme F).State) : shown C f = fun i => if i ∈ C then some (f i) else none :=
    funext fun i => by unfold Reshare.Control.shown; split_ifs <;> rfl
  simp only [success_eq, same]
  rfl
theorem sound : Sound (course F C e) :=
  sound_of (fun g s => Traced g s.2.1.log fun i => (s.2.1.state i).1) (fun _ _ _ _ => .cores F ..)
    (fun _ x _ u => sure_map.2 ((u.move x).mono fun _ v => v.1)) fun _ _ u _ m => by cases m; exact ⟨_, u⟩
theorem plainWins : PlainWins := fun E L kem F C e A => (same E L kem F C e A).ge.trans ((sound e).wins A)
theorem onePoint : OnePoint := fun _ _ _ _ _ e A => (sound e).few A
theorem won : Won := fun _ _ _ F C e msg fits => by
  intro A
  have b : Bounded Move.isOracle A 4 0 1 := fun _ => ⟨⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ =>
    ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩, fun _ _ _ _ => le_rfl⟩
  have one : Strong.Dealt.forge F C e A = 1 := (success_eq ..).trans (chance_one _ fun g => sure_skip fun k =>
    sure_dealer.bind fun κ opens => sure_skip fun a => sure_bind.2 (signed_wins (pub := (κ.table, k.1)) fits opens :))
  obtain ⟨B, u, v⟩ := quantum_of b
  exact ⟨b, one, B, u, v ▸ one⟩
theorem steady {κ a pub cmd} {c : Move (scheme F) → Prop} (ok : ∀ i run x, c (.step i run (.inl x)) → cmd x)
    {p : Reshare.Control.Player F α} (moves : Only c p) {w l} (h : Steady C κ a pub cmd w) :
    Sure g (p.serve (host e κ) (w, l)) fun y => Steady C κ a pub cmd y.2.1 := by
  induction p generalizing w l with
  | ret => exact h
  | draw q k ih => exact fun b _ => ih b (moves b) h
  | ask x k ih => exact sure_bind.2 (sure_map.2 ((h.move fun i run c e => ok i run c (e ▸ moves.1)).mono fun y u => ih y.1 (moves.2 _) u))
theorem twinsWin : TwinsWin := fun E L kem F C S r t I msg fits tol e lie => by
  refine (success_eq ..).trans (chance_one _ fun g => sure_skip fun k => sure_dealer.bind fun κ opens => sure_skip fun a => ?_)
  refine sure_bind.2 (sure_serve_bind.2 ((steady e (c := Reshare.Control.Asks r t False) (cmd := Ordered r t) (fun _ _ _ u => u.1 _ _ _ rfl) ?_
    (steady_start k)).mono fun y ⟨⟨_, sh⟩, _⟩ => (paired_wins opens (safe sh fits tol fun _ _ _ u => u.1 _ _ _ rfl) :)))
  have ora {z} : Reshare.Control.Asks (F := F) r t False (.oracle z) := ⟨nofun, fun _ => nofun⟩
  rw [signedAt_eq]
  exact ((asks_reaching ..).bind fun _ => asks_played (named_first ..) _).bind fun _ =>
    (asks_played (within_round _ fun _ _ _ _ => by exact not_false) _).bind fun _ =>
      ⟨ora, fun _ => ⟨ora, fun _ => ⟨ora, fun _ => ⟨ora, fun _ => trivial⟩⟩⟩⟩
end Graupel.Reshare.Strong.Control.Dealt
