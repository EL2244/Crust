import Rime.Proof.Game.MoveAgree
import Rime.Proof.Game.MoveTop
import Rime.Reasons.Proof.Shown.Pass
open Common.Hop Rime.Model Rime.Model.Moves
noncomputable section
namespace Rime.Reasons
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Model.Moves
variable {ρ : Row} {W : World ρ.n} {α D : Type} (h : Fin ρ.n)

theorem attempt_up (c : Y (signer ρ W) α) : up h (attempt c) = attempt (up h c) :=
  (Hop.via_bind ..).trans (congrArg _ (funext fun _ => rfl))
theorem unboxed_up (p : Description (setting ρ W)) (s : Key) (i : Party (setting ρ W)) (r : RecoveryData (setting ρ W)) :
    unboxed (T := signer ρ (counting W h)) (mvParams h p) s i (moveRec h r) = up h (unboxed p s i r) := by
  simp only [unboxed, up_bind, check_up, unbox_up, fm_left]; rfl
theorem spilt_up (i : Party (setting ρ W)) (a : Run (setting ρ W)) (r : Reply (setting ρ W)) :
    (fun m => shownBy (some m)) <$> Run.spill (T := signer ρ (counting W h)) i (mvInst h a) (moveReply h r) =
      up h ((fun m => shownBy (some m)) <$> Run.spill i a r) := by
  cases a <;> cases r <;> try rfl
  all_goals
    simp only [Run.spill, mvInst, moveReply, up_bind, up_pure, up_mapM, view_up, fm_bind, fm_pure]
    rfl
theorem attempt_spilt {W : World ρ.n} (c : Y (signer ρ W) (Message (setting ρ W))) : (attempt c >>= fun o => pure (shownBy o)) =
    (attempt ((fun m => shownBy (some m)) <$> c) >>= fun o => pure (o.getD .none) : Y (signer ρ W) ShownValues) := by
  show OptionT.mk (Prog.bind (Prog.bind c.run _) _) = OptionT.mk (Prog.bind (Prog.bind (Prog.bind c.run _) _) _)
  simp only [Law.bind_assoc]
  exact congrArg (fun f => OptionT.mk (Prog.bind c.run f)) (funext fun o => by cases o <;> rfl)
theorem spill_up (y : Move ρ W) (s : Model.State ρ W) : shownAt (moveMove h y) (mvState h s) = up h (shownAt y s) := by
  obtain ⟨seed, vk, params, runs, procs, kept, log⟩ := s
  cases y
  case deliver m r =>
    simp only [shownAt, moveMove, mvState, up_bind, up_test, up_need, List.getElem?_map, Option.isSome_map]
    refine Moves.bind_eq rfl fun _ => ?_
    rcases runs[m]? with _ | ⟨j, _ | a⟩
    · rfl
    · rfl
    · refine (attempt_spilt (Run.spill (T := signer ρ (counting W h)) j (mvInst h a) (moveReply h r))).trans
        (Eq.trans ?_ ((congrArg (up h) (attempt_spilt (Run.spill j a r))).symm.trans (up_bind ..)))
      rw [up_bind, attempt_up, ← spilt_up]; rfl
  case recover j r =>
    cases params with
    | none => rfl
    | some p =>
      show (test (j ∉ W.C) >>= fun _ => unboxed (T := signer ρ (counting W h)) (mvParams h p) (seed j) j (moveRec h r) >>= fun b =>
        pure (⟨[], 0, [], b⟩ : ShownValues)) =
        up h (test (j ∉ W.C) >>= fun _ => unboxed p (seed j) j r >>= fun b => pure (⟨[], 0, [], b⟩ : ShownValues))
      simp only [up_bind, up_test, unboxed_up, up_pure]
  all_goals rfl
theorem secrets_up (y : Move ρ W) (s : Model.State ρ W) :
    (secrets (counting W h)).tell (moveMove h y) (mvState h s) = ((secrets W).tell y s).via (ren h) := by
  show _ <$> (shownAt _ _).run = (_ <$> (shownAt y s).run).via _
  rw [spill_up, Hop.via_map]; rfl

theorem refuses_back (y : Move ρ W) (r : (moveMove h y).Reply) : refuses y (backReply h y r) = refuses (moveMove h y) r := by
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _⟩ <;> first | rfl | exact Option.isNone_map
variable {τ : Tell ρ W D} {τ' : Tell ρ (counting W h) D} (q : τ'.quiet = τ.quiet)
  (t : ∀ y s, τ'.tell (moveMove h y) (mvState h s) = (τ.tell y s).via (ren h))
include q t
theorem told_up (x : Tests) (y : Move ρ W) (s : Model.State ρ W) :
    (fun r => ((backReply h y r.1.1, r.1.2), r.2)) <$> answer τ' x (moveMove h y) (mvState h s) =
    (fun r => (r.1, mvState h r.2)) <$> (answer τ x y s).via (ren h) := by
  let K (r : y.Reply × Model.State ρ (counting W h)) : X (signer ρ (counting W h)) (Told D y × Model.State ρ (counting W h)) :=
    (fun d => ((r.1, d), r.2)) <$> if refuses y r.1 then (τ.tell y s).via (ren h) else pure τ.quiet
  have a := congrArg (· >>= K) (answer_up h x y s)
  simp only [bind_map_left] at a
  simp only [answer, Hop.via_bind, Hop.via_map, Moves.via_ite, Hop.via_pure, map_then, Functor.map_map]
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (a.trans (congrArg _ (funext fun r => rfl)))
  simp only [K, refuses_back, q, t]
omit q t
def run (τ : Tell ρ W D) (x : Tests) (Φ : Face (signer ρ W)) (weak : Bool) (A : Player Φ D (Output ρ W)) : Prog Φ.Z Φ.V (Prop × Model.State ρ W) :=
  play (setup.via Φ.text) (host τ x Φ) (fun f s => (·, s) <$> (core weak f s).via Φ.text) A
theorem chance_run (τ : Tell ρ W D) (x : Tests) (Φ : Face (signer ρ W)) (k least weak) (A : Player Φ D (Output ρ W)) :
    chance τ x Φ k least weak A =
    (lazy Φ.ν ((fun r => decide (r.1 ∧ Within k least r.2)) <$> run τ x Φ weak A) (fun _ => none) true).toReal := by
  unfold chance game
  rw [chance_on]
  simp only [run, play, Moves.serve_map, map_then, bind_map_left, final_core, Hop.via_map, Functor.map_map]
include q t
theorem run_over (Φ : Face (signer ρ W)) (sh u) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren h z).via u = Φ.text z)
    (x weak) (A : Player Φ D (Output ρ W)) :
    run τ' x (twin h Φ sh u) weak (move h A) = (fun r => (r.1, mvState h r.2)) <$> run τ x Φ weak A := by
  have via_face {β : Type} (p : X (signer ρ W) β) : (p.via (ren h)).via u = p.via Φ.text :=
    (Moves.via_via ..).trans (congrArg (p.via ·) (funext ht))
  have one : (setup (W := counting W h)).via u = (fun r => (r.1, mvState h r.2)) <$> (setup (W := W)).via Φ.text := by
    rw [opening_up, Hop.via_map, via_face]
  have two (y s) : (fun r => (backCall h y r.1, r.2)) <$> host τ' x (twin h Φ sh u) (mvCall h y) (mvState h s) =
      (fun r => (r.1, mvState h r.2)) <$> host τ x Φ y s := by
    rcases y with o | y
    · show (fun r : Φ.Rep o × _ => (r.1, r.2)) <$> (·, _) <$> sh o = _ <$> (·, _) <$> Φ.shown o
      rw [hs, Functor.map_map, Functor.map_map]
    · refine (Hop.via_map _ _ _).symm.trans ((congrArg (Prog.via _) (told_up h q t x y s)).trans ((Hop.via_map ..).trans ?_))
      exact congrArg _ (via_face _)
  rw [move_named]
  refine (congrArg (· >>= _) one).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (map_then ..).symm)
  refine (congrArg (· >>= _) (serve_named (mvOut h) (mvState h) two (A y.1) y.2)).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun r => ?_)) (map_then ..).symm)
  show _ <$> (core weak (mvOut h r.1) (mvState h r.2)).via u = _
  rw [core_up, via_face, Functor.map_map]
omit q t
theorem least_told (hρ : ρ ∈ allowed) {w : Encoding.Wire (setting ρ W)} (hw : Wired w) (τ : Tell ρ W D) (τ' : ∀ h, Tell ρ (counting W h) D)
    (q : ∀ h, (τ' h).quiet = τ.quiet) (t : ∀ h y s, (τ' h).tell (moveMove h y) (mvState h s) = (τ.tell y s).via (ren h))
    (A : Player (both (code w)) D (Output ρ W)) (x k weak) :
    chance τ x _ k True weak A ≤ ∑ h ∈ univ \ W.C, chance (τ' h) x _ k False weak (moved h A) := by
  have e (h) : chance (τ' h) x _ k False weak (moved h A) = (lazy (both (code w)).ν ((fun r => decide (r.1 ∧
      Within k False (mvState h r.2))) <$> run τ x _ weak A) (fun _ => none) true).toReal := by
    have := run_over h (q h) (t h) (both (code w)) (both (code (wire h w))).shown (both (code (wire h w))).text
      (face_shown h hρ hw) (face_text h) x weak A
    refine (chance_run (τ' h) x (twin h (both (code w)) (both (code (wire h w))).shown (both (code (wire h w))).text) k False weak
      (move h A)).trans ?_
    rw [this, Functor.map_map]
  simp only [e]
  rw [chance_run]
  exact lazy_union _ _ _ (fun r : Prop × Model.State ρ W => r.1 ∧ Within k True r.2) _
    (fun h r => r.1 ∧ Within k False (mvState h r.2)) fun r c => (within_mv c.2).imp fun j b => ⟨b.1, c.1, b.2⟩
theorem Shown.least : Shown.Least := fun _ hρ W _ A hw =>
  ⟨least_told hρ hw (secrets W) (fun h => secrets (counting W h)) (fun _ => rfl) secrets_up A,
    fun h => ⟨move_bounds h A, move_sends h A⟩⟩
end Rime.Reasons
