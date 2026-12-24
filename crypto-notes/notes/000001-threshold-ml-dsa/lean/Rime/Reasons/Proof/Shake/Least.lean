import Rime.Proof.Shake.Least
import Rime.Reasons.Proof.Shown.Move
import Rime.Reasons.Statement.Shake.Fewest
open Common.Hop Rime.Encoding Rime.Model Rime.Model.Moves Rime.Reasons Rime.Shake.Reasons Rime.Shake.Shown
noncomputable section
namespace Rime.Shake.Least
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Model.Moves Rime.Bound Rime.Keygen
open Shared.Games.Roster.Core (val_cut)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {σ : Type}
namespace Shown
theorem spillRun_up {W : World ρ.n} (h : Fin ρ.n) (x p seed) (j : Party (setting ρ W)) (a : Run ρ W σ) (r) :
    shownByRun x (mvParams h p) seed j (mvRun h a) (moveReply h r) = Moves.up h (shownByRun x p seed j a r) := by
  have sp (a : _root_.Rime.Run (setting ρ W)) (r) : (attempt (Run.spill (T := signer ρ (Model.counting W h)) j (mvInst h a) (Model.moveReply h r)) >>=
      fun o => pure (shownBy o)) = Moves.up h (attempt (Run.spill (T := signer ρ W) j a r) >>= fun o => pure (shownBy o)) := by
    rw [attempt_spilt, attempt_spilt, up_bind, attempt_up, ← spilt_up]; rfl
  rcases a with _ | a
  · cases r <;> rfl
  cases r with
  | three e l => exact sp a (.three e l)
  | four e =>
    cases a <;> try rfl
    rename_i a b c d r t e₃ u g m
    have one : attempt (toCert x (mvParams h p) seed j a b c d r t (fun j => moveThird h (e₃ j)) u g m e) =
        Option.map (fun y => (y.1, mvPublic h y.2.1, y.2.2)) <$> Moves.up h (attempt (toCert x p seed j a b c d r t e₃ u g m e)) := by
      rw [toCert_up, attempt_up]
      show OptionT.mk (Prog.bind (Prog.bind _ _) _) = OptionT.mk (Prog.bind (Prog.bind _ _) _)
      simp only [Law.bind_assoc]
      exact congrArg (fun f => OptionT.mk (Prog.bind _ f)) (funext fun o => by cases o <;> rfl)
    refine (congrArg (· >>= _) one).trans ((bind_map_left ..).trans (Eq.trans ?_ (up_bind ..).symm))
    refine Moves.bind_eq rfl fun o => Eq.trans ?_ (up_bind ..).symm
    exact Moves.bind_eq (by rw [Option.isNone_map, up_test]) fun _ => sp (.four a b c d r t e₃ u g m) (.four e)
  | _ => cases a <;> rfl
theorem spill_mv {W : World ρ.n} (h : Fin ρ.n) {w : Wire (setting ρ W)} (S : Coded (code w).L W.identity.VK σ) (x y) (s : State ρ W σ) :
    (Shown.shownAt x (code (wire h w)) (carried h S) (moveMove h y) (mvAll h s) : Step (code w) ShownValues) = Shown.shownAt x (code w) S y s := by
  obtain ⟨⟨seed, vk, params, runs, procs, kept, log⟩, live⟩ := s
  cases y
  case deliver m r =>
    refine Eq.trans (congrArg (up' h w) ?_) (up_up h w _)
    cases params with
    | none => rfl
    | some p =>
      simp only [mvAll, mvState, List.getElem?_map]
      rcases runs[m]? with _ | ⟨j, u⟩
      · rfl
      rcases live m with _ | a
      · rfl
      · exact spillRun_up h x p (seed j) j a r
  case recover j r =>
    cases params with
    | none => rfl
    | some p =>
      refine om_eq (M := Code (code w).L) (test_up h w _) fun _ => om_eq (M := Code (code w).L) ?_ fun _ => rfl
      refine (congrArg (· >>= _) (check_mv h S p r)).trans ((bind_map_left ..).trans (om_eq (M := Code (code w).L) rfl fun g => ?_))
      exact (congrArg (up' h w) (unbox_up h ..).symm).trans (up_up h w _)
  all_goals rfl
theorem refuses_back {W : World ρ.n} (h : Fin ρ.n) (y : Move ρ W σ) (r : (moveMove h y).Reply) :
    Reasons.refuses y (backReply h y r) = Reasons.refuses (moveMove h y) r := by
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _⟩ <;> first | rfl | exact Option.isNone_map
theorem told_mv {W : World ρ.n} (h : Fin ρ.n) {w : Wire (setting ρ W)} (S : Coded (code w).L W.identity.VK σ) (x y) (s : State ρ W σ) :
    (fun r => ((backReply h y r.1.1, r.1.2), r.2)) <$> (Reasons.answer x (code (wire h w)) (carried h S)
      (Shown.shows x (code (wire h w)) (carried h S)) (moveMove h y) (mvAll h s) : Code (code w).L _) =
    (fun r => (r.1, mvAll h r.2)) <$> Reasons.answer x (code w) S (Shown.shows x (code w) S) y s := by
  have t : ((Shown.shows x (code (wire h w)) (carried h S)).tell (moveMove h y) (mvAll h s) : Code (code w).L ShownValues) =
      (Shown.shows x (code w) S).tell y s := congrArg (fun u : Step (code w) ShownValues => (fun o : Option ShownValues => o.getD ShownValues.none) <$> u.run) (spill_mv h S x y s)
  let k (r : y.Reply × State ρ (Model.counting W h) σ) : Code (code w).L (Reasons.Told ShownValues y × State ρ (Model.counting W h) σ) :=
    (fun d => ((r.1, d), r.2)) <$> if Reasons.refuses y r.1 then (Shown.shows x (code w) S).tell y s else pure .none
  refine Eq.trans ?_ ((congrArg (· >>= k) (answer_mv h S x y s)).trans ?_)
  · refine (_root_.map_bind ..).trans (Eq.trans (congrArg _ (funext fun r => ?_)) (bind_map_left ..).symm)
    simp only [k, refuses_back, ← t]
    exact Functor.map_map ..
  · refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun r => ?_)) (_root_.map_bind ..).symm)
    exact (Functor.map_map (fun d => ((r.1, d), r.2)) (fun r => (r.1, mvAll h r.2)) _).symm
def run' (x : Tests) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) (weak : Bool) (A : Shown.Player ρ W σ C.L) :
    Code C.L (Prop × State ρ W σ) := play (opening C S) (Shown.host x C S) (fun f s => (·, s) <$> core' C S weak f s) A
theorem chance_run' (x : Tests) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ) (k least weak) (A : Shown.Player ρ W σ C.L) :
    (Shown.game x C S k least weak).chance A =
    (lazy (law C.L) ((fun r => decide (r.1 ∧ Within k least r.2.base)) <$> run' x C S weak A) (fun _ => none) true).toReal := by
  unfold Shown.game Reasons.game
  rw [chance_on]
  simp only [run', play, map_then, final_core', Functor.map_map]
end Shown
variable (h : Fin ρ.n) {w : Wire (setting ρ W)} (S : Coded (code w).L W.identity.VK σ)
namespace Shown
def backCall' {L : ℕ} : (y : Hash ⊕ Move ρ W σ) → Shown.Replies ρ (Model.counting W h) σ L (mvCall' h y) → Shown.Replies ρ W σ L y
  | .inl _, r => r | .inr y, r => (backReply h y r.1, r.2)
theorem moved_named (A : Shown.Player ρ W σ (code w).L) : moved h A = Moves.named (mvCall' h) (backCall' h) (mvOut' h) A :=
  funext fun vk => congrArg (fun g => mvOut' h <$> (A vk).via g) (funext fun | .inl _ => rfl | .inr _ => rfl)
theorem run_mv (x weak) (A : Shown.Player ρ W σ (code w).L) : (run' x (code (wire h w)) (carried h S) weak (moved h A) : Code (code w).L _) =
    (fun r => (r.1, mvAll h r.2)) <$> run' x (code w) S weak A := by
  have two (y s) : (fun r => (backCall' h y r.1, r.2)) <$> (Shown.host x (code (wire h w)) (carried h S) (mvCall' h y) (mvAll h s) :
      Code (code w).L _) = (fun r => (r.1, mvAll h r.2)) <$> Shown.host x (code w) S y s := by
    rcases y with o | y
    · rfl
    · exact told_mv h S x y s
  rw [moved_named]
  refine (congrArg (· >>= _) (opening_mv h S)).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (map_then ..).symm)
  refine (congrArg (· >>= _) (serve_named (mvOut' h) (mvAll h) two (A y.1) y.2)).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun r => ?_)) (map_then ..).symm)
  refine (congrArg _ (core_mv h S weak r.1 r.2)).trans (Eq.trans ?_ (Functor.map_map ..).symm)
  rfl
theorem union : Union := fun ρ W σ w S A =>
  ⟨fun x k weak => by
    have e (h) : (Shown.game x (code (wire h w)) (carried h S) k False weak).chance (moved h A) = (lazy (law (code w).L) ((fun r => decide (r.1 ∧
        Within k False (mvState h r.2.base))) <$> run' x (code w) S weak A) (fun _ => none) true).toReal :=
      (chance_run' ..).trans (congrArg (fun p => (lazy (law (code w).L) p (fun _ => none) true).toReal)
        ((congrArg _ (run_mv h S x weak A)).trans (Functor.map_map ..)))
    simp only [e]
    rw [chance_run']
    exact lazy_union _ _ _ (fun r : Prop × State ρ W σ => r.1 ∧ Within k True r.2.base) _
      (fun h r => r.1 ∧ Within k False (mvState h r.2.base)) fun r c => (within_mv c.2).imp fun j b => ⟨b.1, c.1, b.2⟩,
  fun h => ⟨wired_mv h w, fun _ ok => ok, fun v b => moved_named h A ▸ named_bounds _ _ _ (left_mv' h) A v b,
    fun N n => moved_named h A ▸ named_sends _ _ _ (left_mv' h) A N n⟩⟩
theorem bound_of (H : Shown.Bound) : Each fun o A v => Pos v ∧ v.Bounds o A :=
  fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A f oy xo u b n => by
    obtain ⟨l, m⟩ := union ρ (marked W₀ lab σ) σ w S A
    refine (l x k weak).trans (sum_le_sum fun h hh => ?_)
    exact H ρ hρ (Model.counting W₀ h) VK σ lab (wire h w) (carried h S) c ((m h).1 hw) ⟨(m h).2.1 c ok.toOk, ok.shows⟩ C' ld y x k weak v N _
      ⟨(mem_sdiff.1 hh).2, f.sub, f.lead, f.small, f.sound⟩ oy xo u ⟨b.1, (m h).2.2.1 v b.2⟩ ((m h).2.2.2 N n)
theorem each_mono {P P' : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each P) : Each P' :=
  fun ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A f oy xo u p =>
    H ρ hρ W₀ VK σ lab w S c hw ok C' ld y x k weak v N A f oy xo u (h _ _ _ _ _ _ _ p)
theorem fewest_of (H : Shown.Bound) : Fewest := ⟨bound_of H,
  each_mono (by rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) (bound_of H),
  each_mono (by rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩) (bound_of H)⟩
theorem claims_of (H : Shown.Bound) : Claims := ⟨union, fewest_of H⟩
end Shown
end Rime.Shake.Least
