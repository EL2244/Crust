import Refine.RimeSeeded.Statement.Game
import Refine.RimeSeeded.Proof.Eval
import Refine.Rime.Proof.GameModel
/-! # The model's side of the game at fixed tables -/
noncomputable section
namespace Rime.Tie.Seeded.Play
attribute [local instance] flagsForm
open Classical Function Common Common.Hop
open Rime.Estimates.Repair (Plain.step Plain.sign Plain.give Plain.rebox)
open Rime.Estimates.Wide (Spot)
open Rime.Estimates.Whole (Hash)
attribute [local irreducible] keyCheck accept gaussianSample

/-! ## Programs that draw nothing -/
section
variable {G : Setting} {T : Estimates.Repair.Signer G} {ι : Type}
theorem calm_H (x : Point G) : Calm (H (T := T) x) := ⟨fun _ => trivial⟩
theorem calm_expand (rho : Key) : Calm (expandA (T := T) rho) := ⟨fun _ => trivial⟩
theorem calm_test (p : Prop) : Calm (test (T := T) p) := by unfold test; split <;> exact ⟨trivial⟩
theorem calm_need {α : Type} (o : Option α) : Calm (need (T := T) o) := ⟨trivial⟩
theorem calm_all {f : ι → Y T Unit} (h : ∀ i, Calm (f i)) (l : List ι) : Calm (all l f) := ⟨noDraw_optionForM fun i => (h i).still⟩
theorem calm_lift {α : Type} {p : X T α} (h : NoDraw p) : Calm (OptionT.lift p) := ⟨noDraw_bind h fun _ => trivial⟩
theorem calm_tries (key : Key) (sid : Dig) (C : PieceSet G) : ∀ l, Calm (pieceTries (T := T) key sid C l)
  | [] => calm_failure
  | r :: l => by
    unfold pieceTries
    refine calm_bind (calm_H _) fun _ => calm_bind (calm_need _) fun _ => ?_
    split; exacts [calm_pure _, calm_tries key sid C l]
theorem calm_piece (seed : Key) (sid : Dig) (C : PieceSet G) : Calm (piece (T := T) seed sid C) := calm_bind (calm_H _) fun _ => calm_tries ..
theorem calm_seedId (seed : Key) (sid : Dig) (C : PieceSet G) : Calm (seedId (T := T) seed sid C) := calm_map (calm_H _)
theorem still_answer (a : Held G) (x) : NoDraw (a.answer (T := T) x) := by
  cases x <;> first | exact noDraw_call _ | exact noDraw_pure _
theorem still_noise {P : Type} {A : P → Type} (x : P) (l : A x → Dig) (i : Party G) : NoDraw (Estimates.noise x l i) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_each fun _ => still_ite (noDraw_call _) (still_ite (noDraw_call _) trivial)
theorem calm_load (P : Public G) (i : Party G) (secret : List Key) : Calm (load (T := T) P i secret) := by
  unfold load
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_H _ | exact calm_test _ | exact calm_expand _ | exact calm_seedId .. | exact calm_piece ..
    | exact calm_lift (noDraw_via (still_noise ..) (still_answer _)) | apply calm_bind | apply calm_all | apply calm_mapM | intro _
theorem calm_check (p : Description G) (r : RecoveryData G) : Calm (check (T := T) p r) := by
  unfold check
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_H _ | exact calm_test _ | exact calm_expand _ | apply calm_bind | apply calm_all | intro _
theorem calm_unbox (seed : Key) (gid : Dig) (i : ℕ) (b : Box) : Calm (unbox (T := T) seed gid i b) := by
  unfold unbox
  repeat' with_reducible first | exact calm_pure _ | exact calm_H _ | exact calm_test _ | apply calm_bind | intro _
theorem calm_recover (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Calm (recover (T := T) p seed i r) :=
  calm_bind (calm_check ..) fun _ => calm_bind (calm_unbox ..) fun _ => calm_bind (calm_load ..) fun _ => calm_pure _
theorem calm_deal (rs : Dig) (i j : Party G) : Calm (dealSeeds (T := T) rs i j) := calm_mapM (fun C => calm_H (.dealDraw rs (.seed C))) _
theorem calm_view (D : Dig) (k : ℕ) (es : Party G → Entry G) : Calm (view (T := T) D k es) :=
  calm_bind (calm_mapM (fun j => calm_H (.entry (es j))) _) fun _ => calm_H _
theorem calm_sign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Calm (Plain.sign (T := T) seed c m rnd) :=
  calm_bind (calm_H _) fun _ => calm_need _
theorem calm_round (p seed i a r) : Calm (Plain.step (T := T) p seed i a r) := by
  cases a <;> cases r <;> simp only [Plain.step, Estimates.Repair.Run.step] <;>
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_failure | exact calm_H _ | exact calm_test _ | exact calm_expand _ | exact calm_seedId ..
    | exact calm_piece .. | exact calm_view .. | exact calm_deal .. | exact calm_sign .. | exact calm_unbox ..
    | exact calm_load .. | apply calm_bind | apply calm_all | apply calm_mapM | apply calm_elim | apply calm_discard
    | apply calm_map | intro _ | split
theorem once_start (p seed i) : Once Key (start (T := T) p seed i).run := by
  refine fun _ => ⟨⟨rfl, rfl⟩, fun _ => ?_⟩
  refine Calm.still (calm_bind (calm_H _) fun _ => ?_)
  repeat' with_reducible first | exact calm_pure _ | exact calm_H _ | exact calm_deal .. | apply calm_bind | apply calm_mapM | intro _
theorem calm_kem (seed gid q) : Calm (repairKem (T := T) seed gid q) := calm_map (calm_H _)
theorem calm_stream (gid q key j ct) : Calm (stream (T := T) gid q key j ct) := calm_bind (calm_H _) fun _ => calm_H _
theorem calm_offered (gid q dk l) : Calm (offered (T := T) gid q dk l) :=
  calm_map (calm_mapM (fun _ => calm_bind (calm_stream ..) fun _ => calm_pure _) _)
theorem calm_tested (P l) : Calm (tested (T := T) P l) := calm_mapM (fun _ => calm_bind (calm_seedId ..) fun _ => calm_pure _) _
theorem calm_give (seed gid q a ek) : Calm (Plain.give (T := T) seed gid q a ek) :=
  calm_bind (calm_test _) fun _ => calm_bind (calm_H _) fun _ => calm_bind (calm_stream ..) fun _ => calm_pure _
theorem calm_rebox (seed gid q P x) : Calm (Plain.rebox (T := T) seed gid q P x) :=
  calm_bind (calm_H _) fun _ => calm_bind (calm_H _) fun _ =>
    calm_bind (calm_unbox ..) fun _ => calm_bind (calm_discard (calm_load ..)) fun _ => calm_pure _
theorem calm_reopen (p seed q r b) : Calm (reopen (T := T) p seed q r b) :=
  calm_bind (calm_check ..) fun _ => calm_bind (calm_test _) fun _ => calm_bind (calm_unbox ..) fun _ => calm_pure _
end
section
open Estimates.Masked
variable {ρ : Estimates.Row} {W : World ρ.n} (g : Group (setting ρ W)) (a : Share (setting ρ W))
theorem still_values (g : Rime.Group (setting ρ W)) (u salt) : NoDraw (values g a u salt) := by
  unfold values Estimates.Masked.H own
  repeat' with_reducible first
    | exact noDraw_pure _ | exact noDraw_call _ | apply noDraw_bind | apply noDraw_each | apply noDraw_map | intro _
theorem still_share (S v X k c) : NoDraw (share a S v X k c) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind
    (noDraw_bind (noDraw_each fun _ => still_ite (noDraw_map _ (noDraw_call _)) trivial) fun _ => trivial) fun _ => trivial
theorem once_offer : Once Seed (offer (ρ := ρ) (W := W)) := once_early once_sample fun _ => noDraw_call _
/-- The request draws nothing. -/
def Dry : Req ρ W → Prop | .offer | .commit .. => False | _ => True
theorem still_step (r l) {y : Req ρ W} (h : Dry y) : NoDraw (Estimates.Repair.Masked.step g a r y l) := by
  have picks (c p) : NoDraw (picks g.toGroup (fips (ρ := ρ) (W := W)) c p) := noDraw_each fun _ => still_steer (fun _ => noDraw_call _) _ _ _ _ _
  have mu (k m) : NoDraw (digest (fips (ρ := ρ) (W := W)) k m) := still_digest (fun _ => noDraw_call _) _ _
  have fl (R v X k c) : NoDraw (flag (ρ := ρ) (W := W) R v X k c) := noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
  cases y <;> simp only [Estimates.Repair.Masked.step]
  · exact h.elim
  · exact h.elim
  all_goals
    try simp only [Estimates.Masked.H]
    repeat' with_reducible first
      | exact noDraw_pure _ | exact noDraw_call _ | exact still_share _ _ _ _ _ _ | exact still_values _ _ _ _ | exact fl _ _ _ _ _
      | exact still_noise _ _ _ | exact picks _ _ | exact mu _ _ | intro _ | apply still_ite | apply noDraw_bind | apply noDraw_each
      | apply still_elim | apply noDraw_map | split
theorem still_session (st) {y : Req ρ W} (h : Dry y) : NoDraw (Estimates.Repair.Model.session g a y st) := by
  have picks (c p) : NoDraw (picks g.toGroup (fips (ρ := ρ) (W := W)) c p) := noDraw_each fun _ => still_steer (fun _ => noDraw_call _) _ _ _ _ _
  have mu (k m) : NoDraw (digest (fips (ρ := ρ) (W := W)) k m) := still_digest (fun _ => noDraw_call _) _ _
  have fl (R v X k c) : NoDraw (flag (ρ := ρ) (W := W) R v X k c) := noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
  cases y <;> simp only [Estimates.Repair.Model.session]
  · exact h.elim
  · exact h.elim
  all_goals
    try simp only [Estimates.Masked.H]
    repeat' with_reducible first
      | exact noDraw_pure _ | exact noDraw_call _ | exact still_share _ _ _ _ _ _ | exact fl _ _ _ _ _
      | exact still_noise _ _ _ | exact picks _ _ | exact mu _ _ | intro _ | apply still_ite | apply noDraw_bind | apply noDraw_each
      | apply still_elim | apply noDraw_map | split
theorem once_session (st) (y : Req ρ W) : Once Seed (Estimates.Repair.Model.session g a y st) := by
  cases y with
  | offer => exact once_early once_offer fun _ => trivial
  | commit u salt =>
    simp only [Estimates.Repair.Model.session]; split
    · refine once_late (still_values _ _ _ _) fun _ => ?_
      split; exacts [once_early once_offer fun _ => trivial, trivial]
    · trivial
  | _ => exact once_of_still (still_session g a st (by trivial))
open Estimates.Repair.Model in
theorem once_answer (d) (y : Move ρ W) (h : ∀ n x, y ≠ .request n x) (m) : Once Key (Estimates.Repair.Model.answer d y m) := by
  have run {α β : Type} {y : Y (signer ρ W) α} (f : Option α → β) (h : Calm y) : Once Key (f <$> y.run) := once_of_still (noDraw_map _ h.still)
  cases y <;> simp only [Estimates.Repair.Model.answer]
  · trivial
  · repeat' split
    exacts [once_map (once_start _ _ _), trivial, trivial]
  · split; exacts [run _ (calm_round ..), trivial]
  · repeat' split
    exacts [run _ (calm_recover ..), trivial, trivial]
  · split; exacts [once_early once_sample fun _ => noDraw_map _ (calm_sign ..).still, trivial]
  · exact absurd rfl (h _ _)
  · refine run _ ?_
    repeat' with_reducible first
      | exact calm_pure _ | exact calm_need _ | exact calm_test _ | exact calm_check .. | exact calm_kem .. | apply calm_bind | intro _
  · repeat' split
    all_goals first | exact run _ (calm_give ..) | trivial
  · refine run _ ?_
    repeat' with_reducible first
      | exact calm_pure _ | exact calm_need _ | exact calm_test _ | exact calm_check .. | exact calm_kem .. | exact calm_offered ..
      | exact calm_tested .. | exact calm_lift (calm_bind (calm_need _) fun _ => calm_rebox ..).still | apply calm_bind | intro _
  · refine run _ ?_
    repeat' with_reducible first
      | exact calm_pure _ | exact calm_need _ | exact calm_test _ | exact calm_reopen .. | exact calm_load .. | apply calm_bind | intro _
theorem still_final (k least c f s) : NoDraw (Estimates.Repair.Model.final (ρ := ρ) (W := W) k least c f s) :=
  still_elim trivial fun _ => noDraw_bind (calm_check ..).still fun _ => still_elim trivial fun _ =>
    noDraw_bind (still_pointOf (fun _ => noDraw_call _) _ _ _) fun _ => noDraw_bind (still_pointOf (fun _ => noDraw_call _) _ _ _) fun _ => trivial
end

/-! ## Tables -/
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {α β δ : Type} (g : Tables φ κ)
/-- A program of the model's code, on the cells of both hashes. -/
abbrev down (p : X (T φ κ) α) : Prog (face φ κ).Z (face φ κ).V α := p.via (face φ κ).text
theorem matrix_same (x : B 1344) : Estimates.Wide.intt (Estimates.Wide.rej x) = Wide.intt (Wide.rej x) := by
  have b : Estimates.Wide.brv = Wide.brv := rfl
  have z : Estimates.Wide.zeta = Wide.zeta := funext fun i => by simp only [Estimates.Wide.zeta, Wide.zeta, b]
  have t : Estimates.Wide.triple = Wide.triple := rfl
  have k : Estimates.Wide.taken = Wide.taken := funext fun x => by simp only [Estimates.Wide.taken, Wide.taken, t]
  have r : Estimates.Wide.rej x = Wide.rej x := funext fun i => by simp only [Estimates.Wide.rej_form, Wide.rej_form, t, k]
  funext j; simp only [Estimates.Wide.intt_form, Wide.intt_form, z, r]
theorem text_value (v : δ) (z : Ora (T φ κ)) :
    value (fun z => value g v (Estimates.Repair.Wide.bytes (coding φ κ) z)) v ((coding φ κ).text z) = oracle g.oracles z := by
  cases z with
  | a rho =>
    have (p : Spot) : (g.oracles.shake128 (spotBytes p)).cut 0 1344 = g (.inl p) := by
      have e : ∃ p', spotBytes p' = spotBytes p := ⟨p, rfl⟩
      simp only [Tables.oracles, dif_pos e]; rw [spotBytes_injective e.choose_spec]; exact cut_stream _
    refine (value_call _ v (Hash.a rho)).trans ?_
    rw [Estimates.Repair.Wide.bytes, oracle]
    simp only [Estimates.Wide.expandA, Estimates.Wide.shake, matrix_same]
    erw [value_each]
    funext r; erw [value_each]
    funext s; simp only [Oracles.matrix, this]; rfl
  | _ => rfl
theorem value_down (v : δ) (p : X (T φ κ) α) : value g v (down p) = value (oracle g.oracles) v p := by
  rw [down, value_via]
  exact congrArg (value · v p) (funext fun z => (value_via ..).trans (text_value g v z))
theorem text_still (z : Ora (T φ κ)) : NoDraw ((face φ κ).text z) := by
  refine noDraw_via (by cases z <;> exact fun _ => trivial) fun z => ?_
  cases z with
  | a rho => exact noDraw_each fun _ => noDraw_each fun _ => noDraw_map _ (noDraw_call _)
  | o y => exact fun _ => trivial
theorem law_once [Fintype δ] [Nonempty δ] {p : X (T φ κ) α} (h : Once δ p) :
    fixed g (down p) = (unif δ).map fun v => value (oracle g.oracles) v p := by
  rw [down, once_law g _ (once_via text_still h)]; exact congrArg (PMF.map · _) (funext fun v => value_down g v p)
theorem law_still {p : X (T φ κ) α} (h : NoDraw p) : fixed g (down p) = .pure (value (oracle g.oracles) () p) := by
  rw [down, still_law g () _ (noDraw_via h text_still)]; exact congrArg _ (value_down g () p)

/-! ## The model's answers on fresh bytes -/
open Estimates.Repair.Model (Move)
export Estimates.Repair.Model (answer)
abbrev Fresh := Key × Seed
abbrev Outer (φ : Fns) {ρ : Estimates.Row} (κ : Tie.Caps ρ.n) := Estimates.Repair.Model.State ρ (world φ κ)
def answerAt (O : Oracles (ρ := ρ.toRow) φ κ) (d : ℕ) (τ : Fresh) : (y : Move ρ (world φ κ)) → Outer φ κ → y.Reply × Outer φ κ
  | .request n y, m => value (oracle O) τ.2 (answer d (.request n y) m)
  | y, m => value (oracle O) τ.1 (answer d y m)
/-- The value of a program of the front that makes moves alone. -/
def under (O : Oracles (ρ := ρ.toRow) φ κ) (d : ℕ) (τ : Fresh) : Below φ κ α → Outer φ κ → α × Outer φ κ
  | .ret x, m => (x, m)
  | .draw p k, m => under O d τ (k p.support_nonempty.some) m
  | .ask (.inl (.inl _)) k, m => under O d τ (k fun _ => 0) m
  | .ask (.inl (.inr _)) k, m => under O d τ (k fun _ => 0) m
  | .ask (.inr y) k, m => under O d τ (k (answerAt O d τ y m).1) (answerAt O d τ y m).2
variable (O : Oracles (ρ := ρ.toRow) φ κ) (d : ℕ) (τ : Fresh) (m : Outer φ κ)
theorem under_pure (x : α) : under O d τ (pure x) m = (x, m) := rfl
theorem under_send (y : Move ρ (world φ κ)) (f : y.Reply → α) :
    under O d τ (@Functor.map (Below φ κ) _ (no_index y.Reply) α f (move y)) m = (f (answerAt O d τ y m).1, (answerAt O d τ y m).2) := rfl
theorem under_then (y : Move ρ (world φ κ)) (f : y.Reply → Below φ κ α) :
    under O d τ (@Bind.bind (Below φ κ) _ (no_index y.Reply) α (move y) f) m = under O d τ (f (answerAt O d τ y m).1) (answerAt O d τ y m).2 := rfl
theorem answer_law (y : Move ρ (world φ κ)) : fixed g (down (answer d y m)) = (unif Fresh).map fun τ => answerAt g.oracles d τ y m := by
  by_cases h : ∀ n x, y ≠ .request n x
  · rw [law_once g (once_answer d y h m), ← unif_fst, PMF.map_comp]
    cases y <;> first | exact absurd rfl (h _ _) | rfl
  · obtain ⟨n, x, rfl⟩ : ∃ n x, y = .request n x := by simpa using h
    have : Once Seed (answer d (.request n x) m) := by
      simp only [answer]; split
      exacts [once_map (once_via (still_answer _) (once_session _ _ _ _)), trivial]
    rw [law_once g this, ← unif_snd, PMF.map_comp]; rfl
end Rime.Tie.Seeded.Play
