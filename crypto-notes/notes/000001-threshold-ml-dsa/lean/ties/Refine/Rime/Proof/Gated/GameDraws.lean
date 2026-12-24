import Refine.Rime.Proof.GameModel
import Refine.Rime.Statement.Gated.Game
/-! # Bound sessions: each step draws at most once -/
noncomputable section
namespace Rime.Tie.Gated.Play
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function Common Common.Hop
section
variable {G : Setting} {T : Signer G} {α ι : Type}
theorem calm_H (x : BoundSessions.Point G) : Calm (BoundSessions.H (T := T) x) := ⟨fun _ => trivial⟩
theorem calm_expand (rho : Key) : Calm (BoundSessions.expandA (T := T) rho) := ⟨fun _ => trivial⟩
theorem calm_test (p : Prop) : Calm (BoundSessions.test (T := T) p) := by unfold BoundSessions.test; split <;> exact ⟨trivial⟩
theorem calm_need (o : Option α) : Calm (BoundSessions.need (T := T) o) := ⟨trivial⟩
theorem calm_all {f : ι → BoundSessions.Y T Unit} (h : ∀ i, Calm (f i)) (l : List ι) : Calm (BoundSessions.all l f) :=
  ⟨noDraw_optionForM fun i => (h i).still⟩
theorem calm_tries (key : Key) (sid : Dig) (C : PieceSet G) : ∀ l, Calm (BoundSessions.pieceTries (T := T) key sid C l)
  | [] => calm_failure
  | r :: l => by
    unfold BoundSessions.pieceTries
    refine calm_bind (calm_H _) fun _ => calm_bind (calm_need _) fun _ => ?_
    split; exacts [calm_pure _, calm_tries key sid C l]
theorem calm_piece (seed : Key) (sid : Dig) (C : PieceSet G) : Calm (BoundSessions.piece (T := T) seed sid C) :=
  calm_bind (calm_H _) fun _ => calm_tries ..
theorem calm_keyId (K : Key) (sid : Dig) (i j : Party G) : Calm (BoundSessions.keyId (T := T) K sid i j) :=
  calm_bind (calm_H _) fun _ => calm_pure _
theorem calm_load (P : Public G) (i : Party G) (secret : List Key) : Calm (BoundSessions.load (T := T) P i secret) := by
  unfold BoundSessions.load
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_H _ | exact calm_test _ | exact calm_expand _ | exact calm_keyId .. | exact calm_piece ..
    | apply calm_bind | apply calm_all | apply calm_mapM | intro _ | split
theorem calm_check (p : Description G) (r : RecoveryData G) : Calm (BoundSessions.check (T := T) p r) := by
  unfold BoundSessions.check
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_H _ | exact calm_test _ | exact calm_expand _ | apply calm_bind | apply calm_all | intro _
theorem calm_unbox (seed : Key) (gid : Dig) (i : ℕ) (b : Box) : Calm (BoundSessions.unbox (T := T) seed gid i b) := by
  unfold BoundSessions.unbox
  repeat' with_reducible first | exact calm_pure _ | exact calm_H _ | exact calm_test _ | apply calm_bind | intro _
theorem calm_recover (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) :
    Calm (BoundSessions.recover (T := T) p seed i r) :=
  calm_bind (calm_check ..) fun _ => calm_bind (calm_unbox ..) fun _ => calm_bind (calm_load ..) fun _ => calm_pure _
theorem calm_deal (rs : Dig) (i j : Party G) : Calm (BoundSessions.dealSeeds (T := T) rs i j) :=
  calm_mapM (fun C => calm_H (.dealDraw rs (.seed C))) _
theorem calm_view (D : Dig) (k : ℕ) (es : Party G → BoundSessions.Entry G) : Calm (BoundSessions.view (T := T) D k es) :=
  calm_bind (calm_mapM (fun j => calm_H (.entry (es j))) _) fun _ => calm_H _
end
section
variable {ρ : Row} {W : World ρ.n}
attribute [local irreducible] keyCheck accept
theorem calm_sign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Calm (BoundSessions.Model.identitySign (ρ := ρ) (W := W) seed c m rnd) :=
  calm_bind (calm_H _) fun _ => calm_need _
theorem calm_round (x p seed i a r) : Calm (BoundSessions.Model.round (ρ := ρ) (W := W) x p seed i a r) := by
  unfold BoundSessions.Model.round
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_failure | exact calm_H _ | exact calm_test _ | exact calm_expand _ | exact calm_keyId ..
    | exact calm_piece .. | exact calm_view .. | exact calm_deal .. | exact calm_sign .. | exact calm_unbox ..
    | exact calm_load .. | apply calm_bind | apply calm_all | apply calm_mapM | apply calm_elim | apply calm_discard
    | apply calm_map | intro _ | split
theorem once_round1 (p seed i) : Once Key (BoundSessions.Model.round1 (ρ := ρ) (W := W) p seed i).run := by
  refine fun _ => ⟨⟨rfl, rfl⟩, fun _ => ?_⟩
  refine Calm.still (calm_bind (calm_H _) fun _ => ?_)
  repeat' with_reducible first
    | exact calm_pure _ | exact calm_H _ | exact calm_deal .. | apply calm_bind | apply calm_mapM | intro _
open BoundSessions.Masked
variable (g : Group (Masked.setting ρ W)) (a : Share (Masked.setting ρ W))
theorem still_values (u z) : NoDraw (values g a u z) := by
  unfold values BoundSessions.Masked.H own
  repeat' with_reducible first
    | exact noDraw_pure _ | exact noDraw_call _ | apply noDraw_bind | apply noDraw_each | apply noDraw_map | intro _
theorem still_share (S v X k c) : NoDraw (share a S v X k c) :=
  have masks (lab) : NoDraw (masks a S lab) :=
    noDraw_bind (noDraw_each fun _ => still_ite (noDraw_map _ (noDraw_call _)) trivial) fun _ => trivial
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
    still_ite (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (masks _) fun _ => trivial) trivial
theorem still_tags (i) (S : SignerSet (Masked.setting ρ W)) (c lab) : NoDraw (tags (BoundSessions.Masked.pair (ρ := ρ) (W := W)) i S c lab) :=
  noDraw_each fun _ => still_ite (noDraw_bind (noDraw_call _) fun _ =>
    still_ite (noDraw_map _ (noDraw_call _)) (still_ite (noDraw_map _ (noDraw_call _)) (noDraw_pure _))) trivial
theorem still_session {y : BoundSessions.Masked.Req ρ W} (h : (y matches .reveal ..) ∨ (y matches .sign ..)) (st) :
    NoDraw (BoundSessions.Model.session g a y st) := by
  have picks (c p) : NoDraw (picks g (fips (ρ := ρ) (W := W)) c p) := noDraw_each fun _ => still_steer (fun _ => noDraw_call _) _ _ _ _ _
  have mu (k m) : NoDraw (digest (fips (ρ := ρ) (W := W)) k m) := still_digest (fun _ => noDraw_call _) _ _
  cases y <;> simp only [BoundSessions.Model.session, BoundSessions.Masked.step]
  · simp at h
  · simp at h
  all_goals
    simp only [BoundSessions.Masked.H]
    repeat' with_reducible first
      | exact noDraw_pure _ | exact noDraw_call _ | exact still_share _ _ _ _ _ _ | exact still_tags _ _ _ _
      | exact picks _ _ | exact mu _ _ | intro _ | apply still_ite | apply noDraw_bind | apply noDraw_each | apply still_elim | split
theorem once_session (y st) : Once Seed (BoundSessions.Model.session g a y st) := by
  cases y
  · exact once_early (once_early once_sample fun _ => noDraw_call _) fun _ => trivial
  · simp only [BoundSessions.Model.session, BoundSessions.Masked.step]
    split
    · exact once_early once_sample fun _ => noDraw_bind (still_values _ _ _ _) fun _ =>
        still_ite (noDraw_bind (noDraw_call _) fun _ => trivial) trivial
    · trivial
  all_goals exact once_of_still (still_session g a (by simp) st)
theorem still_final (k least weak f s) : NoDraw (BoundSessions.Model.final (ρ := ρ) (W := W) k least weak f s) :=
  still_elim trivial fun _ => noDraw_bind (calm_check ..).still fun _ => still_elim trivial fun _ =>
    noDraw_bind (still_pointOf (fun _ => noDraw_call _) _ _ _) fun _ => trivial
end

/-! ## The laws at fixed tables -/
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α β δ : Type} (g : Tables φ κ)
theorem text_value (v : δ) (z : BoundSessions.Ora (T φ κ)) : value g v ((face φ κ).text z) = oracle g.oracles z := by
  cases z with
  | a rho =>
    have (p : Wide.Spot) : (g.oracles.shake128 (spotBytes p)).cut 0 1344 = g (.inl p) := by
      have e : ∃ p', spotBytes p' = spotBytes p := ⟨p, rfl⟩
      simp only [Tables.oracles, dif_pos e]; rw [spotBytes_injective e.choose_spec]; exact cut_stream _
    show value g v (Wide.expandA Wide.shake rho >>= fun a => Prog.ret a) = _
    simp only [value_bind, value_ret, Wide.expandA, value_each, Wide.shake]
    funext r s; simp only [oracle, Oracles.matrix, this]; rfl
  | _ => rfl
theorem text_still (z : BoundSessions.Ora (T φ κ)) : NoDraw ((face φ κ).text z) := by
  cases z with
  | a rho => exact noDraw_bind (noDraw_each fun _ => noDraw_each fun _ => noDraw_map _ (noDraw_call _)) fun _ => trivial
  | _ => exact fun _ => trivial
theorem value_text (v : δ) (p : BoundSessions.X (T φ κ) α) : value g v (p.via (face φ κ).text) = value (oracle g.oracles) v p := by
  rw [value_via]; simp only [text_value]
theorem law_once [Fintype δ] [Nonempty δ] {p : BoundSessions.X (T φ κ) α} (h : Once δ p) :
    fixed g (p.via (face φ κ).text) = (unif δ).map fun v => value (oracle g.oracles) v p := by
  rw [once_law g _ (once_via text_still h)]; simp only [value_text]
theorem law_still {p : BoundSessions.X (T φ κ) α} (h : NoDraw p) :
    fixed g (p.via (face φ κ).text) = .pure (value (oracle g.oracles) () p) := by
  rw [still_law g () _ (noDraw_via h text_still), value_text]
abbrev Move (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := BoundSessions.Model.Move ρ (φ.world κ)
abbrev Table (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := BoundSessions.Model.State ρ (φ.world κ)
/-- The model's answer to a move on the fresh bytes τ. -/
def answerAt (O : Oracles φ κ) (τ : Key × Seed) : (y : Move φ κ) → Table φ κ → y.Reply × Table φ κ
  | .request n y, m => value (oracle O) τ.2 (BoundSessions.Model.answer tests (.request n y) m)
  | y, m => value (oracle O) τ.1 (BoundSessions.Model.answer tests y m)
theorem answer_law (y : Move φ κ) (m : Table φ κ) :
    fixed g ((BoundSessions.Model.answer tests y m).via (face φ κ).text) = (unif (Key × Seed)).map fun τ => answerAt g.oracles τ y m := by
  have k (h : Once Key (BoundSessions.Model.answer tests y m)) : fixed g ((BoundSessions.Model.answer tests y m).via (face φ κ).text) =
      (unif (Key × Seed)).map fun τ => value (oracle g.oracles) τ.1 (BoundSessions.Model.answer tests y m) := by
    rw [law_once g h, ← unif_fst, PMF.map_comp]; rfl
  cases y with
  | request n y =>
    have h : Once Seed (BoundSessions.Model.answer tests (.request n y) m) := by
      simp only [BoundSessions.Model.answer]; split
      · exact once_map (once_via (fun x => by cases x <;> first | exact noDraw_call _ | exact noDraw_pure _) (once_session _ _ _ _))
      · trivial
    rw [law_once g h, ← unif_snd, PMF.map_comp]; simp only [answerAt, Function.comp_def]
  | «name» p => exact k trivial
  | start i => exact k (by simp only [BoundSessions.Model.answer]; repeat' split
                           exacts [once_early (once_round1 _ _ _) fun _ => trivial, trivial, trivial])
  | deliver n r => exact k (by simp only [BoundSessions.Model.answer]; split
                               exacts [once_of_still (noDraw_bind (calm_round ..).still fun _ => trivial), trivial])
  | recover i r => exact k (by simp only [BoundSessions.Model.answer]; repeat' split
                               exacts [once_of_still (noDraw_bind (calm_recover ..).still fun _ => trivial), trivial, trivial])
  | ack i gid => exact k (by simp only [BoundSessions.Model.answer]; split
                             exacts [once_early once_sample fun _ => noDraw_map _ (calm_sign ..).still, trivial])
end Rime.Tie.Gated.Play
