import Rime.Proof.Game.MoveAgree
import Rime.Proof.Game.MoveCode
import Rime.Proof.Shake.LeastSpec
open Rime.Model Rime.Model.Moves
noncomputable section
namespace Rime.Shake.Least
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Model.Moves
variable {ρ : Row} {W : World ρ.n} {σ α β : Type} (h : Fin ρ.n)
section
variable (x : Tests) (p : Description (setting ρ W)) (s : Key) (i : Party (setting ρ W))
theorem round_up (v j) (m : SecondEntry (setting ρ W)) : Moves.up h (roundDigest v j m) = roundDigest (W := Model.counting W h) v j (mvSecond h m) := rfl
theorem toTwo_up (a b m e) : toTwo x (mvParams h p) i a b m e =
    (fun y => (y.1, mvSecond h y.2.1, y.2.2)) <$> Moves.up h (toTwo x p i a b m e) := by
  simp only [toTwo, up_bind, up_pure, up_test, up_ite, up_all, view_up, round_up, fm_bind, fm_pure, fm_ite]
  rfl
theorem toThree_up (a b c d e) : toThree x (mvParams h p) i a b c d (fun j => mvSecond h (e j)) =
    (fun y => (moveThird h y.1, y.2.1, mvInst h y.2.2)) <$> Moves.up h (toThree x p i a b c d e) := by
  simp only [toThree, up_bind, up_pure, up_test, up_ite, up_all, up_mapM, up_expand, view_up, piece_up, payload_up, keyId_up,
    fm_bind, fm_pure, fm_ite]
  rfl
theorem toCert_up (a b c d r t e₃ u g m e) : toCert x (mvParams h p) s i a b c d r t (fun j => moveThird h (e₃ j)) u g m e =
    (fun y => (y.1, mvPublic h y.2.1, y.2.2)) <$> Moves.up h (toCert x p s i a b c d r t e₃ u g m e) := by
  simp only [toCert, up_bind, up_pure, up_test, up_elim, discard_load, up_mapM, view_up, unbox_up, fm_bind, fm_pure]
  iterate 8 refine Moves.bind_eq rfl fun _ => ?_
  refine Moves.bind_eq (congrArg (List.mapM · _) (funext fun C => ?_)) fun _ => rfl
  rw [show dealer (G := setting ρ (Model.counting W h)) C = dealer (G := setting ρ W) C from rfl]
  cases dealer (G := setting ρ W) C
  · rfl
  · simp only [up_ite]; rfl
end
variable (w : Encoding.Wire (setting ρ W))
theorem text_at' (z : Ora (signer ρ W)) (hz : ∀ r, z ≠ .a r) : text (code w) z =
    .ask (.inr ((code w).code z)) fun o : B (code w).L => .ret ((code w).reading (Whole.stream o) z) := by
  rcases z with x | r | x | y
  exacts [rfl, absurd rfl (hz r), rfl, rfl]
def text' (z : Ora (signer ρ (Model.counting W h))) : Code (code w).L z.Ans := text (code (wire h w)) z
theorem text_mv (z : Ora (signer ρ W)) : (ren h z).via (text' h w) = text (code w) z := by
  by_cases hz : ∀ r, z ≠ .a r
  · show (text (code (wire h w)) (mvOra h z)).bind (fun a => .ret (backOra h z a)) = _
    rw [text_at' w z hz, text_at' _ (mvOra h z) (by rcases z with x | r | x | y <;> first | exact absurd rfl (hz _) | exact fun _ => nofun),
      ← code_mv h w z]
    exact congrArg _ (funext fun o => congrArg _ (reading_mv h w _ z))
  · push Not at hz
    obtain ⟨r, rfl⟩ := hz
    exact bind_pure (text (code w) (.a r))
theorem via_mv (p : X (signer ρ W) α) : (p.via (ren h)).via (text' h w) = p.via (text (code w)) :=
  (Moves.via_via ..).trans (congrArg (p.via ·) (funext (text_mv h w)))
def up' (u : Y (signer ρ (Model.counting W h)) α) : Step (code w) α := Shake.up (code (wire h w)) u
theorem up_up (u : Y (signer ρ W) α) : up' h w (Moves.up h u) = Shake.up (code w) u := via_mv h w _
theorem up_fmap (f : α → β) (u : Y (signer ρ W) α) : up' h w (f <$> Moves.up h u) = f <$> Shake.up (code w) u := by
  refine (congrArg (Prog.via (text' h w)) (run_up h f u)).trans ((Hop.via_map ..).trans ?_)
  rw [via_mv]
  exact congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)
theorem test_up (c : Prop) : up' h w (test c) = Shake.up (code w) (test c) := by unfold test; split <;> rfl
def mvSent' : Sent ρ W σ → Sent ρ (Model.counting W h) σ
  | .one e => .one e | .two e => .two (mvSecond h e.1, e.2) | .three e l => .three (moveThird h e) l | .four op => .four op
  | .sealed vw pub s => .sealed vw (mvPublic h pub) s
theorem back_mv (m : Sent ρ W σ) : backSent h (mvSent' h m) = m := by cases m <;> rfl
theorem bare_mv (m : Model.Message ρ W) : (bare (mvSent h m) : Option (Sent ρ (Model.counting W h) σ)) = (bare m).map (mvSent' h) := by
  cases m <;> rfl
def mvRun : Run ρ W σ → Run ρ (Model.counting W h) σ
  | .two a b c e m => .two a b c e (mvSecond h m.1, m.2) | .other a => .other (mvInst h a)
def mvAll (s : State ρ W σ) : State ρ (Model.counting W h) σ := ⟨mvState h s.base, fun m => (s.live m).map (mvRun h)⟩
variable {w} (S : Coded (code w).L W.identity.VK σ)
section
variable {M : Type → Type 1} [Monad M] [LawfulMonad M] {γ δ : Type}
theorem mv_bind {p' : OptionT M β} {p : OptionT M α} {f : α → β} {k' : β → OptionT M δ} {k : α → OptionT M γ} {g : γ → δ}
    (e : p' = f <$> p) (e' : ∀ a, k' (f a) = g <$> k a) : p' >>= k' = g <$> (p >>= k) := by
  rw [e, bind_map_left, _root_.map_bind, funext e']
theorem mv_same {p' p : OptionT M α} {k' : α → OptionT M δ} {k : α → OptionT M γ} {g : γ → δ}
    (e : p' = p) (e' : ∀ a, k' a = g <$> k a) : p' >>= k' = g <$> (p >>= k) := by
  rw [e, _root_.map_bind, funext e']
omit [LawfulMonad M] in
theorem om_eq {p p' : OptionT M α} {f f' : α → OptionT M β} (e : p = p') (e' : ∀ a, f a = f' a) : p >>= f = p' >>= f' := by
  rw [e, funext e']
end
theorem sign_mv (s c m r) : (sign (code (wire h w)) (carried h S) s c m r : Step (code w) σ) = sign (code w) S s c m r :=
  om_eq (M := Code (code w).L) (up_up h w (H (.identity s))) fun _ => rfl
theorem passes_mv (vk c m s) : (passes (code (wire h w)) (carried h S) vk c m s : Step (code w) Unit) = passes (code w) S vk c m s :=
  om_eq (M := Code (code w).L) rfl fun _ => test_up h w _
theorem need_mv (m : Model.Message ρ W) :
    up' h w (need (bare (σ := σ) (mvSent h m))) = mvSent' h <$> Shake.up (code w) (need (bare m)) := by
  rw [bare_mv]; cases (bare m : Option (Sent ρ W σ)) <;> rfl
variable (x : Tests) (p : Description (setting ρ W)) (s : Key) (i : Party (setting ρ W))
theorem round1_mv : (round1 (σ := σ) (code (wire h w)) (mvParams h p) s i : Step (code w) _) =
    (fun y => (mvSent' h y.1, mvRun h y.2)) <$> round1 (code w) p s i :=
  mv_bind (M := Code (code w).L) ((congrArg (up' h w) (round1_up h p s i)).trans (up_fmap ..)) fun y =>
    mv_bind (M := Code (code w).L) (need_mv h y.1) fun _ => rfl
theorem second_eq' {a b : SecondEntry (setting ρ W) × σ} : ((mvSecond h a.1, a.2) = (mvSecond h b.1, b.2)) = (a = b) := by
  obtain ⟨⟨_, _⟩, _⟩ := a; obtain ⟨⟨_, _⟩, _⟩ := b; simp [mvSecond]
def mvStep' (y : Sent ρ W σ × Option (Run ρ W σ)) : Sent ρ (Model.counting W h) σ × Option (Run ρ (Model.counting W h) σ) :=
  (mvSent' h y.1, y.2.map (mvRun h))
theorem round_mv (a : Run ρ W σ) (r : Reply ρ W σ) :
    (round x (code (wire h w)) (carried h S) (mvParams h p) s i (mvRun h a) (moveReply h r) : Step (code w) _) =
      mvStep' h <$> round x (code w) S p s i a r := by
  rcases a with ⟨a, b, c, d, m⟩ | a
  · cases r with
    | two e =>
      exact mv_same (M := Code (code w).L) ((test_up h w _).trans
        (congrArg (fun c => Shake.up (code w) (test c)) (second_eq' h (a := e i) (b := m)))) fun _ =>
        mv_same (M := Code (code w).L) (congrArg (List.forM _) (funext fun j =>
          om_eq (M := Code (code w).L) (up_up h w (roundDigest c j (e j).1)) fun _ => passes_mv h S ..)) fun _ =>
        mv_bind (M := Code (code w).L) ((congrArg (up' h w) (toThree_up h x p i a b c d fun j => (e j).1)).trans (up_fmap ..))
          fun _ => rfl
    | _ => rfl
  · cases r with
    | three e l =>
      have e₁ : round x (code w) S p s i (.other a) (.three e l) = (do
          let y ← Shake.up (code w) (Model.round x p s i a (.three e l))
          pure (← Shake.up (code w) (need (bare y.1)), y.2.map .other)) := by cases a <;> rfl
      have e₂ : (round x (code (wire h w)) (carried h S) (mvParams h p) s i (mvRun h (.other a)) (moveReply h (.three e l)) :
          Step (code w) _) = (do
          let y ← up' h w (Model.round x (mvParams h p) s i (mvInst h a) (Model.moveReply h (.three e l)))
          pure (← up' h w (need (bare y.1)), y.2.map .other)) := by cases a <;> rfl
      refine e₂.trans (Eq.trans ?_ (congrArg _ e₁.symm))
      exact mv_bind (M := Code (code w).L) ((congrArg (up' h w) (Moves.round_up h x p s i a (.three e l))).trans (up_fmap ..)) fun y =>
        mv_bind (M := Code (code w).L) (need_mv h y.1) fun _ => by obtain ⟨_, _ | _⟩ := y <;> rfl
    | one e =>
      cases a with
      | one a b m =>
        exact mv_bind (M := Code (code w).L) ((congrArg (up' h w) (toTwo_up h x p i a b m e)).trans (up_fmap ..)) fun y =>
          mv_same (M := Code (code w).L) (sign_mv h S ..) fun _ => rfl
      | _ => rfl
    | four e =>
      cases a with
      | four a b c d r t e₃ u g m =>
        exact mv_bind (M := Code (code w).L) ((congrArg (up' h w) (toCert_up h x p s i a b c d r t e₃ u g m e)).trans (up_fmap ..))
          fun y => mv_same (M := Code (code w).L) (sign_mv h S ..) fun _ => rfl
      | _ => rfl
    | two e => cases a <;> rfl
theorem check_mv (r : Rec ρ W σ) : (check (code (wire h w)) (carried h S) (mvParams h p) (moveRec h r) : Step (code w) _) =
    mvGroup h <$> check (code w) S p r :=
  mv_same (M := Code (code w).L) (test_up h w _) fun _ =>
    mv_same (M := Code (code w).L) (up_up h w (Shake.named p r.V r.pub)) fun gid =>
    mv_same (M := Code (code w).L) (congrArg (List.forM _) (funext fun j =>
      om_eq (M := Code (code w).L) (up_up h w (H (.certify gid (number j) (r.seals j).1))) fun _ => passes_mv h S ..)) fun _ =>
    mv_same (M := Code (code w).L) (up_up h w (expandA r.pub.rho)) fun _ => rfl
theorem recover_mv (r : Rec ρ W σ) : (recover (code (wire h w)) (carried h S) (mvParams h p) s i (moveRec h r) : Step (code w) _) =
    (fun y => (mvGroup h y.1, mvHeld h y.2)) <$> recover (code w) S p s i r := by
  have e (g : Dig) : (do load (T := signer ρ (Model.counting W h)) (mvPublic h r.pub) i (keys (← unbox s g (number i) (r.seals i).1))) =
      mvHeld h <$> Moves.up h (do load r.pub i (keys (← unbox s g (number i) (r.seals i).1))) := by
    simp only [up_bind, unbox_up, fm_bind, load_up]
  exact mv_bind (M := Code (code w).L) (check_mv h S p r) fun g =>
    mv_bind (M := Code (code w).L) ((congrArg (up' h w) (e g.gid)).trans (up_fmap ..)) fun _ => rfl
end Rime.Shake.Least
