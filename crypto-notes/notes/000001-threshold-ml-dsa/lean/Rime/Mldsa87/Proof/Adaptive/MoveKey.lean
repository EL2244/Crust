import Common.Hops.Proof.LawVia
import Rime.Mldsa87.Proof.Adaptive.MoveBase
import Shared.Games.Base.MeanRime
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α β : Type} (cs : Finset (Fin ρ.n) × Fin ρ.n)

def up (p : Y (signer ρ W) α) : Y (signer ρ (recast W cs)) α := OptionT.mk (p.run.via (ren cs))
theorem up_pure (a : α) : up (W := W) cs (pure a) = pure a := rfl
theorem up_bind (p : Y (signer ρ W) α) (f : α → Y (signer ρ W) β) : up cs (p >>= f) = up cs p >>= fun a => up cs (f a) :=
  (Hop.via_bind ..).trans (congrArg _ (funext fun o => by cases o <;> rfl))
theorem up_map (p : Y (signer ρ W) α) (f : α → β) : up cs (f <$> p) = f <$> up cs p := by
  rw [map_eq_pure_bind, map_eq_pure_bind, up_bind]; rfl
theorem up_ite (c : Prop) [Decidable c] (p q : Y (signer ρ W) β) : up cs (if c then p else q) = if c then up cs p else up cs q := by
  split <;> rfl
theorem up_elim (o : Option α) (p : Y (signer ρ W) β) (f : α → Y (signer ρ W) β) :
    up cs (o.elim p f) = o.elim (up cs p) fun a => up cs (f a) := by cases o <;> rfl
theorem up_test (c : Prop) : up (W := W) cs (test c) = test c := up_ite ..
theorem up_need (o : Option α) : up (W := W) cs (need o) = need o := rfl
theorem up_sample (p : PMF α) : up (W := W) cs (OptionT.lift (sample p)) = OptionT.lift (sample p) := rfl
theorem up_expand (r : Key) : up (W := W) cs (expandA r) = expandA r := rfl
theorem up_mapM (l : List α) (f : α → Y (signer ρ W) β) : up cs (l.mapM f) = l.mapM fun a => up cs (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, up_bind, ih, up_pure]
theorem up_all (l : List α) (f : α → Y (signer ρ W) Unit) : up cs (all l f) = all l fun a => up cs (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (up_bind ..).trans (congrArg _ (funext fun _ => ih))
theorem up_discard (p : Y (signer ρ W) α) : up cs (discard p) = discard (up cs p) := up_map ..
section
variable {G : Setting} {T : Signer G} {γ : Type} (f : α → β)
theorem fm_bind (p : Y T γ) (k : γ → Y T α) : f <$> (p >>= k) = p >>= fun a => f <$> k a := _root_.map_bind ..
theorem fm_pure (a : α) : f <$> (pure a : Y T α) = pure (f a) := rfl
theorem fm_ite (c : Prop) [Decidable c] (p q : Y T α) : f <$> (if c then p else q) = if c then f <$> p else f <$> q := by
  split <;> rfl
theorem fm_left (p : Y T α) (k : β → Y T γ) : (f <$> p) >>= k = p >>= fun a => k (f a) := bind_map_left ..
end

theorem tries_up (k : Key) (sid : Dig) (C : PieceSet (setting ρ W)) (l : List (Fin 64)) :
    up cs (pieceTries k sid C l) = pieceTries (T := signer ρ (recast W cs)) k sid C l := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [pieceTries, up_bind, up_need, up_ite, up_pure, ih]; rfl
theorem piece_up (k : Key) (sid : Dig) (C : PieceSet (setting ρ W)) : up cs (piece k sid C) = piece (T := signer ρ (recast W cs)) k sid C := by
  simp only [piece, up_bind, tries_up]; rfl
theorem keyId_up (k : Key) (sid : Dig) (i j : Party (setting ρ W)) : up cs (keyId k sid i j) = keyId (T := signer ρ (recast W cs)) k sid i j := rfl
theorem load_up (P : Public (setting ρ W)) (i : Party (setting ρ W)) (s : List Key) :
    load (T := signer ρ (recast W cs)) (mvPublic cs P) i s = mvHeld cs <$> up cs (load P i s) := by
  simp only [load, up_bind, up_expand, up_test, up_ite, up_pure, up_all, up_mapM, keyId_up, piece_up, fm_bind, fm_pure, fm_ite]
  rfl
theorem check_up (p : Description (setting ρ W)) (r : RecoveryData (setting ρ W)) :
    check (T := signer ρ (recast W cs)) (mvParams cs p) (moveRec cs r) = mvGroup cs <$> up cs (check p r) := by
  simp only [check, up_bind, up_expand, up_test, up_pure, up_all, fm_bind, fm_pure]
  rfl
theorem unbox_up (s : Key) (g : Dig) (i : ℕ) (b : Box) : up (W := W) cs (unbox s g i b) = unbox s g i b := by
  simp only [unbox, up_bind, up_test, up_pure]; rfl
theorem recover_up (p : Description (setting ρ W)) (s : Key) (i : Party (setting ρ W)) (r : RecoveryData (setting ρ W)) :
    recover (T := signer ρ (recast W cs)) (mvParams cs p) s i (moveRec cs r) =
      (fun y => (mvGroup cs y.1, mvHeld cs y.2)) <$> up cs (recover p s i r) := by
  simp only [recover, up_bind, up_pure, check_up, unbox_up, fm_bind, fm_pure, fm_left]
  refine congrArg _ (funext fun g => congrArg _ (funext fun b => ?_))
  exact (congrArg (· >>= _) (load_up cs r.publicValues i _)).trans (fm_left ..)
theorem payload_up (rs : Dig) (i j : Party (setting ρ W)) : up cs (dealSeeds rs i j) = dealSeeds (T := signer ρ (recast W cs)) rs i j := by
  simp only [dealSeeds, up_mapM]; rfl
theorem view_up (V : Dig) (k : ℕ) (es : Party (setting ρ W) → Entry (setting ρ W)) :
    up cs (view V k es) = view (T := signer ρ (recast W cs)) V k fun j => mvEntry cs (es j) := by
  simp only [view, up_mapM, up_bind]; rfl
theorem sign_up (s : Key) (c : String) (m : Dig) (r : Key) : up (W := W) cs (identitySign s c m r) = identitySign (W := recast W cs) s c m r := rfl
theorem round1_up (p : Description (setting ρ W)) (s : Key) (i : Party (setting ρ W)) :
    round1 (mvParams cs p) s i = (fun y => (mvSent cs y.1, mvInst cs y.2)) <$> up cs (round1 p s i) := by
  simp only [round1, up_bind, up_pure, up_sample, up_mapM, payload_up, fm_bind, fm_pure]
  rfl
end Rime.Mldsa87.MaskedForm.Model.Adaptive.Moves
