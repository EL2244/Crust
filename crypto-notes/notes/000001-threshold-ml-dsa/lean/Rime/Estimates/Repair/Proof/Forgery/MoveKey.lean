import Rime.Estimates.Repair.Proof.Forgery.MoveSess
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Estimates.Repair.Model.Shift
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {α β : Type} (h : Fin ρ.n)

def up (p : Y (signer ρ W) α) : Y (signer ρ (counting W h)) α := OptionT.mk (p.run.via (ren h))
theorem up_pure (a : α) : up (W := W) h (pure a) = pure a := rfl
theorem up_bind (p : Y (signer ρ W) α) (f : α → Y (signer ρ W) β) : up h (p >>= f) = up h p >>= fun a => up h (f a) :=
  (Hop.via_bind ..).trans (congrArg _ (funext fun o => by cases o <;> rfl))
theorem up_map (p : Y (signer ρ W) α) (f : α → β) : up h (f <$> p) = f <$> up h p := by
  rw [map_eq_pure_bind, map_eq_pure_bind, up_bind]; rfl
theorem up_ite (c : Prop) [Decidable c] (p q : Y (signer ρ W) β) : up h (if c then p else q) = if c then up h p else up h q := by
  split <;> rfl
theorem up_elim (o : Option α) (p : Y (signer ρ W) β) (f : α → Y (signer ρ W) β) :
    up h (o.elim p f) = o.elim (up h p) fun a => up h (f a) := by cases o <;> rfl
theorem up_test (c : Prop) : up (W := W) h (test c) = test c := up_ite ..
theorem up_need (o : Option α) : up (W := W) h (need o) = need o := rfl
theorem up_sample (p : PMF α) : up (W := W) h (OptionT.lift (sample p)) = OptionT.lift (sample p) := rfl
theorem up_lift (p : X (signer ρ W) α) : up h (OptionT.lift p) = OptionT.lift (p.via (ren h)) := Hop.via_bind ..
theorem up_expand (r : Key) : up (W := W) h (expandA r) = expandA r := rfl
theorem up_mapM (l : List α) (f : α → Y (signer ρ W) β) : up h (l.mapM f) = l.mapM fun a => up h (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, up_bind, ih, up_pure]
theorem up_all (l : List α) (f : α → Y (signer ρ W) Unit) : up h (all l f) = all l fun a => up h (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (up_bind ..).trans (congrArg _ (funext fun _ => ih))
theorem up_discard (p : Y (signer ρ W) α) : up h (discard p) = discard (up h p) := up_map ..
section
variable {G : Setting} {T : Signer G} {γ : Type} (f : α → β)
theorem fm_bind (p : Y T γ) (k : γ → Y T α) : f <$> (p >>= k) = p >>= fun a => f <$> k a := _root_.map_bind ..
theorem fm_pure (a : α) : f <$> (pure a : Y T α) = pure (f a) := rfl
theorem fm_ite (c : Prop) [Decidable c] (p q : Y T α) : f <$> (if c then p else q) = if c then f <$> p else f <$> q := by
  split <;> rfl
theorem fm_left (p : Y T α) (k : β → Y T γ) : (f <$> p) >>= k = p >>= fun a => k (f a) := bind_map_left ..
theorem bind_eq {p p' : Y T α} {f f' : α → Y T β} (e : p = p') (e' : ∀ a, f a = f' a) :
    p >>= f = p' >>= f' := by rw [e, funext e']
end

theorem tries_up (k : Key) (sid : Dig) (C : PieceSet (setting ρ W)) (l : List (Fin 64)) :
    up h (pieceTries k sid C l) = pieceTries (T := signer ρ (counting W h)) k sid C l := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [pieceTries, up_bind, up_need, up_ite, up_pure, ih]; rfl
theorem piece_up (k : Key) (sid : Dig) (C : PieceSet (setting ρ W)) : up h (piece k sid C) = piece (T := signer ρ (counting W h)) k sid C := by
  simp only [piece, up_bind, tries_up]; rfl
theorem seedId_up (k : Key) (sid : Dig) (C : PieceSet (setting ρ W)) : up h (seedId k sid C) = seedId (T := signer ρ (counting W h)) k sid C := rfl
theorem noise_up (a : Held (setting ρ W)) (sid : Dig) (i : Party (setting ρ W)) :
    ((noise ((signer ρ W).tag sid) ((signer ρ W).label sid) i).via (a.answer (T := signer ρ W))).via (ren h) =
      (noise (G := setting ρ (counting W h)) ((signer ρ (counting W h)).tag sid) ((signer ρ (counting W h)).label sid) i).via
        ((mvHeld h a).answer (T := signer ρ (counting W h))) := by
  refine Eq.trans ?_ (congrArg (Prog.via _) (noise_ask h sid i))
  refine (Moves.via_via ..).trans (Eq.trans ?_ (Moves.via_via ..).symm)
  exact congrArg (Prog.via · _) (funext fun x => (ask_answer h a x).symm)
theorem load_up (P : Public (setting ρ W)) (i : Party (setting ρ W)) (s : List Key) :
    load (T := signer ρ (counting W h)) (mvPublic h P) i s = mvHeld h <$> up h (load P i s) := by
  simp only [load, up_bind, up_expand, up_test, up_pure, up_all, up_mapM, seedId_up, piece_up, up_lift, fm_bind, fm_pure]
  iterate 6 refine bind_eq rfl fun _ => ?_
  refine bind_eq (congrArg OptionT.lift (Eq.symm ?_)) fun _ => rfl
  exact noise_up (W := W) h _ P.sid i
theorem check_up (p : Description (setting ρ W)) (r : RecoveryData (setting ρ W)) :
    check (T := signer ρ (counting W h)) (mvParams h p) (moveRec h r) = mvGroup h <$> up h (check p r) := by
  simp only [check, up_bind, up_expand, up_test, up_pure, up_all, fm_bind, fm_pure]
  rfl
theorem unbox_up (s : Key) (g : Dig) (i : ℕ) (b : Box) : up (W := W) h (unbox s g i b) = unbox s g i b := by
  simp only [unbox, up_bind, up_test, up_pure]; rfl
theorem recover_up (p : Description (setting ρ W)) (s : Key) (i : Party (setting ρ W)) (r : RecoveryData (setting ρ W)) :
    recover (T := signer ρ (counting W h)) (mvParams h p) s i (moveRec h r) =
      (fun y => (mvGroup h y.1, mvHeld h y.2)) <$> up h (recover p s i r) := by
  simp only [recover, up_bind, up_pure, check_up, unbox_up, fm_bind, fm_pure, fm_left]
  refine congrArg _ (funext fun g => congrArg _ (funext fun b => ?_))
  exact (congrArg (· >>= _) (load_up h r.publicValues i _)).trans (fm_left ..)
theorem payload_up (rs : Dig) (i j : Party (setting ρ W)) : up h (dealSeeds rs i j) = dealSeeds (T := signer ρ (counting W h)) rs i j := by
  simp only [dealSeeds, up_mapM]; rfl
theorem view_up (V : Dig) (k : ℕ) (es : Party (setting ρ W) → Entry (setting ρ W)) :
    up h (view V k es) = view (T := signer ρ (counting W h)) V k fun j => mvEntry h (es j) := by
  simp only [view, up_mapM, up_bind]; rfl
theorem sign_up (s : Key) (c : String) (m : Dig) (r : Key) :
    up (W := W) h (Plain.sign s c m r) = Plain.sign (T := signer ρ (counting W h)) s c m r := rfl
theorem start_up (p : Description (setting ρ W)) (s : Key) (i : Party (setting ρ W)) :
    start (T := signer ρ (counting W h)) (mvParams h p) s i = (fun y => (mvMessage h y.1, mvInst h y.2)) <$> up h (start p s i) := by
  simp only [start, up_bind, up_pure, up_sample, up_mapM, payload_up, fm_bind, fm_pure]
  rfl
theorem discard_load (P : Public (setting ρ W)) (i : Party (setting ρ W)) (k : List Key) :
    up h (discard (load P i k)) = discard (load (T := signer ρ (counting W h)) (mvPublic h P) i k) := by
  rw [load_up, up_discard]; simp only [discard, map_const, Function.comp, Functor.map_map]

variable (s : Key) (gid : Dig) (q : Party (setting ρ W))
theorem stream_up (key : Key) (j : Party (setting ρ W)) (ct) : up h (stream gid q key j ct) = stream (T := signer ρ (counting W h)) gid q key j ct := rfl
theorem give_up (a : Held (setting ρ W)) (ek) :
    up h (Plain.give s gid q a ek) = Plain.give (T := signer ρ (counting W h)) s gid q (mvHeld h a) ek := by
  simp only [Plain.give, up_bind, up_test, up_pure, stream_up]; rfl
theorem offered_up (dk) (l : List (Party (setting ρ W) × Parcel (setting ρ W))) :
    up h (offered gid q dk l) = offered (T := signer ρ (counting W h)) gid q dk l := by
  simp only [offered, up_map, up_mapM, up_bind, up_pure, stream_up]; rfl
theorem tested_up (P : Public (setting ρ W)) (l : List (PieceSet (setting ρ W) × Key)) :
    up h (tested P l) = tested (T := signer ρ (counting W h)) (mvPublic h P) l := by
  simp only [tested, up_mapM, up_bind, up_pure, seedId_up]; rfl
theorem rebox_up (P : Public (setting ρ W)) (x : List Key) :
    up h (Plain.rebox s gid q P x) = Plain.rebox (T := signer ρ (counting W h)) s gid q (mvPublic h P) x := by
  simp only [Plain.rebox, up_bind, up_pure, unbox_up, discard_load]; rfl
theorem reopen_up (p : Description (setting ρ W)) (r : RecoveryData (setting ρ W)) (b : Box) :
    reopen (T := signer ρ (counting W h)) (mvParams h p) s q (moveRec h r) b = (fun y => (mvGroup h y.1, y.2)) <$> up h (reopen p s q r b) := by
  simp only [reopen, up_bind, up_pure, up_test, check_up, unbox_up, fm_bind, fm_pure, fm_left]
  rfl
end Rime.Estimates.Repair.Model.Shift
