import Rime.OpenForm.Proof.Plan
import Rime.Proof.Game.MoveAgree
/-! # The move to the party h: values and key generation -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common Common.Hop
open Rime.Open (setting signer Req Token Content Link)
open Model (Face Counts both)
open Rime.Model.Moves (via_via via_each via_sample via_ite via_elim fm_bind fm_pure fm_ite fm_left bind_eq via_digest via_pointOf via_steer pm_bind pm_pure pm_ite update_map)
variable {ℓ : Line} {W : World ℓ.n} {α β : Type} (h : Fin ℓ.n)

def mvParams (p : Description (setting ℓ W)) : Description (setting ℓ (counting W h)) := ⟨p.name, p.keys⟩
def mvSecond (e : SecondEntry (setting ℓ W)) : SecondEntry (setting ℓ (counting W h)) := ⟨e.ek, e.coin⟩
def moveThird (e : ThirdEntry (setting ℓ W)) : ThirdEntry (setting ℓ (counting W h)) := ⟨e.tags, e.rootId, e.pairIds, e.sessionKey, e.images⟩
def mvEntry : Entry (setting ℓ W) → Entry (setting ℓ (counting W h))
  | .one e => .one e | .two e => .two (mvSecond h e) | .three e => .three (moveThird h e) | .four s => .four s
def mvPublic (P : Public (setting ℓ W)) : Public (setting ℓ (counting W h)) := ⟨P.rho, P.sid, P.ids, P.img⟩
def mvName : DrawName (setting ℓ W) → DrawName (setting ℓ (counting W h))
  | .nonce => .nonce | .role => .role | .kem => .kem | .sig => .sig | .m j ek => .m j ek
def mvDeal : Deal (setting ℓ W) → Deal (setting ℓ (counting W h))
  | .coin => .coin | .root => .root | .seed C => .seed C | .opening V => .opening V
def mvPt : Point (setting ℓ W) → Point (setting ℓ (counting W h))
  | .identity s => .identity s | .description p => .description (mvParams h p) | .other x => .other x | .run s V r => .run s V r
  | .draw s V x => .draw s V (mvName h x) | .entry e => .entry (mvEntry h e) | .round V k j e => .round V k j e
  | .view V k es c => .view V k es c | .pair k V i j c => .pair k V i j c | .pad p => .pad p | .tag p x => .tag p x
  | .give p => .give p | .group a b c => .group a b c | .publicValues P => .publicValues (mvPublic h P) | .mac s g i y => .mac s g i y
  | .box s m => .box s m | .certify g j b => .certify g j b | .id s => .id s | .piece s C r => .piece s C r
  | .pieceKey s d C => .pieceKey s d C | .dealDraw r x => .dealDraw r (mvDeal h x) | .rootKey r => .rootKey r
  | .coin p i c => .coin p i c | .dealDigest p i j y => .dealDigest p i j y | .rho V c => .rho V c | .pairKey p => .pairKey p
  | .image V i s => .image V i s
def mvTag : Open.Point ℓ W → Open.Point ℓ (counting W h)
  | .offer g i f => .offer g i f | .ns g i k x => .ns g i k x | .cs g i k x => .cs g i k x | .handle l => .handle l
  | .tau g i u s S => .tau g i u s S | .nonce t k => .nonce t k | .cm g i S s => .cm g i S s | .ct g m S p c s => .ct g m S p c s
  | .floor c i k => .floor c i k
def mvOra : Ora (signer ℓ W) → Ora (signer ℓ (counting W h))
  | .h x => .h (mvPt h x) | .a r => .a r | .s x => .s (mvTag h x) | .f y => .f y
def backPt : (x : Point (setting ℓ W)) → (mvPt h x).Ans → x.Ans
  | .draw _ _ .nonce, a | .draw _ _ .role, a | .draw _ _ .kem, a | .draw _ _ .sig, a | .draw _ _ (.m ..), a
  | .dealDraw _ .coin, a | .dealDraw _ .root, a | .dealDraw _ (.seed _), a | .dealDraw _ (.opening _), a
  | .identity _, a | .pieceKey .., a | .pairKey _, a | .box .., a | .description _, a | .other _, a | .run .., a | .entry _, a
  | .round .., a | .view .., a | .pair .., a | .tag .., a | .give _, a | .group .., a | .publicValues _, a | .mac .., a
  | .certify .., a | .id _, a | .piece .., a | .coin .., a | .dealDigest .., a | .pad _, a | .rootKey _, a | .rho .., a
  | .image .., a => a
def backTag : (x : Open.Point ℓ W) → (mvTag h x).Ans → x.Ans
  | .offer .., a | .ns .., a | .cs .., a | .handle _, a | .tau .., a | .nonce .., a | .cm .., a | .ct .., a | .floor .., a => a
def backOra : (z : Ora (signer ℓ W)) → (mvOra h z).Ans → z.Ans
  | .h x, a => backPt h x a | .a _, a => a | .s x, a => backTag h x a | .f _, a => a
def ren (z : Ora (signer ℓ W)) : X (signer ℓ (counting W h)) z.Ans := .ask (mvOra h z) fun a => .ret (backOra h z a)

def mvSent : Message (setting ℓ W) → Message (setting ℓ (counting W h))
  | .one e => .one e | .two e => .two (mvSecond h e.1, e.2) | .three e l n => .three (moveThird h e) l n | .four op => .four op
  | .certification vw pub s => .certification vw (mvPublic h pub) s | .failed a b c => .failed a b c
theorem back_mvSent (m : Message (setting ℓ W)) : backSent h (mvSent h m) = m := by cases m <;> rfl
def mvInst : Run (setting ℓ W) → Run (setting ℓ (counting W h))
  | .one a b m => .one a b m
  | .two a b c e m => .two a b c e (mvSecond h m.1, m.2)
  | .three a b c d e r s p m => .three a b c d e r s p (moveThird h m)
  | .four a b c d r s e p g m => .four a b c d r s (fun j => moveThird h (e j)) p g m
def mvGroup (g : Group (setting ℓ W)) : Group (setting ℓ (counting W h)) := ⟨g.gid, g.rho, g.A, g.img, g.vs⟩
def mvShare (a : Share (setting ℓ W)) : Share (setting ℓ (counting W h)) := ⟨a.i, a.ks, a.E⟩
def mvHeld (a : Held (setting ℓ W)) : Held (setting ℓ (counting W h)) := ⟨mvShare h a.toShare, a.rootKey, a.pairKeys⟩
def mvNote : Note (setting ℓ W) → Note (setting ℓ (counting W h))
  | .offer => .offer | .commit => .commit | .bind S c m => .bind S c m | .answer c p => .answer c p
def mvToken (k : Token ℓ W) : Token ℓ (counting W h) := ⟨k.f, k.u, k.salt, k.S⟩
def mvLink (l : Link ℓ W) : Link ℓ (counting W h) := ⟨l.offer, l.other.map fun y => (mvToken h y.1, y.2)⟩
def mvStore (s : Store ℓ W) : Store ℓ (counting W h) :=
  ⟨s.offered, fun u => (s.committed u).map (mvToken h), fun u => (s.revealed u).map fun y => (mvToken h y.1, y.2)⟩
def mvLog (l : Log ℓ W) : Log ℓ (counting W h) := l.map fun y => (y.1, y.2.1, mvNote h y.2.2)
def mvState (s : State ℓ W) : State ℓ (counting W h) :=
  ⟨s.seed, s.vk, s.description.map (mvParams h), s.runs.map fun y => (y.1, y.2.map (mvInst h)),
    s.processes.map fun y => (mvGroup h y.1, mvHeld h y.2), fun m => mvStore h (s.kept m), mvLog h s.log⟩
def mvOut (f : Forgery (setting ℓ W)) : Forgery (setting ℓ (counting W h)) := ⟨moveRec h f.recoveryData, f.ctx, f.msg, f.first, f.second⟩

def core (c : Win) (f : Forgery (setting ℓ W)) (s : State ℓ W) : X (signer ℓ W) Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g =>
      verdict (signer ℓ W) c (fun y => call (Ora.f y)) g.pk (under (G := setting ℓ W) s.log g.gid) f.ctx f.msg f.first f.second

def up (p : Y (signer ℓ W) α) : Y (signer ℓ (counting W h)) α := OptionT.mk (p.run.via (ren h))
theorem up_pure (a : α) : up (W := W) h (pure a) = pure a := rfl
theorem up_bind (p : Y (signer ℓ W) α) (f : α → Y (signer ℓ W) β) : up h (p >>= f) = up h p >>= fun a => up h (f a) :=
  (Hop.via_bind ..).trans (congrArg _ (funext fun o => by cases o <;> rfl))
theorem up_map (p : Y (signer ℓ W) α) (f : α → β) : up h (f <$> p) = f <$> up h p := by
  rw [map_eq_pure_bind, map_eq_pure_bind, up_bind]; rfl
theorem up_ite (c : Prop) [Decidable c] (p q : Y (signer ℓ W) β) : up h (if c then p else q) = if c then up h p else up h q := by
  split <;> rfl
theorem up_elim (o : Option α) (p : Y (signer ℓ W) β) (f : α → Y (signer ℓ W) β) :
    up h (o.elim p f) = o.elim (up h p) fun a => up h (f a) := by cases o <;> rfl
theorem up_test (c : Prop) : up (W := W) h (test c) = test c := up_ite ..
theorem up_need (o : Option α) : up (W := W) h (need o) = need o := rfl
theorem up_sample (p : PMF α) : up (W := W) h (OptionT.lift (sample p)) = OptionT.lift (sample p) := rfl
theorem up_expand (r : Key) : up (W := W) h (expandA r) = expandA r := rfl
theorem up_mapM (l : List α) (f : α → Y (signer ℓ W) β) : up h (l.mapM f) = l.mapM fun a => up h (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, up_bind, ih, up_pure]
theorem up_all (l : List α) (f : α → Y (signer ℓ W) Unit) : up h (all l f) = all l fun a => up h (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (up_bind ..).trans (congrArg _ (funext fun _ => ih))
theorem up_discard (p : Y (signer ℓ W) α) : up h (discard p) = discard (up h p) := up_map ..
theorem tries_up (k : Key) (sid : Dig) (C : PieceSet (setting ℓ W)) (l : List (Fin 64)) :
    up h (pieceTries k sid C l) = pieceTries (T := signer ℓ (counting W h)) k sid C l := by
  induction l with
  | nil => rfl
  | cons r l ih => simp only [pieceTries, up_bind, up_need, up_ite, up_pure, ih]; rfl
theorem piece_up (k : Key) (sid : Dig) (C : PieceSet (setting ℓ W)) : up h (piece k sid C) = piece (T := signer ℓ (counting W h)) k sid C := by
  simp only [piece, up_bind, tries_up]; rfl
theorem keyId_up (k : Key) (sid : Dig) (i j : Party (setting ℓ W)) : up h (keyId k sid i j) = keyId (T := signer ℓ (counting W h)) k sid i j := rfl
theorem load_up (P : Public (setting ℓ W)) (i : Party (setting ℓ W)) (s : List Key) :
    load (T := signer ℓ (counting W h)) (mvPublic h P) i s = mvHeld h <$> up h (load P i s) := by
  simp only [load, up_bind, up_expand, up_test, up_ite, up_pure, up_all, up_mapM, keyId_up, piece_up, fm_bind, fm_pure, fm_ite]
  rfl
theorem check_up (p : Description (setting ℓ W)) (r : RecoveryData (setting ℓ W)) :
    check (T := signer ℓ (counting W h)) (mvParams h p) (moveRec h r) = mvGroup h <$> up h (check p r) := by
  simp only [check, up_bind, up_expand, up_test, up_pure, up_all, fm_bind, fm_pure]
  rfl
theorem unbox_up (s : Key) (g : Dig) (i : ℕ) (b : Box) : up (W := W) h (unbox s g i b) = unbox s g i b := by
  simp only [unbox, up_bind, up_test, up_pure]; rfl
theorem recover_up (p : Description (setting ℓ W)) (s : Key) (i : Party (setting ℓ W)) (r : RecoveryData (setting ℓ W)) :
    recover (T := signer ℓ (counting W h)) (mvParams h p) s i (moveRec h r) =
      (fun y => (mvGroup h y.1, mvHeld h y.2)) <$> up h (recover p s i r) := by
  simp only [recover, up_bind, up_pure, check_up, unbox_up, fm_bind, fm_pure, fm_left]
  refine congrArg _ (funext fun g => congrArg _ (funext fun b => ?_))
  exact (congrArg (· >>= _) (load_up h r.publicValues i _)).trans (fm_left ..)
theorem payload_up (rs : Dig) (i j : Party (setting ℓ W)) : up h (dealSeeds rs i j) = dealSeeds (T := signer ℓ (counting W h)) rs i j := by
  simp only [dealSeeds, up_mapM]; rfl
theorem view_up (V : Dig) (k : ℕ) (es : Party (setting ℓ W) → Entry (setting ℓ W)) :
    up h (view V k es) = view (T := signer ℓ (counting W h)) V k fun j => mvEntry h (es j) := by
  simp only [view, up_mapM, up_bind]; rfl
theorem sign_up (s : Key) (c : String) (m : Dig) (r : Key) :
    up (W := W) h (signAs s c m r) = signAs (T := signer ℓ (counting W h)) s c m r := rfl
theorem start_up (p : Description (setting ℓ W)) (s : Key) (i : Party (setting ℓ W)) :
    Rime.start (T := signer ℓ (counting W h)) (mvParams h p) s i = (fun y => (mvSent h y.1, mvInst h y.2)) <$> up h (Rime.start p s i) := by
  simp only [Rime.start, up_bind, up_pure, up_sample, up_mapM, payload_up, fm_bind, fm_pure]
  rfl

theorem second_eq {a b : SecondEntry (setting ℓ W) × W.identity.Sig} : ((mvSecond h a.1, a.2) = (mvSecond h b.1, b.2)) = (a = b) := by
  obtain ⟨⟨_, _⟩, _⟩ := a; obtain ⟨⟨_, _⟩, _⟩ := b; simp [mvSecond]
theorem third_eq {a b : ThirdEntry (setting ℓ W)} : (moveThird h a = moveThird h b) = (a = b) := by
  cases a; cases b; simp [moveThird]
def mvStep (y : Message (setting ℓ W) × Option (Run (setting ℓ W))) : Message (setting ℓ (counting W h)) × Option (Run (setting ℓ (counting W h))) :=
  (mvSent h y.1, y.2.map (mvInst h))
variable (x : Bool) (p : Description (setting ℓ W)) (s : Key) (i : Party (setting ℓ W))
theorem round_one (a b m e) : roundZ (T := signer ℓ (counting W h)) (mvParams h p) s i x (.one a b m) (.one e) =
    mvStep h <$> up h (roundZ p s i x (.one a b m) (.one e)) := by
  simp only [roundZ, pairIds, pairKeys, Bool.false_eq_true, if_false, up_bind, up_pure, up_test, up_ite, up_all, view_up, sign_up, fm_bind, fm_pure, fm_ite]
  rfl
theorem round_two (a b c d m e) : roundZ (T := signer ℓ (counting W h)) (mvParams h p) s i x (.two a b c d (mvSecond h m.1, m.2))
      (.two fun j => (mvSecond h (e j).1, (e j).2)) =
    mvStep h <$> up h (roundZ p s i x (.two a b c d m) (.two e)) := by
  simp only [roundZ, pairIds, pairKeys, Bool.false_eq_true, if_false, up_bind, up_pure, up_test, up_ite, up_all, up_mapM, up_expand, view_up, piece_up, payload_up, keyId_up,
    fm_bind, fm_pure, fm_ite, second_eq]
  rfl
theorem round_three (a b c d e₁ r t u m e l) : roundZ (T := signer ℓ (counting W h)) (mvParams h p) s i x (.three a b c d e₁ r t u (moveThird h m))
      (.three (fun j => moveThird h (e j)) l) =
    mvStep h <$> up h (roundZ p s i x (.three a b c d e₁ r t u m) (.three e l)) := by
  simp only [roundZ, pairIds, pairKeys, Bool.false_eq_true, if_false, up_bind, up_pure, up_test, up_ite, up_map, up_mapM, view_up, fm_bind, fm_pure, fm_ite, third_eq]
  rfl
theorem discard_load (P : Public (setting ℓ W)) (k : List Key) :
    up h (discard (load P i k)) = discard (load (T := signer ℓ (counting W h)) (mvPublic h P) i k) := by
  rw [load_up, up_discard]; simp only [discard, map_const, Function.comp, Functor.map_map]
theorem round_four (a b c d r t e₃ u g m e) :
    roundZ (T := signer ℓ (counting W h)) (mvParams h p) s i x (.four a b c d r t (fun j => moveThird h (e₃ j)) u g m) (.four e) =
    mvStep h <$> up h (roundZ p s i x (.four a b c d r t e₃ u g m) (.four e)) := by
  simp only [roundZ, pairIds, pairKeys, Bool.false_eq_true, if_false, up_bind, up_pure, up_test, up_elim, discard_load, up_mapM, view_up, unbox_up, sign_up, fm_bind, fm_pure]
  iterate 8 refine bind_eq rfl fun _ => ?_
  refine bind_eq (congrArg (List.mapM · _) (funext fun C => ?_)) fun _ => rfl
  rw [show dealer (G := setting ℓ (counting W h)) C = dealer (G := setting ℓ W) C from rfl]
  cases dealer (G := setting ℓ W) C
  · rfl
  · simp only [up_ite]; rfl
theorem round_up (a : Run (setting ℓ W)) (r : Reply (setting ℓ W)) :
    roundZ (T := signer ℓ (counting W h)) (mvParams h p) s i x (mvInst h a) (moveReply h r) = mvStep h <$> up h (roundZ p s i x a r) := by
  cases a <;> cases r <;> first
    | exact round_one .. | exact round_two .. | exact round_three .. | exact round_four .. | rfl
end Rime.Tie.OpenTie.Outer.Moves
