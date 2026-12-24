import Rime.Mldsa87.Statement.Claims
import Rime.Proof.Game.LiftTree
open Rime.Model.Hosted
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model
open Classical Function Shared.Games Shared.GamesRime Common Rime.Model.Hosted
variable {ρ : Row} {W : World ρ.n} {O I Q α σ : Type} {Rep : O → Type} {R : Q → Type}

theorem lifted_of {Φ : Face (signer ρ W)} {o : Q → Bool} {e : Φ.O → Q} {back : (z : Φ.O) → R (e z) → Φ.Rep z}
    {L : Player Φ (Output ρ W) → I → Prog Q R α} (inp : I → Keys ρ W) (s₀ : σ)
    (h : (x : Φ.O ⊕ Move ρ W) → σ → Prog Q R (Replies Φ x × σ)) (fin : Output ρ W → σ → Prog Q R α)
    (run : ∀ A i, L A i = (A (inp i)).serve h s₀ >>= fun r => fin r.1 r.2) (mark : ∀ z, o (e z))
    (ora : ∀ z s, h (.inl z) s = .ask (e z) fun r => .ret (back z r, s))
    (msg : ∀ y s, Law.Calls o (h (.inr y) s) 0) (last : ∀ a s, Law.Calls o (fin a s) 0) : Lifted o e back L := by
  have one : ∀ x s, Sum.isLeft x → ∃ z, ∃ m : R z → Replies Φ x, o z ∧ h x s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s c
    exacts [⟨e z, back z, mark z, ora z s⟩, by cases c]
  have msg' : ∀ x s, ¬ Sum.isLeft x → Law.Calls o (h x s) 0 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, msg y s]
  refine ⟨σ, inp, s₀, h, fin, run, pointwise_one h one, fun F q d n c => ⟨funext fun i => (tree_shadow ..).trans (run F.shadow i).symm,
    ⟨c.1, fun i => tree_caps h fin one msg' last (fun f s k => plain_kept h one f s 1 k) _ _ _ _ _ (c.2 _)⟩,
    fun enc enc' code u => ⟨u.1, fun i => tree_caps h fin one msg' last (fun f s k => ?_) _ _ _ _ _ (u.2 _)⟩⟩⟩
  obtain ⟨z | y, k, rfl⟩ := k
  · have : (Prog.ask (R := Replies Φ) (.inl z) fun r => .ret (enc (.inl z) r)).serve h s =
        .ask (e z) fun r => .ret (enc (.inl z) (back z r), s) := by rw [Prog.serve, ora]; rfl
    unfold Model.Hosted.Kept; rw [this]
    exact ⟨rfl, e z, mark z, congrArg _ (funext fun r => congrArg Prog.ret (code z r).symm)⟩
  · cases k

theorem run_rename {Q' : Type} (R' : Q' → Type) (e : Q → Q') (back : (x : Q) → R' (e x) → R x) (B : I → Prog Q R α) (i) :
    (rename R' e back).run B i = (B i).via fun x => .ask (e x) fun r => .ret (back x r) := by
  refine (aside_strip _ _).trans ?_
  show Prog.via strip ((B i).serve (rename (I := I) (α := α) R' e back).host () >>= fun r => pure r.1) = _
  generalize B i = p
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext fun r => ih _)
theorem run_down (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Output ρ W)) (i) :
    (down ρ W Rep).run A i = (A i).serve (fun x s => ((down ρ W Rep).host x s).via strip) ⟨0, fun _ => none, fun _ => none, fun _ => none⟩
      >>= fun r => .ret ⟨r.1.recoveryData, r.1.ctx, r.1.msg, r.1.sig, r.1.sig⟩ := by
  refine (aside_strip _ _).trans ((Model.Hosted.via_bind _ ((A i).serve (down ρ W Rep).host _) _).trans ?_)
  exact congrArg (· >>= _) (Model.Hosted.via_serve (down ρ W Rep).host strip (A i) _)
def called : (O ⊕ Send ρ W) ⊕ _root_.Empty → Bool | .inl (.inl _) => true | _ => false
theorem fresh_quiet {β} (m s) (f : _ → β) : Law.Calls called (fresh (ρ := ρ) (W := W) (Rep := Rep) m s >>= fun o => pure (f o)) 0 :=
  ⟨le_rfl, fun _ => trivial⟩
theorem relay_quiet (y : Move ρ W) (s) : Law.Calls called (relay (Rep := Rep) y s) 0 := by
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, y⟩
  · rw [relay]; split_ifs
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact fun _ _ => ⟨le_rfl, fun _ => trivial⟩
  · cases y <;> rw [relay]
    · exact ⟨le_rfl, fun _ => trivial⟩
    · split
      · refine ⟨le_rfl, fun r => ?_⟩
        cases r
        exacts [trivial, fresh_quiet _ _ _]
      · trivial
    all_goals (split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial])
theorem lifted_down {Φ : Face (signer ρ W)} {o : Q → Bool} (e : Φ.O ⊕ Send ρ W → Q) (back : (x : _) → R (e x) → Lower ρ W Φ.Rep x)
    {e' : Φ.O → Q} {back' : (z : Φ.O) → R (e' z) → Φ.Rep z} (mark : ∀ z, o (e' z)) (bare : ∀ y, ¬ o (e (.inr y)))
    (same : ∀ z (s : Links), (Prog.ask (e (.inl z)) fun r => .ret (back (.inl z) r, s) : Prog Q R (Φ.Rep z × Links)) =
      .ask (e' z) fun r => .ret (back' z r, s)) :
    Lifted (Φ := Φ) o e' back' fun A => (rename (I := Keys ρ W) (α := Forgery (setting ρ W)) R e back).run ((down ρ W Φ.Rep).run A) := by
  refine lifted_of (σ := Links) id ⟨0, fun _ => none, fun _ => none, fun _ => none⟩ (fun x s => (((down ρ W Φ.Rep).host x s).via strip).via fun x => .ask (e x) fun r => .ret (back x r))
    (fun f _ => .ret ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩) (fun A i => ?_) mark same (fun y s => ?_) fun _ _ => trivial
  · rw [run_rename, run_down, Model.Hosted.via_bind]
    exact congrArg (· >>= _) (Model.Hosted.via_serve (σ := Links) (fun x s => ((down ρ W Φ.Rep).host x s).via strip) _ (A i) _)
  · refine calls_via (o := Sum.isLeft) (fun x n => ⟨e x, back x, ?_, rfl⟩) (calls_via (fun x n => ?_) (relay_quiet y s))
    · rcases x with z | y
      exacts [(n rfl).elim, bare y]
    · rcases x with (z | y) | c
      exacts [(n rfl).elim, ⟨.inr y, id, nofun, rfl⟩, c.elim]

def carried (h : Fin ρ.n) : (x : O ⊕ Move ρ W) → Prog (O ⊕ Move ρ (counting W h)) (Upper ρ (counting W h) Rep) (Upper ρ W Rep x)
  | .inl o => call (Sum.inl o)
  | .inr y => backReply h y <$> call (Sum.inr (moveMove h y))
theorem run_move (h : Fin ρ.n) (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Output ρ W)) (i) :
    move h A i = (A i).serve (fun x (s : Unit) => (·, s) <$> carried h x) () >>=
      fun r => .ret ⟨moveRec h r.1.recoveryData, r.1.ctx, r.1.msg, r.1.sig⟩ := by
  rw [serve_unit, map_eq_pure_bind, LawfulMonad.bind_assoc]
  exact congrArg (fun g => _ <$> (A i).via g) (funext fun x => by cases x <;> rfl)
theorem lifted_moved (w : Encoding.Wire (setting ρ W)) (whole : Bool) (h : Fin ρ.n) :
    Lifted (Φ := both (code w) whole) Sum.isLeft .inl (fun _ r => r) (moved h) :=
  lifted_of (Φ := both (code w) whole) (R := Upper ρ (counting W h) (both (code w) whole).Rep) id ()
    (fun x s => Functor.map (f := Prog _ (Upper ρ (counting W h) (both (code w) whole).Rep)) (·, s) (carried h x))
    (fun f _ => .ret ⟨moveRec h f.recoveryData, f.ctx, f.msg, f.sig⟩) (run_move h) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial

theorem lifts : Lifts := fun ρ W =>
  ⟨lifted_down (Φ := typed _) _ _ (fun _ => rfl) (fun y => by cases y <;> nofun) fun _ _ => rfl,
    fun w whole => ⟨lifted_down (Φ := both (code w) whole) _ _ (fun z => by cases z <;> rfl) (fun _ => nofun)
      fun z _ => by cases z <;> rfl, lifted_moved w whole⟩⟩
end Rime.Mldsa87.MaskedForm.Model
