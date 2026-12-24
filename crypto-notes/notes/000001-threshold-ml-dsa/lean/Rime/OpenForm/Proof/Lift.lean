import Rime.OpenForm.Statement.Bound
import Rime.Proof.Game.Lift
/-! # The layers lift quantum adversaries -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Function Shared.Games Shared.GamesRime Common Rime.Model.Hosted
open Rime.Open (setting signer)
open Model (Face Links run_rename)
variable {ℓ : Line} {W : World ℓ.n} {O I Q α σ : Type} {Rep : O → Type} {R : Q → Type}

theorem lifted_of {Φ : Face (signer ℓ W)} {o : Q → Bool} {e : Φ.O → Q} {back : (z : Φ.O) → R (e z) → Φ.Rep z}
    {L : Player Φ (Forgery (setting ℓ W)) → I → Prog Q R α} (inp : I → Keys ℓ W) (s₀ : σ)
    (h : (x : Φ.O ⊕ Move ℓ W) → σ → Prog Q R (Replies Φ x × σ)) (fin : Forgery (setting ℓ W) → σ → Prog Q R α)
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

theorem run_down (A : Keys ℓ W → Prog (O ⊕ Move ℓ W) (Upper ℓ W Rep) (Forgery (setting ℓ W))) (i) :
    (down ℓ W Rep).run A i = (A i).serve (fun x s => ((down ℓ W Rep).host x s).via strip) ⟨0, fun _ => none, fun _ => none, fun _ => none⟩
      >>= fun r => .ret r.1 := by
  refine (aside_strip _ _).trans ((Model.Hosted.via_bind _ ((A i).serve (down ℓ W Rep).host _) _).trans ?_)
  exact congrArg (· >>= _) (Model.Hosted.via_serve (down ℓ W Rep).host strip (A i) _)
def called : (O ⊕ Send ℓ W) ⊕ _root_.Empty → Bool | .inl (.inl _) => true | _ => false
theorem fresh_quiet {β} (m s) (f : _ → β) : Law.Calls called (fresh (ℓ := ℓ) (W := W) (Rep := Rep) m s >>= fun o => pure (f o)) 0 :=
  ⟨le_rfl, fun _ => trivial⟩
theorem relay_quiet (y : Move ℓ W) (s) : Law.Calls called (relay (Rep := Rep) y s) 0 := by
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, y⟩ | ⟨m, n, u⟩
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
  · exact trivial
theorem lifted_down {Φ : Face (signer ℓ W)} {o : Q → Bool} (e : Φ.O ⊕ Send ℓ W → Q) (back : (x : _) → R (e x) → Lower ℓ W Φ.Rep x)
    {e' : Φ.O → Q} {back' : (z : Φ.O) → R (e' z) → Φ.Rep z} (mark : ∀ z, o (e' z)) (bare : ∀ y, ¬ o (e (.inr y)))
    (same : ∀ z (s : Links), (Prog.ask (e (.inl z)) fun r => .ret (back (.inl z) r, s) : Prog Q R (Φ.Rep z × Links)) =
      .ask (e' z) fun r => .ret (back' z r, s)) :
    Lifted (Φ := Φ) o e' back' fun A => (Model.rename (I := Keys ℓ W) (α := Forgery (setting ℓ W)) R e back).run ((down ℓ W Φ.Rep).run A) := by
  refine lifted_of (σ := Links) id ⟨0, fun _ => none, fun _ => none, fun _ => none⟩ (fun x s => (((down ℓ W Φ.Rep).host x s).via strip).via fun x => .ask (e x) fun r => .ret (back x r))
    (fun f _ => .ret f) (fun A i => ?_) mark same (fun y s => ?_) fun _ _ => trivial
  · rw [run_rename, run_down, Model.Hosted.via_bind]
    exact congrArg (· >>= _) (Model.Hosted.via_serve (σ := Links) (fun x s => ((down ℓ W Φ.Rep).host x s).via strip) _ (A i) _)
  · refine calls_via (o := Sum.isLeft) (fun x n => ⟨e x, back x, ?_, rfl⟩) (calls_via (fun x n => ?_) (relay_quiet y s))
    · rcases x with z | y
      exacts [(n rfl).elim, bare y]
    · rcases x with (z | y) | c
      exacts [(n rfl).elim, ⟨.inr y, id, nofun, rfl⟩, c.elim]

def carried (h : Fin ℓ.n) : (x : O ⊕ Move ℓ W) → Prog (O ⊕ Move ℓ (counting W h)) (Upper ℓ (counting W h) Rep) (Upper ℓ W Rep x)
  | .inl o => call (Sum.inl o)
  | .inr y => backReply h y <$> call (Sum.inr (moveMove h y))
theorem run_move (h : Fin ℓ.n) (A : Keys ℓ W → Prog (O ⊕ Move ℓ W) (Upper ℓ W Rep) (Forgery (setting ℓ W))) (i) :
    move h A i = (A i).serve (fun x (s : Unit) => (·, s) <$> carried h x) () >>=
      fun r => .ret ⟨moveRec h r.1.recoveryData, r.1.ctx, r.1.msg, r.1.first, r.1.second⟩ := by
  rw [serve_unit, map_eq_pure_bind, LawfulMonad.bind_assoc]
  exact congrArg (fun g => _ <$> (A i).via g) (funext fun x => by cases x <;> rfl)
theorem lifted_moved (w : Encoding.Wire (setting ℓ W)) (h : Fin ℓ.n) :
    Lifted (Φ := shakes w) Sum.isLeft .inl (fun _ r => r) (moved h) :=
  lifted_of (Φ := shakes w) (R := Upper ℓ (counting W h) (shakes w).Rep) id ()
    (fun x s => Functor.map (f := Prog _ (Upper ℓ (counting W h) (shakes w).Rep)) (·, s) (carried h x))
    (fun f _ => .ret ⟨moveRec h f.recoveryData, f.ctx, f.msg, f.first, f.second⟩) (run_move h) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial
end Rime.Tie.OpenTie.Outer
