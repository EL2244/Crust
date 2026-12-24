import Rime.Proof.Game.Lift
import Rime.Proof.Game.MovePass
import Rime.Proof.Game.Relay
import Rime.Reasons.Statement.Claims
open Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Model.Hosted Rime.Model.Small
variable {ρ : Row} {W : World ρ.n} {O D I Q α σ : Type} {Rep : O → Type} {R : Q → Type}

theorem relay_calls (c : O ⊕ Send ρ W → Bool) (w : ℕ) (h : ∀ y, 2 * (c (.inr y)).toNat ≤ w) (h' : ∀ y y', c (.inr y) = c (.inr y'))
    (y : Move ρ W) (s : Links) : Law.Calls (onBelow c) (relay (Rep := Rep) y s) w := by
  have one (y : Send ρ W) : (c (.inr y)).toNat ≤ w := by have := h y; omega
  cases y
  case deliver => exact ⟨one _, fun _ => trivial⟩
  case recover => exact ⟨one _, fun _ => trivial⟩
  all_goals exact Law.calls_map.2 (Small.relay_calls c w h h' _ s)
theorem down_profile : (down ρ W Rep).Profile Sum.isLeft Sum.isLeft id := by
  rintro (o | y) s hx
  · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases hx
theorem down_quiet (y : Move ρ W) (s : Links) : Law.Calls (onBelow Sum.isLeft) (relay (Rep := Rep) y s) 0 :=
  relay_calls _ 0 (fun _ => le_rfl) (fun _ _ => rfl) y s
theorem Shown.relayed : Shown.Relayed := by
  refine fun ρ W O Rep A v N => ⟨fun h => ?_, fun h => ?_, fun q h i => ?_⟩
  · refine bounds_run (down ρ W Rep) ⟨0, fun _ => none, fun _ => none, fun _ => none⟩ _ _ down_profile (fun _ => trivial) ?_
      (fun _ _ => trivial) h
    rintro (o | y) s hx
    · exact absurd rfl hx
    · exact down_quiet y s
  · refine calls_run (down ρ W Rep) _ _ 2 (fun _ => trivial) ?_ (fun _ _ => trivial) h
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact relay_calls _ 2 (fun _ => le_rfl) (fun _ _ => rfl) y s
  · rw [← one_mul q]
    refine calls_run (down ρ W Rep) _ _ 1 (fun _ => trivial) ?_ (fun _ _ => trivial) h i
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact down_quiet y s
def backCall (h : Fin ρ.n) : (y : O ⊕ Move ρ W) → Upper ρ (counting W h) D Rep (Moves.mvCall h y) → Upper ρ W D Rep y
  | .inl _, r => r | .inr y, r => (backReply h y r.1, r.2)
theorem move_named (h : Fin ρ.n) (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W D Rep) (Output ρ W)) :
    move h A = Moves.named (Moves.mvCall h) (backCall h) (Moves.mvOut h) A := funext fun vk =>
  congrArg (fun g => Moves.mvOut h <$> (A vk).via g) (funext fun | .inl _ => rfl | .inr _ => rfl)
theorem move_bounds (h : Fin ρ.n) (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W D Rep) (Output ρ W)) (v : Gains)
    (hv : v.Bounds Sum.isLeft A) : v.Bounds Sum.isLeft (move h A) :=
  move_named h A ▸ Moves.named_bounds _ _ _ (Moves.left_mv h) A v hv
theorem move_sends (h : Fin ρ.n) (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W D Rep) (Output ρ W)) (N : ℕ)
    (hN : Sends Sum.isLeft A N) : Sends Sum.isLeft (move h A) N :=
  move_named h A ▸ Moves.named_sends _ _ _ (Moves.left_mv h) A N hN

theorem lifted_of {Φ : Face (signer ρ W)} {o : Q → Bool} {e : Φ.O → Q} {back : (z : Φ.O) → R (e z) → Φ.Rep z}
    {L : Player Φ ShownValues (Output ρ W) → I → Prog Q R α} (inp : I → Keys ρ W) (s₀ : σ)
    (h : (x : Φ.O ⊕ Move ρ W) → σ → Prog Q R (Replies Φ ShownValues x × σ)) (fin : Output ρ W → σ → Prog Q R α)
    (run : ∀ A i, L A i = (A (inp i)).serve h s₀ >>= fun r => fin r.1 r.2) (mark : ∀ z, o (e z))
    (ora : ∀ z s, h (.inl z) s = .ask (e z) fun r => .ret (back z r, s))
    (msg : ∀ y s, Law.Calls o (h (.inr y) s) 0) (last : ∀ a s, Law.Calls o (fin a s) 0) : Shown.Lifted o e back L := by
  have one : ∀ x s, Sum.isLeft x → ∃ z, ∃ m : R z → Replies Φ ShownValues x, o z ∧ h x s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s c
    exacts [⟨e z, back z, mark z, ora z s⟩, by cases c]
  have msg' : ∀ x s, ¬ Sum.isLeft x → Law.Calls o (h x s) 0 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, msg y s]
  refine ⟨σ, inp, s₀, h, fin, run, pointwise_one h one, fun F q d n c => ⟨funext fun i => (tree_shadow ..).trans (run F.shadow i).symm,
    ⟨c.1, fun i => tree_caps h fin one msg' last (fun f s k => plain_kept h one f s 1 k) _ _ _ _ _ (c.2 _)⟩,
    fun enc enc' code u => ⟨u.1, fun i => tree_caps h fin one msg' last (fun f s k => ?_) _ _ _ _ _ (u.2 _)⟩⟩⟩
  obtain ⟨z | y, k, rfl⟩ := k
  · have : (Prog.ask (R := Replies Φ ShownValues) (.inl z) fun r => .ret (enc (.inl z) r)).serve h s =
        .ask (e z) fun r => .ret (enc (.inl z) (back z r), s) := by rw [Prog.serve, ora]; rfl
    unfold Hosted.Kept; rw [this]
    exact ⟨rfl, e z, mark z, congrArg _ (funext fun r => congrArg Prog.ret (code z r).symm)⟩
  · cases k
theorem run_down (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W ShownValues Rep) (Output ρ W)) (i) :
    (down ρ W Rep).run A i = (A i).serve (fun x s => ((down ρ W Rep).host x s).via strip) ⟨0, fun _ => none, fun _ => none, fun _ => none⟩
      >>= fun r => .ret ⟨r.1.recoveryData, r.1.ctx, r.1.msg, r.1.sig, r.1.sig⟩ := by
  refine (aside_strip _ _).trans ((Hosted.via_bind _ ((A i).serve (down ρ W Rep).host _) _).trans ?_)
  exact congrArg (· >>= _) (Hosted.via_serve (down ρ W Rep).host strip (A i) _)
theorem relay_quiet (y : Move ρ W) (s) : Law.Calls called (relay (Rep := Rep) y s) 0 := by
  cases y
  case deliver => exact ⟨le_rfl, fun _ => trivial⟩
  case recover => exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact Law.calls_map.2 (Model.relay_quiet _ s)
theorem lifted_down {Φ : Face (signer ρ W)} {o : Q → Bool} (e : Φ.O ⊕ Send ρ W → Q) (back : (x : _) → R (e x) → Lower ρ W Φ.Rep x)
    {e' : Φ.O → Q} {back' : (z : Φ.O) → R (e' z) → Φ.Rep z} (mark : ∀ z, o (e' z)) (bare : ∀ y, ¬ o (e (.inr y)))
    (same : ∀ z (s : Links), (Prog.ask (e (.inl z)) fun r => .ret (back (.inl z) r, s) : Prog Q R (Φ.Rep z × Links)) =
      .ask (e' z) fun r => .ret (back' z r, s)) :
    Shown.Lifted (Φ := Φ) o e' back' fun A =>
      (Model.rename (I := Keys ρ W) (α := Forgery (setting ρ W)) R e back).run ((down ρ W Φ.Rep).run A) := by
  refine lifted_of (σ := Links) id ⟨0, fun _ => none, fun _ => none, fun _ => none⟩
    (fun x s => (((down ρ W Φ.Rep).host x s).via strip).via fun x => .ask (e x) fun r => .ret (back x r))
    (fun f _ => .ret ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩) (fun A i => ?_) mark same (fun y s => ?_) fun _ _ => trivial
  · rw [run_rename, run_down, Hosted.via_bind]
    exact congrArg (· >>= _) (Hosted.via_serve (σ := Links) (fun x s => ((down ρ W Φ.Rep).host x s).via strip) _ (A i) _)
  · refine Hosted.calls_via (o := Sum.isLeft) (fun x n => ⟨e x, back x, ?_, rfl⟩) (Hosted.calls_via (fun x n => ?_) (relay_quiet y s))
    · rcases x with z | y
      exacts [(n rfl).elim, bare y]
    · rcases x with (z | y) | c
      exacts [(n rfl).elim, ⟨.inr y, id, nofun, rfl⟩, c.elim]
def carried (h : Fin ρ.n) : (x : O ⊕ Move ρ W) → Prog (O ⊕ Move ρ (counting W h)) (Upper ρ (counting W h) D Rep) (Upper ρ W D Rep x)
  | .inl o => call (Sum.inl o)
  | .inr y => (fun r => (backReply h y r.1, r.2)) <$> call (Sum.inr (moveMove h y))
theorem run_move (h : Fin ρ.n) (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W D Rep) (Output ρ W)) (i) :
    move h A i = (A i).serve (fun x (s : Unit) => (·, s) <$> carried h x) () >>=
      fun r => .ret ⟨moveRec h r.1.recoveryData, r.1.ctx, r.1.msg, r.1.sig⟩ := by
  rw [serve_unit, map_eq_pure_bind, LawfulMonad.bind_assoc]
  exact congrArg (fun g => _ <$> (A i).via g) (funext fun x => by cases x <;> rfl)
theorem lifted_moved (w : Encoding.Wire (setting ρ W)) (h : Fin ρ.n) :
    Shown.Lifted (Φ := both (code w)) Sum.isLeft .inl (fun _ r => r) (moved h) :=
  lifted_of (Φ := both (code w)) (R := Upper ρ (counting W h) ShownValues (both (code w)).Rep) id ()
    (fun x s => Functor.map (f := Prog _ (Upper ρ (counting W h) ShownValues (both (code w)).Rep)) (·, s) (carried h x))
    (fun f _ => .ret ⟨moveRec h f.recoveryData, f.ctx, f.msg, f.sig⟩) (run_move h) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) fun _ _ => trivial
theorem Shown.lifts : Shown.Lifts := fun ρ W =>
  ⟨lifted_down (Φ := typed _) _ _ (fun _ => rfl) (fun y => by cases y <;> nofun) fun _ _ => rfl,
    fun w => ⟨fun whole => lifted_down (Φ := bytes _ whole) _ _ (fun _ => rfl) (fun _ => nofun) fun _ _ => rfl,
      lifted_down (Φ := both (code w)) _ _ (fun z => by cases z <;> rfl) (fun _ => nofun) fun z _ => by cases z <;> rfl,
      lifted_moved w⟩⟩
end Rime.Reasons
