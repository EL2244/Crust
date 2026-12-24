import Rime.BoundSessions.Statement.FlagsClaims
import Rime.Proof.Game.LiftTree
import Rime.Proof.Game.Relay
namespace Rime.BoundSessions.Model
export Rime.Model (Hosted.via_serve Keys Output)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Flags

end Rime.BoundSessions.Model.Flags
noncomputable section
namespace Rime.BoundSessions.Model.Flags
open Classical Function Shared.Games Shared.GamesRime Common Rime.Model.Hosted Rime.Model.Small
variable {ρ : Row} {W : World ρ.n} {O α : Type} {Rep : O → Type}

abbrev served (Rep : O → Type) (α : Type) (y : O ⊕ Move ρ W) (s : Kept ρ) :
    Prog (O ⊕ Model.Move ρ W) (Upper ρ W Rep) (Two Rep (Move.Reply (ρ := ρ) (W := W)) y × Kept ρ) :=
  ((lift ρ W Rep α).host y s).via strip
theorem run_lift (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Two Rep (Move.Reply (ρ := ρ) (W := W))) α) (i) :
    (lift ρ W Rep α).run A i = (A i).serve (served Rep α) (fun _ => none) >>= fun r => .ret r.1 := by
  refine (aside_strip _ _).trans ((Model.Hosted.via_bind _ ((A i).serve (lift ρ W Rep α).host _) _).trans ?_)
  exact congrArg (· >>= _) (Hosted.via_serve (lift ρ W Rep α).host strip (A i) _)

theorem lift_profile : (lift ρ W Rep α).Profile Sum.isLeft Sum.isLeft id := by
  rintro (o | y) s hx
  · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases hx
theorem relay_calls (c : O ⊕ Model.Move ρ W → Bool) (w : ℕ) (h : ∀ y, (c (.inr y)).toNat ≤ w) (y : Move ρ W)
    (s : Kept ρ) : Law.Calls (onBelow c) (relay (Rep := Rep) y s) w := by
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _ | _⟩ <;> unfold relay
  all_goals first | trivial | exact ⟨h _, fun _ => trivial⟩
theorem passes : Passes := by
  refine fun ρ W Φ α A => ⟨fun v h => ?_, fun N h i => ?_, fun q h i => ?_⟩
  · refine bounds_run (lift ρ W Φ.Rep α) (fun _ => none) _ _ lift_profile (fun _ => trivial) ?_ (fun _ _ => trivial) h
    rintro (o | y) s hx
    · exact absurd rfl hx
    · exact relay_calls _ 0 (fun _ => le_rfl) y s
  · rw [← one_mul N]
    refine calls_run (lift ρ W Φ.Rep α) _ _ 1 (fun _ => trivial) ?_ (fun _ _ => trivial) h i
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact relay_calls _ 1 (fun _ => le_rfl) y s
  · rw [← one_mul q]
    refine calls_run (lift ρ W Φ.Rep α) _ _ 1 (fun _ => trivial) ?_ (fun _ _ => trivial) h i
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact relay_calls _ 0 (fun _ => le_rfl) y s

theorem served_quiet (y : Move ρ W) (s : Kept ρ) : Law.Calls Sum.isLeft (served Rep α (.inr y) s) 0 := by
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _ | _⟩
  all_goals first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem lifts : Lifts := by
  intro ρ W Φ
  have one : ∀ (x : Φ.O ⊕ Move ρ W) s, Sum.isLeft x → ∃ z, ∃ m : Upper ρ W Φ.Rep z → Replies Φ x, Sum.isLeft z ∧
      served Φ.Rep (Output ρ W) x s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s c
    exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
  have msg : ∀ (x : Φ.O ⊕ Move ρ W) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (served Φ.Rep (Output ρ W) x s) 0 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, served_quiet y s]
  have last : ∀ (a : Output ρ W) (_ : Kept ρ), Law.Calls Sum.isLeft
      (.ret a : Prog (Φ.O ⊕ Model.Move ρ W) (Upper ρ W Φ.Rep) _) 0 := fun _ _ => trivial
  refine ⟨_, fun _ => none, served Φ.Rep (Output ρ W), fun a _ => .ret a, run_lift, pointwise_one _ one, fun F q d n c =>
    ⟨funext fun i => (tree_shadow ..).trans (run_lift F.shadow i).symm,
    ⟨c.1, fun i => tree_caps _ _ one msg last (fun f s k => plain_kept _ one f s 1 k) _ _ _ _ _ (c.2 _)⟩,
    fun enc enc' code u => ⟨u.1, fun i => tree_caps _ _ one msg last (fun f s k => ?_) _ _ _ _ _ (u.2 _)⟩⟩⟩
  obtain ⟨z | y, k, rfl⟩ := k
  · exact ⟨rfl, .inl z, rfl, congrArg _ (funext fun r => congrArg Prog.ret (code z r).symm)⟩
  · cases k

theorem lifted_tallied {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} (A : Player Φ α) : lifted (tallied A) = Model.tallied (lifted A) := by
  funext i
  rw [Model.tallied, lifted, lifted, run_lift, run_lift, tallied]
  generalize (fun _ => none : Kept ρ) = s
  generalize 0 = n
  induction A i generalizing s n with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s n)
  | ask y k ih =>
    rcases y with o | p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _ | _⟩
    all_goals first | exact congrArg _ (funext fun r => ih r _ _) | exact congrArg _ (funext fun r => ih _ _ _) | exact ih _ _ _
theorem lifted_map {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} {β : Type} (f : α → β) (A : Player Φ α) :
    lifted (fun vk => f <$> A vk) = fun vk => f <$> lifted A vk := by
  funext i
  rw [lifted, lifted, run_lift, run_lift]
  generalize (fun _ => none : Kept ρ) = s
  induction A i generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask y k ih =>
    rcases y with o | p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _ | _⟩
    all_goals first | exact congrArg _ (funext fun r => ih r _) | exact congrArg _ (funext fun r => ih _ _) | exact ih _ _
theorem hosts : Host := by
  refine fun ρ W => ⟨fun x k least weak o => ⟨o, id, fun _ => rfl⟩, fun w _ => ⟨fun whole x k least weak o => ?_, fun x k least weak o => ?_⟩⟩
  · rcases o with y | rho
    · exact ⟨.o y, Whole.shown _ whole y, fun _ => rfl⟩
    · exact ⟨.a rho, id, fun _ => rfl⟩
  · rcases o with p | y
    · exact ⟨.inl p, id, fun _ => rfl⟩
    · exact ⟨.inr (.o y), Whole.shown _ false y, fun _ => rfl⟩
end Rime.BoundSessions.Model.Flags
