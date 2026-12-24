import Rime.Proof.Adaptive.LiftTree
import Rime.Proof.Game.Relay
import Rime.Reasons.Statement.FlagsClaims
open Rime.Model Rime.Model.Flags
noncomputable section
namespace Rime.Reasons.Flags
open Classical Function Shared.Games Shared.GamesRime Common Rime.Model.Hosted Rime.Model.Small
open Rime.Model.Flags (Kept)
variable {ρ : Row} {W : World ρ.n} {O α : Type} {Rep : O → Type}

abbrev served (Rep : O → Type) (α : Type) (y : O ⊕ Move ρ W) (s : Flags.Kept ρ) :
    Prog (O ⊕ Model.Move ρ W) (Upper ρ W (Option Why) Rep) (Two Rep (Told (ρ := ρ) (W := W)) y × Flags.Kept ρ) :=
  ((lift ρ W Rep α).host y s).via strip
theorem run_lift (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Two Rep (Told (ρ := ρ) (W := W))) α) (i) :
    (lift ρ W Rep α).run A i = (A i).serve (served Rep α) (fun _ => none) >>= fun r => .ret r.1 := by
  refine (aside_strip _ _).trans ((Hosted.via_bind _ ((A i).serve (lift ρ W Rep α).host _) _).trans ?_)
  exact congrArg (· >>= _) (Hosted.via_serve (lift ρ W Rep α).host strip (A i) _)

theorem lift_profile : (lift ρ W Rep α).Profile Sum.isLeft Sum.isLeft id := by
  rintro (o | y) s hx
  · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases hx
theorem relay_calls (c : O ⊕ Model.Move ρ W → Bool) (w : ℕ) (h : ∀ y, (c (.inr y)).toNat ≤ w) (y : Move ρ W)
    (s : Flags.Kept ρ) : Law.Calls (onBelow c) (relay (Rep := Rep) y s) w := by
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

theorem served_quiet (y : Move ρ W) (s : Flags.Kept ρ) : Law.Calls Sum.isLeft (served Rep α (.inr y) s) 0 := by
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _ | _⟩
  all_goals first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem lifts : Lifts := by
  intro ρ W Φ
  have one : ∀ (x : Φ.O ⊕ Move ρ W) s, Sum.isLeft x → ∃ z, ∃ m : Upper ρ W (Option Why) Φ.Rep z → Replies Φ x, Sum.isLeft z ∧
      served Φ.Rep (Output ρ W) x s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s c
    exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
  have msg : ∀ (x : Φ.O ⊕ Move ρ W) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (served Φ.Rep (Output ρ W) x s) 0 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, served_quiet y s]
  have last : ∀ (a : Output ρ W) (_ : Flags.Kept ρ), Law.Calls Sum.isLeft
      (.ret a : Prog (Φ.O ⊕ Model.Move ρ W) (Upper ρ W (Option Why) Φ.Rep) _) 0 := fun _ _ => trivial
  have free : ∀ (x : Φ.O ⊕ Move ρ W) s, Sum.isLeft x → Law.Calls (!Sum.isLeft ·) (served Φ.Rep (Output ρ W) x s) 0 := by
    rintro (z | y) s c
    exacts [⟨le_rfl, fun _ => trivial⟩, by cases c]
  have once : ∀ (x : Φ.O ⊕ Move ρ W) s, ¬ Sum.isLeft x → Law.Calls (!Sum.isLeft ·) (served Φ.Rep (Output ρ W) x s) 1 := by
    rintro (z | p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _ | _⟩) s c
    · exact (c rfl).elim
    all_goals first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  refine ⟨_, fun _ => none, served Φ.Rep (Output ρ W), fun a _ => .ret a, run_lift, pointwise_one _ one, fun F q d n c =>
    ⟨funext fun i => (tree_shadow ..).trans (run_lift F.shadow i).symm,
    ⟨c.1, fun i => tree_caps _ _ one msg last (fun f s k => plain_kept _ one f s 1 k) _ _ _ _ _ (c.2 _)⟩,
    fun N hN i => Law.calls_mono (Adaptive.Lifting.under_skel _ id (c := (!Sum.isLeft ·)) (a := 0) (w := 1) free once
      (fun f s k => (plain_kept (o := Sum.isLeft) (o' := Sum.isLeft) _ one f s 1 k).1) _ _ _ _ _ N (c.2 _) (hN _)) (by omega),
    fun enc enc' code u => ⟨u.1, fun i => tree_caps _ _ one msg last (fun f s k => ?_) _ _ _ _ _ (u.2 _)⟩⟩⟩
  obtain ⟨z | y, k, rfl⟩ := k
  · exact ⟨rfl, .inl z, rfl, congrArg _ (funext fun r => congrArg Prog.ret (code z r).symm)⟩
  · cases k

theorem lifted_tallied {Φ : Face (signer ρ W)} (A : Player Φ α) : lifted (tallied A) = Reasons.tallied (lifted A) := by
  funext i
  rw [Reasons.tallied, lifted, lifted, run_lift, run_lift, tallied]
  generalize (fun _ => none : Flags.Kept ρ) = s
  generalize 0 = n
  induction A i generalizing s n with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s n)
  | ask y k ih =>
    rcases y with o | p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _ | _⟩
    all_goals first | exact congrArg _ (funext fun r => ih r _ _) | exact congrArg _ (funext fun r => ih _ _ _) | exact ih _ _ _
theorem lifted_map {Φ : Face (signer ρ W)} {β : Type} (f : α → β) (A : Player Φ α) :
    lifted (fun vk => f <$> A vk) = fun vk => f <$> lifted A vk := by
  funext i
  rw [lifted, lifted, run_lift, run_lift]
  generalize (fun _ => none : Flags.Kept ρ) = s
  induction A i generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask y k ih =>
    rcases y with o | p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _ | _⟩
    all_goals first | exact congrArg _ (funext fun r => ih r _) | exact congrArg _ (funext fun r => ih _ _) | exact ih _ _
theorem hosts : Host := by
  refine fun ρ W => ⟨⟨fun x k least weak o => ⟨o, id, fun _ => rfl⟩, fun w _ => ⟨fun whole x k least weak o => ?_,
    fun x k least weak o => ?_⟩⟩, fun w _ x k least weak o => ⟨o, id, fun _ => rfl⟩⟩
  · rcases o with y | rho
    · exact ⟨.o y, Whole.shown _ whole y, fun _ => rfl⟩
    · exact ⟨.a rho, id, fun _ => rfl⟩
  · rcases o with p | y
    · exact ⟨.inl p, id, fun _ => rfl⟩
    · exact ⟨.inr (.o y), Whole.shown _ false y, fun _ => rfl⟩
end Rime.Reasons.Flags
