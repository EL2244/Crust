import Rime.BoundSessions.Proof.StatementTop
import Rime.Proof.Game.LiftTree
import Rime.Proof.Game.Relay
import Rime.TwoSigners.Statement
/-! # Rime for two signers in one round trip: the proof -/
noncomputable section
namespace Rime.TwoSigners
open Classical Function Shared.Games Shared.GamesRime Common Rime.Model.Hosted Rime.Model.Small
namespace Schedule
variable {I O M α β σ Z : Type} {Rep : O → Type} {R : M → Type} {V : Z → Type} (P : Schedule M R)
/-- What the reduction does after the first reply. -/
def next (Rep : O → Type) (j : P.J) (o : Option P.A) : Prog (O ⊕ M) (Two Rep R) (Option (P.A × P.B)) :=
  o.elim (.ret none) fun a => .ask (.inr (P.second j a)) fun z => .ret ((P.got' j a z).map (a, ·))
theorem serve_via {Q Q' Q'' : Type} {S : Q → Type} {S' : Q' → Type} {S'' : Q'' → Type} (g : (x : Q) → Prog Q' S' (S x))
    (h : (x : Q') → σ → Prog Q'' S'' (S' x × σ)) (p : Prog Q S α) : ∀ s, (p.via g).serve h s = p.serve (fun x s => (g x).serve h s) s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact fun s => (serve_bind h (g x) _ s).trans (congrArg ((g x).serve h s >>= ·) (funext fun r => ih r.1 r.2))
theorem host_eq (host : (y : O ⊕ M) → σ → Prog Z V (Two Rep R y × σ)) (y s) : P.host host y s = (P.split y).serve host s := by
  rcases y with o | m | j
  · exact (bind_pure (host (.inl o) s)).symm
  · exact (bind_pure (host (.inr m) s)).symm
  · refine congrArg (host (.inr (P.first j)) s >>= ·) (funext fun r => ?_)
    show _ = (P.next Rep j (P.got j r.1)).serve host r.2
    cases P.got j r.1
    · rfl
    · exact (bind_pure_comp _ _).symm
theorem same (ν : (z : Z) → PMF (V z)) (first : Prog Z V (I × σ)) (host : (y : O ⊕ M) → σ → Prog Z V (Two Rep R y × σ))
    (last : β → σ → Prog Z V Bool) (f : α → β) (A : I → Prog (O ⊕ M ⊕ P.J) (P.Replies Rep) α) :
    (Game.on ν first (P.host host) last).chance (fun i => f <$> A i) =
      (Game.on ν first host last).chance fun i => f <$> P.unfolded A i := by
  have e (i) : f <$> P.unfolded A i = (f <$> A i).via P.split := (Hop.via_map _ _ _).symm
  rw [Hop.chance_on, Hop.chance_on]
  simp only [Hop.play, e, serve_via, ← P.host_eq]
/-- The reduction as a layer. -/
def layer (I α : Type) (Rep : O → Type) : Layer I (P.Replies Rep) α I (Two Rep R) α where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, ())
  host y s := (·, s) <$> (P.split y).via fun x => call (Sum.inl x)
  last a _ := pure a
abbrev served (y : O ⊕ M ⊕ P.J) (s : Unit) : Prog (O ⊕ M) (Two Rep R) (P.Replies Rep y × Unit) := (·, s) <$> P.split y
theorem unfolded_eq (A : I → Prog (O ⊕ M ⊕ P.J) (P.Replies Rep) α) (i) :
    P.unfolded A i = (A i).serve P.served () >>= fun r => .ret r.1 := by
  rw [serve_unit, unfolded]
  induction (A i).via P.split with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem strip_split (y : O ⊕ M ⊕ P.J) : ((P.split (Rep := Rep) y).via fun x => (call (Sum.inl x) : Prog ((O ⊕ M) ⊕ Empty)
    (Two (Two Rep R) Nothing) _)).via strip = P.split y := by
  induction P.split (Rep := Rep) y with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem run_layer (A : I → Prog (O ⊕ M ⊕ P.J) (P.Replies Rep) α) : (P.layer I α Rep).run A = P.unfolded A := funext fun i => by
  refine (aside_strip _ _).trans ((Model.Hosted.via_bind _ ((A i).serve (P.layer I α Rep).host _) _).trans ?_)
  rw [unfolded_eq]
  refine (congrArg (· >>= _) (Model.Hosted.via_serve (P.layer I α Rep).host strip (A i) _)).trans ?_
  refine congrArg (fun h => (A i).serve h () >>= fun r => .ret r.1) (funext fun y => funext fun s => ?_)
  exact (Hop.via_map _ _ _).trans (congrArg _ (P.strip_split y))
theorem split_calls (c : O ⊕ M → Bool) (w : ℕ) (h : ∀ m, (c (.inr m)).toNat ≤ w) (y : M ⊕ P.J) (s : Unit) :
    Law.Calls (onBelow c) ((P.layer I α Rep).host (.inr y) s) (2 * w) := by
  rcases y with m | j
  · exact ⟨(h m).trans (by omega), fun _ => trivial⟩
  · refine ⟨(h _).trans (by omega), fun r => ?_⟩
    show Law.Calls _ ((·, s) <$> (P.next Rep j (P.got j r)).via fun x => (call (Sum.inl x) : Prog ((O ⊕ M) ⊕ Empty)
      (Two (Two Rep R) Nothing) _)) _
    cases P.got j r
    · trivial
    · rename_i a
      refine ⟨?_, fun _ => trivial⟩
      show (c (.inr (P.second j a))).toNat ≤ 2 * w - (c (.inr (P.first j))).toNat
      have := h (P.first j); have := h (P.second j a); omega
theorem quiet (y : M ⊕ P.J) (s : Unit) : Law.Calls Sum.isLeft (P.served (Rep := Rep) (.inr y) s) 0 := by
  rcases y with m | j
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine ⟨le_rfl, fun r => ?_⟩
    show Law.Calls _ ((·, s) <$> P.next Rep j (P.got j r)) _
    cases P.got j r
    · trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
theorem keeps : P.Keeps I α Rep := by
  refine ⟨fun A => ⟨fun v h => ?_, fun q h i => ?_, fun N h i => ?_⟩, ?_, fun _ _ _ _ _ _ => rfl⟩
  · rw [← run_layer]
    refine bounds_run (P.layer I α Rep) () _ _ ?_ (fun _ => trivial) ?_ (fun _ _ => trivial) h
    · rintro (o | y) s hx
      · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
      · cases hx
    · rintro (o | y) s hx
      · exact absurd rfl hx
      · exact P.split_calls _ 0 (fun _ => le_rfl) y s
  · rw [← run_layer, ← one_mul q]
    refine calls_run (P.layer I α Rep) _ _ 1 (fun _ => trivial) ?_ (fun _ _ => trivial) h i
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact P.split_calls _ 0 (fun _ => le_rfl) y s
  · rw [← run_layer]
    refine calls_run (P.layer I α Rep) _ _ 2 (fun _ => trivial) ?_ (fun _ _ => trivial) h i
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact P.split_calls _ 1 (fun _ => le_rfl) y s
  · have one : ∀ (x : O ⊕ M ⊕ P.J) s, Sum.isLeft x → ∃ z, ∃ m : Two Rep R z → P.Replies Rep x, Sum.isLeft z ∧
        P.served x s = .ask z fun r => .ret (m r, s) := by
      rintro (z | y) s c
      exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
    have msg : ∀ (x : O ⊕ M ⊕ P.J) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (P.served (Rep := Rep) x s) 0 := by
      rintro (z | y) s c
      exacts [(c rfl).elim, P.quiet y s]
    have last : ∀ (a : α) (_ : Unit), Law.Calls Sum.isLeft (.ret a : Prog (O ⊕ M) (Two Rep R) _) 0 := fun _ _ => trivial
    refine ⟨pointwise_one _ one, fun F q d c h => ⟨funext fun i => (tree_shadow ..).trans (P.unfolded_eq F.shadow i).symm,
      ⟨h.1, fun i => tree_caps _ _ one msg last (fun f s k => plain_kept _ one f s 1 k) _ _ _ _ _ (h.2 _)⟩,
      fun enc enc' code u => ⟨u.1, fun i => tree_caps _ _ one msg last (fun f s k => ?_) _ _ _ _ _ (u.2 _)⟩⟩⟩
    obtain ⟨z | y, k, rfl⟩ := k
    · exact ⟨rfl, .inl z, rfl, congrArg _ (funext fun r => congrArg Prog.ret (code z r).symm)⟩
    · cases k
end Schedule

theorem same : Same := fun _ _ _ _ _ _ =>
  ⟨fun _ A => Schedule.same _ _ _ _ _ _ A, fun _ A => Schedule.same _ _ _ _ _ _ A, fun _ A => Schedule.same _ _ _ _ _ _ A,
    fun _ A => Schedule.same _ _ _ _ _ _ A⟩
theorem carried : Carried := fun _ _ _ _ _ _ P => P.keeps
theorem numbers (H : Rime.Numbers) : Numbers := fun ρ hρ W U i w k δ d p c g weak A qH qM calls moves => by
  have K := ((masked ρ W).keeps.1 A).2
  simp only [fun l => (same ρ W checks k l weak).1 (shakes w) A]
  exact H ρ hρ W U i w k δ d p c g weak _ qH qM (K.1 qH calls) moves
theorem numbersBound (H : BoundSessions.Numbers) : NumbersBound := fun ρ hρ W U i w k δ d p c g weak A qH qM calls moves => by
  have K := ((bound ρ W).keeps.1 A).2
  simp only [fun l => (same ρ W checks k l weak).2.2.1 (BoundSessions.shakes w) A]
  exact H ρ hρ W U i w k δ d p c g weak _ qH qM (K.1 qH calls) moves
theorem quantumBounds (H : Rime.QuantumBound) (H' : BoundSessions.QuantumBound) : QuantumBounds :=
  fun ρ hρ W U i w k δ s p g y ok weak q d c qM => ⟨fun F caps moves => by
    obtain ⟨e, caps', -⟩ := (masked ρ W).keeps.2.1.2 F q d c caps
    rw [(same ρ W checks k True weak).1, ← e]
    exact H ρ hρ W U i w k δ s p g y ok weak _ q d c _ caps' (e ▸ moves), fun F caps moves => by
    obtain ⟨e, caps', -⟩ := (bound ρ W).keeps.2.1.2 F q d c caps
    rw [(same ρ W checks k True weak).2.2.1, ← e]
    exact H' ρ hρ W U i w k δ s p g y ok weak _ q d c _ caps' (e ▸ moves)⟩
end Rime.TwoSigners
