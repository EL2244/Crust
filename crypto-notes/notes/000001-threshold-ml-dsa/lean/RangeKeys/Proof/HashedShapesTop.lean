import RangeKeys.Proof.HashedShapes
import RangeKeys.Proof.HashedMore
/-! # The forger for one shape beside digests as a layer, and the claims -/
noncomputable section
namespace RangeKeys.HashedShapes
open Common Common.Hop ShortLived RangeKeys.Lists RangeKeys.Hashed Classical Finset Function
open Shapes (Shape Kinds)
variable {G : Setting} {B : Hashed.Book G} {Z : Kinds} {α : Type}

theorem calls_keep (f : Bool → Bool) {p : Prog (Move B Z) Move.Reply α} {k} (h : Law.Calls (fun x => f x.isHash) p k) (n) :
    Law.Calls (fun x => f x.isHash) (Prod.fst <$> p.serve plays n) k := by
  induction p generalizing k n with
  | ret => trivial
  | draw l q ih => exact fun b hb => ih b (h b hb) n
  | ask x q ih =>
    have more (r n') := Law.calls_mono (ih r (h.2 r) n') (Nat.sub_le k (f x.isHash).toNat)
    cases x with
    | shape => exact more _ _
    | turn κ S T t =>
      show Law.Calls _ (Prod.fst <$> (plays (.turn κ S T t) n >>= _)) k
      simp only [plays]; split
      · exact ⟨h.1, fun r => ih _ (h.2 _) _⟩
      · exact more _ _
    | _ => exact ⟨h.1, fun r => ih _ (h.2 _) _⟩
def lift (p : Lower B Z α) : Prog (Hashed.Move B (Z.dealing G) ⊕ Empty) (Two Hashed.Move.Reply Nothing) α :=
  p.via fun y => call (Sum.inl y)
def wrap (B : Hashed.Book G) (Z : Kinds) : Layer ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Move.Reply (B := B) (Z := Z)) (Hashed.Forgery B)
    ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Hashed.Move.Reply (B := B) (X := Z.dealing G)) (Hashed.Forgery B) where
  σ := Notes G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, fun _ => none, 0)
  host x n := lift (plays x n)
  last f _ := pure f
theorem wrap_run (𝒜 : Adversary B Z) : (wrap B Z).run 𝒜 = toHashed 𝒜 := by
  funext i
  show Prod.fst <$> ((𝒜 i).serve (wrap B Z).host (fun _ => none, 0) >>= fun r => pure r.1).serve _ _ =
    Prod.fst <$> (𝒜 i).serve plays (fun _ => none, 0)
  generalize ((fun _ => none, 0) : Notes G) = n
  induction 𝒜 i generalizing n with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b n)
  | ask x k ih =>
    cases x with
    | shape => exact ih _ _
    | turn κ S T t =>
      show Prod.fst <$> ((lift (plays (.turn κ S T t) n) >>= _) >>= _).serve _ _ = Prod.fst <$> (plays (.turn κ S T t) n >>= _)
      simp only [plays]; split
      · exact congrArg (Prog.ask _) (funext fun r => ih _ _)
      · exact ih _ _
    | _ => exact congrArg (Prog.ask _) (funext fun r => ih _ _)
theorem quiet {c : Hashed.Move B (Z.dealing G) ⊕ Empty → Bool} (hc : ∀ y, c (.inl y) = y.isHash) (x : Move B Z) (n : Notes G)
    (h : ¬ x.isHash = true) {P : x.Reply × Notes G → ℕ → Prop} (p : ∀ r, P r 0) : Law.Spends c (lift (plays x n)) 0 P := by
  cases x with
  | hash | commit | draw | name => exact (h rfl).elim
  | shape => exact p _
  | turn κ S T t =>
    simp only [plays]; split
    · exact ⟨by rw [hc]; rfl, fun _ => (Nat.zero_sub _).symm ▸ p _⟩
    · exact p _
  | _ => exact ⟨by rw [hc]; rfl, fun _ => (Nat.zero_sub _).symm ▸ p _⟩
theorem wrap_own (p : Prog (Move B Z) Move.Reply (Hashed.Forgery B)) (n) :
    (wrap B Z).Mine Move.isHash (onBelow Hashed.Move.isHash) p n 0 := by
  induction p generalizing n with
  | ret o => trivial
  | draw l k ih => exact fun b _ => ih b n
  | ask x k ih =>
    rw [Layer.Mine]; split
    · exact fun r => ih r n
    · exact quiet (fun _ => rfl) x n ‹_› fun r => ih _ _
theorem reduces : Reduces := fun G B Z 𝒜 => by
  refine ⟨simulates 𝒜, fun n m h => ⟨fun i => calls_keep (!·) (h.1 i) _, fun i => RangeKeys.leaves_bind (leaves_serve (h.2 i) _ _) fun _ => id⟩,
    fun k h i => calls_keep id (h i) _, fun v h => ?_⟩
  have := rulesPass _ _ _ _ _ _ _ _ (wrap B Z) Move.isHash Hashed.Move.isHash id (fun x n hx =>
    ⟨routine () x, (by cases x <;> first | rfl | (cases hx)),
      fun k => by cases x <;> first | exact ⟨rfl, le_rfl, fun _ => trivial⟩ | (cases hx)⟩) ⟨(fun _ => none, 0)⟩ 𝒜 v 0
    (fun i => wrap_own (𝒜 i) _) h
  rw [wrap_run] at this
  simpa [Rules.under, Gains.under] using this
theorem unforgeable_of (h : Hashed.Unforgeable) : Unforgeable := fun G B Z c E w hB hX W eS μ fit 𝒜 n m v hA hv =>
  have ⟨a, b, _, d⟩ := reduces G B Z 𝒜
  a.trans (h G B _ c E w hB hX W eS μ fit _ n m v (b n m hA) (d v hv))
theorem atRows_of (h : Hashed.AtRows) (h' : Hashed.TightAtRows) : AtRows := fun G B Z c E w hB hX r hr hU 𝒜 k n m t hA hk ht ht' =>
  have ⟨a, b, e, _⟩ := reduces G B Z 𝒜
  ⟨a.trans (h G B _ c E w hB hX r hr hU _ k n m t (b n m hA) (e k hk) ht ht'),
    a.trans (h' G B _ c E w hB hX r hr hU _ k n m t (b n m hA) (e k hk) ht ht')⟩
theorem atRowsQuantum_of (H : Hops) (rc : RankCounts) (T : Tight.Together) (C : Tight.ManyCounts) (M : Many.BoundRules)
    (hR : Hashed.Reduces) (hQ : Hashed.Unforgeable) : AtRowsQuantum := fun G B Z c E w hB hX r hr hU 𝒜 k d j n m t caps hA ht hd ht' =>
  have ⟨a, b, _, e⟩ := reduces G B Z 𝒜.shadow
  have v := e _ ((rulesMeet _ _ _ _ _).2 𝒜 k d j caps)
  ⟨a.trans (quantum_core H rc hR hQ G B _ c E w hB hX r hr hU _ k d j n m t v (b n m hA) (by omega) hd ht'),
    a.trans (tightQuantum_core H T C M hR G B _ c E w hB hX r hr hU _ k d j n m t v (b n m hA) ht hd ht')⟩
theorem small_moves : Hop.Small Move.isHash (Move.Reply (B := B) (Z := Z)) :=
  small_of_kinds [Out, Dig × Cover (bare G), Z.Bits × Op, Dig]
    (by simp only [List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun x hx => by cases x <;> first | (cases hx; done) | simp
theorem solves : Solves := fun G B Z _ => by
  refine ⟨Notes G, (wrap B Z).ν, (wrap B Z).first, (wrap B Z).host, (wrap B Z).last, fun _ => (), ?_⟩
  have r : Compose.Ready (wrap B Z) Move.isHash Hashed.Move.isHash (fun _ => ()) (fun _ => True) routine [] 1 0 1 := by
    refine ⟨(max · 1), fun _ => True, rfl, le_rfl, ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩,
      ⟨fun _ => trivial, fun x n hx _ => quiet (fun _ => rfl) x n hx fun _ => trivial, fun _ _ _ => trivial⟩, fun _ _ => trivial,
      ⟨fun e => e.elim, fun e => e.elim⟩, small_hashed, .inr (.inr ⟨fun _ x hx => ?_, le_rfl⟩)⟩
    · cases x with
      | hash | commit | draw | name => rfl
      | _ => cases hx
    · cases x with
      | hash | commit | draw | name => exact ⟨rfl, le_max_left .., fun _ => trivial⟩
      | _ => cases hx
    · cases x with
      | hash | commit | draw | name => exact .inr ⟨.inl _, rfl, rfl, rfl⟩
      | _ => cases hx
  exact (funext wrap_run : (wrap B Z).run = toHashed) ▸ r.reduction small_moves
end RangeKeys.HashedShapes
