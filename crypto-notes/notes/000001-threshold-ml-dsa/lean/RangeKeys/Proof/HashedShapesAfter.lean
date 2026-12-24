import RangeKeys.Proof.HashedShapesTop
import RangeKeys.Proof.HashedLazy
/-! # The reductions after the forger for one shape beside digests -/
noncomputable section
namespace RangeKeys.HashedShapes
open Common Common.Hop ShortLived RangeKeys.Lists RangeKeys.Hashed Classical Finset Function
open Shapes (Shape Kinds)
variable {G : Setting} {B : Hashed.Book G} {Z : Kinds}

theorem pointwise (a : Rho × Mat) (sk) :
    Law.Pointwise Move.isHash (fun _ => true) 1 fun x s => (host (B := B) (Z := Z) a x s).via (Hashed.below sk) := fun x s hx => by
  cases x with
  | hash y => exact ⟨call (Sum.inl (Full.Point.h y)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | commit e op => exact ⟨call (Sum.inl (Full.Point.g e op)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | draw e σ => exact ⟨call (Sum.inl (Full.Point.draw e σ)), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | name y => exact ⟨call (Sum.inr y), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  | _ => cases hx
theorem sends (x : Move B Z) (n : Notes G) (h : ¬ x.isHash = true) :
    Law.Spends (onBelow (!Hashed.Move.isHash ·)) (lift (plays x n)) 1 fun _ _ => True := by
  cases x with
  | hash | commit | draw | name => exact (h rfl).elim
  | shape => trivial
  | turn κ S T t =>
    simp only [plays]; split
    · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · trivial
  | _ => exact ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem wrap_relays : Compose.Relays (wrap B Z) Move.isHash Hashed.Move.isHash (fun _ => ()) routine [] (fun _ => True) 0 1 where
  reads := by
    refine ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩
    · cases x with
      | hash | commit | draw | name => rfl
      | _ => cases hx
    · cases x with
      | hash | commit | draw | name => exact ⟨rfl, le_max_left .., fun _ => trivial⟩
      | _ => cases hx
  calls := ⟨fun _ => trivial, fun x n hx _ => quiet (fun _ => rfl) x n hx fun _ => trivial, fun _ _ _ => trivial⟩
  sends := ⟨fun _ => trivial, fun x n hx _ => sends x n hx, fun _ _ _ => trivial⟩
  uniform := ⟨fun e => e.elim, fun e => e.elim⟩
  passing _ x hx := by
    cases x with
    | hash | commit | draw | name => exact .inr ⟨.inl _, rfl, rfl, rfl⟩
    | _ => cases hx
  covers y hy := by
    cases y with
    | hash x => exact ⟨.hash x, rfl, rfl⟩
    | commit e op => exact ⟨.commit e op, rfl, rfl⟩
    | draw e σ => exact ⟨.draw e σ, rfl, rfl⟩
    | name x => exact ⟨.name x, rfl, rfl⟩
    | _ => cases hy
theorem runs_of {Q I' α' T : Type} {R : Q → Type} [Nonempty α'] {o' : Q → Bool}
    (L : Layer _ (Hashed.Move.Reply (B := B) (X := Z.dealing G)) (Hashed.Forgery B) I' R α')
    {S : Hashed.Adversary B (Z.dealing G) → I' → Prog Q R α'} {data : L.σ → T} {fits ans kinds k n s} (e : ∀ ℬ, S ℬ = L.run ℬ)
    (h : Compose.Ready L Hashed.Move.isHash o' data fits ans kinds k n s) : Runs B Z o' S fits ans kinds k n s := by
  have u := ((wrap_relays (B := B) (Z := Z)).comp h).mono (w' := 2 * n) (by omega)
  exact ⟨_, _, _, _, _, _, Eq.subst (motive := fun S => Hop.Reduction _ _ _ S _ _ _ _ _ _ _)
    (funext fun 𝒜 => (composes ..).trans ((congrArg _ (wrap_run 𝒜)).trans (e _).symm)) (u.reduction small_moves)⟩
theorem after_of (c : Cut G) {E : Fin G.f ↪ Party G} {w : ℕ} {Z' I' α' T : Type} {V : Z' → Type} [Nonempty α'] (h : B.Fit E w)
    {S : RangeKeys.Adversary (bare (bare G)) → I' → Prog Bytes (fun _ => Out) α'} {fits : T → Prop}
    {ans : T → (x : RangeKeys.Move (bare (bare G))) → Prog (Bytes ⊕ Z') (Two (fun _ => Out) V) x.Reply} {k n s}
    (p : Solver.Prepared (fun _ => true) S fits ans k n s) (hk : k ≤ 2) : RunsAfter c E B Z w S fits ans k n := by
  obtain ⟨σ, ν, first, host, last, data, rfl, p⟩ := p
  have r := (Full.relays (G := bare (bare G)) (X := bareDealing (bareDealing (Z.dealing G))) E).comp p
  rw [show 0 * k + (1 + 1) * n = 2 * n by omega] at r
  exact runs_of _ (Lazy.run_after c _) (Lazy.ready_under (j := 3) (Lazy.layer_reads c E) (by omega) (by decide)
    (Lazy.layer_calls c h) (Lazy.layer_sends c h) (Lazy.layer_uniform c E) r)
theorem unforgeableOnce_of (h : Lazy.Unforgeable) : UnforgeableOnce := fun G B Z c E w hB hX W eS μ fit 𝒜 n m v hA hv p =>
  have ⟨a, b, _, e⟩ := reduces G B Z 𝒜
  a.trans (h.2.2 G B _ c E w hB hX W eS μ fit _ n m v (b n m hA) (e v hv) p)
theorem solvesAfter : SolvesAfter := by
  intro G B Z c E w h W σ0 u m G'
  have b := bare_fit (pool_fit h fun _ => ∅).base
  exact ⟨pointwise, fun 𝒜 n hA => let z := Lazy.start_short (E := E) c ((reduces G B Z 𝒜).2.1 n m hA).2
      ⟨(Solver.cuts (G := bare (bare G)) (E := E) _ z).1, rank_cut z, Tight.many_cut (G := bare (bare G)) E _ m z⟩,
    fun _ j => runs_of _ (fun ℬ => (toEuf_wrap ℬ j).trans (Solver.inward_run _ _ ℬ).symm) (Hashed.ready_euf h j),
    after_of c h (Solver.prepared_msis b m) one_le_two,
    fun j => ⟨after_of c h (rank_key b W m j) le_rfl, after_of c h (rank_sis b W m j) le_rfl,
      after_of c h (Tight.many_key b W σ0 u m j) le_rfl⟩,
    after_of c h (Tight.many_sis b W u m) le_rfl⟩
end RangeKeys.HashedShapes
