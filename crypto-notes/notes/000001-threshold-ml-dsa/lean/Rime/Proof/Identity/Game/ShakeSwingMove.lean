import Rime.Proof.Identity.Game.ShakePlan
open Rime.Identity Rime.Model
noncomputable section
namespace Rime.Shake.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}

theorem fresh_asks {G : Setting} {T : Signer G} (m : ℕ) (z : Ora T ⊕ Cell G) (P : Ora T ⊕ Cell G → Prop) (hz : P z)
    (hc : ∀ c, P (.inr c)) : Keygen.Asks P (Identity.fresh m z) := by
  unfold Identity.fresh; split
  · exact fun _ => trivial
  · exact ⟨hc _, fun _ => trivial⟩
  · exact ⟨hz, fun _ => trivial⟩
theorem fresh_params {G : Setting} {T : Signer G} (m : ℕ) (q : Description G) :
    Identity.fresh (T := T) m (.inl (.h (.description q))) = call (Sum.inl (Ora.h (.description q))) := rfl
theorem pair_fresh {G : Setting} {T : Signer G} {Z : Type} {V : Z → Type} {τ : Equiv.Perm G.W.identity.VK} {K K' : Swing.Reading T V}
    (h : Swing.Pair τ K K') (m : ℕ) : Swing.Pair τ (fun c => (Identity.lift (Identity.fresh m) c).via K)
      fun c => (Identity.lift (Identity.fresh m) c).via K' := by
  have inr (L : Swing.Reading T V) (z) : (Identity.lift (Identity.fresh m) (.inr z)).via L =
      (Identity.fresh m z).via fun y => L (.inr y) :=
    (Swing.via_via ..).trans (congrArg (Prog.via · _) (funext fun y => Keygen.via_call L (.inr y)))
  have key (z) (hz : K (.inr z) = K' (.inr z)) : (Identity.lift (Identity.fresh m) (.inr z)).via K =
      (Identity.lift (Identity.fresh m) (.inr z)).via K' := by
    rw [inr, inr]
    exact via_congr (c := fun y => K (.inr y) = K' (.inr y)) (fun y e => e) (fresh_asks m z _ hz h.cell)
  refine ⟨fun c => (Keygen.via_call K (.inl c)).trans ((h.sign c).trans (Keygen.via_call K' (.inl c)).symm),
    fun c => key (.inr c) (h.cell c), ⟨fun x e => key (.inl (.h x)) (h.agree.h x e), fun x => key (.inl (.a x)) (h.agree.a x),
    fun x => key (.inl (.s x)) (h.agree.s x), fun x => key (.inl (.f x)) (h.agree.f x)⟩, fun p => ?_, h.blind⟩
  refine (inr K (.inl (.h (.description p)))).trans (Eq.trans ?_ (inr K' (.inl (.h (.description (turn τ p))))).symm)
  rw [fresh_params, fresh_params, Keygen.via_call, Keygen.via_call]
  exact h.params p
theorem pair_at {w : Encoding.Wire (setting ρ (marked W₀ lab σ))} (so : (code w).Sound) (wi : Wired w) (n : ρ.n ≤ 5) (τ : Equiv.Perm VK)
    (m : ℕ) : Swing.Pair (G := setting ρ (marked W₀ lab σ)) τ (fun c => (readingAt (code w) m c).via (Swing.ren (code w) τ))
      (readingAt (code w) m) := by
  have e : (fun c => (readingAt (code w) m c).via (Swing.ren (code w) τ)) = fun c =>
      (Identity.lift (Identity.fresh m) c).via fun c => (Swing.reading (code w) c).via (Swing.ren (code w) τ) :=
    funext fun c => Swing.via_via ..
  rw [e]
  exact pair_fresh (Swing.pair τ so wi n) m
variable {C : Whole.Coding (signer ρ (marked W₀ lab σ))} (τ : Equiv.Perm VK)
theorem runOf_move (use : Bool) (y : Model.Move ρ (marked W₀ lab σ)) (s : Swing.All ρ (marked W₀ lab σ)) :
    runOf C use y (Swing.moveAll τ s) = runOf C use y s := by cases y <;> rfl
theorem host_moveAt (m : ℕ)
    (h : Swing.Pair (G := setting ρ (marked W₀ lab σ)) τ (fun c => (readingAt C m c).via (Swing.ren C τ)) (readingAt C m))
    (y : Model.Move ρ (marked W₀ lab σ)) (n : ∀ p, y ≠ .name p) (s : Swing.All ρ (marked W₀ lab σ)) :
    flatBy C.L (readingAt C m) y (Swing.moveAll τ s) =
      (fun r => (r.1, Swing.moveAll τ r.2)) <$> (flatBy C.L (readingAt C m) y s).via (Swing.ren C τ) := by
  rw [flatBy, flatBy, via_map, via_serve, Functor.map_map]
  refine (congrArg _ (Swing.serve_move (f := Swing.moveRest τ) (h := fun x s => (stepBy (L := C.L) (readingAt C m) x s).via (Swing.ren C τ))
    (fun x s o => ?_) (Swing.relay_asks y n s.1) s.2)).trans (Functor.map_map ..)
  rcases x with (_ | x) | _
  · exact o.elim
  · simp only [stepBy, via_map, Swing.via_via, Functor.map_map]
    exact (congrArg _ (h.serve s.2.2.2 x.call (Swing.other_of o))).trans (Functor.map_map ..)
  · exact o.elim
theorem name_moveAt (m : ℕ) (p : Description (setting ρ (marked W₀ lab σ))) (s : Swing.All ρ (marked W₀ lab σ)) :
    flatBy C.L (readingAt C m) (.name (turn (G := setting ρ (marked W₀ lab σ)) τ p)) (Swing.moveAll τ s) =
      (fun r => (r.1, Swing.moveAll τ r.2)) <$> (flatBy C.L (readingAt C m) (.name p) s).via (Swing.ren C τ) := by
  rw [flatBy, flatBy, Model.relay, Model.relay]
  by_cases l : p.name.length < 256
  · rw [dif_pos l, dif_pos (show (turn (G := setting ρ (marked W₀ lab σ)) τ p).name.length < 256 from l), serve_map, serve_map, send, send,
      serve_call, serve_call]
    simp only [stepBy, via_map, Swing.via_via, Functor.map_map]
    exact (congrArg _ (Swing.serve_name (K := fun c => (readingAt C m c).via (Swing.ren C τ)) s.2.2.2.2 p)).trans (Functor.map_map ..)
  · rw [dif_neg l, dif_neg (show ¬ (turn (G := setting ρ (marked W₀ lab σ)) τ p).name.length < 256 from l)]; rfl
theorem host_deadAt (m : ℕ) (y : Model.Move ρ (marked W₀ lab σ)) (n : ∀ p, y ≠ .name p) (s : Swing.All ρ (marked W₀ lab σ))
    (d : Swing.Dead s.2.2.2.2) : Leaves (fun r => Swing.Dead r.2.2.2.2.2) (flatBy C.L (readingAt C m) y s) := by
  refine Whole.leaves_fmap (Swing.serve_keeps (D := fun s : Swing.Rest ρ (marked W₀ lab σ) => Swing.Dead s.2.2.2) (fun x s o d => ?_)
    (Swing.relay_asks y n s.1) s.2 d) fun _ c => c
  rcases x with (_ | x) | _
  · exact o.elim
  · exact Whole.leaves_fmap (Whole.leaves_through (Swing.serve_dead _ d _ (Swing.other_of o)) _) fun _ c => c
  · exact o.elim
end Rime.Shake.Identity
