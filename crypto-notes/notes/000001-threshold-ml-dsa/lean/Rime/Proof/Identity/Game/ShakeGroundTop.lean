import Rime.Proof.Identity.Game.ShakeGroundOpen
import Rime.Proof.Shake.Ground
open Common.Hop Rime.Identity Rime.Model
noncomputable section
namespace Rime.Shake.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool Rime.Shake.Swing Rime.Shake.Grounding
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ)))
abbrev highF (c) := (stamped σ lab (layersF C use) c).via fun z => ofCellsF C use z <$> call (toCellsF C use z)
abbrev lowF : Swing.Reading (signer ρ (marked W₀ lab σ)) (Wide.Three (Grounding.Rest C (Cell.Ans (G := setting ρ (marked W₀ lab σ))))) :=
  fun c => ((bare' C c).via (parted C Cell.Ans)).via (matrices C)
theorem shiftsF : shift (shift (shift (shift (shift (shift (highF C use)))))) = lowF C := by
  funext c
  rcases c with ⟨j, y, r⟩ | (z | z | z | z) | c <;> rfl
theorem fresh_call {G : Setting} {T : Signer G} (z : Ora T) (s : Shell.Now T) :
    (toFresh T).host (.ora z) s = .ask (.inr (.inl z)) fun r => .ret (r, s) := by
  have a : Shell.serve (.ora z) s = .ask (.inr (.inl z)) fun r => .ret (r, s) := if_pos (.inl rfl)
  have b : (toFresh T).host (.ora z) s = (Shell.serve (.ora z) s).via (Identity.lift call) :=
    congrArg (fun τ => (Shell.serve (.ora z) s).via (Identity.lift τ)) (if_pos rfl)
  rw [b, a]; rfl
theorem recs_call {G : Setting} {T : Signer G} (z : Ora T) (s : ((recs T use).comp (toFresh T)).σ) :
    ((recs T use).comp (toFresh T)).host (.ora z) s = .ask (.inr (.inr (.inl z))) fun r => .ret (r, s) :=
  (congrArg (fun u => _ <$> Prog.bind (right u) _) (fresh_call z s.2)).trans rfl
abbrev typedF := (Whole.toTyped C true).comp ((recs (signer ρ (marked W₀ lab σ)) use).comp (toFresh _))
theorem typed_matrix (rho : Key) (s : (typedF C use).σ) : (typedF C use).host (.hash (.a rho)) s =
    .ask (.inr (.inr (.inr (.inl (.a rho))))) fun A => .ret (A, s) :=
  (congrArg (fun u => _ <$> Prog.bind (right u) _) (recs_call use (.a rho) s.2)).trans rfl
theorem typed_string (y : Bytes) (s : (typedF C use).σ) : (typedF C use).host (.hash (.o y)) s =
    .ask (.inr (.inr (.inr (.inl (C.sort y))))) fun a => .ask (.inr (.inl y)) fun r => .ret (C.fill _ a r, s) :=
  (congrArg (fun u => _ <$> Prog.bind (right u) _) (recs_call use (C.sort y) s.2)).trans rfl
theorem chainF_matrix (rho : Key) (s : (chainF C use).σ) : (chainF C use).host (.inl (.a rho)) s =
    .ask (.inr (.inr (.inr (.inr (.inr (.inl (.a rho))))))) fun A => .ret (A, s) :=
  (congrArg (fun u => _ <$> Prog.bind (right (_ <$> Prog.bind (right u) _)) _) (typed_matrix C use rho s.2.2)).trans rfl
theorem matF_host (p : Wide.Spot) (s : (chainF C use).σ) (f : Mat → Wide.Full → Wide.Stream) : Prog.via (Swing.shift (highF C use))
    ((fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((chainF C use).inner fun _ : Wide.Spot => Wide.Full)
      (.ask (.inl (.inl (.a p.1))) fun A => .ask (.inr p) fun u => .ret (f A u, ())) s) =
    .ask (.inr (.inl p.1)) fun A => .ask (.inl p) fun u => .ret (f A u, (), s) :=
  (congrArg (fun u => Prog.via (Swing.shift (highF C use)) (_ <$> Prog.bind (right u) _)) (chainF_matrix C use p.1 s)).trans rfl
theorem matF_eq (p : Wide.Spot) (s : (chainF C use).σ) : ((toMat C).comp (chainF C use)).host (.x p) ((), s) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> Prog.serve ((chainF C use).inner fun _ : Wide.Spot => Wide.Full)
      (.ask (.inl (.inl (.a p.1))) fun A : Mat => .ask (.inr p) fun u => .ret (Wide.fill (Wide.ntt (A p.2.1 p.2.2)) u.1, ())) s := rfl
theorem matF_via (p : Wide.Spot) (s : (chainF C use).σ) :
    (((toMat C).comp (chainF C use)).host (.x p) ((), s)).via (Swing.shift (highF C use)) =
    .ask (.inr (.inl p.1)) fun A => .ask (.inl p) fun u => .ret (Wide.fill (Wide.ntt (A p.2.1 p.2.2)) u.1, (), s) :=
  (congrArg (Prog.via _) (matF_eq C use p s)).trans (matF_host C use p s fun A u => Wide.fill (Wide.ntt (A p.2.1 p.2.2)) u.1)
theorem chainF_string (y : Bytes) (s : (chainF C use).σ) : (chainF C use).host (.inl (.o y)) s =
    .ask (.inr (.inr (.inr (.inr (.inr (.inl (C.sort y))))))) fun a => .ask (.inr (.inr (.inr (.inl y)))) fun r =>
      .ret (C.fill _ a r, s) :=
  (congrArg (fun u => _ <$> Prog.bind (right (_ <$> Prog.bind (right u) _)) _) (typed_string C use y s.2.2)).trans rfl
theorem highF_cell (z : Ora (signer ρ (marked W₀ lab σ))) (n : ∀ rho, z ≠ .a rho) :
    highF C use (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl z)))))))) = .ask (.inr (.inr (.inr (.inr (.inl z))))) .ret := by
  cases z with
  | a rho => exact (n rho rfl).elim
  | _ => rfl
theorem hostF_string (y : Bytes) (s : (chainF C use).σ) : ((layersF C use).host (.inl (.inr y)) ((), (), s)).via (highF C use) =
    .ask (.inr (.inr (.inr (.inr (.inl (C.sort y)))))) fun a => .ask (.inr (.inr (.inr (.inl y)))) fun r =>
      .ret (C.fill _ a r, (), (), s) := by
  refine (Swing.via_forward _ _ _ _ _ _ _ rfl).trans ((congrArg _ (Swing.via_forward _ _ _ _ _ _ _ rfl)).trans ?_)
  refine (Functor.map_map ..).trans ((congrArg (fun u => _ <$> Prog.via _ u) (chainF_string C use y s)).trans ?_)
  exact congrArg (fun u => _ <$> Prog.bind u _) (highF_cell C use _ (Whole.sort_ne C y))
theorem hostF_spot (y : Bytes) (p : Wide.Spot) (s : (chainF C use).σ)
    (h : (toSpots C).host (.inl (.inl y)) () = .ask (.inl (.x p)) fun r => .ret (r, ())) :
    ((layersF C use).host (.inl (.inl y)) ((), (), s)).via (highF C use) =
      (fun r => (r, (), (), s)) <$> matrices C (.inl p) := by
  refine (Swing.via_forward (toSpots C) ((toMat C).comp (chainF C use)) (highF C use) (.inl (.inl y)) ((), (), s) (.x p)
    (fun r => (r, ())) h).trans ((congrArg (Functor.map _) (matF_via C use p s)).trans ?_)
  rw [matrices_spot]
  exact congrArg (Prog.ask _) (funext fun A => congrArg (Prog.ask _) (funext fun u => by generalize Wide.fill _ _ = v; rfl))
theorem hostF_hash (z : Hash) (s : (chainF C use).σ) : ((layersF C use).host (.inl z) ((), (), s)).via (highF C use) =
    (fun r => (r.1, (), (), r.2)) <$> Prog.via (matrices C) (Prog.via (parted C Cell.Ans) (.ask (.inl z) fun r => .ret (r, s))) := by
  rcases z with y | y
  · refine Eq.trans ?_ (via_one ..).symm
    by_cases h : ∃ p, spot p = y
    · rw [parted_pos C (placeBy_pos h)]
      exact (hostF_spot C use y _ s (Grounding.spots_pos C h ())).trans (congrArg _ (bind_pure _).symm)
    · rw [parted_neg C (placeBy_neg h)]
      exact via_side _ _ _ _ _ _ _ (Grounding.spots_neg C h ())
  · exact hostF_string C use y s
theorem hostF_move (y) (s : All ρ (marked W₀ lab σ)) : ((layersF C use).host (.inr y) ((), (), s)).via (highF C use) =
    (fun r => (r.1, (), (), r.2)) <$> flatBy C.L (behind (runAt y s) (lowF C)) y s := by
  refine (Swing.via_forward _ _ _ _ _ _ _ rfl).trans ((congrArg _ (Swing.via_forward _ _ _ _ _ _ _ rfl)).trans ?_)
  refine (Functor.map_map ..).trans (congrArg₂ _ rfl ((chainF_by C use _ y s).trans ?_))
  exact congrArg (fun K => flatBy C.L (behind (runAt y s) K) y s) (shiftsF C use)
theorem lastF_eq (f) (s : All ρ (marked W₀ lab σ)) : ((layersF C use).last f ((), (), s)).via (highF C use) =
    (Shell.low (Shell.found (handed use f s.2.2.2.1) s.2.2.2.2)).via (lowF C) := by
  have e (p : Shell.Full (signer ρ (marked W₀ lab σ)) (Option (Shell.Forged (setting ρ (marked W₀ lab σ))))) :
      (right (right (right (right (right (right p)))))).via (highF C use) = p.via (lowF C) :=
    (via_right ..).trans ((via_right ..).trans ((via_right ..).trans ((via_right ..).trans ((via_right ..).trans
      ((via_right ..).trans (congrArg (Prog.via · p) (shiftsF C use)))))))
  cases use <;> exact e _
theorem highF_le (S : C.Sound) (A) : (marking σ lab i).chance ((layersF C use).run A) ≤ (lowProbe C use i).chance A := by
  have : ∀ z : Ora (signer ρ (marked W₀ lab σ)), Countable z.Ans := by
    rintro (x | _ | x | _)
    · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
    all_goals first | exact S.count x | infer_instance
  have : ∀ c : Cell (setting ρ (marked W₀ lab σ)), Countable c.Ans := by
    intro c; cases c <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
  rw [marking_run, low_eqF, ← cells_lawF]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_of_eq_of_le ?_ (parted_le C Cell.Ans Cell.law S _))
  refine congrArg (fun p => lazy _ p (fun _ => none) true) ((via_play ..).trans (Eq.trans ?_
    ((congrArg _ (via_play ..)).trans (via_play ..)).symm))
  refine Wide.Swap.play_sim (fun s : All ρ (marked W₀ lab σ) => (((), (), s) : (layersF C use).σ)) (fun _ => True) ?_
    (leaves_true _) (fun x s _ => ?_) (fun _ _ _ => leaves_true _) (fun f s _ => ?_) A
  · rfl
  · refine (Whole.via_twice ..).trans ?_
    rcases x with z | y
    · exact hostF_hash C use z s
    · refine (hostF_move C use y s).trans (congrArg _ ?_)
      refine Eq.trans ?_ ((congrArg _ (move_via C y s _)).trans (flatBy_via ..)).symm
      exact congrArg (flatBy C.L · y s) (behind_via ..).symm
  · refine (Hop.via_map ..).trans (Eq.trans (congrArg _ ((Whole.via_twice ..).trans (lastF_eq C use f s))) ?_)
    exact ((congrArg _ (endsBy_via ..)).trans (endsBy_via ..)).symm
theorem grounds : Plan.Grounds := fun ρ hρ W₀ VK σ lab w _ _ hw _ A i => by
  have S : (code w).Sound := Whole.sounds.2 ρ hρ _ w hw.1 hw.2.2
  have e (use : Bool) : (layersF (code w) use).run A =
      (toFresh _).run ((recs _ use).run (typedOf (w := w) A)) := by
    simp only [layersF, chainF, restF]
    rw [composes, composes, composes, composes, composes, composes]; rfl
  refine ⟨?_, ?_⟩
  · have := (euf_le σ lab i _).trans (highF_le (code w) false i S A)
    rwa [e, recs_false] at this
  · have := (euf_le σ lab i _).trans (highF_le (code w) true i S A)
    rwa [e] at this
end Rime.Shake.Identity
