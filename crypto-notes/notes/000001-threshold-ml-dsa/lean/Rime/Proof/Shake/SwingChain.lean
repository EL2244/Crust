import Common.Hops.Proof.LawVia
import Rime.Proof.Shake.Plan
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Swing
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
def shift {G Z Z₀ Q : Type} {RG : G → Type} {V : Z → Type} {V₀ : Z₀ → Type} {R : Q → Type}
    (g : (c : G ⊕ Z₀ ⊕ Z) → Prog Q R (Two RG (Two V₀ V) c)) : (c : G ⊕ Z) → Prog Q R (Two RG V c)
  | .inl x => g (.inl x) | .inr z => g (.inr (.inr z))
theorem via_right {G Z Z₀ Q : Type} {RG : G → Type} {V : Z → Type} {V₀ : Z₀ → Type} {R : Q → Type}
    (g : (c : G ⊕ Z₀ ⊕ Z) → Prog Q R (Two RG (Two V₀ V) c)) (p : Prog (G ⊕ Z) (Two RG V) β) :
    (right p).via g = p.via (shift g) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih => rcases y with y | y <;> exact congrArg (Prog.bind _) (funext ih)
theorem via_via {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (h : (x : Q) → Prog Q' R' (R x))
    (g : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) : (p.via h).via g = p.via fun x => (h x).via g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (Hop.via_bind g (h x) _).trans (congrArg _ (funext ih))
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (use : Bool)
def reading : (c : Shell.Sg (setting ρ (marked W₀ lab σ)) ⊕ Ora (signer ρ (marked W₀ lab σ)) ⊕ Cell (setting ρ (marked W₀ lab σ))) →
    Prog Ground (GroundAns C) (Two (Signing (marks lab σ) (HonestParty (setting ρ (marked W₀ lab σ)))) (Keygen.Below (signer ρ (marked W₀ lab σ))) c)
  | .inl (_, y, rnd) => .ret (some ((y, rnd), none))
  | .inr (.inl z) => (pull C z).via (ground C)
  | .inr (.inr c) => .ask (.inr (.inr c)) .ret
abbrev Rest (ρ : Row) (W : World ρ.n) := Unit × Unit × Option (RecoveryData (setting ρ W)) × Shell.Now (signer ρ W)
def kept {W : World ρ.n} : (y : Send ρ W) → y.Reply → Option (RecoveryData (setting ρ W)) → Option (RecoveryData (setting ρ W))
  | .recover _ r, b, s => if b.1 ∧ Whole.Half r.publicValues.rho then s.or (some r) else s
  | _, _, s => s
def step (y : Send ρ (marked W₀ lab σ)) (s : Rest ρ (marked W₀ lab σ)) :
    Prog Ground (GroundAns C) (y.Reply × Rest ρ (marked W₀ lab σ)) :=
  (fun r => (r.1, (), (), kept y r.1 s.2.2.1, r.2)) <$> (Shell.serve y.call s.2.2.2).via (reading C)
abbrev rest := (toBytes C true).comp ((Whole.toTyped C true).comp ((recs (signer ρ (marked W₀ lab σ)) use).comp (Shell.toEuf _)))
def lowHost (c : (Whole.Hash ⊕ Send ρ (marked W₀ lab σ)) ⊕ _root_.Empty) (s : Rest ρ (marked W₀ lab σ)) :
    Prog Ground (GroundAns C) (Two (Lower ρ (marked W₀ lab σ) (bytes C true).Rep) Nothing c × Rest ρ (marked W₀ lab σ)) :=
  grounded C use ((rest C use).inner Nothing c s)
theorem via_forward {I Q α I' Q' α' I'' Q'' α'' Z : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
    (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (g : (c : Q'' ⊕ L.Z ⊕ L'.Z) → Prog Z V (Two R'' (Two L.V L'.V) c))
    (x : Q) (s : L.σ × L'.σ) (c : Q') (back : R' c → R x × L.σ) (h : L.host x s.1 = .ask (.inl c) fun r => .ret (back r)) :
    ((L.comp L').host x s).via g = (fun r => ((back r.1).1, (back r.1).2, r.2)) <$>
      (L'.host c s.2).via (shift g) := by
  refine (Hop.via_map ..).trans ?_
  rw [h]
  refine (congrArg _ (Hop.via_bind g (right (L'.host c s.2)) _)).trans ?_
  rw [via_right]
  refine (_root_.map_bind ..).trans (Eq.trans ?_ (bind_pure_comp _ _))
  exact congrArg (Prog.bind _) (funext fun _ => rfl)
theorem shifted : shift (shift (shift (shift fun c => (route C use c).via (ground C)))) = reading C := by
  funext c
  rcases c with ⟨j, y, r⟩ | z | c
  · exact congrArg (Prog.via (ground C)) (rfl : route C use (.inl (j, y, r)) = .ret (some ((y, r), none)))
  · have e : route C use (.inr (.inr (.inr (.inr (.inr (.inl z)))))) = pull C z := by generalize h : pull C z = u; unfold route; exact h
    simp only [shift, reading]; exact congrArg _ e
  · exact congrArg (Prog.via (ground C)) (rfl : route C use (.inr (.inr (.inr (.inr (.inr (.inr c)))))) = .ask (.inr (.inr c)) .ret)
theorem lowHost_send (y : Send ρ (marked W₀ lab σ)) (s) : lowHost C use (.inl (.inr y)) s = step C y s := by
  refine (via_via ..).trans ((via_right ..).trans ((via_forward _ _ _ _ _ _ _ rfl).trans ?_))
  refine (congrArg _ ((via_forward _ _ _ _ _ _ _ rfl).trans (congrArg _ (via_forward _ _ _ _ _ y.call
    (fun r => (r, kept y r s.2.2.1)) (by cases y <;> rfl))))).trans ?_
  refine (congrArg _ (Functor.map_map ..)).trans ((Functor.map_map ..).trans ?_)
  exact congrArg₂ _ rfl (congrArg (Prog.via · _) (shifted C use))
theorem chain_host (y : Model.Move ρ (marked W₀ lab σ)) (s : (chain C use).σ) : grounded C use ((chain C use).host (.inr y) s) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (Model.relay y s.1).serve (lowHost C use) s.2 :=
  (congrArg _ ((Hop.via_map ..).trans (congrArg _ (Hop.via_serve ..)))).trans ((Hop.via_map ..).trans (congrArg _ (Hop.via_serve ..)))
theorem chain_first (vk) : grounded C use ((chain C use).first vk) =
    pure ((Shell.begin (T := signer ρ (marked W₀ lab σ)) vk).1, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩, (), (), none, (Shell.begin vk).2) := rfl
def handed {W : World ρ.n} (use : Bool) (f : Model.Output ρ W) (s : Option (RecoveryData (setting ρ W))) : Forgery (setting ρ W) :=
  ⟨if use then s.getD f.recoveryData else f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩
theorem chain_last (f : Model.Output ρ (marked W₀ lab σ)) (s : (chain C use).σ) : grounded C use ((chain C use).last f s) =
    (Shell.low (Shell.found (handed use f s.2.2.2.1) s.2.2.2.2)).via (reading C) := by
  have e : ∀ (p : Shell.Full (signer ρ (marked W₀ lab σ)) (Option (Shell.Forged (setting ρ (marked W₀ lab σ))))), grounded C use (right (right (right (right p)))) =
      p.via (reading C) := fun p => by
    refine (via_via ..).trans ((via_right ..).trans ((via_right ..).trans ((via_right ..).trans ((via_right ..).trans ?_))))
    exact congrArg (Prog.via · _) (shifted C use)
  cases use <;> exact e _
end Rime.Shake.Swing
