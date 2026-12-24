import Rime.Proof.Core.Wit.Base
import Rime.Proof.HashBytes.Read
import Rime.Proof.HashBytes.StrayBase
import Rime.Proof.Join.Carry
import Rime.Witness.Controls.NeverBase
import Rime.Witness.Game.CarryStep
import Rime.Witness.Game.Plan
open Rime.Model Rime.Witness.Controls Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Encoding Rime.Whole Rime.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff)
variable {ρ : Row} {W : World ρ.n} {τ : Table ρ W}
theorem free_before {r x s l s'} (go : Goes τ (Controls.answer r x) s l s') (h : ¬ Marked s') : ¬ Marked s := by
  induction go with
  | nil => exact h
  | @cons s _ _ y _ _ m _ ih => exact fun ⟨a, ha, e⟩ => ih h ⟨a, (leaves_at τ (answer_keeps r x y s) _ m).1.subset ha, e⟩
theorem follows {w : Wire (setting ρ W)} (S : (codeMasked w).Sound) (z : Sizes w) (ht : ρ.t ≤ 5) (hk : ρ.K ≤ 900)
    (hR : ∀ z, ¬ Whole.Rare z (τ z)) {Φ : Face (signer ρ W)} {g : (z : Φ.Z) → Φ.V z} (hg : ∀ z, g z ∈ (Φ.ν z).support)
    (hc : ∃ o a, Lifted.OneH.Live.Path g (Φ.shown o) a) (h : ∀ y, Good (codeMasked w) y → fixed g (Φ.text y) = .pure (τ y)) : Follows Φ τ g := by
  have c {α : Type} {p : X (signer ρ W) α} {P a} (u : Proper (Good (codeMasked w)) Whole.Rare p P) (m : Lifted.OneH.Live.Path τ p a) :
      Lifted.OneH.Live.Path g (p.via Φ.text) a ∧ P a :=
    (Join.proper_carry h hR u a (path_iff.1 m)).imp_left path_iff.2
  have moves {r x s l s'} (go : Goes τ (Controls.answer r x) s l s') (n : ¬ Marked s') (i : Kept s) :
      Goes g (fun m s => (Controls.answer r x m s).via Φ.text) s l s' ∧ Kept s' := by
    induction go with
    | nil s => exact ⟨.nil s, i⟩
    | @cons s s₁ _ y _ l m go ih =>
      have k := c (proper_move S z ht hk r x y s i) (path_iff.2 m)
      have t := ih n (k.2.resolve_right (free_before go n))
      exact ⟨.cons (path_iff.1 k.1) t.1, t.2⟩
  refine ⟨hg, hc, fun y m => (c (proper_opening S z) m).1, fun y r x l s m go n => ?_, fun y b n m => (c (proper_challenge S n) m).1⟩
  have k := moves go (fun ⟨a, ha, e⟩ => n a ha e) (c (proper_opening S z) m).2
  exact ⟨k.1, fun _ _ _ _ _ u m => (c (proper_tested S z _ _ _ _ k.2 u) m).1⟩
theorem via_self {Z α : Type} {V : Z → Type} (p : Prog Z V α) : p.via (fun z => call z) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
theorem follows_typed (hτ : ∀ z, τ z ∈ z.law.support) : Follows (Model.typed _) τ τ := by
  have e {α : Type} (p : X (signer ρ W) α) : p.via (Model.typed _).text = p := via_self p
  exact ⟨hτ, ⟨.f [], _, rfl⟩, fun _ m => by rwa [e], fun _ _ _ _ _ _ go _ => ⟨by simp only [e]; exact go, fun _ _ _ _ _ _ m => by rwa [e]⟩,
    fun _ _ _ m => by rwa [e]⟩
def flatTable (C : Coding (signer ρ W)) (τ : Table ρ W) : (z : Hash) → z.Ans C.L
  | .o y => C.fill (C.sort y) (τ (C.sort y)) 0 | .a rho => τ (.a rho)
theorem flat_read {C : Coding (signer ρ W)} (s : C.Sound) (y) (h : Good C y) : fixed (flatTable C τ) (C.text y) = .pure (τ y) := by
  have k (z : Ora (signer ρ W)) (n : ∀ rho, z ≠ .a rho) (h : Good C z) : C.reading (stream (flatTable C τ (.o (C.code z)))) z = τ z := by
    obtain ⟨rho, e⟩ | e := h
    · exact (n rho e).elim
    · show C.reading (stream (C.fill (C.sort (C.code z)) (τ (C.sort (C.code z))) 0)) z = τ z
      rw [e]; exact s.fill z _ _ n
  cases y with
  | a rho => rfl
  | h x => exact congrArg PMF.pure (k (.h x) nofun h)
  | s x => exact congrArg PMF.pure (k (.s x) nofun h)
  | f y => exact congrArg PMF.pure (k (.f y) nofun h)
theorem carries : Carries := fun ρ hρ W τ hτ hA hR => by
  refine ⟨⟨τ, follows_typed hτ⟩, fun w wired => ?_⟩
  have n := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 5 ∧ ρ.t ≤ 5 ∧ ρ.K ≤ 900) ρ hρ
  have S := sounds.2 ρ hρ W w wired.1 wired.2.2
  have z : Sizes w := ⟨wired.1, wired.2.1, n.1, wired.2.2.short⟩
  refine ⟨fun whole => ⟨flatTable _ τ, follows S z n.2.1 n.2.2 hR ?_ ⟨.o [], _, rfl⟩ (flat_read S)⟩,
    Join.table _ τ, follows S z n.2.1 n.2.2 hR ?_ ⟨.inr [], _, rfl⟩ (Join.good_read S hA)⟩
  · exact fun z : Hash => match z with
      | .o _ => PMF.mem_support_uniformOfFintype (α := B _) _ | .a _ => PMF.mem_support_uniformOfFintype (α := Mat) _
  · exact fun z : Wide.Spot ⊕ Hash => match z with
      | .inl _ => PMF.mem_support_uniformOfFintype (α := Wide.Stream) _
      | .inr (.o _) => PMF.mem_support_uniformOfFintype (α := B _) _ | .inr (.a _) => PMF.mem_support_uniformOfFintype (α := Mat) _
end Rime.Witness
