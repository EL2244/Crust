import Rime.BoundSessions.Proof.Carry.Carry
import Rime.BoundSessions.Witness.CarryStep
import Rime.BoundSessions.Witness.Sessions.CarryAll
import Rime.Proof.Core.Wit.Base
import Rime.Proof.ExpandA.Plan
import Rime.Proof.HashBytes.StrayBase
open Common.Hop Shared.Games.Lifted.OneH.Live
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Stream Wire)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Join
export Rime.Join (proper_carry)
end Rime.BoundSessions.Join
namespace Rime.BoundSessions.Live
export Rime.Live (Goes Sound)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (setting Sound)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Wit

end Rime.BoundSessions.Model.Wit
namespace Rime.BoundSessions.Whole
export Rime.Whole (Hash Proper Sizes leaves_after leaves_at leaves_if short stream)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (Kept Spot Stream fill of z)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Encoding Rime.BoundSessions.Whole Rime.BoundSessions.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff)
variable {ρ : Row} {W : World ρ.n} {τ : Table ρ W}
theorem answer_keeps (x) (y : Move ρ W) (s : State ρ W) : Leaves (fun o => s.processes <+: o.2.processes ∧
    ((∀ m q, y ≠ .request m q) → o.2.kept = s.kept)) (answer x y s) := by
  have k : s.processes <+: s.processes := List.prefix_rfl
  cases y with
  | name p => show _ ∧ _; dsimp only; split <;> exact ⟨k, fun _ => rfl⟩
  | start i =>
    simp only [answer]; split
    · exact leaves_if (leaves_after fun _ => ⟨k, fun _ => rfl⟩) ⟨k, fun _ => rfl⟩
    · exact ⟨k, fun _ => rfl⟩
  | deliver m c =>
    simp only [answer]; split
    · exact leaves_after fun _ => ⟨k, fun _ => rfl⟩
    · exact ⟨k, fun _ => rfl⟩
  | recover i c =>
    simp only [answer]; split
    · exact leaves_if (leaves_after fun _ => ⟨List.prefix_append .., fun _ => rfl⟩) ⟨k, fun _ => rfl⟩
    · exact ⟨k, fun _ => rfl⟩
  | ack i gid =>
    simp only [answer]
    exact leaves_if (leaves_after fun _ => leaves_map _ fun _ => ⟨k, fun _ => rfl⟩) ⟨k, fun _ => rfl⟩
  | request m y =>
    simp only [answer]; split
    · exact leaves_map _ fun _ => ⟨k, fun n => (n _ _ rfl).elim⟩
    · exact ⟨k, fun _ => rfl⟩
theorem free_before {x s l s'} (go : Goes τ (answer x) s l s') (h : ¬ Marked s') : ¬ Marked s := by
  induction go with
  | nil => exact h
  | @cons s _ _ y _ _ m _ ih => exact fun ⟨a, ha, e⟩ => ih h ⟨a, (leaves_at τ (answer_keeps x y s) _ m).1.subset ha, e⟩
theorem follows {w : Wire (setting ρ W)} (S : (codeMasked w).Sound) (z : Sizes w) (cl : Clean (codeMasked w))
    (hR : ∀ z, ¬ Whole.Rare z (τ z)) {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} {g : (z : Φ.Z) → Φ.V z} (hg : ∀ z, g z ∈ (Φ.ν z).support)
    (hc : ∃ o a, Lifted.OneH.Live.Path g (Φ.shown o) a) (h : ∀ y, Good (codeMasked w) y → fixed g (Φ.text y) = .pure (τ y)) : Follows Φ τ g := by
  obtain ⟨ok, e₀, cl⟩ := cl
  have c {α : Type} {p : X (signer ρ W) α} {P a} (u : Proper (Good (codeMasked w)) Whole.Rare p P) (m : Lifted.OneH.Live.Path τ p a) :
      Lifted.OneH.Live.Path g (p.via Φ.text) a ∧ P a :=
    (Join.proper_carry h hR u a (path_iff.1 m)).imp_left path_iff.2
  have moves {x s l s'} (go : Goes τ (answer x) s l s') (n : ¬ Marked s') (i : Kept ok s) :
      Goes g (fun m s => (answer x m s).via Φ.text) s l s' ∧ Kept ok s' := by
    induction go with
    | nil s => exact ⟨.nil s, i⟩
    | @cons s s₁ _ y _ l m go ih =>
      have k := c (proper_move S z cl x y s i) (path_iff.2 m)
      have t := ih n (k.2.resolve_right (free_before go n))
      exact ⟨.cons (path_iff.1 k.1) t.1, t.2⟩
  refine ⟨hg, hc, fun y m => (c (proper_opening S z e₀) m).1, fun y x l s m go n => ?_⟩
  have k := moves go (fun ⟨a, ha, e⟩ => n a ha e) (c (proper_opening S z e₀) m).2
  exact ⟨k.1, fun _ _ _ _ _ u m => (c (proper_tested S z _ _ _ _ k.2 u) m).1⟩
theorem follows_typed (hτ : ∀ z, τ z ∈ z.law.support) : Follows (_root_.Rime.BoundSessions.Model.typed _) τ τ := by
  have e {α : Type} (p : X (signer ρ W) α) : p.via (_root_.Rime.BoundSessions.Model.typed _).text = p := via_self p
  exact ⟨hτ, ⟨.f [], _, rfl⟩, fun _ m => by rwa [e], fun _ _ _ _ _ go _ => ⟨by simp only [e]; exact go, fun _ _ _ _ _ _ m => by rwa [e]⟩⟩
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
  have S := Whole.sound hρ w wired.1 wired.2.2
  have z : Sizes w := ⟨wired.1, wired.2.1, n.1, wired.2.2.short⟩
  have cl := cleanMasked w n.1 n.2.1 n.2.2 z.pre
  refine ⟨fun whole => ⟨flatTable _ τ, follows S z cl hR ?_ ⟨.o [], _, rfl⟩ (flat_read S)⟩,
    Join.table _ τ, follows S z cl hR ?_ ⟨.inr [], _, rfl⟩ (Join.good_read S hA)⟩
  · exact fun z : Hash => match z with
      | .o _ => PMF.mem_support_uniformOfFintype (α := B _) _ | .a _ => PMF.mem_support_uniformOfFintype (α := Mat) _
  · exact fun z : Wide.Spot ⊕ Hash => match z with
      | .inl _ => PMF.mem_support_uniformOfFintype (α := Wide.Stream) _
      | .inr (.o _) => PMF.mem_support_uniformOfFintype (α := B _) _ | .inr (.a _) => PMF.mem_support_uniformOfFintype (α := Mat) _
end Rime.BoundSessions.Model.Wit
