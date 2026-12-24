import Common.Hops.Proof.Eval
import Cost.Proof.Table
import Shared.Gauss.Hints.HintRing
import Moulin.Counted.Kept.SoundRun
import Moulin.Model.Window.Defs
import MoulinMajority.Proof.Packed.Base
namespace MoulinMajority.Counted.Kept.Base
end MoulinMajority.Counted.Kept.Base
noncomputable section
set_option exponentiation.threshold 1100
namespace Cost.Kept.Sound
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Circuit Cost.Circuit.Shape
open Cost.Data (code)
variable {L : Lent} {ρ σ j b r m : ℕ} {E : Library} {w : Table} {t u : Shape} {v : Val}

variable {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)]
theorem _root_.MoulinMajority.Counted.Kept.Base.lent_fit (F : L.Fits R' E ρ) (T : Truly E R' ρ w) : Fit L w := by
  rintro (_ | k) t u v hu s a e
  · obtain ⟨x, y, rfl, rfl, l⟩ := T.2 v a e
    exact F.1 t u hu x s y l
  · obtain ⟨a', e', l⟩ := T.1 k v
    obtain rfl : a = a' := Option.some.inj (e.symm.trans e')
    exact F.2 k t u hu v s a l
theorem _root_.MoulinMajority.Counted.Kept.Base.truly_full (h : ∀ x, ∃ y : R' x, (code y).size ≤ ρ) : ∃ w, Truly E R' ρ w ∧ ∀ x : Q', ∃ a, w (.inl (code x)) = some a :=
  ⟨Sum.elim (fun v => if c : Codes Q' v then some (code (h c.choose).choose) else none) fun z => some (E.law z.1 z.2).support_nonempty.some,
    ⟨fun j v => ⟨_, rfl, (E.law j v).support_nonempty.some_mem⟩, fun v a e => by
      simp only [Sum.elim_inl, Option.mem_def] at e
      split_ifs at e with c
      obtain rfl := Option.some.inj e
      exact ⟨_, _, c.choose_spec, rfl, (h _).choose_spec⟩⟩, fun x => ⟨_, dif_pos ⟨x, rfl⟩⟩⟩
end Cost.Kept.Sound
