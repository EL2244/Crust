import Common.Hops.Proof.LawVia
import Rime.Mldsa87.Proof.Game.CapsBase
import Rime.Mldsa87.Proof.Game.Down
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.End
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Model.Caps
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Z α β : Type} {V : Z → Type}

theorem avg_bind' (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (p >>= f)) F = avg (fixed g p) fun a => avg (fixed g (f a)) F := by
  rw [fixed_bind]; exact avg_bind ..
theorem avg_map' (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) (F : β → ℝ≥0∞) :
    avg (fixed g (f <$> p)) F = avg (fixed g p) fun a => F (f a) := by
  rw [fixed_map, avg_map]; rfl
theorem avg_pure' (g : (z : Z) → V z) (a : α) (F : α → ℝ≥0∞) : avg (fixed g (pure a : Prog Z V α)) F = F a := avg_pure a F
theorem avg_mono {p : PMF α} {F F' : α → ℝ≥0∞} (h : ∀ a, F a ≤ F' a) : avg p F ≤ avg p F' := avg_le_avg fun a _ => h a
theorem ind_le {P P' : Prop} {d : Decidable P} {d' : Decidable P'} (h : P → P') : indB (@decide P d) ≤ indB (@decide P' d') := by
  by_cases e : P
  · simp [indB, e, h e]
  · simp [indB, e]
def Covers (l l' : Notes (setting ρ W)) : Prop := ∀ gid j,
  (∀ S c msg, (gid, j, Note.bind S c msg) ∈ l' → (gid, j, Note.bind S c msg) ∈ l) ∧
  ∀ c pts, (gid, j, Note.answer c pts) ∈ l' → (gid, j, Note.answer c pts) ∈ l
theorem released {l l' : Notes (setting ρ W)} (h : Covers l l') {gid : Dig} {msg y : Bytes}
    (e : Masked.Released (under l' gid) msg y) : Released (under l gid) y := by
  obtain ⟨S, c, k, ⟨j, hj⟩, e⟩ := e
  refine ⟨S, c, k, ⟨j, msg, mem_under.2 ((h gid j).1 _ _ _ (mem_under.1 hj))⟩, fun i hi ho => ?_⟩
  obtain ⟨pts, a, b⟩ := e i hi ho
  exact ⟨pts, mem_under.2 ((h gid i).2 _ _ (mem_under.1 a)), b⟩
theorem final_le (g : (z : Ora (signer ρ W)) → z.Ans) (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W) (n : ℕ)
    {s : State ρ W} {b : Mldsa87.State (signer ρ W)} (hp : s.description = b.description) (hl : Covers s.log b.log) :
    fixed g (final k least weak (f, n) s) true ≤
      fixed g (raise ((Mldsa87.game (signer ρ W) (claim weak)).last ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩ b)) true := by
  simp only [Mldsa87.game, raise_lower, final, ← hp, ← avg_true]
  cases s.description with
  | none => exact le_rfl
  | some p =>
    simp only [Option.elim_some, avg_bind']
    refine avg_mono fun o => ?_
    cases o with
    | none => exact le_rfl
    | some gr =>
      simp only [Option.elim_some, verdict, avg_bind', avg_pure']
      refine avg_mono fun a => (avg_const _ _).symm.trans_le (avg_mono fun a' => ind_le ?_)
      rintro ⟨hc, ⟨y, hy, e⟩, -⟩
      refine ⟨hc, y, hy, ?_⟩
      cases weak
      · exact fun h => e (released hl h)
      · exact fun j S c h => e j S c (mem_under.2 ((hl _ j).1 _ _ _ (mem_under.1 h)))
end Rime.Mldsa87.MaskedForm.Model.End
