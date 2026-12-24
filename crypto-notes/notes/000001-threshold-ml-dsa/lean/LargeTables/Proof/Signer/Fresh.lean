import LargeTables.Proof.Signer.Large
import MoulinTables.Proof.Fresh
import Common.Tools.Calls
import Common.KeyOnly.Proof.Swap

/-! # The attempts fit, the steps are short, and bounds pass through the calls of the vault -/
noncomputable section
namespace LargeTables.Signer
open MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits)
open scoped ENNReal
variable {p : Profile} {N : Counts}

namespace Fresh
theorem ruled_complete (key : Key) (l : Listing p) (s : Seen₁ p × Vault p) : ruledStep N key (.complete l) (some s) =
    if GoodKey key ∧ s.1.Allows N (.complete l) then
      if s.1.Guessed (s.2.coins l.coin) l then pure (s.2.coins l.coin, none) else
        (fun o => (s.2.coins l.coin, o.map fun o => (s.1.note (.complete l) (s.2.coins l.coin) o, s.2))) <$> openSteps key.1.2 l l.positions
    else pure (Ask.refuse (.complete l), none) := rfl
theorem ruled_other (key : Key) {x : Ask p} (hx : ∀ l, x ≠ .complete l) (s : Seen₁ p × Vault p) : ruledStep N key x (some s) =
    if GoodKey key ∧ s.1.Allows N x.use then (fun r => (r.1, some r.2)) <$> sample (plainAnswer key x s) else pure (x.refuse, none) := by
  cases x with
  | complete l => exact absurd rfl (hx l)
  | _ => rfl
theorem complete_or (x : Ask p) : (∃ l, x = .complete l) ∨ ∀ l, x ≠ .complete l := by
  cases x with
  | complete l => exact .inl ⟨l, rfl⟩
  | _ => exact .inr nofun
end Fresh
open MoulinTables.Fresh (only_map only_open calls_open leaves_bind leaves_pure)
open LargeTables.Signer.Fresh

theorem stepFresh : StepFresh := by
  intro p N ok
  refine ⟨fun key x s _ => ?_, fun key x s => ?_, fun k x s => ?_⟩
  · show Only _ (ruledStep N key x s)
    rcases s with _ | s
    · cases x <;> trivial
    rcases complete_or x with ⟨l, rfl⟩ | hx
    · rw [ruled_complete]
      split_ifs with hx
      · trivial
      · exact only_map (only_open (p := p.base) ok.ranks hx.1.2.1 _ _)
      · trivial
    · rw [ruled_other _ hx]
      split_ifs
      · exact fun _ _ => trivial
      · trivial
  · show (ruledStep N key x s).Calls _ 272
    rcases s with _ | s
    · cases x <;> trivial
    rcases complete_or x with ⟨l, rfl⟩ | hx
    · rw [ruled_complete]
      split_ifs with hx
      · trivial
      · have : l.positions.length ≤ 16 := hx.2.1.2.2.1
        exact (calls_open _ _ _).map.mono (by omega)
      · trivial
    · rw [ruled_other _ hx]
      split_ifs
      · exact fun _ => trivial
      · trivial
  · show (simulate k x s).Calls _ 272 ∧ Leaves (·.1.2.length ≤ 272) (simulate k x s)
    cases x with
    | key | nonce | kit | coin | verdict => exact ⟨trivial, Nat.zero_le _⟩
    | commit a C v =>
      rw [simulate]
      refine ⟨Prog.Calls.sample_bind fun o => ?_, ?_⟩
      swap
      · intro o
        simp only [bind_eq, Prog.bind]
        generalize each (M := Prog Seed fun _ => Out) 16 _ = u
        refine leaves_bind u fun c e z Ω => ?_
        exact Nat.zero_le _
      exact Prog.Calls.bind_le (a := 16 * 1) (b := 0) (Prog.Calls.each fun j => (Prog.Calls.call_one _).map) (fun _ =>
        Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _) (by norm_num)
    | complete l =>
      rw [simulate]
      exact ⟨Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _,
        leaves_bind _ fun _ => leaves_bind _ fun w => leaves_pure ((List.length_take_le 16 w.1).trans (by norm_num))⟩
    | _ => exact ⟨fun _ => trivial, fun _ => Nat.zero_le _⟩

/-- The caller with its calls turned into those of the late games. -/
theorem lawWith_through {τ α : Type} (h : (x : Use₁ p) → τ → PMF (x.Shown × τ)) (D : Prog (Ask p) Ask.Shown α) (s : τ) :
    lawWith (through h) D s = lawWith h (D.via fun x => .ask x.use fun r => .ret (x.down r.1, r.2)) s := by
  induction D generalizing s with
  | ret a => rfl
  | draw q k ih => simp only [Prog.via, lawWith, ih]
  | ask x k ih =>
    simp only [Prog.via, Prog.bind, lawWith, through, ih]
    exact PMF.bind_map ..
theorem stepThrough : StepThrough := by
  intro p τ τ' h h' s s' E E' Φ b D
  have := b (D.via fun x => .ask x.use fun r => .ret (x.down r.1, r.2))
  simpa only [Run.odds, lawWith_through] using this

end LargeTables.Signer
