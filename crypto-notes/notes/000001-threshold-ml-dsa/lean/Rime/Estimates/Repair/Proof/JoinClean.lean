import Rime.Estimates.Repair.Proof.HashBytes.Clean
import Rime.Estimates.Repair.Proof.HashBytes.CleanRare
import Rime.Estimates.Repair.Proof.HashBytes.OrderKey
import Rime.Estimates.Repair.Proof.JoinSpec
noncomputable section
namespace Rime.Estimates.Repair.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Encoding Rime.Estimates.Repair.Whole
section
variable {G : Setting} {T : Signer G} {L : Type} {e : L} {st}
def down : Ora (T.redo L e st) → Ora T | .h x => .h x | .a r => .a r | .s x => .s x | .f y => .f y
theorem sound_again {C : Coding T} (s : C.Sound) : (again (e := e) (st := st) C).Sound where
  one z hz z' hz' h := by
    have k : down z = down z' := s.one (by cases z <;> exact hz) (by cases z' <;> exact hz') (by cases z <;> cases z' <;> exact h)
    cases z <;> cases z' <;> cases k <;> rfl
  head z hz := by have := s.head (down z) (by cases z <;> exact hz); cases z <;> exact this
  fill
    | .h x, a, r, _ => s.fill (.h x) a r nofun | .s x, a, r, _ => s.fill (.s x) a r nofun
    | .f y, a, r, _ => s.fill (.f y) a r nofun | .a rho, _, _, h => (h rho rfl).elim
  rest
    | .h x, a, _ => s.rest (.h x) a nofun | .s x, a, _ => s.rest (.s x) a nofun
    | .f y, a, _ => s.rest (.f y) a nofun | .a rho, _, h => (h rho rfl).elim
  law
    | .h x, _ => s.law (.h x) nofun | .s x, _ => s.law (.s x) nofun
    | .f y, _ => s.law (.f y) nofun | .a rho, h => (h rho rfl).elim
  count := s.count
theorem clean_again {C : Coding T} (t : Tagged C) (ok : L → Prop) (h₀ : ok e) (h : ∀ g a room x s, ¬ Half g.rho → ok s →
    Proper (GoodAsk C) RareAsk (st g a room x s) fun r => ok r.2.1 ∧ Plainly r.2.2) : Clean (again (e := e) (st := st) C) := by
  have a : GoodAsk (again (e := e) (st := st) C) = GoodAsk C := by funext x; cases x <;> rfl
  have b : RareAsk (T := T.redo L e st) = RareAsk (T := T) := by funext x; cases x <;> rfl
  exact ⟨t, ok, h₀, fun g a' room x s u v => a ▸ b ▸ h g a' room x s u v⟩
end

variable {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) (hn : ρ.n ≤ 10) (hk : ρ.K ≤ 1000)
include hn hk
theorem offer9 (l) : Safe9 w (Strict.Masked.offer l) := safe_then (proper_sample _) fun _ =>
  safe_then (h9 w hn hk _ trivial nofun) fun _ => trivial
theorem cleanFlags : Clean (T := Strict.Masked.signer ρ W) (again (codeFlags w)) :=
  clean_again (taggedFlags w hn hk) (fun s => ok9 s.1) nofun fun g a room x ⟨s, last⟩ half ok => by
  have same : ok9 s ∧ Plainly (G := Masked.setting ρ W) [] := ⟨ok, plainly_of nofun⟩
  cases x with
  | offer =>
    rw [Strict.Masked.step]
    exact proper_ite (fun _ => safe_then (offer9 w hn hk _) fun o => by
      cases o <;> exact ⟨ok, plainly_of (by simp)⟩) fun _ => same
  | commit u salt =>
    rw [Strict.Masked.step]
    exact proper_ite (fun _ => safe_then (values9 w hn hk ..) fun _ => proper_ite (fun _ => safe_then (offer9 w hn hk _)
      fun o => by cases o; exacts [⟨ok, plainly_of (by simp)⟩, ⟨nofun, plainly_of (by simp)⟩]) fun _ => ⟨ok, plainly_of (by simp)⟩) fun _ => same
  | reveal u S cms sealed ctx M => exact proper_map (step9 w hn hk g a room (.reveal u S cms sealed ctx M) s half ok)
  | sign u sd => exact proper_map (step9 w hn hk g a room (.sign u sd) s half ok)
  | answer u want => exact proper_map (step9 w hn hk g a room (.answer u want) s half ok)
omit hn hk
theorem few9 (ρ : Row) (W : World ρ.n) : Few (Strict.Masked.signer ρ W) ρ.K := fun g a room x ⟨s, last⟩ => by
  cases x with
  | reveal u S cms sealed ctx M => exact leaves_fmap (fewFlags ρ W g a room (.reveal u S cms sealed ctx M) s) fun _ h => h
  | sign u sd => exact leaves_fmap (fewFlags ρ W g a room (.sign u sd) s) fun _ h => h
  | answer u want => exact leaves_fmap (fewFlags ρ W g a room (.answer u want) s) fun _ h => h
  | _ =>
    simp only [Strict.Masked.step]
    repeat' first | exact Nat.zero_le _ | apply leaves_if | apply leaves_after | intro _
    all_goals (rename_i o; show (Recorded.points _).length ≤ _; cases o <;> exact Nat.zero_le _)
end Rime.Estimates.Repair.Join
