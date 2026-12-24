import Ml87.ShortLived.Statement.Game
import Ml87.Common.Ladder.Proof.Law
-- A copy of `ShortLived.Proof.Late` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The share may be drawn at the key's request

Nothing reads the share before the key is fixed, so the game keeps its chance if the signer draws the share only then. -/
noncomputable section
namespace ShortLived
open Common Common.Ladder Classical Function
variable (S : Signer)

/-- The signer that draws its share when the key is requested. -/
def lateStep (a : Rho × Mat) : (x : Move S.X S.Off) → State S → Prg (x.Reply × State S)
  | .key r o, st => if st.t = none then do step S a (.key r o) { st with s := ← sample S.share } else step S a (.key r o) st
  | x, st => step S a x st
/-- The game with the share drawn late. The share at the start is never read. -/
def lateGame (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat))
  let r ← (𝒜 a).serve (lateStep S a) ⟨0, none, 0, fun _ => none⟩
  winsWith S call a r.1 r.2.t r.2.sessions

section Leaves
variable {Q : Type} {R : Q → Type} {α β : Type}
theorem leaves_then {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem bind_congr_leaves {P : α → Prop} {p : Prog Q R α} {f f' : α → Prog Q R β} (hp : Leaves P p)
    (e : ∀ a, P a → f a = f' a) : p >>= f = p >>= f' := by
  induction p with
  | ret a => exact e a hp
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (hp r))
end Leaves

variable {S} (a : Rho × Mat) {α β : Type}
/-- Once the key is fixed it stays fixed, and the two signers take the same steps. -/
theorem step_keeps_some (x : Move S.X S.Off) {st : State S} (ht : st.t ≠ none) :
    Leaves (fun y => y.2.t ≠ none) (step S a x st) := by
  cases x with
  | hash x => exact fun _ => ht
  | key r o => rw [step]; split <;> first | contradiction | exact ht
  | «open» k msg g o =>
    rw [step]; split
    · split_ifs
      · exact leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ => ht
      · exact ht
    · exact ht
  | answer k => rw [step]; split <;> [split_ifs; skip] <;> exact ht
theorem serve_late_of_some (A : Prog (Move S.X S.Off) Move.Reply α) {st : State S} (ht : st.t ≠ none) :
    A.serve (lateStep S a) st = A.serve (step S a) st := by
  induction A generalizing st with
  | ret x => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b ht)
  | ask x k ih =>
    have e : lateStep S a x st = step S a x st := by cases x <;> first | rfl | exact if_neg ht
    rw [Prog.serve, Prog.serve, e]
    exact bind_congr_leaves (step_keeps_some a x ht) fun y hy => ih y.1 hy
/-- Before the key is fixed, a step other than the key's request reads no share and keeps the state. -/
theorem step_early {x : Move S.X S.Off} (hx : ∀ r o, x ≠ .key r o) (r : ZMod 512) :
    ∃ q : Prg x.Reply, ∀ s, step S a x ⟨s, none, r, fun _ => none⟩ = q >>= fun y => pure (y, ⟨s, none, r, fun _ => none⟩) := by
  cases x with
  | hash x => exact ⟨call x, fun _ => rfl⟩
  | key r o => exact absurd rfl (hx r o)
  | «open» k msg g o => exact ⟨pure none, fun _ => rfl⟩
  | answer k => exact ⟨pure none, fun _ => rfl⟩
theorem late_same (A : Prog (Move S.X S.Off) Move.Reply α) (r : ZMod 512) (s₀ : Pair)
    (last : α → Option (Vec 8 Fq) → (ℕ → Option Session) → Prg β) :
    Same (sample S.share >>= fun s => A.serve (step S a) ⟨s, none, r, fun _ => none⟩ >>= fun y => last y.1 y.2.t y.2.sessions)
      (A.serve (lateStep S a) ⟨s₀, none, r, fun _ => none⟩ >>= fun y => last y.1 y.2.t y.2.sessions) := by
  induction A with
  | ret x => exact Same.sample_const S.share (last x none fun _ => none)
  | draw l k ih =>
    exact (Same.sample_comm S.share (sample l) fun s b => (k b).serve (step S a) ⟨s, none, r, fun _ => none⟩ >>= fun y =>
      last y.1 y.2.t y.2.sessions).trans (Same.right (sample l) ih)
  | ask x k ih =>
    by_cases hx : ∃ r o, x = .key r o
    · obtain ⟨r', o, rfl⟩ := hx
      refine Same.right (sample S.share) fun s => .of_eq (congrArg (· >>= _) ?_)
      exact (serve_late_of_some a (k _) (Option.some_ne_none _)).symm
    · have hx' : ∀ r o, x ≠ .key r o := fun r o c => hx ⟨r, o, c⟩
      obtain ⟨q, e⟩ := step_early a hx' r
      have e' : lateStep S a x ⟨s₀, none, r, fun _ => none⟩ = step S a x ⟨s₀, none, r, fun _ => none⟩ := by
        cases x <;> first | rfl | exact absurd rfl (hx' _ _)
      simp only [Prog.serve, ← bind_def, e', e, bind_assoc, pure_bind]
      exact (Same.sample_comm S.share q fun s y => (k y).serve (step S a) ⟨s, none, r, fun _ => none⟩ >>= fun y =>
        last y.1 y.2.t y.2.sessions).trans (Same.right q ih)
/-- The share drawn at the key's request gives the chance of the game. -/
theorem chance_late (𝒜 : Adversary S) : chance S 𝒜 = Pr (lateGame S 𝒜) :=
  (rom_pr _).symm.trans ((Same.pr (Same.right (sample (unif (Rho × Mat))) fun a =>
    late_same a (𝒜 a) 0 0 fun out t ss => winsWith S call a out t ss) World.rom.env).trans (rom_pr _))
end ShortLived
