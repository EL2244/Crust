import Ogive.Witness.Runs.Statement
/-! # Two of three with a helper, on the samplers of the specification

The run of Witness/Runs at row 1, in the setting of Theorem 1 in numbers: three parties, two approvers, the cap 2^70, and pieces, nonces, noise, counts, kits, pads and
shifts from the programs of the specification on uniform bytes. The chance is positive and no more: the proof takes a zero matrix and bytes that give zero pieces and nonces. -/
noncomputable section
namespace Ogive.Witness.Runs
open Classical Function Common Three
open Finset hiding image
variable {f : Form} {Γ : Setting}

/-- The coordinator stages, where the lists name the approvers ap. -/
def helped (ap : Finset Γ.Party) (S : Three.Seats Γ) (K s n : ℕ) : Three.Adversary Γ := fun a => Lead.done do
  let t ← .mk (send (Move.deal 0))
  let (pid, l₀) ← stock S (.of a t) K; let (pid', l₁) ← stock S (.of a t) K
  let l := (l₀.zip l₁).flatMap fun x => [x.1, x.2]
  let r : Ask .three Γ := { request pid S 0 0 with approvers := ap, places := l.map fun x => (x.pid, x.j) }
  let (mu, d₁) ← hashes (Front.naming (.of a t) r l)
  let h ← each 3 fun p => .mk (send (Move.list (S p) r))
  let coin := ∑ p, h p
  let (told, word) ← stage S d₁ fun _ => .first s 0 coin
  test (word = 0 ∧ (← hashes (picks a.2 t d₁ ⟨pid, mu, l, ()⟩ coin 0 s)).length = s)
  let later (p : Fin 3) : Request Γ := .later (2 * K - s) s (told (p + 1))
  let (told, word) ← stage S d₁ later
  let y ← need (← hashes (picks a.2 t d₁ ⟨pid, mu, l, ()⟩ coin s (2 * K - s)))[n]?
  test (((List.finRange 64).find? (word · = 1)).map (·.val) = some n ∧ y.2.1.pid = pid' ∧ pid' ≠ pid)
  let z ← each 3 fun p => .mk (send (Move.release (S p) d₁ (n + 1) (told (p + 1))))
  let sealed (p : Fin 3) := ∑ l, (z l).2 p
  let m ← each 3 fun p => hashes do
    let pb ← H (.asked (← H (.asked (← H (.asked d₁ (.first s 0 coin))) (later p))) (.release (n + 1) (told (p + 1))))
    pure ((z p).1 - (← H (.mask pb (S p) (sealed p))))
  let _ ← each 3 fun p => .mk (send (Move.reclaim (S p) d₁ (sealed p)))
  let _ ← each 3 fun p => .mk (send (Move.list (S p) { r with pid := pid', places := r.places.drop (y.1 + 1), msg := [0] }))
  hashes (signature a.2 t [] d₁ coin y (Form.three.add m))

/-- A valid signature on a message that an opened list holds, and that no List asked the party i to approve. -/
def Aided (i : Γ.Party) : Goal f Γ := fun log msg => Signed log msg ∧ ∀ e ∈ log, e.r.msg = msg → i ∉ e.r.approvers
/-- **Two of three.** The party u stands at any place p and follows the protocol, and the helper stands at any place h. -/
def Helped : Prop := ∀ p h : Fin 3, ∃ r ∈ Three.rows.head?, ∃ (Γ : Setting) (S : Three.Seats Γ), Γ.At r.ρ ∧ Γ.N = 3 ∧ Γ.T = 2 ∧ Γ.Qa = 2 ^ 70 ∧ S p = Γ.u ∧
  0 < (Three.game (Aided (S h))).chance (beside (helped ((univ.image S).erase (S h)) S 3 2 1))
end Ogive.Witness.Runs
