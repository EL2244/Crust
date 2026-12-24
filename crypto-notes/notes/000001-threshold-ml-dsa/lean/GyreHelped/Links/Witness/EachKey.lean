import GyreHelped.Links.Witness.Signs
/-! # A signature on real links for each key

For each draw of the key and each KEM that does not always fail, the fixed relay of `signs` ends in the real game with a
positive chance in an accepted signature on its message under that key, with the message signed (from `exists_meets`,
`exists_passing`, `signs` and `chance_pos_of`). No size of the chance is claimed. -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Links.Witness
open Classical Function Common Common.Channels GyreHelped.Engine
open Finset hiding image
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-- **Witness: a signature under each key.** With no corrupt party, under the design's rules on sizes, for each draw of the key
and each KEM whose failure is below one, the relay of `signs` ends on real links with a positive chance in a state whose key is
that draw's, with its message signed and an output that the stock verifier accepts under that key. -/
theorem each_key (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (cap : Cap p) (hS : 0 < cap.runs) (r : Run p) (t : TaskNo p)
    (T : Finset (Fin p.N)) (level : ℕ) (senders : Finset (Fin p.M)) (l : Fin p.κ) (msg : Bytes) (w : Engine.Witness.Own p L) (h0 : 0 < t.val)
    (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hM : p.M + p.N ≤ cap.n) (hd : sl.d ≤ 32) (ht : t.val = 1)
    (hT : #T = p.T) (hl : level ∈ p.levels) (hs : p.D₀ + p.h + level - 1 < #senders) (hs' : p.M + p.h < 2 * #senders)
    (hκ : κ.failure < 1) (ω₀ : Table p L) (k : Gyre.Circuit.KeyDraw) :
    0 < Kem.chance (net p L).host false (Net.onKem cap.runs fun keys =>
      aside In.law ((served cap.n H E sl (relaySigner (κ := κ) H E sl r t T level senders l msg) keys).via wired) >>= fun y =>
      pure (y.2.keyOf E r = ((k.2.2, E k.2.2), image (E k.2.2) k.key) ∧ y.1.2.1 = msg ∧ y.2.Signed r msg ∧
        accepts (LowerBounds.Exact.fixedHash H) 55 (.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)) msg y.1.2.2 = pure True)) := by
  obtain ⟨a, b⟩ := exists_meets L r hp hC (κ := κ) (⟨0, hS⟩ : Fin cap.runs)
  obtain ⟨z, hz, ho⟩ := b hκ
  obtain ⟨ω, d, σ, -, hF, hP⟩ := exists_passing H E sl t l msg w h0 hp ht (hS := hS) (a (flat z ω₀ r (.inr ())) (ho _ rfl)) ω₀ k 0 0 0
  obtain ⟨pl, out, acc⟩ := signs hp hC hM hd ht hT hl hs hs' _ hF k _ σ hP
  refine chance_pos_of (C := (flat z ω₀ r (.inr ())).dealing r ω d) (hz := hz)
    (y := (atEnd H E sl cap r t T level senders l msg ((flat z ω₀ r (.inr ())).dealing r ω d)).1)
    (u := (atEnd H E sl cap r t T level senders l msg ((flat z ω₀ r (.inr ())).dealing r ω d)).2) (hu := rfl) (hf := rfl)
    (hP := ⟨pl.2.2.2.2.1, by rw [out], pl.2.2.2.2.2.2.1, by rw [out]; exact acc⟩)
end GyreHelped.Links.Witness
