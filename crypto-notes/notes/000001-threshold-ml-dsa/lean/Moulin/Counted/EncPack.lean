import Moulin.Counted.BytesGame
import Moulin.Counted.BytesPack
import Moulin.Counted.MathBase
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace Cost.Enc
open Classical Shared.Games Shared.GamesMoulin Cost.Val
open Cost.Data (code)
open Shared.GamesMoulin.Groups (le)
variable {E : Library} {v : Val} {c : Code} {a m n : ℕ}

theorem short {y : Bytes} (h : Ev E v y (sized a) c m) (e : 8 * y.length + 2 ≤ n) : Ev E v y (sized n) c m :=
  h.as fun _ t => sized_pack.2 ⟨t.1, e⟩
theorem wide' {k : ℕ} (n : ℕ) (h : Ev E v k (sized a) c m) : Ev E v (le n k) (sized (8 * n + 2))
    (ap .add (ap .low c (.num (8 * n))) (ap .shl (.num 1) (.num (8 * n)))) (m + 2 * a + 4 * wd (8 * n) + 16 * n + 20) := by
  have h0 := (inferInstance : Ev E v (lit (8 * n)) _ _ _)
  have h1 := h.low h0; have h2 := (ev_num 1 2).shl (d := 8 * n) h0 le_rfl
  have h3 := (inferInstance : Ev E v (k % 2 ^ lit (8 * n) + 1 * 2 ^ lit (8 * n)) _ _ _)
  refine (h3.as fun _ t => sized_pack.2 ⟨?_, (congrArg (8 * · + 2) (length_le' n k)).le⟩).le (by omega)
  rw [t.1]; exact congrArg num (by rw [pack_eq, body_le', length_le', one_mul]; rfl)
instance {b : ℕ} {f : Fin n → ℕ} [h : Ev E v (stack' b f) (sized a) c m] : Ev E v (bitPack b f) (sized (8 * (n * b / 8) + 2))
    (ap .add (ap .low c (.num (8 * (n * b / 8)))) (ap .shl (.num 1) (.num (8 * (n * b / 8)))))
    (m + 2 * a + 4 * wd (8 * (n * b / 8)) + 16 * (n * b / 8) + 20) := wide' _ h
theorem length_pack' (b : ℕ) (f : Fin n → ℕ) : (bitPack b f).length = n * b / 8 := by simp [bitPack]
theorem w1 : Made (2 ^ 12) fun c => ∀ E (x : Vec 6 (ZMod 16)) w, w1vec x w → Ev E w (w1Encode x) (sized 6146) c (2 ^ 28) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact (short (by (rewrite [w1Encode_fun]; beta_reduce); infer_instance) (by rw [w1Encode_form, length_pack'])).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem pk : Made (2 ^ 12) fun c => ∀ E (x : PK) w, pkey x w → Ev E w x.encode (sized 15618) c (2 ^ 28) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact (short (by (rewrite [PK.encode_fun]; beta_reduce); infer_instance) (by simp [PK.encode_form, length_pack'])).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end Cost.Enc
