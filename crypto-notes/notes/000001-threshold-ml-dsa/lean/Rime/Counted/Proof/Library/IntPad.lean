import Cost.Proof.IntRing
import Rime.Counted.Proof.Library.BytesGame
import Rime.Counted.Proof.Library.IntTop
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 100000
namespace Cost
open Classical Shared.Games Cost.Val
open Cost.Data (code)
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n t : ℕ}

instance : Fact (23 ≤ 23) := ⟨le_rfl⟩

theorem centred5 : Made 200 fun c => ∀ E (x : Vec 5 Fq) w, vec 5 x w → Ev E w (centred x) (table (sized 26)) c 400000 :=
  ⟨_, fun E x w p => have : Has _ x w := ⟨p⟩; Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Vec 5 Fq} {r} [h : Ev E v x r c m] [s : Sub r (vec 5)] :
    Ev E v (centred x) (table (sized 26)) (.comp centred5.code c) (m + 400000 + 1) :=
  h.comp fun w p => centred5.spec E x w (s.out _ _ p)
theorem modq5 : Made 260 fun c => ∀ a E (x : Vec 5 ℤ) w, table (sized a) x w → Ev E w (modq x) (vec 5) c (1100000 + 30720 * a) :=
  ⟨_, fun a E x w p => have : Has _ x w := ⟨p⟩
    Ev.mono (r := table (sized _)) inferInstance (fun _ z i => ⟨(z i).1, (z i).2.trans (by omega)⟩)
      (by simp only [wd_eq, sz, sz', Nat.reduceMul]; omega), Sized.out.trans (by decide +kernel)⟩
instance {x : Vec 5 ℤ} [h : Ev E v x (table (sized a)) c m] :
    Ev E v (modq x) (vec 5) (.comp modq5.code c) (m + (1100000 + 30720 * a) + 1) := h.comp (modq5.spec a E x)
end Cost
