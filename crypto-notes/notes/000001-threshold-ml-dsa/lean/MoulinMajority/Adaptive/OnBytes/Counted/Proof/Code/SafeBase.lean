-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.SafeBase`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Port
import MoulinMajority.Counted.Proof.Programs.SafeBase
namespace MoulinMajority.Adaptive.OnBytes.Code
namespace Safe
end Safe
export MoulinMajority.Counted.Programs (exact)
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.OnBytes.Code.Safe
attribute [local instance] Bad.none
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {I Q α γ I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {E : Library} {v : Val} {c c' : Code} {b m m' n s f β π : ℕ}
  {G : Setup} {k : Kit G}

section
variable {J : Port Q R} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep γ} {c'' : Code} {n' : ℕ}
end

variable [L : Lends E G k β π]
include L
theorem seats_lt : G.n < 2 ^ 256 := by have := L.caps; omega
theorem seat_sized (j : Party G) : sized 257 j (code j) :=
  ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (j.isLt.trans (seats_lt (E := E))))⟩
scoped instance {j : Party G} [h : Ev E v j (sized b) c m] : Ev E v (k.host j) (sized 257) (.comp (.box 10) c) (m + π + 7) :=
  (h.comp fun _ e => e.1 ▸ L.host j).le (by omega)
scoped instance {x : Dig} [h : Ev E v x (sized b) c m] : Ev E v (k.K.gen x) (sized (2 ^ 17)) (.comp (.box 14) c) (m + π + 1) :=
  h.comp fun _ e => e.1 ▸ L.gen x
theorem ev_enc {y : Bytes} {x : Coins} (h : Ev E v y (sized b) c m) (h' : Ev E v x (sized s) c' m') (e : b ≤ 32770) :
    Ev E v (k.K.enc y x) (sized (2 ^ 14)) (.comp (.box 15) (.pair c c')) (m + m' + 1 + π + 1) :=
  (h.two h').comp fun _ ⟨_, _, e₀, u, u'⟩ => by
    rw [e₀, u.1, u'.1]; exact L.enc y x (u.1 ▸ u.2.trans e)
theorem ev_dec {y ct : Bytes} (h : Ev E v y (sized 32770) c m) (h' : Ev E v ct (sized (2 ^ 14)) c' m') :
    Ev E v (k.K.dec y ct) (sized 258) (.comp (.box 16) (.pair c c')) (m + m' + 1 + π + 1) :=
  (h.two h').comp fun _ ⟨_, _, e₀, u, u'⟩ => by
    rw [e₀, u.1, u'.1]; exact L.dec y ct (u.1 ▸ u.2) (u'.1 ▸ u'.2)
end MoulinMajority.Adaptive.OnBytes.Code.Safe
