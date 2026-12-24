import MoulinMajority.Sealed.OnBytes.Tables.Plan
import MoulinMajority.Proof.ByteSwap
/-! # Values as prefixes of strings -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type}

variable {N : Setting G V} {x : Point G} {f : Fun} {k : ℕ}
def sizeOf' : Fun → ℕ | .hash _ => 64 | _ => 2 ^ 25
def Point.len : Point G → ℕ
  | .keyed _ (.echo ..) => 32 | .keyed _ (.mark ..) => 48 | .seeds .. => 4096 | .bindKey .. | .bindSeed .. => 192
  | .cover .. | .audit .. => 2 ^ 25 | .streams .. | .dither .. => 0 | _ => 64
theorem bytes_of (u : ℕ → Fin 256) (h : k < sizeOf' f) : bytesOf f (ofBytes f u) k = u k := by cases f <;> exact dif_pos h
theorem of_bytes (w : f.Ans) : ofBytes f (bytesOf f w) = w := by cases f <;> exact funext fun k => dif_pos k.2
theorem of_congr {u u' : ℕ → Fin 256} (h : ∀ k < sizeOf' f, u k = u' k) : ofBytes f u = ofBytes f u' := by cases f <;> exact funext fun k => h k k.2
theorem size_le (f : Fun) : sizeOf' f ≤ 2 ^ 25 := by cases f <;> simp [sizeOf']
theorem ofFn_at {n : ℕ} (y : Fin n → Fin 256) (k : ℕ) : (List.ofFn y)[k]? = if h : k < n then some (y ⟨k, h⟩) else none := List.getElem?_ofFn ..
theorem fixes_none (y : x.Ans) (h : x.len ≤ k) (hk : k < 2 ^ 25) : x.fixes y k = none := by
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | rfl | exact absurd hk (not_lt.2 h) | exact if_neg (not_lt.2 h) | exact (ofFn_at ..).trans (dif_neg (not_lt.2 h))
theorem fixes_cut (u : ℕ → Fin 256) (h : k < x.len) : x.fixes (x.cut u) k = some (u k) := by
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  case seeds =>
    have h : k < 4096 := h
    refine (if_pos h).trans (congrArg some ?_)
    simp only [Point.cut, nth, dif_pos (show k / 64 < 64 by omega), dif_pos (show k % 64 < 64 by omega), Nat.div_add_mod]
  case cover | audit => exact congrArg some (dif_pos h)
  case streams | dither => exact absurd h (Nat.not_lt_zero _)
  all_goals exact (ofFn_at ..).trans (dif_pos h)
theorem cut_fixes (y : x.Ans) {u : ℕ → Fin 256} (pos : x.len ≠ 0) (h : ∀ k < x.len, ∀ v, x.fixes y k = some v → u k = v) : x.cut u = y := by
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  case seeds =>
    funext c k
    have lt : 64 * c.1 + k.1 < 4096 := by omega
    refine h _ lt _ ((if_pos lt).trans (congrArg some ?_))
    rw [show (64 * c.1 + k.1) / 64 = c.1 by omega, show (64 * c.1 + k.1) % 64 = k.1 by omega]
    simp only [nth, dif_pos c.2, dif_pos k.2]
  case cover | audit => exact funext fun k => h k k.2 _ (congrArg some (dif_pos k.2))
  case streams | dither => exact absurd rfl pos
  all_goals exact funext fun k => h k k.2 _ ((ofFn_at ..).trans (dif_pos k.2))
theorem len_le (h : N.input x = some f) : x.len ≠ 0 ∧ x.len ≤ sizeOf' f := by
  rcases x with (_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, _, _ | _⟩ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals simp only [Setting.input] at h
  all_goals first | (split_ifs at h; cases h; exact ⟨by simp [Point.len], by simp [Point.len, sizeOf', hashIn, xofIn, prfIn]⟩) | cases h
theorem stream_form {rk : Dig} {a b : Party G} {u h} (e : streamIn rk a b u h = some f) : ∃ l y, f = .g l y := by
  obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨_, _, rfl⟩
end MoulinMajority.Sealed.OnBytes
