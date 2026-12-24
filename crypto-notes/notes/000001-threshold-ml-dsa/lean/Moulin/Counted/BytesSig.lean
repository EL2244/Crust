import Moulin.Counted.ShapeRec
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
namespace Cost
open Classical Shared.Games Shared.GamesMoulin
open Cost.Val hiding put
open Cost.Data (code)
variable {E : Library} {v w : Val} {c : Code} {a b m : ℕ}

theorem size_log' (n : ℕ) : Nat.size n = if n = 0 then 0 else Nat.log 2 n + 1 := by
  split_ifs with h
  · simp [h]
  · exact le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) n)) (Nat.lt_size.2 (Nat.pow_log_le_self 2 h))
def sigParts' (s : Sig) := (s.ct, s.z, s.h)
section
variable {s : Sig}
instance {ρ} [h : Ev E v s (via' sigParts' ρ) c m] : Ev E v (sigParts' s) ρ c m := h.as fun _ => id
instance {r} [h : Ev E v (sigParts' s).1 r c m] : Ev E v s.ct r c m := h
instance {r} [h : Ev E v (sigParts' s).2.1 r c m] : Ev E v s.z r c m := h
instance {r} [h : Ev E v (sigParts' s).2.2 r c m] : Ev E v s.h r c m := h
end

end Cost
