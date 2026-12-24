import Cost.Proof.Forward
import Cost.Proof.FastScale
/-! # The verifier of ML-DSA-65 as code, with its calls of the hash -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Ladder
open Classical Common Val Cost.Mldsa Finset
open Data (code)
variable {O : Oracles} {v : Val} {c c' : Code} {m m' : ℕ}

/-- A toll is at most fix + slope n. -/
def Oracles.fix (O : Oracles) : ℕ := O.g * (O.ρ / 1088 + 1)
def Oracles.slope (O : Oracles) : ℕ := O.g / 1088 + 1
theorem Oracles.toll_le (O : Oracles) (n : ℕ) : O.toll n ≤ O.fix + O.slope * n := by
  have h : O.g * (n / 1088) ≤ O.slope * n :=
    calc O.g * (n / 1088) ≤ O.slope * 1088 * (n / 1088) := Nat.mul_le_mul_right _ (by unfold Oracles.slope; omega)
      _ = O.slope * (n / 1088 * 1088) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  unfold Oracles.toll Oracles.fix
  rw [Nat.add_assoc, Nat.mul_add]; omega
theorem Oracles.slope_le (O : Oracles) (n : ℕ) : O.slope * n ≤ O.g * (n / 1088 + 1) + n := by
  have h : O.g / 1088 * n ≤ O.g * (n / 1088 + 1) :=
    calc O.g / 1088 * n ≤ O.g / 1088 * (1088 * (n / 1088 + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = O.g / 1088 * 1088 * (n / 1088 + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  unfold Oracles.slope
  rw [Nat.add_mul]; omega
instance hash_ex {y : Bytes} {b : ℕ} [h : Ev O.library v y (sized b) c m] : Ex O.library 0 O.port v (O.hash y) out256
    (.comp .ask (.pair (.num 0) c)) (m + b + O.fix + O.slope * b + 2 * O.slope + 7) := by
  obtain ⟨w, n, h1, h2, h3⟩ := h.out
  have e : O.port.fee (Sum.inl y) = O.toll (w.size + 2) := by
    rw [h2.1]; exact congrArg O.toll (show 1 + (code y).size + 1 = _ by omega)
  have t := O.toll_le (w.size + 2); have s := Nat.mul_le_mul_left O.slope h2.2
  refine ⟨?_⟩
  simp only [run, h1]
  refine Sim.ask (J := O.port) (x := Sum.inl y) (congrArg (fun u => Sum.inl (pair (num 0) u)) h2.1) fun o u hu =>
    Sim.ret ⟨⟨hu, by rw [show u = code (α := Out) o from hu]; exact (out_size o).le⟩, ?_⟩
  have := h2.2
  rw [e]; rw [Nat.mul_add] at t
  simp only [Val.size, Nat.size_zero]; omega
theorem size_log (n : ℕ) : Nat.size n = if n = 0 then 0 else Nat.log 2 n + 1 := by
  split_ifs with h
  · simp [h]
  · exact le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two n)) (Nat.lt_size.2 (Nat.pow_log_le_self 2 h))
theorem wd_le (B : ℕ) : wd B ≤ B + 1 := wd_eq B ▸ Nat.succ_le_succ (Nat.size_le.2 B.lt_two_pow_self)
theorem recompute_made : Made 17000 fun c => ∀ (O : Oracles) (B : ℕ) (k : PK) (msg : Bytes) (g : Sig) w,
    both pkey (both (sized B) (sigOf B)) (k, msg, g) w → Ex O.library 0 O.port w (recompute O.hash k msg g)
      (both (sized 514) (both w1vec ball)) c (438000000 + 3 * O.fix + 16200 * O.slope + 12 * B + 2 * (O.slope * B)) := by
  apply Exists.intro
  refine ⟨fun O B k msg g w p => ?_, ?_⟩
  · exact (Ex.once (x := (k, msg, g)) (fun z => recompute O.hash z.1 z.2.1 z.2.2) (ev_id p) fun z => by
      unfold recompute digest take; infer_instance).mono (fun _ _ => id)
      (by norm_num [wd_eq, size_log, Nat.mul_add, Nat.add_mul, Steps.appSteps]; omega)
  · exact Sized.out.trans (by decide +kernel)
instance {B : ℕ} {k : PK} {msg : Bytes} {g : Sig} {r} [h : Ev O.library v (k, msg, g) r c m] [s : Sub r (both pkey (both (sized B) (sigOf B)))] :
    Ex O.library 0 O.port v (recompute O.hash k msg g) (both (sized 514) (both w1vec ball)) (.comp recompute_made.code c)
      (m + (438000000 + 3 * O.fix + 16200 * O.slope + 12 * B + 2 * (O.slope * B)) + 1) :=
  Ex.from h fun w q => recompute_made.spec O B k msg g w (s.out _ _ q)
theorem accepts_made (ω : ℕ) (hω : ω ≤ 1536) : Made 23000 fun c => ∀ (O : Oracles) (B : ℕ) (k : PK) (msg : Bytes) (g : Sig) w,
    both pkey (both (sized B) (sigOf B)) (k, msg, g) w → Ex O.library 0 O.port w (accepts O.hash ω k msg g)
      (sized 2) c (447000000 + 4 * O.fix + 23000 * O.slope + 20 * B + 2 * (O.slope * B)) := by
  have : Fixed ω := ⟨⟩
  have s : ω.size ≤ 11 := Nat.size_le.2 (by omega)
  have s' : wd ω ≤ 12 := wd_eq ω ▸ Nat.succ_le_succ s
  apply Exists.intro
  refine ⟨fun O B k msg g w p => ?_, ?_⟩
  · exact (Ex.once (x := (k, msg, g)) (fun z => accepts O.hash ω z.1 z.2.1 z.2.2) (ev_id p) fun z => by
      unfold accepts verify take weight; infer_instance).mono (fun _ _ => id)
      (by generalize wd ω = j at s' ⊢; norm_num [wd_eq, size_log, Nat.mul_add, Nat.add_mul]; omega)
  · exact Sized.out.trans (by generalize ω.size = j at s ⊢; norm_num [wd_eq, size_log]; omega)
end Cost.Ladder
