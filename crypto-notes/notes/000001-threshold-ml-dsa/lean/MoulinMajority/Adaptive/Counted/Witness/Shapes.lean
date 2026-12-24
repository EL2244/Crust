import MoulinMajority.Adaptive.Counted.Witness.Base
import MoulinMajority.Adaptive.Counted.Witness.Codes
/-! # Sizes of codes, and the shapes of circuits -/
noncomputable section
set_option exponentiation.threshold 1100
set_option maxRecDepth 20000
namespace MoulinMajority.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost Cost.Val Cost.Circuit Cost.Met
open Cost.Data (code)
open MoulinMajority.Adaptive.Witness.Won (leaves_bind leaves_map)
open MoulinMajority.Counted.Forgery.Witness (string_holds lends_hash)
variable {G : Setup}

theorem pair_size {α β : Type} [Data α] [Data β] (a : α) (b : β) : (code (a, b)).size = (code a).size + (code b).size + 1 := rfl
theorem nat_size {n k : ℕ} (h : n < 2 ^ k) : (code n).size ≤ k + 1 := Nat.succ_le_succ (Nat.size_le.2 h)
theorem fp_lt (x : Moulin.Fp) : x.val < 2 ^ 44 := (ZMod.val_lt x).trans (by norm_num [Moulin.P])
theorem sig_size (σ : Sig) : (code σ).size ≤ 8 * σ.ct.length + 36614 := by
  have z := fun_size' σ.z fun _ => fq_size' _
  have h := fun_size' (b := 2) σ.h fun i => by cases σ.h i <;> decide
  show (code σ.ct).size + ((code σ.z).size + (code σ.h).size + 1) + 1 ≤ _
  rw [bytes_size']; omega
theorem small_size {n : ℕ} (v : Fin n → ℤ) (h : size v ≤ 4) : (code v).size ≤ n * 8 + 1 := fun_size' (b := 7) v fun i => by
  have a := nat_size (k := 3) (((le_sup (f := fun i => (v i).natAbs) (mem_univ i)).trans h).trans_lt (by norm_num))
  have b : (if v i < 0 then 1 else 0 : ℕ).size ≤ 1 := by split_ifs <;> decide
  change (v i).natAbs.size + 1 ≤ _ at a
  show (if v i < 0 then 1 else 0 : ℕ).size + 1 + ((v i).natAbs.size + 1) + 1 ≤ 7
  omega
theorem leaves_first {Q α : Type} {R : Q → Type} {P : Option α → Prop} {p : Prog Q R (Option α)} (h0 : P none) (h : Leaves P p) :
    ∀ n, Leaves P (firstSome p n)
  | 0 => h0
  | n + 1 => leaves_bind (fun | none, _ => leaves_first h0 h n | some _, a => a) p h
theorem sizes : Sizes := by
  refine ⟨fun i => ?_, out_size', fun L a s m _ _ => leaves_first (by decide) (fun _ o _ => ?_) L, fun no hno => ?_⟩
  · have := mat_size' i.1.2; have := vec_size' i.2; have := bytes_size' (List.ofFn i.1.1)
    rw [List.length_ofFn] at this
    show (code (List.ofFn i.1.1 : Bytes)).size + (code i.1.2).size + 1 + (code i.2).size + 1 ≤ _; omega
  · show (code (ite _ _ _ : Option Sig)).size ≤ _
    split_ifs
    · refine (Nat.add_le_add_right (Nat.add_le_add_left (sig_size _) _) 1).trans ?_
      have : (take 48 o).length ≤ 48 := List.length_take_le _ _
      show Nat.size 1 + 1 + (8 * (take 48 o).length + _) + 1 ≤ _
      rw [Nat.size_one]; omega
    · decide
  have n := nat_size hno
  have t (k : ℕ) (h : k < 4) := nat_size (k := 2) h
  refine ⟨fun m σ h => ?_, fun s h => ?_, fun v => ?_, fun v => ?_⟩
  · have := sig_size σ; have := t 0 (by decide)
    show (code (0, no, m, σ)).size ≤ _
    simp only [pair_size]; omega
  · have := small_size _ h.1; have := small_size _ h.2; have := t 1 (by decide)
    show (code (1, no, s.1, s.2)).size ≤ _
    simp only [pair_size]; omega
  · have := fun_size' v.1 fun _ => nat_size (fp_lt _); have := fun_size' v.2 fun _ => nat_size (fp_lt _); have := t 2 (by decide)
    show (code (2, no, v.1, v.2)).size ≤ _
    simp only [pair_size]; omega
  · have := fun_size' v fun _ => fq_size' _; have := t 3 (by decide)
    show (code (3, no, v)).size ≤ _
    simp only [pair_size]; omega

theorem bytes_hold {n : ℕ} (r : Fin n → Fin 256) : (Shape.bits (8 * n + 1)).Holds (code r) :=
  bits_iff'.2 (Nat.le_of_succ_le_succ ((bytes_size' (List.ofFn r)).le.trans (by rw [List.length_ofFn])))
theorem sites : Sites := fun _ _ =>
  ⟨fun _ h => ⟨rfl, string_holds h⟩, fun r h => ⟨rfl, string_holds (y := List.ofFn r) (by rw [List.length_ofFn]; exact h)⟩,
    fun sid ω i => ⟨rfl, bytes_hold sid, rows_holds ω fun _ => bits_iff'.2 (Nat.size_le.2 (fp_lt _)),
      bits_iff'.2 (Nat.size_le.2 (i.2.trans (by norm_num)))⟩⟩
theorem answers : Answers := ⟨fun | 0 => .bits 2049 | 1 => Circuit.answer 0 1 | _ => .bits 10241, fun | 0, _ | 1, _ | _ + 2, _ => rfl, fun _ z hz => by
  cases z with
  | h y => exact fun r => out_holds (ρ := 0) r
  | a rho => exact fun r => matrix_holds (ρ := 0) r
  | tie => exact fun r => bytes_hold (n := 1280) r
  | _ => simp [Call.isOra, Call.kind] at hz⟩
theorem lends : Lends := fun G D S y => by
  have F : (MoulinMajority.Counted.Forgery.lends true).Fits Hash (library G D S y) (2 ^ 14) := ⟨fun t u e x hx r _ => lends_hash t u e x hx r,
    fun j t u e v hv w hw => MoulinMajority.Counted.Forgery.Witness.lends_laws (MoulinMajority.Counted.Witness.trioKit 0 0 0 0 0 ∅ 0) D y true j t u e v hv w
      (by match j with | 0 | 1 | 2 | 3 | 4 | _ + 5 => exact hw)⟩
  exact ⟨F, fun _ _ _ _ _ _ h hv => lay_sound F h hv⟩
theorem gives : Gives := MoulinMajority.Counted.Forgery.Witness.gives
end MoulinMajority.Adaptive.Counted.Witness
