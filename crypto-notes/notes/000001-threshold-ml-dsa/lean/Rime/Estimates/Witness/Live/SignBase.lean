import Common.Tools.Challenge
import Rime.Estimates.Witness.Live.Spec
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.SignRuns
noncomputable section
namespace Rime.Estimates.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Rime.Live (Goes onGame)
variable {I Q Z α σ ι Req N Link : Type} {R : Q → Type} {V : Z → Type} {Rep : Req → Type}
theorem script_eq : ∀ l : Play R, script l = Rime.Live.script l
  | [] => rfl
  | c :: l => by rw [script, Rime.Live.script, script_eq l]
theorem plays_of (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (hg : ∀ z, g z ∈ (Γ.ν z).support) {y s l}
    (h₀ : y ∈ (fixed (onGame g) (Γ.first ())).support) (h : Goes (onGame g) Γ.host y.2 l s) : Plays Γ l := by
  rw [Plays, script_eq]; exact Rime.Live.plays_of Γ g hg h₀ h

theorem ends_of (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (hg : ∀ z, g z ∈ (Γ.ν z).support) {y s l}
    (h₀ : y ∈ (fixed (onGame g) (Γ.first ())).support) (h : Goes (onGame g) Γ.host y.2 l s) : Ends Γ l s := by
  rw [Ends, script_eq]; exact Rime.Live.mem_aside Γ.ν g hg _ _ (Rime.Live.mem_bind h₀ h.mem)

structure Move (ι N : Type) (Rep : Req → Type) where (i : ι) (x : Req) (r : Option (Rep x)) (n : List N)
abbrev Steps (ι N Link : Type) (Rep : Req → Type) := ι → (x : Req) → Link → PMF (Option (Rep x) × Link × List N)
inductive Runs (st : Steps ι N Link Rep) : (ι → Link) → List (Move ι N Rep) → (ι → Link) → Prop
  | nil (L) : Runs st L [] L
  | cons {L L' l i x r k n} : (r, k, n) ∈ (st i x (L i)).support → n.length ≤ 2 →
      Runs st (update L i k) l L' → Runs st L (⟨i, x, r, n⟩ :: l) L'
variable {st : Steps ι N Link Rep}
theorem Runs.append {L L' L'' l l'} (h : Runs st L l L') (h' : Runs st L' l' L'') : Runs st L (l ++ l') L'' := by
  induction h with
  | nil _ => exact h'
  | cons h₁ h₂ _ ih => exact .cons h₁ h₂ (ih h')
theorem Runs.phase (ms : List ι) (n : ms.Nodup) (L k : ι → Link) (x : ι → Req) (r : ∀ i, Option (Rep (x i)))
    (o : ι → List N) (h : ∀ i ∈ ms, (r i, k i, o i) ∈ (st i (x i) (L i)).support ∧ (o i).length ≤ 2) :
    ∃ L', Runs st L (ms.map fun i => ⟨i, x i, r i, o i⟩) L' ∧ (∀ i ∈ ms, L' i = k i) ∧ ∀ i ∉ ms, L' i = L i := by
  induction ms generalizing L with
  | nil => exact ⟨L, .nil L, by simp, fun _ _ => rfl⟩
  | cons i ms ih =>
    obtain ⟨hi, n⟩ := List.nodup_cons.1 n
    have ne (j) (hj : j ∈ ms) : j ≠ i := fun e => hi (e ▸ hj)
    obtain ⟨L', r', a', b'⟩ := ih n (update L i (k i)) fun j hj => by
      rw [update_of_ne (ne j hj)]; exact h j (List.mem_cons_of_mem _ hj)
    refine ⟨L', .cons (h i List.mem_cons_self).1 (h i List.mem_cons_self).2 r', fun j hj => ?_, fun j hj => ?_⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · rw [b' _ hi, update_self]
      · exact a' j hj
    · rw [List.mem_cons, not_or] at hj; rw [b' j hj.2, update_of_ne hj.1]
theorem Runs.goes {tb : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)} (e : Move ι N Rep → (x : Q) × R x)
    (ok : ι → Prop) (At : σ → (ι → Link) → ℕ → Prop)
    (one : ∀ s L m i x r k n, At s L m → m < 99 → ok i → (r, k, n) ∈ (st i x (L i)).support → n.length ≤ 2 →
      ∃ s', ((e ⟨i, x, r, n⟩).2, s') ∈ (fixed tb (h (e ⟨i, x, r, n⟩).1 s)).support ∧ At s' (update L i k) (m + 2))
    {L l L'} (run : Runs st L l L') (hi : ∀ y ∈ l, ok y.i) {s m} (a : At s L m) (hm : m + 2 * l.length < 99) :
    ∃ s' m', Goes tb h s (l.map e) s' ∧ At s' L' m' := by
  induction run generalizing s m with
  | nil L => exact ⟨s, m, .nil _, a⟩
  | @cons L L' l i x r k n h₁ h₂ _ ih =>
    rw [List.length_cons] at hm
    obtain ⟨s', p, a'⟩ := one s L m i x r k n a (by omega) (hi _ List.mem_cons_self) h₁ h₂
    obtain ⟨s'', m', go, a''⟩ := ih (fun y hy => hi y (List.mem_cons_of_mem _ hy)) a' (by omega)
    exact ⟨s'', m', .cons p go, a''⟩
def Wide {n : ℕ} (W : World n) : Prop := 99 ≤ W.qOff ∧ 99 ≤ W.qC ∧ 99 ≤ W.qS
theorem Wide.room {G : Setting} (w : Wide G.W) (log : List (Dig × Party G × Note G)) (gid : Dig) (h : log.length < 99) :
    Rime.room log gid = Rime.Live.Sign.free :=
  Rime.Live.Sign.room_free _ _ (h.trans_le w.1) (h.trans_le w.2.1) (h.trans_le w.2.2)

def Coins (ρ : Row) : Prop := ∃ b ∈ List.range 65, ρ.lnMZ + 4352 * (49 * 2 ^ ρ.nb) ^ 2 < 2 ^ b ∧
  ∀ j ∈ List.range b, (0 : ℤ) < (powers ρ.Z 64 192).getD j 0
instance (ρ : Row) : Decidable (Coins ρ) := by unfold Coins; infer_instance
theorem energy_le (o : Out) (nb : ℕ) (x : Pair) (h : (∀ i, -2 ^ nb ≤ x.1 i ∧ x.1 i < 2 ^ nb) ∧ ∀ i, -2 ^ nb ≤ x.2 i ∧ x.2 i < 2 ^ nb) :
    energy (sampleInBall o) x ≤ 4352 * (49 * 2 ^ nb) ^ 2 := by
  have w {n : ℕ} (v : Vec n ℤ) (hv : ∀ i, -2 ^ nb ≤ v i ∧ v i < 2 ^ nb) :
      ∑ i, scale (sampleInBall o) v i ^ 2 ≤ (n * 256 : ℕ) * (49 * 2 ^ nb) ^ 2 := by
    refine (sum_le_card_nsmul _ _ ((49 * 2 ^ nb) ^ 2) fun i _ => ?_).trans (by simp)
    exact sq_le_sq' (abs_le.1 (abs_scale_challenge o v _ (fun i => abs_le.2 ⟨(hv i).1, (hv i).2.le⟩) i)).1
      (abs_le.1 (abs_scale_challenge o v _ (fun i => abs_le.2 ⟨(hv i).1, (hv i).2.le⟩) i)).2
  have a := w x.1 h.1; have b := w x.2 h.2
  rw [energy]; push_cast at a b; linarith
theorem accept_rest {ρ : Row} (h : Coins ρ) (o : Out) (x : Pair) (k : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off x = true) :
    accept ρ.Z ρ.L ρ.lnMZ (sampleInBall o) x 0 0 = true := by
  obtain ⟨b, -, h₁, h₂⟩ := h
  have e := energy_le o ρ.nb x (of_decide_eq_true (Bool.and_eq_true_iff.1 k).1)
  have c : cross (sampleInBall o) x 0 = 0 := by simp [cross, dot]
  have z : le (0 : B 8) = 0 := by simp [le]
  simp only [accept, c, mul_zero, zero_add, Pi.zero_apply, z, Bool.or_eq_true, decide_eq_true_eq]
  refine .inr fun j hj => h₂ j (List.mem_range.2 (not_le.1 fun hb => ?_))
  have : (energy (sampleInBall o) x + ρ.lnMZ).toNat < 2 ^ j.val := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right two_pos hb)
    have h₁ : ((ρ.lnMZ + 4352 * (49 * 2 ^ ρ.nb) ^ 2 : ℕ) : ℤ) < (2 ^ b : ℕ) := by exact_mod_cast h₁
    push_cast at h₁
    rw [Int.toNat_lt' (by positivity)]; push_cast; linarith
  rw [Nat.testBit_lt_two_pow this] at hj; cases hj
end Rime.Estimates.Live.Sign
