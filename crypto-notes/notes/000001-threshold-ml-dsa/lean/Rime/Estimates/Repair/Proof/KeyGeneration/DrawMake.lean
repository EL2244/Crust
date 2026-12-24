import Rime.Estimates.Repair.Proof.KeyGeneration.DrawMove
import Rime.Estimates.Repair.Proof.KeyGeneration.DrawZero
import Rime.Proof.Functions
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Couple
open Classical Function Shared.Games Common Finset
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
def count (μ : ℕ → Option (Party G × Key)) : ℕ := #((range G.W.qRun).filter fun m => (μ m).isSome)
def rest (μ : ℕ → Option (Party G × Key)) : ℝ≥0∞ := ((G.W.qRun ^ 2 - count μ ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 257
theorem count_make {μ : ℕ → Option (Party G × Key)} {m x} (u : μ m = none) (l : m < G.W.qRun) :
    count (update μ m (some x)) = count μ + 1 ∧ count μ < G.W.qRun := by
  have e : (range G.W.qRun).filter (fun k => (update μ m (some x) k).isSome) = insert m ((range G.W.qRun).filter fun k => (μ k).isSome) := by
    ext k; by_cases i : k = m <;> simp [i, l]
  have a : count (update μ m (some x)) = count μ + 1 := by rw [count, e, card_insert_of_notMem (by simp [u])]; rfl
  have b : count (update μ m (some x)) ≤ G.W.qRun := (card_filter_le ..).trans (card_range _).le
  omega
theorem rest_make {μ : ℕ → Option (Party G × Key)} {m x} (u : μ m = none) (l : m < G.W.qRun) :
    rest (update μ m (some x)) + (count μ : ℝ≥0∞) / 2 ^ 256 ≤ rest μ := by
  obtain ⟨a, b⟩ := count_make (x := x) u l
  have e : (count μ : ℝ≥0∞) / 2 ^ 256 = ((2 * count μ : ℕ) : ℝ≥0∞) / 2 ^ 257 := by
    rw [show (257 : ℕ) = 256 + 1 from rfl, pow_succ' (2 : ℝ≥0∞) 256]; generalize (2 : ℝ≥0∞) ^ 256 = y
    rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
  rw [e, rest, rest, a, ← ENNReal.add_div, ← Nat.cast_add]
  refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
  have : (count μ + 1) ^ 2 ≤ G.W.qRun ^ 2 := Nat.pow_le_pow_left b 2
  have : (count μ + 1) ^ 2 = count μ ^ 2 + 2 * count μ + 1 := by ring
  omega
theorem share_le {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) (f : ℕ → α) (S : Finset ℕ) (e : ∀ r, P r → ∃ m ∈ S, f m = r) :
    avg (unif α) (fun r => if P r then 1 else 0) ≤ (#S : ℝ≥0∞) / Fintype.card α := by
  simp only [avg, PMF.uniformOfFintype_apply, tsum_fintype, ← mul_sum, sum_boole]
  rw [ENNReal.div_eq_inv_mul]
  exact mul_le_mul_right (Nat.cast_le.2 ((card_le_card fun r a => mem_image.2 (e r (mem_filter.1 a).2)).trans card_image_le)) _
theorem repeat_le {μ : ℕ → Option (Party G × Key)} (low : ∀ m, (μ m).isSome → m < G.W.qRun) (i : Party G) :
    avg (unif Key) (fun r => if ∃ m, μ m = some (i, r) then 1 else 0) ≤ (count μ : ℝ≥0∞) / 2 ^ 256 := by
  have card : (Fintype.card Key : ℝ≥0∞) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  rw [← card]
  refine share_le _ (fun m => ((μ m).map (·.2)).getD 0) _ fun r ⟨m, e⟩ => ?_
  exact ⟨m, mem_filter.2 ⟨mem_range.2 (low m (by simp [e])), by simp [e]⟩, by simp [e]⟩
theorem val_must {S α : Type} (h : Host T S) (F : Option α → S → ℝ≥0∞) (c : Prop) (f : Unit → Act T α) (t : S) :
    Hop.val h F (must c >>= f).run t = if c then Hop.val h F (f ()).run t else F none t := by
  unfold must; split
  · rw [pure_bind]
  · exact val_pure ..
theorem val_up {S α β : Type} (h : Host T S) (F : Option α → S → ℝ≥0∞) (p : Low T β) (f : β → Act T α) (t : S) :
    Hop.val h F (up p >>= f).run t = Hop.val h (fun b => Hop.val h F (f b).run) p t := by
  rw [show (up p >>= f).run = p >>= fun b => (f b).run by simp [up], val_bind]
abbrev ZeroAt (s : Box' T) := Zero (T := T) (few (core s))
theorem zero_make (s : Box' T) (m i pid mine) (I) :
    Stays (C' := C') (ld := ld) 0 1 (tab T) (tab T) ZeroAt (fun s => rest s.made) I s (.make m i pid mine) := fun t t' F F' r one _ z k => by
  simp only [act, val_must, show 0 < 13 by omega, show 1 < 13 by omega]
  split
  swap; · rw [z]; exact zero_le
  rename_i g
  simp only [val_up, val_sample]
  refine le_trans ?_ (add_le_add le_rfl (rest_make (x := (i, 0)) g.1 g.2.1))
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl (repeat_le (fun m a => (r.low m a).1) i)))
  rw [← avg_const (unif Key) (rest _), ← avg_add, ← avg_add]
  refine avg_le_avg fun x _ => ?_
  by_cases n : ∃ m, (few (core s)).made m = some (i, x)
  · rw [if_pos n]; exact (val_mono _ one _ _).trans ((val_const ..).le.trans (le_add_left le_add_self))
  · rw [if_neg n]
    have c : rest (update s.made m (some (i, 0))) = rest (update s.made m (some (i, x))) := by
      rw [rest, rest, (count_make g.1 g.2.1).1, (count_make g.1 g.2.1).1]
    rw [add_zero, ← val_add, c]
    refine cp_next (C := fun a u u' => ZeroAt a.2 u u' ∧ a.2.made = update s.made m (some (i, x)))
      (zero_even (madeBox s m i pid mine x) m pid .nonce True _ yes) (fun _ => ?_) t t' F _
      (r.make g.1 g.2.1 g.2.2.1 g.2.2.2.1 fun m' e => n ⟨m', e⟩) (fun _ => z) (fun u _ _ => (z u).le.trans zero_le) fun a u u' b => ?_
    · exact cp_pure fun _ _ r => ⟨r, rfl⟩
    · exact b.2 ▸ k a u u' b.1
theorem xor_law (x : Bytes) (n : ℕ) (φ : Bytes → ℝ≥0∞) :
    avg (unif (B n)) (fun p => φ (xorBytes x p.bytes)) = avg (unif (B n)) fun y => φ (y.bytes.take x.length) := by
  conv_rhs => rw [← unif_xor_left (fun k : Fin n => x.getD k 0), avg_map]
  congr 1; funext p; refine congrArg φ (List.ext_getElem (by simp [xorBytes, B.bytes]) fun k a b => Fin.ext ?_)
  have : k < x.length := by simp [xorBytes] at a; exact a.1
  simp [xorBytes, B.bytes, xor, this, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (Fin.isLt _) (Fin.isLt _))]
theorem idle_avg {S α : Type} {h : Host T S} (q : PMF α) {F : α → S → ℝ≥0∞} (e : ∀ a, Idle h (F a)) : Idle h fun u => avg q fun a => F a u :=
  fun β p t => by
    simp only [← e _ β p t, Hop.val, avg, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]; exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm ..
theorem cp_length {S S' α ι : Type} {h : Host T S} {h' : Host T S'} {A D N} {l : List ι} {f f' : ι → Act T α}
    (e : ∀ i, Cp h h' D N A (fun _ => A) (f i) (f' i)) : Cp h h' D N A (fun x u u' => A u u' ∧ x.length = l.length) (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact cp_pure fun _ _ r => ⟨r, rfl⟩
  | cons i l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact cp_next (e i) fun _ => cp_bind ih fun _ => cp_pure fun _ _ r => ⟨r.1, by simp [r.2]⟩
end Rime.Estimates.Repair.Still.Keygen.Couple
