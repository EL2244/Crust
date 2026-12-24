import Rime.Estimates.Repair.Proof.ToolLastZero
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

theorem avg_split2 (φ : Key × Key → ℝ≥0∞) :
    avg (unif (Key × Key)) φ = avg (unif Key) fun m => avg (unif Key) fun u => φ (m, u) := avg_prod φ
theorem solved_eq (v j : ℕ) (β : Bool) (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) :
    solved (a := a) (b := b) v j β B = val (world K a b (unifAt v j β) true) (finW K L D v j) (B ()) (init K) := by
  have := zero (a := a) (b := b) (v := v) (j := j) (β := β) (B ()) (s := ⟨[], [], []⟩) (T := fun _ => none) (f := false)
    (e := []) (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _) ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  rw [avg_split] at this
  simp only [avg_split2] at this
  exact this
def hyb (v j : ℕ) (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) : ℝ≥0∞ :=
  val (world K a b (unifAt v j true) true) (fun r t => indB (r && !t.2.2.1)) (B ()) (init K)
theorem hyb_split (v j : ℕ) (β : Bool) (p : Prog (Lasting K L D) Lasting.Reply Bool) :
    val (world K a b (unifAt v j β) true) (fun r t => indB (r && !t.2.2.1)) p (init K) =
      val (world K a b (unifAt v j β) true) (finW K L D v j) p (init K) +
      val (world K a b (unifAt v j β) true) (fun r t => indB (r && !t.2.2.1 && !decide (Done v j t.1))) p (init K) := by
  rw [← val_add]
  refine congrArg (val _ · _ _) (funext₂ fun r t => ?_)
  obtain ⟨s, T, f, e⟩ := t
  cases r <;> cases f <;> by_cases h : Done v j s <;> simp [h, indB]
theorem val_ne_top (h : (x : Lasting K L D) → St K L D → PMF (x.Reply × St K L D)) (g : Bool → St K L D → Bool)
    (p : Prog (Lasting K L D) Lasting.Reply Bool) (t : St K L D) : val h (fun r t => indB (g r t)) p t ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (val_le_one _ _ (fun _ _ => ind_le _) _ _)
theorem hyb_step (v j : ℕ) (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) :
    (hyb (a := a) (b := b) v j B).toReal ≤ (hyb (a := a) (b := b) v (j + 1) B).toReal + cca K ((toLast K L D a b v j).run B) := by
  rw [cca_toLast, solved_eq, solved_eq, hyb, hyb, world_succ, hyb_split, hyb_split, unused]
  rw [ENNReal.toReal_add (val_ne_top _ _ _ _) (val_ne_top _ _ _ _), ENNReal.toReal_add (val_ne_top _ _ _ _) (val_ne_top _ _ _ _)]
  linarith [le_abs_self ((val (world K a b (unifAt v j true) true) (finW K L D v j) (B ()) (init K)).toReal -
    (val (world K a b (unifAt v j false) true) (finW K L D v j) (B ()) (init K)).toReal)]
theorem hyb_row (v : ℕ) (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) (n : ℕ) :
    (hyb (a := a) (b := b) v 0 B).toReal ≤ (hyb (a := a) (b := b) v n B).toReal +
      ∑ j ∈ Finset.range n, cca K ((toLast K L D a b v j).run B) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; linarith [hyb_step (a := a) (b := b) v n B]
theorem hyb_all (B : Caller (Lasting.Reply (K := K) (L := L) (D := D))) (n : ℕ) :
    (hyb (a := a) (b := b) 0 0 B).toReal ≤ (hyb (a := a) (b := b) n 0 B).toReal +
      ∑ v ∈ Finset.range n, ∑ j ∈ Finset.range b, cca K ((toLast K L D a b v j).run B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : hyb (a := a) (b := b) n b B = hyb (a := a) (b := b) (n + 1) 0 B := by rw [hyb, hyb, world_next]
    rw [Finset.sum_range_succ]; linarith [hyb_row (a := a) (b := b) n B b, congrArg ENNReal.toReal e]
end Rime.Estimates.Repair.Last
