import Graupel.Proof.Layer.Prim.Pair
open Common.Hop
noncomputable section
namespace Graupel.Proof.Hops.Tool.Hyb
open Classical Function Common
open scoped ENNReal
theorem avg_prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (φ : α × β → ℝ≥0∞) :
    avg (unif (α × β)) φ = avg (unif α) fun a => avg (unif β) fun b => φ (a, b) := by
  simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Finset.mul_sum, Fintype.card_prod,
    Nat.cast_mul, ← mul_assoc]
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]
variable {ι : Type} [Fintype ι] (K : Kem) (c j : ℕ) (i : ι) (β : Bool) (B : Caller (Pairing.Reply K (ι := ι)))
def noted (E : Option ι) : ℝ≥0∞ := avg (unif (ι → Dig)) fun x => val (noting K c j β) (notedAs K E) (B ()) (x, [], [], none)
theorem noted_ne (E : Option ι) : noted K c j β B E ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ fun _ => val_le_one _ _ (fun _ _ => ind_le _) _ _)
def pairHost : (x : Pairing K ι) → Solving K ι →
    Prog (K.CT ⊕ Empty) (Two (fun _ => Option Key) Nothing) (x.Reply K × Solving K ι)
  | .key n, (y, x, l, u, b) => pure (if n = i then y.1 else (K.gen (x n)).1, y, x, l, u, b)
  | .enc n, (y, x, l, u, b) => if l.length < c ∧ n ∉ u then
      if l.length = j ∧ n = i then pure (some y.2, y, x, (n, y.2.1) :: l, u, true)
      else .draw (unif (Key × Key)) fun m => let e := K.enc (if n = i then y.1 else (K.gen (x n)).1) m.1
        .ret (some (e.1, if l.length < j then m.2 else e.2), y, x, (n, e.1) :: l, u, b)
    else pure (none, y, x, l, u, b)
  | .dec n ct, (y, x, l, u, b) => if (n, ct) ∈ l then pure (none, y, x, l, n :: u, b)
      else if n = i then .ask (.inl ct) fun r => .ret (r, y, x, l, n :: u, b)
      else pure (some (K.dec (K.gen (x n)).2 ct), y, x, l, n :: u, b)
theorem pairHost_eq : (toPair K c j i).host = pairHost K c j i := by
  funext z ⟨y, x, l, u, b⟩; cases z <;> rfl
theorem run_toPair (y : K.EK × K.CT × Key) (d : K.CT → Option Key) :
    val nil (fun b _ => indB b) (((toPair K c j i).run B y).via fun ct => pure (d ct)) () =
      avg (unif (ι → Dig)) fun x => val (solving K c j i d) (flagged K) (B ()) (y, x, [], [], false) := by
  refine (val_via ..).trans <| (val_aside ..).trans <| (val_bind ..).trans <| (val_map ..).trans <|
    (val_sample ..).trans <| congrArg _ <| funext fun x => (val_bind ..).trans ?_
  rw [pairHost_eq]
  refine Eq.trans (congrArg (val _ · _ _) (funext₂ fun r t => val_pure ..))
    (val_project (h := pairHost K c j i) (g := both (V := Nothing) _ fun e => e.elim) (h' := solving K c j i d)
      (fun s _ => s) (fun z ⟨y, x, l, u, b⟩ t G => ?_) (flagged K) _ _ _)
  rcases z with n | n | ⟨n, ct⟩ <;> simp only [pairHost, solving]
  · simp [avg_pure]
  · split_ifs <;> simp [avg_pure, avg_map]
  · split_ifs <;> simp [avg_pure, avg_map, both]
theorem cca_toPair : cca K ((toPair K c j i).run B) =
    |(noted K c j true B (some i)).toReal - (noted K c j false B (some i)).toReal| := by
  have one (β : Bool) : odds (do
      let k := K.gen (← sample (unif Dig)); let e := K.enc k.1 (← sample (unif Key)); let u ← sample (unif Key)
      ((toPair K c j i).run B (k.1, e.1, if β then e.2 else u)).via fun y => pure (if y = e.1 then none else some (K.dec k.2 y))) =
      (noted K c j β B (some i)).toReal := by
    rw [odds_val, noted, ← avg_update i]
    simp only [val_bind, val_sample, run_toPair]
    refine congrArg _ (congrArg _ (funext fun k => ?_))
    refine Eq.trans ?_ (congrArg (avg _) (funext fun x => before (B ()) k (Nat.zero_le j) List.not_mem_nil))
    rw [avg_comm (unif (ι → Dig)), avg_prod]; rfl
  rw [← one, ← one]; rfl
theorem chance_pairing (fixes : Fixes) (real : ℕ → Bool) (h : ∀ n < c, real n = realAt j β n) :
    (pairing ι K c real).chance B = ∑ E, (noted K c j β B E).toReal := by
  rw [← ENNReal.toReal_sum fun E _ => noted_ne K c j β B E, pairing, chance_on fixes, play, val_bind, val_map, val_sample]
  simp only [noted, ← avg_sum]
  refine congrArg _ (congrArg _ (funext fun x => ?_))
  have split (b : Bool) (s : Noted K ι) : ∑ E, notedAs K E b s = indB b := by
    rw [Finset.sum_eq_single s.2.2.2 (fun E _ e => by simp [notedAs, indB, Ne.symm e]) (by simp)]; simp [notedAs]
  simp only [val_bind, val_pure]
  rw [show ∑ E, val (noting K c j β) (notedAs K E) (B ()) (x, [], [], none) =
    val (noting K c j β) (fun b _ => indB b) (B ()) (x, [], [], none) by simp only [val, ← avg_sum, split]]
  generalize (none : Option ι) = o
  generalize ([] : List ι) = u
  generalize ([] : List (ι × K.CT)) = l
  induction B () generalizing l u o with
  | ret a => simp [Prog.serve]
  | draw p k ih => simp only [Prog.serve, val_draw]; exact congrArg _ (funext fun b => ih b _ _ _)
  | ask z k ih =>
    rcases z with n | n | ⟨n, ct⟩ <;> simp only [Prog.serve, val_bind', val_ask, noting, avg_pure, val_pure]
    · exact ih _ _ _ _
    · by_cases g : l.length < c ∧ n ∉ u
      · simp only [if_pos g, val_draw, val_ret, avg_map, h _ g.1]; exact congrArg _ (funext fun b => ih _ _ _ _)
      · simp only [if_neg g, val_pure, avg_pure]; exact ih _ _ _ _
    · exact ih _ _ _ _
theorem pairs (fixes : Fixes) : Pairs := fun K ι _ c B => by
  let H (j : ℕ) := (pairing ι K c fun n => decide (j ≤ n)).chance B
  have step (j : ℕ) : H j ≤ H (j + 1) + ∑ i : ι, cca K ((toPair K c j i).run B) := by
    have a := chance_pairing K c j true B fixes (fun n => decide (j ≤ n)) fun n _ => by
      simp only [realAt, Bool.and_true, ← Bool.decide_or, decide_eq_decide]; omega
    have b := chance_pairing K c j false B fixes (fun n => decide (j + 1 ≤ n)) fun n _ => by simp [realAt]
    have e : noted K c j true B none = noted K c j false B none := congrArg (avg _) (funext fun x => noted_none (B ()) _)
    simp only [H, a, b, Fintype.sum_option, e, cca_toPair, add_assoc, add_le_add_iff_left, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by linarith [le_abs_self ((noted K c j true B (some i)).toReal - (noted K c j false B (some i)).toReal)]
  have all (j : ℕ) : H 0 ≤ H j + ∑ j ∈ Finset.range j, ∑ i : ι, cca K ((toPair K c j i).run B) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ]; linarith [step j]
  have last : H c = (pairing ι K c fun _ => false).chance B := by
    rw [chance_pairing K c c false B fixes (fun _ => false) fun n hn => by simp [realAt, hn.le]]
    exact chance_pairing K c c false B fixes _ fun n hn => by simp [realAt, hn.not_ge, hn.not_gt]
  have first : H 0 = (pairing ι K c fun _ => true).chance B := by simp [H]
  rw [← first, ← last]; exact all c
end Graupel.Proof.Hops.Tool.Hyb
