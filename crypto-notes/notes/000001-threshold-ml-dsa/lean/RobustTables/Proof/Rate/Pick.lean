import RobustTables.Proof.Rate.OnList
import MoulinTables.Proof.Use.Keeps

/-! # Under a fresh shift the pick is fresh -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
open MoulinCores (Chal bits)
open Moulin (Digits)
open scoped ENNReal
namespace Pick
variable {p : Profile}

/-- The challenge at a point of the hash. -/
def point (x : Bytes) : OnCells p Chal := cell (.hash x) >>= fun o : Out => sampleInBall <$> cell (.hash (take 48 o))
theorem pick_eq (key : Key) (s : Faces p) (A : Mat) (l : Listing p) (κ : Toss) (mu : Bytes) (i : ℕ) (w : Digits) :
    (pickAt A l κ mu i w).via (fromCells key s) =
      cell (.shift κ l i) >>= fun y : Plus => firstAdmitted <$> each 16 fun j => point (mu ++ w1Encode (p.candidate A w y j)) := by
  simp only [pickAt, via_bind, via_map, via_each]
  refine congrArg₂ _ (via_call ..) (funext fun y => congrArg _ (congrArg _ (funext fun j => ?_)))
  simp only [challengeOf, point, see, via_bind, via_call, via_map, fromCells, _root_.map_bind, bind_pure_comp, Functor.map_map]
theorem calls_points {n : ℕ} (x : Fin n → Bytes) : Law.Calls (fun _ => true) (each n fun j => point (p := p) (x j)) (2 * n) := by
  refine MoulinCores.costs_iff.1 ?_
  induction n with
  | zero => trivial
  | succ n ih =>
    refine MoulinCores.Costs.bind (a := 2) (b := 2 * n) ⟨one_le_two, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩ (fun _ => ?_) (by omega)
    exact MoulinCores.Costs.bind (a := 2 * n) (b := 0) (ih fun i => x i.succ) (fun _ => trivial) le_rfl
theorem leaves_points {n : ℕ} (x : Fin n → Bytes) : Leaves (fun v => ∃ o : Fin n → Out, v = fun j => sampleInBall (o j)) (each n fun j => point (p := p) (x j)) := by
  induction n with
  | zero => exact ⟨Fin.elim0, Subsingleton.elim ..⟩
  | succ n ih =>
    intro _ o
    refine leaves_map (f := fun v : Fin n → Chal => (Fin.cons (sampleInBall o) v : Fin (n + 1) → Chal)) (fun v h => ?_) (ih fun i => x i.succ)
    obtain ⟨u, rfl⟩ := h
    exact ⟨Fin.cons o u, funext fun j => by cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]⟩

variable {T : Tab (Cell.Val (p := p))} {N : ℕ}
/-- One new point. -/
theorem one {x : Bytes} (hx : x.length ≠ 48) (h0 : T (.hash x) = none) (hT : Tab.size T ≤ N) {G : Chal → ℝ≥0∞} (h1 : ∀ c, G c ≤ 1) :
    mean (lawWith (ro Cell.law) (point x) T) (fun r => G r.1) ≤ mean ballLaw G + N / 2 ^ 384 := by
  let g : Cell p → Bytes := fun | .hash y => y | _ => []
  rw [point, cell, mean_lawWith_call_seq, ro_none _ h0, mean_map, ← mean_const (unif Out) (mean ballLaw G)]
  refine (mean_le_add_bad (B := fun o => take 48 o ∈ g '' Tab.dom T) (unif Out) (fun _ => mean_le_one _ fun _ => h1 _) fun o _ n => ?_).trans
    (add_le_add_right (mean_take_set 48 (by norm_num) _ N ((Set.encard_image_le ..).trans hT)) _)
  have e : update T (.hash x) (some o) (.hash (take 48 o)) = none := by
    rw [update_of_ne fun e => hx (by rw [← Cell.hash.inj e, length_take48])]
    exact by_contra fun c => n ⟨_, c, rfl⟩
  rw [mean_lawWith_map, cell, lawWith_call, ro_none _ e, mean_map, ballLaw, Common.mean_map']
  dsimp only
  exact le_rfl
/-- Distinct new points. -/
theorem many {n : ℕ} {x : Fin n → Bytes} (inj : Injective x) (hx : ∀ j, (x j).length ≠ 48) (h0 : ∀ j, T (.hash (x j)) = none)
    (hT : Tab.size T + (2 * n : ℕ) ≤ N) {F : (Fin n → Chal) → ℝ≥0∞} (h1 : ∀ c, F c ≤ 1) :
    mean (lawWith (ro Cell.law) (each n fun j => point (x j)) T) (fun r => F r.1) ≤ mean (each n fun _ => ballLaw) F + n * (N / 2 ^ 384) := by
  induction n generalizing T with
  | zero => exact le_add_right (by rw [each_zero, each_zero, mean_lawWith_pure, mean_pure'])
  | succ n ih =>
    rw [each_succ, each_succ, mean_lawWith_seq, mean_bind', Nat.cast_succ, add_mul, one_mul, add_comm (n * _ : ℝ≥0∞), ← add_assoc]
    refine le_trans (mean_mono _ (g' := fun r => mean (each n fun _ => ballLaw) (fun v => F (Fin.cons r.1 v)) + n * (N / 2 ^ 384)) fun r hr => ?_) ?_
    · have only : Only (fun z => z = Cell.hash (x 0) ∨ ∃ y : Bytes, y.length = 48 ∧ z = .hash y) (point (p := p) (x 0)) :=
        ⟨.inl rfl, fun o => ⟨.inr ⟨_, length_take48 o, rfl⟩, fun _ => trivial⟩⟩
      have calls : Law.Calls (fun _ => true) (point (p := p) (x 0)) 2 := ⟨one_le_two, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩
      rw [mean_lawWith_seq]
      simp only [mean_lawWith_pure]
      refine ih (inj.comp (Fin.succ_injective n)) (fun j => hx _) (fun j => (only.stays _ T r hr _ ?_).trans (h0 _)) ?_ fun _ => h1 _
      · rintro (e | ⟨y, hy, e⟩)
        · exact Fin.succ_ne_zero j (inj (Cell.hash.inj e))
        · exact hx _ (Cell.hash.inj e ▸ hy)
      · refine (add_le_add_left (ro_table_grows _ calls (fun _ => rfl) T r hr) _).trans (le_of_eq_of_le ?_ hT)
        push_cast; ring
    · rw [mean_add_const]
      refine add_le_add_left ?_ _
      simp only [mean_bind', mean_pure']
      exact one (hx 0) (h0 0) (le_self_add.trans hT) (G := fun c => mean (each n fun _ => ballLaw) fun v => F (Fin.cons c v))
        fun _ => mean_le_one _ fun _ => h1 _
/-- Few shifts give a candidate whose point stands in the table. -/
theorem few_shifts {A : Mat} (hA : Spread A) (hT : Tab.size T ≤ N) (mu : Bytes) (w : Digits) :
    mean (unif Plus) (fun y => ind (∃ j, T (.hash (mu ++ w1Encode (p.candidate A w y j))) ≠ none)) ≤ N * .ofReal (bits 500) := by
  have card : {v : High | T (.hash (mu ++ w1Encode v)) ≠ none}.encard ≤ N :=
    (Set.encard_le_encard_of_injOn (f := fun v => Cell.hash (p := p) (mu ++ w1Encode v)) (fun _ h => h)
      fun _ _ _ _ e => (commitment_inj (Cell.hash.inj e)).2).trans hT
  have fin := Set.finite_of_encard_le_coe card
  refine (mean_ind_mono _ (E' := fun y => ∃ v ∈ fin.toFinset, ∃ k, Moulin.bucket (Moulin.offsetBy A (w + Moulin.phase (A.app (modq y.int))) k) = v)
    fun y _ ⟨j, h⟩ => ⟨_, fin.mem_toFinset.2 h, _, rfl⟩).trans ((mean_ind_exists_le ..).trans ?_)
  refine (sum_le_card_nsmul _ _ _ fun v _ => (mean_ind ..).trans_le ((hA w).1 v)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_left (Nat.cast_le.2 ?_) _
  rw [fin.encard_eq_coe_toFinset_card] at card
  exact_mod_cast card
theorem numbers (N : ℕ) : ((16 : ℕ) : ℝ≥0∞) * ((N + 33 : ℕ) / 2 ^ 384) + N * .ofReal (bits 500) ≤ .ofReal ((N + 33) * bits 378) := by
  have e : ((N + 33 : ℕ) : ℝ≥0∞) / 2 ^ 384 = .ofReal ((N + 33) * bits 384) := by
    rw [ENNReal.ofReal_mul (by positivity), show (384 : ℝ) = (384 : ℕ) by norm_num, bits_eq, mul_one_div, ← ENNReal.ofReal_natCast]
    push_cast; rfl
  have p1 := Honest.bits_pos 384; have p2 := Honest.bits_pos 500
  rw [e, ← ENNReal.ofReal_natCast 16, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : bits 500 ≤ bits 384 := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have c : bits 378 = 64 * bits 384 := by
    rw [bits, bits, show (-378 : ℝ) = (6 : ℕ) + -384 by norm_num, Real.rpow_add two_pos, Real.rpow_natCast]; norm_num
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [c]; push_cast; nlinarith
end Pick
open Pick

theorem freshPick : FreshPick := fun p key s T l κ mu i w N => by
  rw [pick_eq]
  refine ⟨fun ok hA hm hT h0 F h1 => ?_, fun r hr => ⟨?_, fun z a b => ?_, fun c hc => ?_⟩⟩
  · rw [cell, mean_lawWith_call_seq, ro_none _ h0, mean_map]
    refine (mean_le_add_bad (B := fun y => ∃ j, T (.hash (mu ++ w1Encode (p.candidate key.1.2 w y j))) ≠ none)
      (g' := fun _ => mean pickLaw F + (16 : ℕ) * ((N + 33 : ℕ) / 2 ^ 384)) (unif Plus) (fun _ => mean_le_one _ fun _ => h1 _) fun y _ n => ?_).trans ?_
    · rw [mean_lawWith_map, pickLaw, Common.mean_map']
      refine many (F := fun v => F (firstAdmitted v)) (fun j j' e => ok.ranks _ _ ((hA _).2 (commitment_inj e).2))
        (fun j => by rw [List.length_append, hm, length_w1Encode]; norm_num) (fun j => ?_) ?_ fun _ => h1 _
      · exact (update_of_ne (a' := Cell.shift κ l i) (a := Cell.hash _) nofun ..).trans (by_contra fun c => n ⟨j, c⟩)
      · refine (add_le_add_left ((Tab.size_update_le ..).trans (add_le_add_left hT _)) _).trans (le_of_eq ?_)
        push_cast; ring
    · rw [mean_const, add_assoc]
      exact add_le_add_right ((add_le_add_right (few_shifts hA hT mu w) _).trans (numbers N)) _
  · refine ro_table_grows (n := 33) _ ?_ (fun _ => rfl) T r hr
    exact ⟨by norm_num, fun y => MoulinCores.costs_iff.1 (MoulinCores.Costs.map (MoulinCores.costs_iff.2 (calls_points _)))⟩
  · refine Only.stays (t := fun z => (∃ x, z = .hash x) ∨ z = .shift κ l i) _ ?_ T r hr z fun e => e.elim (fun ⟨x, e⟩ => a x e) b
    exact ⟨.inr rfl, fun y => Only.map _ (.each fun _ => ⟨.inl ⟨_, rfl⟩, fun _ => ⟨.inl ⟨_, rfl⟩, fun _ => trivial⟩⟩)⟩
  · refine lawWith_leaves (P := fun o => ∀ c ∈ o, Fit c) (leaves_bind _ fun y => leaves_map (fun v ⟨o, e⟩ c hc => ?_) (leaves_points _)) T r hr c hc
    exact fit_first (o := o) (e ▸ hc)

end RobustTables.Rate
