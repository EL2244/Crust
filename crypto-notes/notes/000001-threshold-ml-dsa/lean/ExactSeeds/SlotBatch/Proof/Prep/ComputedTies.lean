import ExactSeeds.SlotBatch.Proof.Prep.ComputedStep
/-! # Numbers, sums of gates and the gaps of ties -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Function Batch Lines Design
open Common hiding shown
open ExactSeeds.Proof ExactSeeds.SlotBatch.Proof.Batch
open SeedEngine.Setting (known)
open scoped BigOperators

variable {N : ℕ} {D : Design N}
theorem up_ne (b : Bit) : up D b ≠ 0 ↔ b = 1 := by
  rcases bit_cases b with rfl | rfl
  · simp
  · exact ⟨fun _ => rfl, fun _ c => by simpa [c] using pr_up (D := D) 1⟩
/-- A number with weights `2^i` on its first `w` bits. -/
theorem number_eq {w : ℕ} (hw : w ≤ 23) (z : Fin 23 → D.base.E) (b : Fin 23 → Bit) (h : ∀ i : Fin 23, i.val < w → z i = up D (b i)) :
    SeedEngine.number (fun i : Fin 23 => if i.val < w then 2 ^ i.val else 0) (fun i => z i ≠ 0) = bits w b := by
  unfold SeedEngine.number bits num
  refine Eq.trans (sum_congr rfl fun i _ => ?_) ((Fin.sum_univ_eq_sum_range
    (fun e => if e < w then (if h : e < 23 then b ⟨e, h⟩ else 0).val * 2 ^ e else 0) 23).trans ?_)
  swap
  · rw [← sum_filter]; exact sum_congr (by ext; simp; omega) fun _ _ => rfl
  dsimp only
  split_ifs with c d
  · rw [h i c, mul_comm]
    congr 1
    rcases bit_cases (b i) with e | e <;> simp only [up_ne, Fin.eta, e] <;> decide
  · exact (d i.2).elim
  · exact zero_mul _
theorem bits_lt {m : ℕ} (w : ℕ) (x : Fin m → Bit) : bits w x < 2 ^ w := num_lt ..
section Sums
variable {H L A B F R : Type} [Fintype H] [Fintype L] [Fintype A] [Fintype B] [Fintype F] [AddCommMonoid R]
theorem sum_owned (owner : L → Option H) (g : H → L → R) :
    ∑ j with ∃ l, owner l = some j, ∑ l with owner l = some j, g j l = ∑ l, (owner l).elim 0 (g · l) := by
  rw [sum_filter, sum_congr rfl (g := fun j => ∑ l, if owner l = some j then g j l else 0), sum_comm]
  · exact sum_congr rfl fun l _ => by cases owner l <;> simp
  · intro j _
    split_ifs with c
    exacts [sum_filter .., (sum_eq_zero fun l _ => if_neg fun a => c ⟨l, a⟩).symm]
theorem sum_left (a : A) (g : A ⊕ B × F → R) (h : ∀ x, Sum.inl a ≠ x.map id Prod.fst → g x = 0) : ∑ x, g x = g (.inl a) :=
  sum_eq_single _ (fun x _ e => h x (by rcases x with x | x <;> simp_all [eq_comm])) (by simp)
theorem sum_right (l : B) (g : A ⊕ B × F → R) (h : ∀ x, Sum.inr l ≠ x.map id Prod.fst → g x = 0) :
    ∑ x, g x = ∑ d, g (.inr (l, d)) := by
  rw [Fintype.sum_sum_type, sum_eq_zero fun x _ => h _ (by simp), zero_add, Fintype.sum_prod_type,
    sum_eq_single l (fun l' _ e => sum_eq_zero fun d _ => h _ (by simpa using e.symm)) (by simp)]
end Sums
/-- The gap of a tie is the sum of the numbers that it names, less its side. -/
theorem gap_eq (y : D.Order) (h : D.setting.Hand) (e : D.setting.Replies) (ι : D.setting.Ties) : (flat y).gap h e ι =
    ∑ l, ((owner y l).elim 0 fun j => (if ι.2.1 = l.map id Prod.fst then 1 else 0) * ((flat y).num h e j l : D.base.Res ι.1)) -
      val y h ((flat y).before (D.times.tied + 1) e) (side y ι) := by
  refine congrArg (· - _) (Eq.trans ?_ (sum_owned (owner y) _))
  unfold flat
  congr!
theorem elim_zero {H R : Type} [MulZeroOneClass R] {p : Prop} [Decidable p] (h : ¬ p) (o : Option H) (g : H → R) :
    (o.elim 0 fun j => (if p then 1 else 0) * g j) = 0 := by cases o <;> simp [h]

namespace Scene
variable {c : Scene D} (k : c.Ok)
/-- Place `l mod 1536` of gate `l / 1536`. -/
abbrev spot (l : ℕ) : Fin (6 * 256) := ⟨l % 1536, Nat.mod_lt _ (by decide)⟩
omit k in
theorem gates_at (l : Fin D.n) : c.p.gates.lacks (l / 1536) (spot l) = lacks c.y l ∧
    c.p.gates.summand (l / 1536) (spot l) = summand c.y (known c.h.t) c.ε l := by
  have e : 1536 * (l.val / 1536) + (spot l).val = l := Nat.div_add_mod ..
  constructor
  · show (if h : _ < D.n then lacks c.y ⟨_, h⟩ else none) = _
    simp only [e, dif_pos l.2]
  · show D.at' _ _ = _
    rw [e, at_lt _ l.2]
omit k in
theorem lacks_some {l d} (a : lacks c.y l = some d) : c.y.leader l d ∉ D.base.plus.1 := by
  unfold lacks at a
  split_ifs at a with b
  exact Option.some.inj a ▸ b.choose_spec
omit k in
theorem lacks_none (l) : lacks c.y l = none ↔ (⟨univ.map (c.y.leader l), by simp⟩ : D.setting.Sets) = D.base.plus := by
  unfold lacks
  split_ifs with b
  · exact ⟨nofun, fun e => (b.choose_spec ((congrArg (_ ∈ ·.1) e).mp (mem_map_of_mem _ (mem_univ _)))).elim⟩
  · refine ⟨fun _ => Subtype.ext (eq_of_subset_of_card_le (fun j hj => ?_) (by simp [D.base.plus.2])), fun _ => rfl⟩
    obtain ⟨d, -, rfl⟩ := mem_map.1 hj
    exact not_not.1 fun a => b ⟨d, a⟩
include k
theorem Ok.drawn_eq {l : Fin D.n} (a : l < 1536 * c.y.r.gates) (e) :
    val c.y c.h e (drawnWire l) = D.toQ (c.ξ.drawn (l / 1536) (spot l)) := by
  refine (val_drawn ..).trans ((map_tot c.h D.toQ none (·.1.2.1 l)).symm.trans (congrArg _ ?_))
  rw [tot_eq, if_pos nofun, k.built]
  exact (congrArg (_ + ·) (if_pos a)).trans (add_sub_cancel ..)
theorem Ok.leader_eq {l : Fin D.n} (a : l < 1536 * c.y.r.gates) (d) :
    (bits 10 fun i => tot c.h (c.y.leader l d) (·.1.2.2.1 l d i)) = (c.X.summand (l / 1536) (spot l) (some d)).val := by
  show _ = (update (c.p.gates.summand _ _) (c.p.gates.lacks _ _) _ _).val
  rw [(gates_at l).1, (gates_at l).2]
  simp only [tot_eq, k.built]
  by_cases b : lacks c.y l = some d
  · rw [b, update_self, bits_num le_rfl _ (bit (c.ξ.hidden (l / 1536) (spot l)).val) fun i _ => ?_, num_bit]
    · exact Nat.mod_eq_of_lt (Fin.is_lt _)
    rw [if_pos (by simpa using lacks_some b)]
    exact (congrArg (_ + ·) (if_pos ⟨a, b⟩)).trans (add_sub_cancel ..)
  · rw [update_of_ne (Ne.symm b), Design.summand, Fin.val_ofNat, Nat.mod_eq_of_lt (show _ < 1024 from bits_lt 10 _)]
    refine congrArg _ (funext fun i => congrArg _ ?_)
    by_cases m : c.y.leader l d ∈ D.base.plus.1
    · rw [if_neg (by simpa using m), if_pos m]
    · rw [if_pos (by simpa using m), if_neg m]; exact if_neg fun x => b x.2
theorem Ok.set_eq {l : Fin D.n} (a : l < 1536 * c.y.r.gates) :
    (c.h.t ⟨univ.map (c.y.leader l), by simp⟩).1.2.2.2 l = c.X.summand (l / 1536) (spot l) none := by
  show _ = update (c.p.gates.summand _ _) (c.p.gates.lacks _ _) _ _
  rw [(gates_at l).1, (gates_at l).2]
  by_cases b : lacks c.y l = none
  · rw [b, update_self, (lacks_none l).1 b, k.built]; exact if_pos ⟨a, b⟩
  · rw [update_of_ne (Ne.symm b)]
    have : known c.h.t ⟨univ.map (c.y.leader l), by simp⟩ = some _ := if_neg fun e => b ((lacks_none l).2 e)
    exact (congrArg (fun o : Option D.setting.Stream => (o.map (·.1.2.2.2 l)).getD 0) this).symm
omit k in
theorem sum_at {l : ℕ} (a : l < 1536 * c.y.r.gates) : c.X.sum (l / 1536) (spot l) =
    ∑ d, ((c.X.summand (l / 1536) (spot l) (some d)).val : Fq) - c.ξ.drawn (l / 1536) (spot l) := by
  rw [Run.sum, if_pos (show l / 1536 < c.X.r.gates from (by omega : l / 1536 < c.y.r.gates))]; rfl
omit k in
theorem role_sum {l : Fin D.n} (a : l < 1536 * c.y.r.gates) : c.P.role (.sum l) = .sum (insert (c.y.further l) (univ.map (c.y.leader l)))
    (fun j o _ _ => ∑ d with c.y.leader l d = j, (bits 10 fun i => own o (·.2.2.1 l d i) : ℕ))
    [(drawnWire l).map fun _ => .times _ (-1)] id false := if_pos a
theorem Ok.pub_sum (done : D.times.depth ≤ c.r) {l : Fin D.n} (a : l < 1536 * c.y.r.gates) {ρ : ℕ} (lt : D.times.tied < ρ) :
    pub c.y (c.P.before ρ c.run) (.sum l) = c.e (.sum l) := by
  obtain ⟨-, -, -, -, -, -, -, t₁, t₂, t₃, -⟩ := k.design.times
  have w : D.when c.y.r (.sum l) = D.times.sum := if_pos a
  refine (if_pos a).trans ((before_at (by omega)).trans (run_named _ _ ?_ (t₁.trans w.ge) (w.le.trans (by omega))))
  simp only [SeedEngine.Setting.Program.Formed, role_sum a, not_false_eq_true]
/-- The gap of a place of a gate is the true sum less the reply. -/
theorem Ok.gap_gate (done : D.times.depth ≤ c.r) (l : Fin D.n) : c.P.gap c.h c.run ⟨_, .inr l, rfl⟩ =
    if l < 1536 * c.y.r.gates then D.toQ (c.X.sum (l / 1536) (spot l)) - c.e (.sum l) else 0 := by
  rw [gap_eq, sum_right l _ fun x a => elim_zero a ..]
  by_cases a : l < 1536 * c.y.r.gates
  · rw [if_pos a, show side c.y ⟨_, .inr l, rfl⟩ = _ from if_pos a, val_add _ _ _ (by rfl), k.drawn_eq a, val_public,
      sum_at a, map_sub, map_sum, ← sub_sub]
    refine congrArg₂ (· - ·) (congrArg (· - _) (sum_congr rfl fun d _ => ?_)) (k.pub_sum done a (Nat.lt_succ_self _))
    rw [show owner c.y (.inr (l, d)) = _ from if_pos a, Option.elim_some, if_pos (by rfl), one_mul, map_natCast, ← k.leader_eq a d]
    refine congrArg _ ((number_eq (w := 10) (by decide) _
      (fun i => tot c.h (c.y.leader l d) fun t => if h : i.val < 10 then t.1.2.2.1 l d ⟨i, h⟩ else 0) fun i _ =>
        (val_known ..).trans (map_tot c.h (up D) _ _).symm).trans (num_congr fun i hi => ?_))
    simp only [dif_pos hi, dif_pos (hi.trans (by decide : 10 < 23))]
  · rw [if_neg a, show side c.y ⟨_, .inr l, rfl⟩ = _ from if_neg a, val_public,
      sum_eq_zero fun d _ => by rw [show owner c.y (.inr (l, d)) = _ from if_neg a]; rfl]
    exact sub_self _
/-- The gap of a column in use is the number on its bits less what is due. -/
theorem Ok.gap_column (a : Col D.n D.ι) : c.P.gap c.h c.run ⟨_, .inl a, rfl⟩ = if D.Used c.y.r a then
    (c.P.num c.h c.run (c.y.dealer a.2.2) (.inl a) : D.base.Res _) - ((sign a.1 : D.base.Res _) * c.p.value (c.p.hidden c.y.r c.ξ c.κ) a +
      shift c.y.r (seen c.y (c.P.before (D.times.tied + 1) c.run)) a) else 0 := by
  rw [gap_eq, sum_left a _ fun x e => elim_zero e ..]
  by_cases u : D.Used c.y.r a
  · rw [if_pos u, show side c.y ⟨_, .inl a, rfl⟩ = _ from if_pos u, val_add _ _ _ (by rfl), val_times, val_public, val_column,
      k.column_eq, show owner c.y (.inl a) = _ from if_pos u, Option.elim_some, if_pos (by rfl), one_mul]; rfl
  · rw [if_neg u, show side c.y ⟨_, .inl a, rfl⟩ = _ from if_neg u, val_public, show owner c.y (.inl a) = _ from if_neg u]
    exact sub_self _
theorem Ok.num_column {a : Col D.n D.ι} (u : D.Used c.y.r a)
    (right : ∀ i : Fin 23, i.val < a.1.width → c.Right (.enter (a, i)) (c.run (.enter (a, i)))) :
    c.P.num c.h c.run (c.y.dealer a.2.2) (.inl a) = bits a.1.width fun i => c.v (a, i) := by
  refine number_eq (width_le _) _ _ fun i hi => ?_
  have s : D.since c.y.r (.inl (a, i)) = some (D.times.enter a.1.family) := if_pos ⟨u, hi⟩
  refine (congrArg (val c.y c.h _) (if_pos hi)).trans ?_
  rw [val_input _ _ _ (role_enter s), masked_input _ _ (role_enter s),
    before_at (ρ := c.P.tied + 1) ((k.since_pos s).2.2.trans_lt (Nat.lt_succ_of_le (k.design.times.1 _).2)), ← right i hi, map_add, map_tot]
end Scene
end ExactSeeds.SlotBatch.Prep.Proof
