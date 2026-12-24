import Graupel.Keygen.Whole.Witness.RelayPath
/-! # Key generation: the tests K1 to K4 pass on the true sums -/
noncomputable section
namespace Graupel.Keygen.Whole.Relay.Path
open Classical Finset Function Common
open Checks (primeQ lenSq)
open Moulin (Fp)
open Messages

/-! ## The maps do not read t and the rows of the table -/
theorem phi_told (P : Public) (y t x γ w) : phi x (told P y t) γ w = phi x P.table γ w := rfl
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
theorem weight_told (P : Public) (y t bits w) (a : Target) (c : Cell) :
    a.weight (told P y t) bits w c = a.weight P.table bits w c := by
  have e (l u i) : Checks.groupWeight (upload (told P y t)) bits l u i = Checks.groupWeight (upload P.table) bits l u i := by
    rcases i with i | i
    · simp only [Checks.groupWeight, upload, phi_told]
    · simp only [Checks.groupWeight]
  have e' : (upload (told P y t)).A = (upload P.table).A := rfl
  unfold Target.weight
  split <;> simp only [e, e']
theorem centred_cast {a : ℤ} (h : 2 * |a| < Checks.P') : (a : Fp).valMinAbs = a := by
  have := abs_lt.1 (show |a * 2| < Moulin.P by rwa [abs_mul, mul_comm])
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, this.1, this.2.le⟩
theorem centred_le (y : Fin 512 → ℤ) : lenSq (fun r => (y r : Fp).valMinAbs) ≤ lenSq y := Checks.normSq_le_lenSq y y fun _ => rfl

/-! ## The joint draw -/
variable {T N : ℕ} {C : Finset Party} {ρ : Path}
theorem joint_gamma : (ρ.joint T N C).gamma = ∑ i ∈ uploaders T N C, (ρ.f i).gamma := by
  funext k
  rw [Finset.sum_apply]
  show (2 ^ 30 * weight k * (∑ i ∈ uploaders T N C, (ρ.f i).mask) (.auto k) + (2 ^ 54 * ∑ i ∈ uploaders T N C, (ρ.f i).gamma k -
    2 ^ 30 * weight k * (∑ i ∈ uploaders T N C, (ρ.f i).mask) (.auto k)) + 2 ^ 53) / 2 ^ 54 = _
  rw [add_sub_cancel]
  omega
theorem seen_opened (p) : (ρ.seen T N C).opened p = ρ.d.made.value p - ∑ i ∈ uploaders T N C, (ρ.f i).mask p := by
  show _ - (∑ i ∈ uploaders T N C, (ρ.f i).mask) p = _
  rw [Finset.sum_apply]
theorem joint_rows (t : Table) : ∑ i ∈ uploaders T N C, (ρ.f i).rows t = (ρ.joint T N C).rows t := by
  have e : pairOf (∑ i ∈ uploaders T N C, (ρ.f i).mask) = ∑ i ∈ uploaders T N C, pairOf (ρ.f i).mask :=
    map_sum (AddMonoidHom.mk' pairOf fun _ _ => rfl) _ _
  rw [Draw.rows, joint_gamma]
  simp only [joint, Read.seeds_sum, Read.phi_sum, Read.rows_sum, e, image_sum, ← sum_add_distrib]
  exact (prod_mk_sum ..).symm
theorem joint_projected (bits) : ∑ i ∈ uploaders T N C, (ρ.f i).projected bits = (ρ.joint T N C).projected bits := by
  funext b r
  have e (o : Option Group) (j) : o.elim (tie (ρ.joint T N C).gamma (autoOf (ρ.joint T N C).mask)) (fun g => flat ((ρ.joint T N C).e g)) j =
      ∑ i ∈ uploaders T N C, o.elim (tie (ρ.f i).gamma (autoOf (ρ.f i).mask)) (fun g => flat ((ρ.f i).e g)) j := by
    rcases o with _ | g
    · simp only [Option.elim_none, joint_gamma, tie, Checks.padded]
      split_ifs
      · simp only [joint, autoOf, Finset.sum_apply, mul_sum, sum_sub_distrib]
      · exact sum_const_zero.symm
    · simp only [Option.elim_some, joint, flat, Finset.sum_apply]
  simp only [Finset.sum_apply, Draw.projected, Projection.image, sum_add_distrib, e, mul_sum]
  rw [sum_comm]
  refine congrArg _ ?_
  simp only [joint, Finset.sum_apply, mul_sum]
  exact sum_comm

/-! ## The opened values, the table and the projections -/
theorem opened_eq (h : ρ.Sizes T N C) : (ρ.v24 T N C).opened = (ρ.seen T N C).opened := by
  funext p
  have e : ρ.came T N C (.secret p) = ((ρ.seen T N C).opened p : ℤ) := by
    rw [seen_opened, Int.cast_sub, came, own, Finset.sum_apply]; rfl
  rw [View.opened, show (ρ.v24 T N C).came = ρ.came T N C from rfl, e]
  exact centred_cast (seen_opened p ▸ h.1 p)
theorem gamma_eq (h : ρ.Sizes T N C) : (ρ.v24 T N C).gamma = nearGamma (autoOf (ρ.seen T N C).opened) := by
  rw [View.gamma, opened_eq h]
theorem table_eq (h : ρ.Sizes T N C) : (ρ.v25 T N C).table =
    told ρ.P (rowsOf ρ.P (ρ.seen T N C) ρ.d.made.value) (image ρ.P.A ρ.d.made.s + ρ.δ) := by
  show told ρ.P (phi _ _ _ _ + (ρ.rows T N C).1) (image _ _ + ((ρ.rows T N C).2 + ρ.δ)) = _
  rw [rows, joint_rows, rows_eq ρ.P ρ.d.made.value, gamma_eq h, opened_eq h, ← add_assoc]
  exact congrArg₂ _ (add_sub_cancel ..) (congrArg (· + ρ.δ) (add_sub_cancel ..))
theorem t_eq (h : ρ.Sizes T N C) : (ρ.v25 T N C).table.t = image ρ.P.A ρ.d.made.s + ρ.δ := by rw [table_eq h]; rfl
theorem shown_eq (h : ρ.Sizes T N C) : (ρ.v27 T N C).shown = (ρ.seen T N C).shown := by
  funext b r
  show (∑ i ∈ uploaders T N C, (ρ.f i).projected ρ.P.bits) b r + (if b = 54 then Projection.image ρ.P.bits
    (tie (ρ.v24 T N C).gamma (autoOf (ρ.v24 T N C).opened)) 0 else 0) r = _
  rw [joint_projected, projected_eq ρ.P ρ.d.made.value, gamma_eq h, opened_eq h]
  refine sub_add_eq_add_sub .. |>.trans (sub_eq_iff_eq_add.2 (congrArg _ ?_))
  split_ifs with e
  · rw [Groups.group_fin_eq_none.2 e]; rfl
  · obtain ⟨g, e'⟩ := Option.ne_none_iff_exists'.1 (mt Groups.group_fin_eq_none.1 e)
    simp only [e', Option.elim_some, Projection.image, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]

/-! ## The forms -/
variable (T N C ρ) in
/-- The integers of the long row. -/
def whole : Cell → ℤ
  | .secret p => ρ.d.made.value p | .bit _ => 0
  | .bare x => ∑ i ∈ uploaders T N C, (ρ.f i).own (.bare x) + match x with
    | .gamma k => nearGamma (autoOf fun p => ρ.d.made.value p - ∑ i ∈ uploaders T N C, (ρ.f i).mask p) k | _ => 0
theorem near_eq : (fun p => ρ.d.made.value p - ∑ i ∈ uploaders T N C, (ρ.f i).mask p) = (ρ.seen T N C).opened :=
  funext fun p => (seen_opened p).symm
theorem shifted (h : ρ.Sizes T N C) {v : View} (e : v.came = ρ.came T N C) (c : Cell) (hc : ∀ b, c ≠ .bit b) :
    (ρ.d.value + v.shift) c = ρ.whole T N C c := by
  have γ : v.gamma = nearGamma (autoOf (ρ.seen T N C).opened) := by
    rw [← gamma_eq h]
    unfold View.gamma View.opened
    rw [e]; rfl
  rcases c with p | b | (_ | _ | _ | _ | _)
  · exact add_zero _
  · exact (hc b rfl).elim
  all_goals simp only [Pi.add_apply, View.shift, e, came, own, Finset.sum_apply, whole, add_zero, γ, near_eq, Int.cast_add]; ring
theorem sum_shifted (h : ρ.Sizes T N C) {v : View} (e : v.came = ρ.came T N C) (a : Cell → ℤ) (ha : ∀ b, a (.bit b) = 0) :
    ∑ c, (a c : Fp) * (ρ.d.value + v.shift) c = (∑ c, a c * ρ.whole T N C c : ℤ) := by
  rw [Int.cast_sum]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : ∀ b, c ≠ .bit b
  · rw [shifted h e c hc, Int.cast_mul]
  · obtain ⟨b, rfl⟩ : ∃ b, c = .bit b := by_contra fun n => hc fun b e => n ⟨b, e⟩
    rw [ha, Int.cast_zero, zero_mul, zero_mul, Int.cast_zero]
theorem factor_second (t t' : Table) (bits w w' r) : Form.factor t bits w (.second r) = Form.factor t' bits w' (.second r) := by
  funext c; rcases c with p | _ | (_ | _ | _ | _ | _) <;> rfl
theorem factor_third (t t' : Table) (bits w w' r) : Form.factor t bits w (.third r) = Form.factor t' bits w' (.third r) := by
  funext c; rcases c with p | _ | (_ | _ | _ | _ | _) <;> first | rfl | (cases p <;> rfl)
theorem lengths (h : ρ.Sizes T N C) : (ρ.v27 T N C).K1 T ∧ (ρ.v27 T N C).K2 T ∧ (ρ.v27 T N C).K3 T := by
  refine ⟨fun b => ?_, le_trans (mul_le_mul_of_nonneg_left ?_ (by decide)) h.2.2.2.1,
    le_trans (mul_le_mul_of_nonneg_left ?_ (by decide)) h.2.2.2.2.1⟩
  · refine le_of_eq_of_le (congrArg (128 * lenSq ·) ?_) (h.2.2.1 b)
    show (∑ i ∈ uploaders T N C, (ρ.f i).projected ρ.P.bits) b + (if b = 54 then Projection.image ρ.P.bits
      (tie (ρ.v24 T N C).gamma (autoOf (ρ.v24 T N C).opened)) 0 else 0) = _
    rw [gamma_eq h, opened_eq h, Finset.sum_apply, ← near_eq]
    rfl
  · refine le_of_eq_of_le (congrArg lenSq (funext fun r => congrArg ZMod.valMinAbs ?_)) (centred_le _)
    refine (sub_zero _).trans ((sum_shifted h rfl _ fun _ => rfl).trans ?_)
    rw [factor_second _ ρ.P.table _ _ ρ.P.weights]
    rfl
  · refine le_of_eq_of_le (congrArg lenSq (funext fun r => congrArg ZMod.valMinAbs ?_)) (centred_le _)
    refine (congrArg₂ (· - ·) (sum_shifted h rfl _ fun _ => rfl) (one_mul _)).trans ((Int.cast_sub ..).symm.trans ?_)
    rw [factor_third _ ρ.P.table _ _ ρ.P.weights]
    rfl

/-! ## The digit sums -/
theorem digit_form (d : Digit) :
    ∑ c, Form.factor ρ.P.table ρ.P.bits ρ.P.weights (.digit d) c * ρ.whole T N C c = (ρ.seen T N C).sums d := by
  obtain ⟨-, a, b, c⟩ := digits_zero ρ.P d
  show ∑ c, (ρ.P.digits d c + if c = .bare (.digit d) then 1 else 0) * ρ.whole T N C c = _
  simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  simp only [Cells.sum_cell, Cells.sum_bare, whole, a, b, c, zero_mul, mul_zero, sum_const_zero, add_zero, near_eq]
  simp only [seen, tuple, sumOn, joint_gamma, Pi.add_apply, Finset.sum_apply]
  simp only [joint, own, Draw.own, Finset.sum_apply]
  ring
theorem truth_digit (h : ρ.Sizes T N C) (d) : ρ.truth (ρ.v28 T N C) (.digit d) = (ρ.seen T N C).sums d := by
  have e : Form.factor (ρ.v25 T N C).table ρ.P.bits ρ.P.weights (.digit d) = Form.factor ρ.P.table ρ.P.bits ρ.P.weights (.digit d) := by
    funext c; rw [table_eq h]; simp only [Form.factor, weight_told]
  show ∑ c, (Form.factor (ρ.v25 T N C).table ρ.P.bits ρ.P.weights (.digit d) c : Fp) * (ρ.d.value + (ρ.v28 T N C).shift) c - 0 = _
  rw [sub_zero, e, sum_shifted h rfl _ fun b => ?_, digit_form]
  exact (congrArg₂ (· + ·) ((digits_zero ρ.P d).1 b) (if_neg nofun)).trans (add_zero _)
theorem sums_small (h : ρ.Sizes T N C) (d) : (ρ.seen T N C).sums d ^ 2 ≤ 183 * 2 ^ 70 * T := by
  rw [← digit_form]; exact h.2.2.2.2.2 d
/-- A digit sum that the coordinator keeps is returned whole. -/
theorem kept (fit : Fit T N C) (h : ρ.Sizes T N C) {d} (e : ∀ v J, ρ.sums v J d = J d) :
    ((ρ.v29 T N C).forms (.digit d)).valMinAbs = (ρ.seen T N C).sums d := by
  rw [show (ρ.v29 T N C).forms (.digit d) = ρ.sums _ _ d from rfl, e, truth_digit h]
  have := sums_small h d
  have most : (T : ℤ) ≤ 128 := by exact_mod_cast fit.room.trans fit.most
  have : |(ρ.seen T N C).sums d| ≤ 5260000000000 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  exact centred_cast (by rw [Checks.P']; omega)
theorem join_digit (a : Target) (y : ZMod a.p) : ((∑ k : Fin (Nat.clog 3 a.p), 3 ^ k.val * Checks.digit y.valMinAbs k : ℤ) : ZMod a.p) = y := by
  rw [Checks.digits_sum _ _ (Checks.valMinAbs_small (modulus_pos a) y), ZMod.coe_valMinAbs]
/-- The joined values n of all uploaders after step 23.2. -/
theorem join_joint (a : Target) : ((join (ρ.joint T N C).n a : ℤ) : ZMod a.p) =
    match a with | .shares l c => ∑ i ∈ uploaders T N C, (join (ρ.f i).n (.shares l c) : ℤ) | _ => 0 := by
  have e : join (ρ.joint T N C).n a = ∑ i ∈ uploaders T N C, join (lowered (ρ.f i).n fun t => (join (ρ.f i).n t : ℤ)) a := by
    simp only [join, joint, own, Draw.own, Finset.sum_apply, mul_sum]
    exact sum_comm
  rw [e, Int.cast_sum]
  rcases a with ⟨l, c⟩ | c | ⟨l, c⟩
  · refine sum_eq_zero fun i _ => ?_
    rw [join]; simp only [lowered, mul_sub, sum_sub_distrib, Int.cast_sub]
    exact sub_eq_zero.2 (join_digit (.rows l c) _).symm
  · refine sum_eq_zero fun i _ => ?_
    rw [join]; simp only [lowered, mul_sub, sum_sub_distrib, Int.cast_sub]
    exact sub_eq_zero.2 (join_digit (.key c) _).symm
  · simp only [join, lowered, sub_zero, Int.cast_sum]
theorem joined_eq (fit : Fit T N C) (h : ρ.Sizes T N C) {a : Target} (e : ∀ k v J, ρ.sums v J ⟨a, k⟩ = J ⟨a, k⟩) :
    ((ρ.v29 T N C).joinedAt a : ZMod a.p) = paired ρ.P ρ.d.made.value (ρ.joint T N C) a + (join (ρ.joint T N C).n a : ℤ) := by
  rw [← join_sums]
  refine congrArg Int.cast ?_
  unfold View.joinedAt join
  exact sum_congr rfl fun k _ => congrArg (3 ^ k.val * ·) (kept fit h (e k))
theorem k4 (fit : Fit T N C) (h : ρ.Sizes T N C) (keeps : ρ.Keeps)
    (key : ∀ c, (∀ k, ((ρ.v29 T N C).forms (.digit ⟨.key c, k⟩)).valMinAbs ^ 2 ≤ 183 * 2 ^ 70 * T) ∧
      ((ρ.v29 T N C).joinedAt (.key c) : ZMod q) = ∑ r, ρ.P.weights.2.1 c r * (ρ.v25 T N C).table.t r) :
    (ρ.v29 T N C).K4 T := by
  refine ⟨fun d => ?_, fun a y hy => ?_⟩
  · by_cases e : ∀ c, d.1 ≠ .key c
    · rw [kept fit h fun v J => keeps v J d e]; exact sums_small h d
    · rcases d with ⟨_ | c | _, k⟩
      exacts [(e nofun).elim, (key c).1 k, (e nofun).elim]
  · rcases a with ⟨l, c⟩ | c | ⟨l, c⟩
    · rw [joined_eq fit h fun k v J => keeps v J _ fun _ => Target.noConfusion, join_joint, paired_rows ρ.P _ _ l c (image ρ.P.A ρ.d.made.s + ρ.δ)]
      refine (add_zero _).trans (Eq.trans ?_ (Option.some.inj hy))
      show _ = Checks.groupTotal (upload (ρ.v25 T N C).table) ρ.P.bits (ρ.v27 T N C).shown l (ρ.P.weights.1 l c)
      rw [table_eq h, shown_eq h]; rfl
    · exact (key c).2.trans (Option.some.inj hy)
    · cases hy
/-- K4 passes on the true digit sums if the claims on t do not see the change of t. -/
theorem k4_true (fit : Fit T N C) (h : ρ.Sizes T N C) (same : ∀ v J, ρ.sums v J = J)
    (unseen : ∀ c, ∑ r, ρ.P.weights.2.1 c r * ρ.δ r = 0) : (ρ.v29 T N C).K4 T := by
  refine k4 fit h (fun v J d _ => congrFun (same v J) d) fun c => ⟨fun k => ?_, ?_⟩
  · rw [kept fit h fun v J => congrFun (same v J) _]; exact sums_small h _
  · refine (joined_eq (a := .key c) fit h fun k v J => congrFun (same v J) _).trans ?_
    rw [join_joint, paired_key, t_eq h]
    simp only [Pi.add_apply, mul_add, sum_add_distrib, unseen]
    rfl
theorem keeps_false (sums : ρ.sums = falseDigits) : ρ.Keeps := by
  rintro v J ⟨_ | c | _, k⟩ e <;> rw [sums]
  exacts [rfl, (e c rfl).elim, rfl]
/-- K4 passes for any change of t if the digit sums of the claims on t are the digits of their totals. -/
theorem k4_false (fit : Fit T N C) (h : ρ.Sizes T N C) (sums : ρ.sums = falseDigits) : (ρ.v29 T N C).K4 T := by
  refine k4 fit h (keeps_false sums) fun c => ?_
  have e (k) : ((ρ.v29 T N C).forms (.digit ⟨.key c, k⟩)).valMinAbs =
      Checks.digit (∑ r, ρ.P.weights.2.1 c r * (ρ.v25 T N C).table.t r).valMinAbs k := by
    rw [show (ρ.v29 T N C).forms (.digit ⟨.key c, k⟩) = ρ.sums _ _ _ from rfl, sums]
    exact centred_cast ((mul_le_mul_of_nonneg_left (Checks.digit_abs ..) (by decide)).trans_lt (by decide))
  refine ⟨fun k => ?_, Eq.trans (congrArg Int.cast ?_) (join_digit (.key c) _)⟩
  · have pos : (1 : ℤ) ≤ T := by exact_mod_cast (Nat.zero_le _).trans_lt fit.few
    rw [e]
    exact ((sq_le_one_iff_abs_le_one _).2 (Checks.digit_abs ..)).trans (by omega)
  · unfold View.joinedAt join
    exact sum_congr rfl fun k _ => congrArg (3 ^ k.val * ·) (e k)

/-! ## The claims on shares -/
theorem dealt_joint : (ρ.dealt T N C).1 = (ρ.joint T N C).dealt.1 ∧
    ∀ l c, (ρ.dealt T N C).2 l c = (∑ i ∈ uploaders T N C, join (ρ.f i).n (.shares l c) : ℤ) := by
  simp only [dealt, Prod.fst_sum, Prod.snd_sum, Draw.dealt, Finset.sum_apply, Int.cast_sum, implies_true, and_true]
  funext k
  simp only [joint, Finset.sum_apply, Int.cast_sum]
/-- The value at 0 in K5 is the list of the dealt values. -/
theorem joined_shares (fit : Fit T N C) (h : ρ.Sizes T N C) (keeps : ρ.Keeps) (l c) : let v := ρ.v30 T N C
    (v.joinedAt (.shares l c) : ZMod (primeQ l)) - ∑ k, v.weights.2.2 l c k * v.opened (.ok k) =
      (ρ.v29 T N C).list (ρ.dealt T N C) l c := by
  show ((ρ.v29 T N C).joinedAt (.shares l c) : ZMod (primeQ l)) - ∑ k, ρ.P.weights.2.2 l c k * (ρ.v24 T N C).opened (.ok k) =
    ∑ k, ρ.P.weights.2.2 l c k * ((ρ.dealt T N C).1 k).val + ((ρ.dealt T N C).2 l c).val
  have e := joined_eq (a := .shares l c) fit h fun k v J => keeps v J _ nofun
  rw [join_joint, paired_shares] at e
  rw [dealt_joint.1, dealt_joint.2, opened_eq h, show ((ρ.v29 T N C).joinedAt (.shares l c) : ZMod (primeQ l)) = _ from e]
  show _ - ∑ k, _ * ((ρ.d.made.value (.ok k) - (ρ.joint T N C).mask (.ok k) : ℤ) : ZMod (primeQ l)) = _
  simp only [Draw.dealt, cast_val, Int.cast_sub, mul_sub, sum_sub_distrib]
  rw [Int.cast_sum]
  ring
theorem opened_ok (h : ρ.Sizes T N C) (k) :
    ((ρ.v31 T N C).opened (.ok k) : ZQ) + (ρ.dealt T N C).1 k = ρ.d.made.ok k := by
  rw [show (ρ.v31 T N C).opened = _ from opened_eq h, dealt_joint.1]
  exact (Int.cast_add ..).symm.trans (congrArg _ (sub_add_cancel ..))
end Graupel.Keygen.Whole.Relay.Path
