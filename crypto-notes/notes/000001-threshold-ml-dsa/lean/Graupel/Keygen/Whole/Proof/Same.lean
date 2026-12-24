import Graupel.Keygen.Whole.Proof.Plan
import Graupel.Keygen.Whole.Proof.Read
import Graupel.Keygen.Whole.Proof.Cells
import Graupel.Keygen.Checks.Proof.Joined
import Common.Tools.Ring
/-! # Key generation: leads with the same vectors, rows and t send the same messages -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common
open Checks (prime primeQ count Bits groupTotal)
open Moulin (Fp)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
namespace Messages
variable (P : Public)

/-! ## The stand-ins -/
theorem sum_pick (b : Fin 55) (r : Fin 512) (m : Fin 28672 → ℤ) : ∑ i, layout.pick b r i * m i =
    m ⟨512 * b + r, by omega⟩ + if b.val = 54 then 2 ^ 16 * m ⟨512 * 55 + r, by omega⟩ else 0 := by
  have e (i : Fin 28672) : layout.pick b r i * m i = (if i = ⟨512 * b + r, by omega⟩ then m i else 0) +
      if i = ⟨512 * 55 + r, by omega⟩ then if b.val = 54 then 2 ^ 16 * m i else 0 else 0 := by
    show (if i.val = 512 * b + r then 1 else if b.val = 54 ∧ i.val = 512 * 55 + r then 2 ^ 16 else 0) * m i = _
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
theorem seen_ext {x y : Seen} (a : x.opened = y.opened) (b : x.shown = y.shown) (c : x.second = y.second)
    (d : x.third = y.third) (e : x.sums = y.sums) : x = y := by cases x; cases y; congr
section
variable (x : Seen) (y : Halves) (t : Vec 6 Fq)
theorem opened_standIn : (standIn P x y t).value - (standIn P x y t).draw.mask = x.opened := sub_sub_cancel ..
theorem gamma_standIn : (tuple P (standIn P x y t).value (standIn P x y t).draw).gamma =
    (standIn P x y t).draw.gamma + nearGamma (autoOf x.opened) := by rw [← opened_standIn P x y t]; rfl
theorem seen_standIn : (tuple P (standIn P x y t).value (standIn P x y t).draw).toSeen = x := by
  have Γ := gamma_standIn P x y t
  generalize e : standIn P x y t = L at Γ
  refine seen_ext (e ▸ opened_standIn P x y t) (funext fun b => funext fun r => ?_) (funext fun r => ?_) (funext fun r => ?_)
    (funext fun d => ?_)
  · have m (i : Fin 28672) : L.draw.m i = if h : i.val / 512 < 55 then x.shown ⟨_, h⟩ (.ofNat _ i) - Projection.image P.bits
        ((group (i / 512)).elim (tie (L.draw.gamma + nearGamma (autoOf x.opened)) (autoOf L.value)) fun g => flat (L.draw.e g))
        0 (.ofNat _ i) else 0 := by subst e; rfl
    show ∑ j, _ * (group b).elim (tie (tuple P L.value L.draw).gamma _) _ j + ∑ i, layout.pick b r i * L.draw.m i = _
    have lt : b.val < 55 := b.isLt
    have b' : (512 * b.val + r.val) / 512 = b := by omega
    have r' : Fin.ofNat 512 (512 * b.val + r.val) = r := Fin.ext (by show _ % 512 = _; omega)
    rw [Γ, sum_pick, m, m, dif_pos (by show (512 * b.val + r.val) / 512 < 55; omega),
      dif_neg (by show ¬ (512 * 55 + r.val) / 512 < 55; omega)]
    simp only [b', r', Projection.image, Pi.zero_apply, mul_zero, ite_self, add_zero, add_sub_cancel]
  · subst e; exact add_sub_cancel ..
  · show thirdOn P L.value (tuple P L.value L.draw).gamma r + _ = _
    rw [Γ]; subst e
    refine (congrArg (· - _ + _) (sum_congr rfl fun k _ => ?_)).trans (add_sub_cancel ..)
    exact congrArg _ ((congrArg _ (mul_zero _)).trans (sub_zero _))
  · show sumOn P L.value (tuple P L.value L.draw).gamma d + _ + _ = _
    rw [Γ]; subst e; exact add_sub_cancel ..
theorem rows_standIn : rowsOf P (tuple P (standIn P x y t).value (standIn P x y t).draw) (standIn P x y t).value = y := by
  have split (v Γ w) : phi v P.table Γ w = phi v P.table Γ 0 + phi 0 P.table 0 w := by
    simp only [← Read.phi_add, add_zero, zero_add]
  rw [rowsOf, gamma_standIn, split, add_assoc]
  exact (congrArg _ (Read.rows_read ..)).trans (add_sub_cancel ..)
theorem key_standIn : image P.A (pairOf (standIn P x y t).value) = t := by
  show P.A.app (modq 0) + modq (fun i => (t i).val) = t
  rw [modq_zero, app_zero, zero_add]
  exact funext fun i => (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)
end

/-! ## Linear maps -/
/-- An additive map of the secrets and Γ is fixed by its values on unit vectors. -/
theorem on_units {ι κ M : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing M]
    (Φ : (ι → ℤ) → (κ → ℤ) → M) (add : ∀ x x' γ γ', Φ (x + x') (γ + γ') = Φ x γ + Φ x' γ') (x γ) :
    Φ x γ = ∑ p, Φ (Pi.single p 1) 0 * x p + ∑ k, Φ 0 (Pi.single k 1) * γ k := by
  let φ : (ι → ℤ) × (κ → ℤ) →+ M := .mk' (fun z => Φ z.1 z.2) fun _ _ => add ..
  have e : (x, γ) = ∑ p, x p • (Pi.single p 1, 0) + ∑ k, γ k • (0, Pi.single k 1) := by
    simp only [Prod.smul_mk, smul_zero, ← prod_mk_sum, sum_const_zero, Prod.mk_add_mk, add_zero, zero_add, ← pi_eq_sum_univ']
  refine (congrArg φ e).trans ?_
  simp only [map_add, map_sum, map_zsmul]
  simp only [zsmul_eq_mul']
  rfl
theorem tie_add (γ γ' a a' : Fin 128 → ℤ) : tie (γ + γ') (a + a') = tie γ a + tie γ' a' := by
  funext j
  simp only [tie, Checks.padded, Pi.add_apply]
  split_ifs
  exacts [by ring, (add_zero _).symm]
theorem projection_add {ι ρ : Type} [Fintype ι] (u : ρ → ι → Fin 4) (v v' : ι → ℤ) (o : ρ → ℤ) (r : ρ) :
    Projection.image u (v + v') o r = Projection.image u v o r + Projection.image u v' 0 r := by
  simp only [Projection.image, Pi.add_apply, mul_add, sum_add_distrib, Pi.zero_apply]; ring
theorem projection_mod {ι κ κ' ρ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] {p : ℕ} (u : ρ → ι → Fin 4) {e c : ι → ℤ}
    {a : κ → ι → ℤ} {z : κ → ℤ} {a' : κ' → ι → ℤ} {z' : κ' → ℤ} (o : ρ → ℤ)
    (h : ∀ j, (e j : ZMod p) = c j - (∑ i, (a i j : ZMod p) * z i + ∑ i, (a' i j : ZMod p) * z' i)) (r : ρ) :
    (Projection.image u e o r : ZMod p) = Projection.image u c 0 r - (∑ i, (Projection.image u (a i) 0 r : ZMod p) * z i +
      ∑ i, (Projection.image u (a' i) 0 r : ZMod p) * z' i) + o r := by
  simp only [Projection.image, Pi.zero_apply, add_zero, Int.cast_add, Int.cast_sum, Int.cast_mul, h, mul_sub, mul_add,
    sum_sub_distrib, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm (s := (univ : Finset κ)), sum_comm (s := (univ : Finset κ'))]
theorem total_eq {R γ ρ ι ι' κ : Type} [CommRing R] [Fintype ρ] [Fintype ι] [Fintype ι'] [Fintype κ] {S : Finset γ} (a : γ → R)
    (β : ρ → R) {s c : γ → ρ → R} {m : γ → ρ → ι → R} {x : ι → R} {m' : γ → ρ → ι' → R} {x' : ι' → R} {k : γ → ρ → κ → R}
    {y : κ → R} (h : ∀ b ∈ S, ∀ r, s b r = c b r - (∑ i, m b r i * x i + ∑ i, m' b r i * x' i) + ∑ i, k b r i * y i) :
    ∑ i, (-∑ b ∈ S, a b * ∑ r, β r * m b r i) * x i + ∑ i, (-∑ b ∈ S, a b * ∑ r, β r * m' b r i) * x' i +
      ∑ i, (∑ b ∈ S, a b * ∑ r, β r * k b r i) * y i = ∑ b ∈ S, a b * ∑ r, β r * (s b r - c b r) := by
  have := Checks.form_eq S a β s c (fun b r => Sum.elim (m b r) (m' b r)) (Sum.elim x x') k y
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
  rw [sum_eq_zero fun b hb => by rw [sum_eq_zero fun r _ => by rw [h b hb r, sub_self, mul_zero], mul_zero]] at this
  exact (sub_eq_zero.1 this.symm).symm

/-! ## The claims on true values -/
variable (x : Place → ℤ) (f : Draw)
theorem modulus_pos : ∀ t : Target, 0 < t.p
  | .rows .. => NeZero.pos _ | .key _ => (by decide : 0 < q) | .shares .. => NeZero.pos _
theorem join_add (n n' : Digit → ℤ) (t : Target) : join (fun d => n d + n' d) t = join n t + join n' t := by
  simp only [join, mul_add, sum_add_distrib]
theorem join_digits {ι : Type} [Fintype ι] (t : Target) (c : ι → Cell) (z : ι → ℤ) :
    ((join (fun d => ∑ i, P.digits d (c i) * z i) t : ℤ) : ZMod t.p) = ∑ i, t.weight P.table P.bits P.weights (c i) * z i := by
  have e (w : ZMod t.p) := Checks.digits_sum _ _ (Checks.valMinAbs_small (modulus_pos t) w)
  simp only [join, mul_sum, Public.digits]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, e, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]
/-- The weights of a claim on the secrets, Γ and the masks m. -/
def paired (t : Target) : ZMod t.p := ∑ p, t.weight P.table P.bits P.weights (.secret p) * x p +
  ∑ k, t.weight P.table P.bits P.weights (.bare (.gamma k)) * (tuple P x f).gamma k +
  ∑ i, t.weight P.table P.bits P.weights (.bare (.mask i)) * f.m i
theorem join_sums (t : Target) : ((join (tuple P x f).sums t : ℤ) : ZMod t.p) = paired P x f t + (join f.n t : ℤ) := by
  show ((join (fun d => ∑ p, P.digits d (.secret p) * x p + ∑ k, P.digits d (.bare (.gamma k)) * (tuple P x f).gamma k +
    ∑ i, P.digits d (.bare (.mask i)) * f.m i + f.n d) t : ℤ) : ZMod t.p) = _
  rw [join_add, join_add, join_add, Int.cast_add, Int.cast_add, Int.cast_add, join_digits, join_digits, join_digits, paired]
/-- The table with the rows y and the vector t. -/
def told (y : Halves) (t : Vec 6 Fq) : Table := { P.table with t, bodiesSk := y.1, bodiesOk := y.2 }
theorem cast_eq {g : Group} {p : ℕ} (h : p ∈ g.primes) {a b : ℤ} (e : a ≡ b [ZMOD (g.primes.prod : ℕ)]) : (a : ZMod p) = b :=
  (ZMod.intCast_eq_intCast_iff ..).2 (e.of_dvd (Int.natCast_dvd_natCast.2 (List.dvd_prod h)))
/-- The error of a group is its rows less the map on the secrets and Γ, modulo each prime of the group. -/
theorem error_mod {b : Fin 55} {l : Fin 34} (h : l ∈ layout.holds b) (Γ : Gamma) (e : Errors) (t j) :
    (((group b).elim (tie Γ (autoOf x)) (fun g => flat (e g)) j : ℤ) : ZMod (prime l)) =
      (upload (told P (phi x P.table Γ e.seeds + e.rows) t)).ct b j -
        (∑ p, ((upload P.table).lin b j (.inl (places p)) : ZMod (prime l)) * x p +
          ∑ k, ((upload P.table).lin b j (.inr k) : ZMod (prime l)) * Γ k) := by
  have h := (mem_filter.1 h).2
  simp only [upload, told, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply, Pi.zero_apply]
  generalize group b = o at h ⊢
  rcases o with _ | g
  · simp only [Option.elim_none]
    rw [← on_units (fun x γ => ((-tie γ (autoOf x) j : ℤ) : ZMod (prime l))) fun x x' γ γ' => by
      rw [show autoOf (x + x') = autoOf x + autoOf x' from rfl, tie_add, Pi.add_apply, neg_add, Int.cast_add]]
    simp
  · simp only [Option.elim_some] at h ⊢
    rw [← on_units (fun x γ => ((flat (g.read (phi x P.table γ 0)) j : ℤ) : ZMod (prime l))) fun x x' γ γ' => by
      rw [← add_zero (0 : Fin 3 → Parts), Read.phi_add, ← Int.cast_add, add_zero]; exact cast_eq h (Read.read_add ..)]
    rw [show phi x P.table Γ e.seeds = phi x P.table Γ 0 + phi 0 P.table 0 e.seeds by
      simp only [← Read.phi_add, add_zero, zero_add], add_assoc, eq_sub_iff_add_eq', ← Int.cast_add]
    exact (cast_eq h ((Read.read_add ..).trans ((Int.ModEq.refl _).add (Read.read_rows ..)))).symm
theorem paired_rows (l c t) : paired P x f (.rows l c) =
    groupTotal (upload (told P (rowsOf P (tuple P x f) x) t)) P.bits (tuple P x f).shown l (P.weights.1 l c) := by
  have e (b) (h : l ∈ layout.holds b) (r) := projection_mod P.bits (fun r => ∑ i, layout.pick b r i * f.m i)
    (error_mod P x h (tuple P x f).gamma f.e t) r
  simp only [Int.cast_sum, Int.cast_mul] at e
  simp only [paired, Target.weight, Checks.groupWeight, groupTotal, Int.cast_sub]
  exact total_eq _ _ fun b h => e b (mem_filter.1 h).2
theorem paired_key (c) : paired P x f (.key c) = ∑ r, P.weights.2.1 c r * image P.A (pairOf x) r := by
  have e (r) := on_units (fun (x : Place → ℤ) (_ : Empty → ℤ) => image P.A (pairOf x) r)
    (fun x x' _ _ => by rw [show pairOf (x + x') = pairOf x + pairOf x' from rfl, image_add, Pi.add_apply]) x 0
  show ∑ p, (∑ r, P.weights.2.1 c r * image P.A (pairOf (Pi.single (places.symm (places p)) 1)) r) * x p + ∑ k, 0 * _ +
    ∑ i, 0 * _ = _
  simp only [e, Equiv.symm_apply_apply, zero_mul, sum_const_zero, add_zero, sum_of_isEmpty, sum_mul, mul_sum, mul_assoc]
  exact sum_comm
theorem paired_shares (l c) : paired P x f (.shares l c) = ∑ k, P.weights.2.2 l c k * x (.ok k) := by
  show _ + ∑ k, 0 * _ + ∑ i, 0 * _ = _
  simp only [zero_mul, sum_const_zero, add_zero]
  exact Cells.sum_ok _ fun p h => by cases p <;> first | exact zero_mul _ | exact (h _ rfl).elim

/-! ## The uploads -/
theorem rows_eq : f.rows P.table =
    (rowsOf P (tuple P x f) x - phi (tuple P x f).opened P.table (nearGamma (autoOf (tuple P x f).opened)) 0,
      image P.A (pairOf x) - image P.A (pairOf (tuple P x f).opened)) := by
  refine Prod.ext ?_ ?_
  · show phi _ _ _ _ + f.e.rows = phi x P.table (f.gamma + nearGamma (autoOf (x - f.mask))) f.e.seeds + f.e.rows -
      phi (x - f.mask) P.table (nearGamma (autoOf (x - f.mask))) 0
    rw [add_sub_right_comm, ← Read.phi_sub, sub_sub_cancel, add_sub_cancel_right, sub_zero]
  · show image P.A (pairOf f.mask) = image P.A (pairOf x) - image P.A (pairOf (x - f.mask))
    rw [show pairOf (x - f.mask) = pairOf x - pairOf f.mask from rfl, image_sub, sub_sub_cancel]
theorem projected_eq : f.projected P.bits = fun b r => (tuple P x f).shown b r - Projection.image P.bits
    ((group b).elim (tie (nearGamma (autoOf (tuple P x f).opened)) (autoOf (tuple P x f).opened)) 0) 0 r := by
  funext b r
  refine eq_sub_of_add_eq ((projection_add ..).symm.trans (congrArg (Projection.image P.bits · _ r) ?_))
  generalize group b = o
  rcases o with _ | g
  · exact (tie_add ..).symm.trans (congrArg _ (funext fun k => add_sub_cancel ..))
  · exact add_zero _
theorem cast_val (l : Fin 6) (a : ℤ) : (((a : ZQ).val : ℕ) : ZMod (primeQ l)) = a := by
  rw [ZMod.natCast_val, ZMod.cast_intCast (by revert l; decide +kernel)]
theorem dealt_eq (l c) : (∑ k, P.weights.2.2 l c k * (f.dealt.1 k).val + (f.dealt.2 l c).val : ZMod (primeQ l)) =
    (join (tuple P x f).sums (.shares l c) : ℤ) - ∑ k, P.weights.2.2 l c k * (tuple P x f).opened (.ok k) := by
  refine Eq.trans ?_ (congrArg (· - _) ((join_sums P x f (.shares l c)).trans (congrArg (· + _) (paired_shares ..)))).symm
  show _ = _ - ∑ k, _ * ((x (.ok k) - f.mask (.ok k) : ℤ) : ZMod (primeQ l))
  simp only [Draw.dealt, cast_val, Int.cast_sub, mul_sub, sum_sub_distrib]
  ring

/-! ## The forms -/
/-- The integers of the long row, and what the bits and the uniform values add. -/
def held : Cell → ℤ | .secret p => x p | c => f.own c
def added (bit : Fin 2 → Fp) (R : Others) : Cell → Fp | .secret _ => 0 | .bit b => bit b | .bare y => R.bare y
theorem whole_eq (L : Lead) (ω R c) : (L.whole ω R).1 c = held L.value L.draw c + added L.bit R c := by
  rcases c with p | b | y
  exacts [(add_zero _).symm, ((congrArg (· + _) Int.cast_zero).trans (zero_add _)).symm, add_comm ..]
/-- The joined values n of a claim with a total. -/
def claimed (s : Seen) (y : Halves) (t : Vec 6 Fq) (a : Target) : ZMod a.p :=
  (join s.sums a : ℤ) - (a.total (told P y t) P.bits P.weights s.shown).getD 0
/-- The value of a form on these integers. -/
def valued (s : Seen) (y : Halves) (t : Vec 6 Fq) : Form → ℤ
  | .bit _ => 0
  | .second r => s.second r
  | .third r => s.third r + 116906 * entry P.bits r 0 - ∑ k : Fin 128, entry P.bits r k * nearGamma (autoOf s.opened) k
  | .digit d => s.sums d - ∑ k, P.digits d (.bare (.gamma k)) * nearGamma (autoOf s.opened) k + lowered 0 (claimed P s y t) d
theorem lowered_eq (d : Digit) : lowered f.n (fun a => (join f.n a : ℤ)) d =
    f.n d + lowered 0 (claimed P (tuple P x f).toSeen (rowsOf P (tuple P x f) x) (image P.A (pairOf x))) d := by
  have e (a : Target) (h : paired P x f a = (a.total (told P (rowsOf P (tuple P x f) x) (image P.A (pairOf x))) P.bits P.weights
      (tuple P x f).shown).getD 0) : claimed P (tuple P x f).toSeen (rowsOf P (tuple P x f) x) (image P.A (pairOf x)) a =
      (join f.n a : ℤ) := by rw [claimed, join_sums, h, add_sub_cancel_left]
  rcases d with ⟨⟨l, c⟩ | c | ⟨l, c⟩, k⟩ <;> simp only [lowered, Pi.zero_apply, zero_sub, ← sub_eq_add_neg]
  · rw [e (.rows l c) (by rw [Target.total, Option.getD_some]; exact paired_rows ..)]
  · rw [e (.key c) (by rw [Target.total, Option.getD_some]; exact paired_key ..)]
theorem digits_zero (d : Digit) : (∀ b, P.digits d (.bit b) = 0) ∧ (∀ r, P.digits d (.bare (.second r)) = 0) ∧
    (∀ r, P.digits d (.bare (.third r)) = 0) ∧ ∀ d', P.digits d (.bare (.digit d')) = 0 := by
  rcases d with ⟨_ | _ | _, k⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact fun _ => (congrArg (Checks.digit · _) (ZMod.valMinAbs_zero _)).trans (Cells.digit_zero _)
theorem form_eq (φ : Form) : ∑ c, φ.factor P.table P.bits P.weights c * held x f c =
    valued P (tuple P x f).toSeen (rowsOf P (tuple P x f) x) (image P.A (pairOf x)) φ := by
  rcases φ with b | r | r | d
  · exact sum_eq_zero fun c _ => by rcases c with _ | _ | _ <;> first | exact zero_mul _ | exact mul_zero _
  · simp only [Cells.sum_cell, Cells.sum_bare, Form.factor, held, Draw.own, zero_mul, sum_const_zero, add_zero, zero_add,
      ite_mul, one_mul, sum_ite_eq, mem_univ, if_true]
    rfl
  · rw [Cells.sum_cell, Cells.sum_auto _ fun p h => by cases p <;> first | exact zero_mul _ | exact (h _ rfl).elim]
    simp only [Cells.sum_bare, Form.factor, held, Draw.own, zero_mul, sum_const_zero, add_zero, zero_add,
      ite_mul, one_mul, sum_ite_eq, mem_univ, if_true, valued, tuple, thirdOn, Pi.add_apply, mul_sub, mul_add, sum_sub_distrib,
      sum_add_distrib, neg_mul, sum_neg_distrib, mul_left_comm (rounded _), mul_assoc]
    ring
  · obtain ⟨-, a, b, c⟩ := digits_zero P d
    show ∑ c, (P.digits d c + if c = .bare (.digit d) then 1 else 0) * held x f c = _
    simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    simp only [Cells.sum_cell, Cells.sum_bare, held, Draw.own, a, b, c, lowered_eq P x f, zero_mul, mul_zero, sum_const_zero,
      add_zero, valued]
    simp only [tuple, sumOn, Pi.add_apply, mul_add, sum_add_distrib]
    ring
end Messages
open Messages

theorem standsIn : StandsIn := fun _ _ _ h =>
  ⟨(seen_standIn ..).symm, (rows_standIn ..).symm, (key_standIn ..).symm, h⟩
theorem sameUploads : SameUploads := fun P L L' h => by
  refine ⟨?_, ?_, congrArg Seen.opened h.1, fun l c => ?_⟩
  · rw [rows_eq P L.value, rows_eq P L'.value, h.1, h.2.1, h.2.2.1]
  · rw [projected_eq P L.value, projected_eq P L'.value, h.1]
  · rw [dealt_eq P L.value, dealt_eq P L'.value, h.1]
theorem sameForms : SameForms := fun P L L' ω R φ h => by
  simp only [whole_eq, mul_add, sum_add_distrib, ← Int.cast_mul, ← Int.cast_sum, form_eq]
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
end Graupel.Keygen.Whole
