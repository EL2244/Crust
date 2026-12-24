import Mathlib
import Witnesses
import VerifierQueries
/-! The prover whose secret, noise and mask are 0. With it Ver accepts balanced values for every oracle, in every
form and at all seven sets; the games can be won; variants with a rule left out fail; and the conditions of the
main theorems hold together at the page's parameters. -/
open Finset Function

namespace FieldChallenge
open OneWordPerRow SlopeRowCount RingModQ
variable {d : ℕ} [NeZero d] {K : Type} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type} [Field F]
  {sp : Scheme P F} {CW Dg Msg : Type} {A : Fin sp.M → sp.Vec}

section zero
/-- every challenge has a representative that passes the check on z₀ -/
def Params.Short (pp : Params P F) : Prop := ∀ c, ∃ κ, pp.φ κ = c ∧ P.nrm κ ≤ pp.τ

theorem short_of {pp : Params P F} (hv : pp.Valid) (G : ℝ) (h0 : 0 < G) (hg : P.nrm pp.g = √G) (h : √(d * G / 4) ≤ pp.τ) :
    pp.Short := fun c => by
  obtain ⟨x, rfl⟩ := hv.quot.surj c
  obtain ⟨k, hd⟩ := hv.pow2
  obtain ⟨j, hj, e⟩ := cov_ideal P 1 one_pos (Ideal.span {pp.g}) pp.g (Ideal.mem_span_singleton_self _)
    (unit_of_ne P _ hd _ fun z => (Real.sqrt_pos.2 h0).ne (by simpa [z, Neg.nrm] using hg)) _ hg.le (co P x)
  refine ⟨x - j, by rw [map_sub, (hv.quot.ker j).2 (Ideal.mem_span_singleton.1 hj), sub_zero], le_trans ?_ h⟩
  rw [Real.sqrt_div' _ (by norm_num), Real.sqrt_mul (by positivity), show √4 = 2 by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num, ← co_norm, AddSubgroupClass.coe_sub, map_sub]
  simpa [mq] using e

theorem rnd_zero : rnd P 0 = 0 := by simp [rnd, show ⌊(2⁻¹ : ℝ)⌋ = 0 by norm_num [Int.floor_eq_iff]]

theorem rnd_close (m : ℕ+) (x : K) (i : Fin d) :
    |P.b.repr (((m : ℕ) : ℝ)⁻¹ • (rnd P (((m : ℕ) : ℝ) • x) : K) - x) i| ≤ 1 / (2 * (m : ℕ)) := by
  have m0 : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.pos
  have r : P.b.repr (rnd P (((m : ℕ) : ℝ) • x) : K) i = ⌊(m : ℕ) * P.b.repr x i + 1 / 2⌋ := by
    rw [← bZ_cast, rnd, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]; simp
  have a := Int.floor_le ((m : ℕ) * P.b.repr x i + 1 / 2)
  have b := Int.lt_floor_add_one ((m : ℕ) * P.b.repr x i + 1 / 2)
  rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, r, smul_eq_mul, inv_mul_eq_div,
    div_sub' m0.ne', abs_div, abs_of_pos m0, ← div_div]
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- the bound of a row leaves room for rounding to precision 1/m -/
def RowType.Room (t : RowType) (d : ℕ) : Prop := (if t.list then 1 else √d) / (2 * (t.m : ℕ)) ≤ t.β

/-- Under the secret 0, the noise 0 and U = 0, every challenge is answered at one input, with any z₁ that leaves
room for rounding. -/
theorem all_answered {pp : Params P F} {ρ Y : Type} [AddCommGroup Y] [Module F Y] (hs : pp.Short) (S : Stmt pp ρ Y)
    (hu : ∀ r, (S.all r).u = 0) (hU : S.U = 0) (z : Fin pp.n → P.R) (hr : ∀ r, (S.row r).ty.Room d) (B0 : 0 ≤ pp.B)
    (hz : ∑ k, P.nrm (z k) ^ 2 / pp.sz ^ 2 + pp.M * (d / (2 * (pp.key.m : ℕ) * pp.key.β) ^ 2) ≤ pp.B ^ 2) :
    ∃ W Θ, ∀ c, ∃ κ, (⟨κ, z, 0⟩ : Proof pp ρ).Answers S W Θ c := by
  refine ⟨(⟨0, z, 0⟩ : Proof pp ρ).W S.toRows, S.L ((⟨0, z, 0⟩ : Proof pp ρ).ζ S.toRows), fun c => ?_⟩
  obtain ⟨κ, rfl, hκ⟩ := hs c
  have hb : ∀ κ r, (⟨κ, z, 0⟩ : Proof pp ρ).hbar S.toRows r = (S.all r).lin z := fun κ r => by
    simp [Proof.hbar, Row.frac, hu]
  have h1 : ∀ r i, |P.b.repr ((⟨κ, z, 0⟩ : Proof pp ρ).f S.toRows r) i| ≤ 1 / (2 * ((S.all r).ty.m : ℕ)) :=
    fun r i => by simpa [Proof.f, Proof.h] using rnd_close (P := P) _ _ i
  have h2 : ∀ r, P.nrm ((⟨κ, z, 0⟩ : Proof pp ρ).f S.toRows r) ^ 2 ≤ d / (2 * ((S.all r).ty.m : ℕ)) ^ 2 := fun r => by
    rw [Neg.nrm, Real.sq_sqrt (by positivity)]
    exact (sum_le_card_nsmul _ _ _ fun i _ => sq_le_sq' (abs_le.1 (h1 r i)).1 (abs_le.1 (h1 r i)).2).trans
      (le_of_eq (by simp [div_eq_mul_inv, mul_pow, mul_comm]))
  refine ⟨κ, ⟨hκ, Real.sqrt_le_iff.2 ⟨B0, le_trans (add_le_add_right ?_ _) hz⟩, fun r => ?_⟩, rfl,
    funext fun r => by simp [Proof.W, Proof.h, hb], ?_⟩
  · refine (sum_le_card_nsmul _ _ (d / (2 * (pp.key.m : ℕ)) ^ 2 / pp.key.β ^ 2) fun j _ =>
      div_le_div_of_nonneg_right (h2 (.inl j)) (sq_nonneg _)).trans
      (le_of_eq ?_)
    simp [mul_pow, div_div]
  · have := hr r
    unfold Row.Bd RowType.Room at *
    split_ifs at *
    · exact fun i => (h1 (.inr r) i).trans this
    · refine le_trans (Real.le_sqrt_of_sq_le (h2 (.inr r))) (le_trans (le_of_eq ?_) this)
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]; rfl
  · rw [Proof.Θ, hU, smul_zero, sub_zero]; congr 1; funext r; simp [Proof.ζ, Proof.h, hb]

variable {H : Oracle sp CW Dg Msg}
theorem zero_pass {pp : Params P F} {ρ : Type} (S : Rows pp ρ) (hu : ∀ r, (S.all r).u = 0) (κ : P.R)
    (h1 : P.nrm κ ≤ pp.τ) (h2 : 0 ≤ pp.B) (h3 : ∀ r, 0 ≤ (S.row r).ty.β) :
    (⟨κ, 0, 0⟩ : Proof pp ρ) = S.proof 0 0 (0 + κ • (1, 0, 0)) ∧ (⟨κ, 0, 0⟩ : Proof pp ρ).Norms S ∧ S.W 0 0 0 = 0 ∧
      S.wd 0 0 0 = 0 ∧ (fun r => pp.μ (S.row r).ty.D (S.Γ 0 0 (.inr r))) = 0 := by
  have hh : ∀ x r, S.h 0 0 (x, 0, 0) r = 0 := fun x r => by
    simp [Rows.h, Rows.Γ, Params.that, Params.ψ, Params.scale, rnd_zero, dv]
  have hb : ∀ r, (⟨κ, 0, 0⟩ : Proof pp ρ).hbar S r = 0 := fun r => by simp [Proof.hbar, hu, Row.lin, Row.frac]
  have hf : ∀ r, (⟨κ, 0, 0⟩ : Proof pp ρ).f S r = 0 := fun r => by simp [Proof.f, Proof.h, hb, rnd_zero]
  refine ⟨?_, ⟨h1, by simpa [Params.star, hf, Neg.nrm], fun r => by simp [Row.Bd, hf, Neg.nrm, h3]⟩,
    funext fun r => ?_, funext fun r => ?_, funext fun r => ?_⟩
  · simp [Rows.proof, hh, hb, rnd_zero]; rfl
  · simp [Rows.W, show S.h 0 0 0 _ = 0 from hh 0 _, md]
  · simp [Rows.wd, show S.h 0 0 0 _ = 0 from hh 0 _, dv]
  · simp [Params.μ, Rows.Γ, Params.ψ, Params.scale, rnd_zero, dv]

/-- the conditions under which the prover with secret 0, noise 0 and mask 0 never starts again -/
structure Scheme.Ready (sp : Scheme P F) : Prop extends base : sp.Valid where
  short : sp.Short
  B0 : 0 ≤ sp.B
  β0 : 0 ≤ sp.edge.β
  ne : sp.iw ≠ sp.iv

theorem proves_zero (hv : sp.Ready) (ξ : CInput sp CW Dg) (h1 : ξ.adv.t1 = 0) (h2 : ξ.adv.t2 = 0)
    (h3 : ∀ r, (ξ.rows r).2.2.2 = 0 ∧ 0 ≤ (ξ.rows r).1.β) {κ} (a : sp.φ κ = H (.c { ξ with W := 0, Θ := 0 }))
    (b : P.nrm κ ≤ sp.τ) : ξ.words A H 0 0 = 0 ∧ Proves A H ξ 0 0 ⟨κ, 0, 0⟩ := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := zero_pass (ξ.stmt A H.vectors).toRows
    (by rintro (r | r | r); exacts [congrFun h1 r, congrFun h2 r, (h3 r).1]) κ b hv.B0
    (by rintro (r | r); exacts [(hv.t2 r).2.le, (h3 r).2])
  exact ⟨z5, 0, κ, by simp, by rw [a, z3, z4, map_zero], z1, z2⟩

/-- the advert of the secret 0 with noise 0: all words are 0, and the offsets are v on the row for v and w on the
others -/
def zeroAdv (cw : CW) (pk : Dg) (v w : F) : Advert sp CW Dg := ⟨0, 0, fun r => if r = sp.iv then v else w, cw, pk⟩

/-- For every matrix, oracle and balanced values u, Ver accepts a close in the general form. -/
theorem Close.zero_key (hv : sp.Ready) (H : Oracle sp CW Dg Msg) (k) (k3 : 3 ≤ k) (hk : k ≤ sp.cls)
    (msg : Msg) (pk : Dg) (cw : Fin k → CW) (u : Fin k → ℤ) (w : Fin k → F) (hV : |∑ i, u i| < 2 ^ 63) :
    ∃ π, Close.Accepts A ⟨k, ∑ i, u i, msg, fun i => zeroAdv (cw i) pk (u i) (w i),
      fun i => w i + H (.x0 (zeroAdv (cw i) pk (u i) (w i))) * u i, 0, 0, 0, 0, 0, fun i => u i, π⟩ H := by
  let cl := fun π => (⟨k, ∑ i, u i, msg, fun i => zeroAdv (cw i) pk (u i) (w i),
      fun i => w i + H (.x0 (zeroAdv (cw i) pk (u i) (w i))) * u i, 0, 0, 0, 0, 0, fun i => u i, π⟩ : Close sp CW Dg Msg)
  choose κ a b using fun i => hv.short (H (.c { (cl fun _ => ⟨0, 0, 0⟩).input A H i with W := 0, Θ := 0 }))
  have := fun i => proves_zero (A := A) (H := H) hv ((cl fun i => ⟨κ i, 0, 0⟩).input A H i) rfl rfl
    (by rintro ⟨_, _ | _⟩ <;> exact ⟨rfl, hv.β0⟩) ((a i).trans (by
      simp only [Close.input, CInput.fill]; congr 3; funext ⟨_, t⟩; cases t <;> rfl)) (b i)
  exact ⟨_, (cl _).complete hv.base k3 hk hV 0 0 (fun i => (this i).2) 0 (fun i => (this i).1) (fun i => u i) w 0 0
    (by simp [cl]) (by simp [cl, zeroAdv]) (by simp [cl, zeroAdv, hv.ne]) (by simp) (fun _ => rfl) (by simp [cl])
    (by simp [cl])⟩

/-- The same in the two-party form, for any tags and any V, Υ and Y that meet the relations. -/
theorem Close2.zero_key (hv : sp.Ready) (H : Oracle sp CW Dg Msg) (cl : Close2 sp CW Dg Msg) (hV : |cl.V| < 2 ^ 63)
    (h0 : cl.blinder = 0 ∧ ∀ i, (cl.adv i).t1 = 0 ∧ (cl.adv i).t2 = 0)
    (tag : ∀ i, cl.tag i = (cl.adv i).off sp.iw + H (.x0 (cl.adv i)) * (cl.adv i).off sp.iv)
    (Y : ∀ i, cl.Y' H i = cl.x H * (cl.adv i).off sp.iv) : ∃ π, Close2.Accepts A { cl with π := π } H := by
  choose κ a b using fun i => hv.short (H (.c { cl.input A H i with W := 0, Θ := 0 }))
  have := fun i => proves_zero (A := A) (H := H) hv (Close2.input A { cl with π := fun i => ⟨κ i, 0, 0⟩ } H i)
    (h0.2 i).1 (h0.2 i).2 (fun _ => ⟨congrFun h0.1 i, hv.β0⟩) ((a i).trans (by
      simp only [Close2.input, CInput.fill]; rfl)) (b i)
  refine ⟨fun i => ⟨κ i, 0, 0⟩, hV, fun i => verify_honest hv.base _ (this i).2 ((congrArg _ (this i).1).trans ((map_zero _).trans
    (Prod.ext ?_ ?_).symm))⟩
  · change cl.tag i - _ - _ * _ = 0
    rw [tag]; ring
  · exact sub_eq_zero.2 (Y i)

open Tied in
/-- the rows of the secret 0, for a close with ties -/
def zeroCore {k0 : Type} [Field k0] [Algebra k0 F] {sp : TScheme P F k0} (H : OracleT sp CW Dg Msg) (k) (msg : Msg)
    (pk : Dg) (cw : Fin k → CW) (u : Fin k → ℤ) (w : Fin k → F) : Core sp CW Dg Msg :=
  ⟨k, ∑ i, u i, msg, fun i => zeroAdv (cw i) pk (u i) (w i),
    fun i => w i + H (.base (.x0 (zeroAdv (cw i) pk (u i) (w i)))) * u i, 0, 0, 0, 0, 0, 0, 0, 0, fun i => u i⟩

open Tied in
theorem zeroCore_honest {k0 : Type} [Field k0] [Algebra k0 F] {sp : TScheme P F k0} (hv : sp.Ready) (H : OracleT sp CW Dg Msg)
    {k} (hk : k ≤ sp.cls) (msg pk cw u w) (hV : |∑ i, u i| < 2 ^ 63) :
    (zeroCore H k msg pk cw u w).Honest H (fun _ _ => 0) (fun i => u i) w := by
  have p : ∀ k i j, sp.pad k i j (fun _ => 0) = 0 := fun _ _ _ => map_zero _
  have n : ∀ k i j, sp.blinder k i j (fun _ => 0) = 0 := fun _ _ _ => map_zero _
  refine ⟨hk, hV, (Int.cast_sum ..).symm, by simp [zeroCore, zeroAdv], by simp [zeroCore, zeroAdv, hv.ne],
    by simp [zeroCore, Core.x0], fun i t => ?_, fun i => (add_eq_left.2 (sum_eq_zero fun _ _ => p ..)).symm,
    fun i j _ => by rw [p, p, n, n]; simp [zeroCore]; exact ⟨rfl, rfl⟩⟩
  rw [sub_zero, ← Pi.zero_def, map_zero]; cases t <;> rfl

open Tied in
/-- The same with ties. -/
theorem Tied.CloseT.zero_key {sp : TScheme P F F} {A} (hv : sp.Valid) (hr : sp.Ready) (β0 : 0 ≤ sp.lst.β)
    (H : OracleT sp CW Dg Msg) {k} (hk : k ≤ sp.cls) (msg pk cw u w) (hV : |∑ i, u i| < 2 ^ 63) :
    ∃ π, CloseT.Accepts A H ⟨zeroCore H k msg pk cw u w, π⟩ := by
  let cl := fun π => (⟨zeroCore H k msg pk cw u w, π⟩ : CloseT sp CW Dg Msg)
  choose κ a b using fun i => hr.short (H.base (.c { (cl fun _ => ⟨0, 0, 0⟩).input A H i with W := 0, Θ := 0 }))
  have := fun i => proves_zero (A := A) (H := H.base) hr ((cl fun i => ⟨κ i, 0, 0⟩).input A H i) rfl rfl
    (by rintro (_ | _ | _); exacts [⟨rfl, β0⟩, ⟨rfl, hr.β0⟩, ⟨rfl, hr.β0⟩])
    ((a i).trans (by simp only [CloseT.input, CInput.fill]; rfl)) (b i)
  exact ⟨_, (cl _).complete hv 0 0 (fun i => (this i).2) (fun i => (this i).1) (zeroCore_honest hr H hk msg pk cw u w hV)⟩

open Tied in
/-- The same with ties and digits. -/
theorem Tied.CloseD.zero_key [Finite F] {k0 : Type} [Field k0] [Algebra k0 F] {sp : TScheme P F k0} {A} (hv : sp.Valid)
    (hr : sp.Ready) (β0 : 0 ≤ sp.lst.β) {b : Module.Basis (Fin 2) k0 F} (hb : b 0 = 1) (H : OracleT sp CW Dg Msg) {k}
    (hk : k ≤ sp.cls) (msg pk cw u w) (hV : |∑ i, u i| < 2 ^ 63) :
    ∃ π, CloseD.Accepts b A H ⟨zeroCore H k msg pk cw u w, fun _ => pk, 0, 0, 0, π⟩ := by
  let cl := fun π => (⟨zeroCore H k msg pk cw u w, fun _ => pk, 0, 0, 0, π⟩ : CloseD sp CW Dg Msg)
  have e : ∀ π π' i, (cl π).rel b H i = (cl π').rel b H i ∧ (cl π).val b H i = (cl π').val b H i :=
    fun _ _ _ => ⟨funext (by rintro (_ | _) <;> rfl), funext (by rintro (_ | _) <;> rfl)⟩
  have g : ∀ π π' i, (cl π).γ b H i = (cl π').γ b H i := fun π π' i => by
    unfold CloseD.γ CloseD.G; rw [(e π π' i).1, (e π π' i).2]
  choose κ a c using fun i => hr.short (H.base (.c { (cl fun _ => ⟨0, 0, 0⟩).input b A H i with W := 0, Θ := 0 }))
  have := fun i => proves_zero (A := A) (H := H.base) hr ((cl fun i => ⟨κ i, 0, 0⟩).input b A H i) rfl rfl
    (by rintro ((_ | _ | _) | _); exacts [⟨rfl, β0⟩, ⟨rfl, hr.β0⟩, ⟨rfl, hr.β0⟩, ⟨rfl, hr.β0⟩])
    ((a i).trans (by
      simp only [CloseD.input, CInput.fill]; congr 3
      rw [g (fun _ => ⟨0, 0, 0⟩) fun i => ⟨κ i, 0, 0⟩, (e (fun _ => ⟨0, 0, 0⟩) (fun i => ⟨κ i, 0, 0⟩) i).1])) (c i)
  refine ⟨_, (cl fun i => ⟨κ i, 0, 0⟩).complete hv hb 0 0 (fun i => (this i).2) (m := 0)
    (fun i => (this i).1.trans (funext (by rintro (_ | _ | _) <;> rfl))) (zeroCore_honest hr H hk msg pk cw u w hV)
    (fun _ _ => (map_zero _).symm) fun i t => ((zero_add _).trans (sum_eq_zero fun r _ => ?_)).symm⟩
  rw [show (fun x : Option _ => x.elim (0 : F) fun _ => 0) = 0 from funext (by rintro (_ | _) <;> rfl), map_zero,
    smul_zero]

section assets
open Assets
variable {sp : AScheme P F} {A : Fin sp.M → sp.Vec}
theorem Assets.answers_zero (hv : sp.Valid) (hr : sp.Ready) (H : OracleA sp CW Dg Msg) (ξ : CInputA sp CW Dg)
    (h1 : ξ.adv.t1 = 0) (h2 : ξ.adv.t2 = 0) (h3 : ∀ r, (ξ.rows r).2.2.2 = 0 ∧ 0 ≤ (ξ.rows r).1.β) (holds : ξ.Holds 0)
    (o : ξ.o = 0) {κ} (a : sp.φ κ = H (.c { ξ with W := 0, Θ := 0, ω := 0 })) (b : P.nrm κ ≤ sp.τ) :
    (ξ.fill A H.vectors ⟨κ, 0, 0⟩).Answers A H.vectors ⟨κ, 0, 0⟩ (H (.c (ξ.fill A H.vectors ⟨κ, 0, 0⟩))) := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := zero_pass (ξ.stmt A H.vectors).toRows
    (by rintro (r | r | r); exacts [congrFun h1 r, congrFun h2 r, (h3 r).1]) κ b hr.B0
    (by rintro (r | r); exacts [(hv.t2 r).2.le, (h3 r).2])
  exact Assets.complete hv ξ 0 0 0 κ z5.symm z4.symm z1 (by simp) z2 holds (by simp [o, ← Pi.zero_def])
    (a.trans (by congr 3 <;> simp [z3]))

theorem Assets.bar_eq {k} {u : Fin k → ℤ × ℕ} {V : Public} (h : Balanced u V) (γ : F) :
    ∑ i, ((u i).1 : F) / (γ - (u i).2) = V.bar γ := by
  rw [← sum_fiberwise_of_maps_to (t := univ.image (fun i => (u i).2) ∪ V.listed)
    (fun i hi => mem_union_left _ (mem_image_of_mem _ hi)), Public.bar,
    sum_subset (subset_union_right (s₁ := univ.image fun i => (u i).2) (s₂ := V.listed)) fun s _ hs => by simp [Public.at, hs]]
  refine sum_congr rfl fun s _ => ?_
  rw [← h s, Int.cast_sum, sum_div]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

def zeroAdvA (cw : CW) (pk : Dg) (u : ℤ × ℕ) (w : F) : Advert sp.toScheme CW Dg :=
  ⟨0, 0, fun r => if r = sp.iv then u.1 else if r = sp.ia then u.2 else w, cw, pk⟩

variable (hv : sp.Valid) (hr : sp.Ready) (n1 : sp.ia ≠ sp.iv) (n2 : sp.iw ≠ sp.ia) (H : OracleA sp CW Dg Msg) (msg : Msg)
  (pk : Dg) {V : Public} (hV : V.Ok sp.nA)
include hv hr n1 n2 hV
/-- The same with hidden assets, unless γ is refused. -/
theorem Assets.CloseA.zero_key {k} (k3 : 3 ≤ k) (hk : k ≤ sp.cls) (cw : Fin k → CW) (u : Fin k → ℤ × ℕ) (w : Fin k → F)
    (hu : ∀ i, (u i).2 < 2 ^ 32) (bal : Balanced u V) {adv} (ha : adv = fun i => zeroAdvA (cw i) pk (u i) (w i))
    (hγ : ∀ t : ℕ, t < 2 ^ 32 → H (.γ k adv V) ≠ t) : ∃ Z π, CloseA.Accepts A ⟨k, V, msg, adv, fun i => w i +
      H (.base (.x0 (adv i))) * (u i).1 + H (.base (.x0 (adv i))) ^ 2 * (u i).2, 0, 0, fun _ => pk, 0, 0, 0, 0, Z, 0, π⟩ H := by
  have hi : ∀ i, (adv i).off sp.iv = (u i).1 ∧ (adv i).off sp.ia = (u i).2 := by simp [ha, zeroAdvA, n1]
  let cl := fun π => (⟨k, V, msg, adv, fun i => w i + H (.base (.x0 (adv i))) * (u i).1 +
    H (.base (.x0 (adv i))) ^ 2 * (u i).2, 0, 0, fun _ => pk, 0, 0, 0, 0,
    fun i => (u i).1 / (H (.γ k adv V) - (u i).2), 0, π⟩ : CloseA sp CW Dg Msg)
  choose κ a b using fun i => hr.short (H (.c { (cl fun _ => ⟨0, 0, 0⟩).input A H i with W := 0, Θ := 0, ω := 0 }))
  have := fun i => answers_zero (A := A) hv hr H ((cl fun i => ⟨κ i, 0, 0⟩).input A H i) (by subst ha; rfl)
    (by subst ha; rfl) (by rintro (_ | ⟨_, _ | _⟩) <;> exact ⟨rfl, hr.β0⟩) ⟨(map_zero _).trans (Prod.ext
      (show 0 = tagValue (adv i) _ _ by simp [cl, tagValue, ha, zeroAdvA, hr.ne, n1, n2]; ring) (funext fun j => by
        show 0 = CloseA.Y' _ H i j
        simp [cl, CloseA.Y'])), by
      show ((u i).1 / (H (.γ k adv V) - (u i).2) - CInputA.ℓ _ 0) * (H (.γ k adv V) - (0 + (adv i).off _)) = 0 + (adv i).off _
      simp [hi, div_mul_cancel₀ _ (sub_ne_zero.2 (hγ _ (hu i)))]⟩ rfl ((a i).trans (by
      simp only [CloseA.input, CInputA.fill, CInput.fill]; congr 3; congr 1
      funext t; rcases t with _ | ⟨_, _ | _⟩ <;> rfl)) (b i)
  refine ⟨_, _, k3, hk, hV, hγ, this, ?_⟩
  simpa [cl, CloseA.γ] using bar_eq bal _

/-- The same in the two-party form, unless γ or x is refused. -/
theorem Assets.CloseA2.zero_key (hk : 2 ≤ sp.cls) (cw : Fin 2 → CW) (u : Fin 2 → ℤ × ℕ) (w : Fin 2 → F)
    (hu : ∀ i, (u i).2 < 2 ^ 32) (bal : Balanced u V) {adv} (ha : adv = fun i => zeroAdvA (cw i) pk (u i) (w i))
    (hγ : ∀ t : ℕ, t < 2 ^ 32 → H (.γ 2 adv V) ≠ t) (hx : ∀ X V γ, H (.x X V γ) ≠ 0) :
    ∃ Y π, CloseA2.Accepts A ⟨V, msg, adv, fun i => w i + H (.base (.x0 (adv i))) * (u i).1 +
      H (.base (.x0 (adv i))) ^ 2 * (u i).2, 0, 0, Y, fun _ => pk, 0, 0, π⟩ H := by
  have hi : ∀ i, (adv i).off sp.iv = (u i).1 ∧ (adv i).off sp.ia = (u i).2 := by simp [ha, zeroAdvA, n1]
  let cl := fun Y π => (⟨V, msg, adv, fun i => w i + H (.base (.x0 (adv i))) * (u i).1 +
    H (.base (.x0 (adv i))) ^ 2 * (u i).2, 0, 0, Y, fun _ => pk, 0, 0, π⟩ : CloseA2 sp CW Dg Msg)
  let x := (cl 0 fun _ => ⟨0, 0, 0⟩).x H
  let r := fun i => ((u i).1 : F) / (H (.γ 2 adv V) - (u i).2)
  have hY : ∀ π i, (cl (x * r 0) π).Y' H i = x * r i := fun π i => by
    fin_cases i
    · rfl
    · show 0 + x * V.bar (H (.γ 2 adv V)) - x * r 0 = x * r 1
      rw [← bar_eq bal, Fin.sum_univ_two]; ring
  choose κ a b using fun i =>
    hr.short (H (.c { (cl (x * r 0) fun _ => ⟨0, 0, 0⟩).input A H i with W := 0, Θ := 0, ω := 0 }))
  have := fun i => answers_zero (A := A) hv hr H ((cl (x * r 0) fun i => ⟨κ i, 0, 0⟩).input A H i)
    (by subst ha; rfl) (by subst ha; rfl) (by rintro (_ | _) <;> exact ⟨rfl, hr.β0⟩) ⟨(map_zero _).trans
      (show 0 = tagValue (adv i) _ _ by simp [cl, tagValue, ha, zeroAdvA, hr.ne, n1, n2]; ring), by
      show (x⁻¹ * CloseA2.Y' _ H i - x⁻¹ * 0) * (H (.γ 2 adv V) - (0 + (adv i).off _)) = 0 + (adv i).off _
      rw [hY, inv_mul_cancel_left₀ (show x ≠ 0 from hx _ _ _)]
      simp [r, hi, div_mul_cancel₀ _ (sub_ne_zero.2 (hγ _ (hu i)))]⟩ rfl
    ((a i).trans (by simp only [CloseA2.input, CInputA.fill, CInput.fill]; rfl)) (b i)
  exact ⟨_, _, hk, hV, hγ, hx _ _ _, this⟩
end assets

end zero

section games
open Tied
variable {C : CW → ℤ → F → Prop} (msg : Msg) (pk : Dg)

theorem early_zero {H : Oracle sp CW Dg Msg} {cw : CW} {u v : ℤ} {w : F} (hv : v ∈ Set.Ico (-2 ^ 51) (2 ^ 51) ∧ C cw v w)
    (h : u = v ∨ ∀ adv, H (.x0 adv) = 0) :
    Early C H (zeroAdv cw pk u w) (w + H (.x0 (zeroAdv cw pk u w)) * u) v :=
  ⟨hv.1, w, hv.2, by rcases h with rfl | h; exacts [rfl, by simp [h]]⟩

variable {k : ℕ} (cw : Fin k → CW) (u v : Fin k → ℤ) (w : Fin k → F)
  (hv : ∀ i, v i ∈ Set.Ico (-2 ^ 51) (2 ^ 51) ∧ C (cw i) (v i) (w i)) (hV : |∑ i, u i| < 2 ^ 63)
include pk hv hV

/-- The general form. The strings cw commit to values v, and the rows hold values u. If u = v, or if the oracle
returns x₀ = 0, Ver accepts a close for V = ∑ u and the early proofs hold. If ∑ v ≠ ∑ u this wins the game. -/
theorem plays_general (hr : sp.Ready) (k3 : 3 ≤ k) (hk : k ≤ sp.cls) (H : Oracle sp CW Dg Msg)
    (h : u = v ∨ ∀ adv, H (.x0 adv) = 0) : ∃ (cl : Close sp CW Dg Msg) (e : cl.k = k), cl.msg = msg ∧ cl.V = ∑ i, u i ∧
      cl.Accepts A H ∧ (∀ i, Early C H (cl.adv i) (cl.tag i) (v (i.cast e))) ∧
      (∑ i, v i ≠ ∑ i, u i → Output.Wins A C H (.inl ⟨cl, v ∘ .cast e⟩)) ∧
      ∀ A', Asks (Output.Reads A' · (.inl ⟨cl, v ∘ .cast e⟩)) (9 * k ^ 2) :=
  have ⟨_, a⟩ := Close.zero_key (A := A) hr H k k3 hk msg pk cw u w hV
  have e := fun i => early_zero pk (hv i) (h.imp_left (congrFun · i))
  ⟨_, rfl, rfl, rfl, a, e, fun ne => ⟨a, e, ne⟩, fun _ => Close.ver _ _⟩

/-- The same with ties. -/
theorem plays_ties {sp : TScheme P F F} {A} (h1 : sp.Valid) (hr : sp.Ready) (β0 : 0 ≤ sp.lst.β) (hk : k ≤ sp.cls)
    (H : OracleT sp CW Dg Msg) (h : u = v ∨ ∀ adv, H.base (.x0 adv) = 0) :
    ∃ (cl : CloseT sp CW Dg Msg) (e : cl.k = k), cl.msg = msg ∧ cl.V = ∑ i, u i ∧ cl.Accepts A H ∧
      (∀ i, Early C H.base (cl.adv i) (cl.tag i) (v (i.cast e))) ∧
      (∑ i, v i ≠ ∑ i, u i → orWins winsT A C H (.inr ⟨cl, v ∘ .cast e⟩)) ∧
      ∀ A', Asks (orReads readsT A' · (.inr ⟨cl, v ∘ .cast e⟩)) (11 * (k * (k + (sp.rows k + (sp.T0 + 1))))) :=
  have ⟨_, a⟩ := CloseT.zero_key (A := A) h1 hr β0 H hk msg pk cw u w hV
  have e := fun i => early_zero pk (hv i) (h.imp_left (congrFun · i))
  ⟨_, rfl, rfl, rfl, a, e, fun ne => ⟨a, e, ne⟩, fun _ => CloseT.ver _ _⟩

/-- The same with ties and digits. -/
theorem plays_digits [Finite F] {k0 : Type} [Field k0] [Algebra k0 F] {sp : TScheme P F k0} {A} (h1 : sp.Valid)
    (hr : sp.Ready) (β0 : 0 ≤ sp.lst.β) {b : Module.Basis (Fin 2) k0 F} (hb : b 0 = 1) (hk : k ≤ sp.cls)
    (H : OracleT sp CW Dg Msg) (h : u = v ∨ ∀ adv, H.base (.x0 adv) = 0) :
    ∃ (cl : CloseD sp CW Dg Msg) (e : cl.k = k), cl.msg = msg ∧ cl.V = ∑ i, u i ∧ cl.Accepts b A H ∧
      (∀ i, Early C H.base (cl.adv i) (cl.tag i) (v (i.cast e))) ∧
      (∑ i, v i ≠ ∑ i, u i → orWins (winsD b) A C H (.inr ⟨cl, v ∘ .cast e⟩)) ∧
      ∀ A', Asks (orReads (readsD b) A' · (.inr ⟨cl, v ∘ .cast e⟩)) (12 * (k * (k + (sp.rows k + (sp.T0 + 1) + 2)))) :=
  have ⟨_, a⟩ := CloseD.zero_key (A := A) h1 hr β0 hb H hk msg pk cw u w hV
  have e := fun i => early_zero pk (hv i) (h.imp_left (congrFun · i))
  ⟨_, rfl, rfl, rfl, a, e, fun ne => ⟨a, e, ne⟩, fun _ => CloseD.ver _ _ _⟩
end games

section two
variable {C : CW → ℤ → F → Prop} (msg : Msg) (pk : Dg) (cw : Fin 2 → CW) (w : Fin 2 → F) (hr : sp.Ready)
  (H : Oracle sp CW Dg Msg)
include pk hr

/-- The same in the two-party form. -/
theorem plays_two (u v : Fin 2 → ℤ) (hv : ∀ i, v i ∈ Set.Ico (-2 ^ 51) (2 ^ 51) ∧ C (cw i) (v i) (w i))
    (hV : |∑ i, u i| < 2 ^ 63) (h : u = v ∨ ∀ adv, H (.x0 adv) = 0) :
    ∃ cl : Close2 sp CW Dg Msg, cl.msg = msg ∧ cl.V = ∑ i, u i ∧ cl.Accepts A H ∧
      (∀ i, Early C H (cl.adv i) (cl.tag i) (v i)) ∧ (∑ i, v i ≠ ∑ i, u i → Output.Wins A C H (.inr (cl, v))) ∧
      ∀ A', Asks (Output.Reads A' · (.inr (cl, v))) 16 := by
  let cl := fun Y => (⟨∑ i, u i, msg, fun i => zeroAdv (cw i) pk (u i) (w i),
    fun i => w i + H (.x0 (zeroAdv (cw i) pk (u i) (w i))) * u i, 0, 0, Y, fun _ => ⟨0, 0, 0⟩⟩ : Close2 sp CW Dg Msg)
  obtain ⟨π, a⟩ := Close2.zero_key (A := A) hr H (cl ((cl 0).x H * u 0)) hV ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    (by simp [cl, zeroAdv, hr.ne]) fun i => by
      fin_cases i <;> simp [cl, zeroAdv, Close2.Y', Close2.x, Close2.X, Close2.lab]; ring
  have e := fun i => early_zero pk (hv i) (h.imp_left (congrFun · i))
  exact ⟨_, rfl, rfl, a, e, fun ne => ⟨a, e, ne⟩, fun _ => Close2.ver _ _⟩

include msg in
/-- An input left out of a challenge: if x does not depend on Υ, or x₀ does not depend on the offsets, Ver accepts
any committed values v against any V. -/
theorem late_choice (v : Fin 2 → F) (V : ℤ) (hV : |V| < 2 ^ 63)
    (h : (∀ X Υ, H (.x { X with Υ := Υ }) = H (.x X)) ∨ ∀ a o, H (.x0 { a with off := o }) = H (.x0 a)) :
    ∃ cl : Close2 sp CW Dg Msg, cl.V = V ∧ cl.Accepts A H ∧
      ∀ i, (cl.adv i).cw = cw i ∧ cl.tag i = w i + H (.x0 (cl.adv i)) * v i := by
  let cl := fun (u w' : Fin 2 → F) Υ Y => (⟨V, msg, fun i => zeroAdv (cw i) pk (u i) (w' i),
    fun i => w i + H (.x0 (zeroAdv (cw i) pk (u i) (w' i))) * v i, 0, Υ, Y, fun _ => ⟨0, 0, 0⟩⟩ : Close2 sp CW Dg Msg)
  rcases h with h | h
  · have e : ∀ Υ Y, (cl v w Υ Y).x H = (cl v w 0 0).x H := fun Υ _ => h ((cl v w 0 0).X H) Υ
    obtain ⟨π, a⟩ := Close2.zero_key (A := A) hr H (cl v w ((cl v w 0 0).x H * (v 0 + v 1 - V)) ((cl v w 0 0).x H * v 0))
      hV ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩ (by simp [cl, zeroAdv, hr.ne]) fun i => by
        simp only [Close2.Y', e]; generalize (cl v w 0 0).x H = x; fin_cases i <;> simp [cl, zeroAdv]; ring
    exact ⟨_, rfl, a, fun _ => ⟨rfl, rfl⟩⟩
  · let u : Fin 2 → F := ![V, 0]
    let w' := fun i => w i + H (.x0 (zeroAdv (cw i) pk 0 0)) * (v i - u i)
    obtain ⟨π, a⟩ := Close2.zero_key (A := A) hr H (cl u w' 0 ((cl u w' 0 0).x H * V)) hV ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
      (fun i => by
        have : H (.x0 (zeroAdv (cw i) pk (u i) (w' i))) = H (.x0 (zeroAdv (cw i) pk 0 0)) := h (zeroAdv (cw i) pk 0 0) _
        simp only [cl, this]; simp [zeroAdv, hr.ne, w']; ring)
      fun i => by fin_cases i <;> simp [cl, u, zeroAdv, Close2.Y', Close2.x, Close2.X, Close2.lab]
    exact ⟨_, rfl, a, fun _ => ⟨rfl, rfl⟩⟩

include msg in
/-- The range of v is needed: for every oracle, Ver accepts V = 0 with tags that fit the values p₀ and 0. -/
theorem range_needed {v : Fin 2 → ℤ} (hv : v = ![(ringChar F : ℤ), 0]) :
    ∃ cl : Close2 sp CW Dg Msg, cl.V = 0 ∧ cl.Accepts A H ∧
      (∀ i, (cl.adv i).cw = cw i ∧ cl.tag i = w i + H (.x0 (cl.adv i)) * v i) ∧ ∑ i, v i ≠ cl.V := by
  obtain ⟨π, a⟩ := Close2.zero_key (A := A) hr H ⟨0, msg, fun i => zeroAdv (cw i) pk 0 (w i), w, 0, 0, 0,
    fun _ => ⟨0, 0, 0⟩⟩ (by simp) ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩ (by simp [zeroAdv, hr.ne])
    fun i => by fin_cases i <;> simp [zeroAdv, Close2.Y']
  exact ⟨_, rfl, a, fun i => ⟨rfl, by fin_cases i <;> simp [hv]⟩, by have := hr.char; simp [hv]; omega⟩
end two

section assets
open Assets
variable {sp : AScheme P F} {A : Fin sp.M → sp.Vec} {C : CW → ℤ × ℕ → F → Prop} (h1 : sp.Valid) (hr : sp.Ready)
  (n1 : sp.ia ≠ sp.iv) (n2 : sp.iw ≠ sp.ia) (H : OracleA sp CW Dg Msg) (msg : Msg) (pk : Dg) {V : Public}
  (hV : V.Ok sp.nA) (hγ : ∀ k adv, ∀ t : ℕ, t < 2 ^ 32 → H (.γ k adv V) ≠ t)

theorem early_zeroA {H : OracleA sp CW Dg Msg} {cw : CW} {u v w} (hv : v ∈ Assets.range) (hc : C cw v w)
    (h : u = v ∨ ∀ adv, H (.base (.x0 adv)) = 0) : Assets.Early C H (zeroAdvA cw pk u w)
      (w + H (.base (.x0 (zeroAdvA cw pk u w))) * u.1 + H (.base (.x0 (zeroAdvA cw pk u w))) ^ 2 * u.2) v :=
  ⟨hv, w, hc, by rcases h with rfl | h; exacts [rfl, by simp [h]]⟩
include h1 hr n1 n2 pk hV hγ

/-- The same with hidden assets, for an oracle whose γ is not refused. An imbalance in any one asset s wins. -/
theorem plays_assets {k} (k3 : 3 ≤ k) (hk : k ≤ sp.cls) (cw : Fin k → CW) (u v : Fin k → ℤ × ℕ) (w : Fin k → F)
    (hv : ∀ i, (v i).1 ∈ Set.Ico (-2 ^ 51) (2 ^ 51) ∧ (v i).2 < 2 ^ 32 ∧ (u i).2 < 2 ^ 32 ∧ C (cw i) (v i) (w i))
    (bal : ∀ s, ∑ i with (u i).2 = s, (u i).1 = V.at s) (h : u = v ∨ ∀ adv, H (.base (.x0 adv)) = 0) :
    ∃ (cl : CloseA sp CW Dg Msg) (e : cl.k = k), cl.msg = msg ∧ cl.V = V ∧ cl.Accepts A H ∧
      (∀ i, Assets.Early C H (cl.adv i) (cl.tag i) (v (i.cast e))) ∧
      (∀ s, ∑ i with (v i).2 = s, (v i).1 ≠ V.at s → Assets.Output.Wins A C H (.inl ⟨cl, v ∘ .cast e⟩)) ∧
      ∀ A', Asks (Assets.Output.Reads A' · (.inl ⟨cl, v ∘ .cast e⟩)) (11 * k ^ 2) := by
  obtain ⟨Z, π, a⟩ := CloseA.zero_key (A := A) h1 hr n1 n2 H msg pk hV k3 hk cw u w (fun i => (hv i).2.2.1) bal rfl
    (hγ _ _)
  have e := fun i => early_zeroA pk ⟨(hv i).1, (hv i).2.1⟩ (hv i).2.2.2 (h.imp_left (congrFun · i))
  exact ⟨_, rfl, rfl, rfl, a, e, fun s ne => ⟨a, e, fun b => ne (b s)⟩, fun _ => CloseA.ver _ _ ⟨0, show 0 < k by omega⟩⟩

/-- The same in the two-party form, for an oracle whose x is not 0. -/
theorem plays_assets_two (hk : 2 ≤ sp.cls) (hx : ∀ X V γ, H (.x X V γ) ≠ 0) (cw : Fin 2 → CW) (u v : Fin 2 → ℤ × ℕ)
    (w : Fin 2 → F)
    (hv : ∀ i, (v i).1 ∈ Set.Ico (-2 ^ 51) (2 ^ 51) ∧ (v i).2 < 2 ^ 32 ∧ (u i).2 < 2 ^ 32 ∧ C (cw i) (v i) (w i))
    (bal : ∀ s, ∑ i with (u i).2 = s, (u i).1 = V.at s) (h : u = v ∨ ∀ adv, H (.base (.x0 adv)) = 0) :
    ∃ cl : CloseA2 sp CW Dg Msg, cl.msg = msg ∧ cl.V = V ∧ cl.Accepts A H ∧
      (∀ i, Assets.Early C H (cl.adv i) (cl.tag i) (v i)) ∧
      (∀ s, ∑ i with (v i).2 = s, (v i).1 ≠ V.at s → Assets.Output.Wins A C H (.inr (cl, v))) ∧
      ∀ A', Asks (Assets.Output.Reads A' · (.inr (cl, v))) 20 := by
  obtain ⟨Y, π, a⟩ := CloseA2.zero_key (A := A) h1 hr n1 n2 H msg pk hV hk cw u w (fun i => (hv i).2.2.1) bal rfl
    (hγ _ _) hx
  have e := fun i => early_zeroA pk ⟨(hv i).1, (hv i).2.1⟩ (hv i).2.2.2 (h.imp_left (congrFun · i))
  exact ⟨_, rfl, rfl, a, e, fun s ne => ⟨a, e, fun b => ne (b s)⟩, fun _ => CloseA2.ver _ _⟩
end assets

section bounds
open Matrix
/-- the honest cw commits to its value, for every seed that gives a word -/
theorem Generator.commits {Val} {range : Set Val} {nv nw} (G : Generator F range nv nw) (M) {v} (hv : v ∈ range) {sd w}
    (hw : G.word (G.G2 sd) = some w) : G.Commits M (G.G1 sd + M *ᵥ Sum.elim (G.enc v) (G.G2 sd)) v w :=
  ⟨hv, sd, hw, rfl⟩

theorem exists_generator {Val} (range : Set Val) (nv) (h : range.ncard = 2 ^ nv) :
    ∃ G : Generator F range nv 0, ∀ x, G.word x = some 0 := by
  classical
  have : Finite range := Nat.finite_of_card_ne_zero (by rw [Nat.card_coe_set_eq, h]; positivity)
  obtain ⟨e⟩ : Nonempty (range ≃ Bits nv) := Finite.card_eq.1 (by rw [Nat.card_coe_set_eq, h]; simp)
  exact ⟨⟨0, 0, fun v => if h : v ∈ range then e ⟨v, h⟩ else 0, fun a ha b hb h => by
    simp only [dif_pos ha, dif_pos hb] at h; exact congrArg Subtype.val (e.injective h), fun _ => some 0⟩, fun _ => rfl⟩

theorem card_values : (Set.Ico (-2 ^ 51 : ℤ) (2 ^ 51)).ncard = 2 ^ 52 := by
  rw [← coe_Ico, Set.ncard_coe_finset, Int.card_Ico]; rfl

variable [Finite F]
/-- A bound on the balance game is positive at 16 queries. -/
theorem Bound.pos (hr : sp.Ready) {β} (h : Bound sp β) : 0 < β 16 := by
  have := hr.finite
  have : ∀ ξ : Query sp (Bits 568) Unit Unit, Finite ξ.Out := fun ξ => by cases ξ <;> infer_instance
  obtain ⟨G, hG⟩ := exists_generator (F := F) _ 52 card_values
  let H : Oracle sp (Bits 568) Unit Unit := fun ξ => by cases ξ <;> exact 0
  obtain ⟨cl, -, -, -, -, a, b⟩ := plays_two (A := 0) () () _ 0 hr H ![1, 0] 0
    (fun _ => ⟨by simp, G.commits 0 (by simp) (hG (G.G2 0))⟩) (by simp) (.inr fun _ => rfl)
  obtain ⟨Dom, T, c, e⟩ := can_win (S := Setup sp 52 0) (fun s => Output.Reads s.1)
    (fun s H a => a.Wins s.1 (G.Commits s.2) H) (s := (0, 0)) (a (by simp)) fun s => b s.1
  exact e.trans_le (h _ _ _ G H Dom _ T c)

open Tied in
/-- The same with ties, through the two-party form. -/
theorem BoundTied.pos {k0 : Type} [Field k0] [Algebra k0 F] {sp : TScheme P F k0} (hr : sp.Ready) {α : Type} {R W β}
    (h : BoundTied (α := α) sp Unit R W β) : 0 < β 16 := by
  have := hr.finite
  have : Finite k0 := Finite.of_injective _ (algebraMap k0 F).injective
  have : ∀ ξ : QueryT sp (Bits 568) (Bits 256) Unit, Finite ξ.Out := fun ξ => by
    rcases ξ with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;>
      first | infer_instance | exact Finite.of_injective _ DFunLike.coe_injective
  obtain ⟨G, hG⟩ := exists_generator (F := F) _ 52 card_values
  let H : OracleT sp (Bits 568) (Bits 256) Unit := fun
    | .base ξ => by cases ξ <;> exact 0
    | .χ _ | .χ' _ | .dg _ | .x _ | .γ _ => 0
  obtain ⟨cl, -, -, -, -, a, b⟩ := plays_two (A := 0) () 0 _ 0 hr H.base ![1, 0] 0
    (fun _ => ⟨by simp, G.commits 0 (by simp) (hG (G.G2 0))⟩) (by simp) (.inr fun _ => rfl)
  obtain ⟨Dom, T, c, e⟩ := can_win (S := Setup sp.toScheme 52 0) (fun s => orReads R s.1)
    (fun s H a => orWins W s.1 (G.Commits s.2) H a) (s := (0, 0)) (H0 := H) (a := .inl (.inr (cl, 0))) (a (by simp))
    fun s => (b s.1).base
  exact e.trans_le (h _ G H Dom _ T c)

open Assets in
/-- The same with assets: one unit of asset 1 is spent, and one unit of asset 2 is created. -/
theorem BoundAssets.pos {sp : AScheme P F} (h1 : sp.Valid) (hr : sp.Ready) (n1 : sp.ia ≠ sp.iv) (n2 : sp.iw ≠ sp.ia)
    (hk : 2 ≤ sp.cls) {β} (h : BoundAssets sp β) : 0 < β 20 := by
  have := hr.finite
  have : ∀ ξ : QueryA sp (Bits 600) Unit Unit, Finite ξ.Out := fun ξ => by
    rcases ξ with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> infer_instance
  obtain ⟨G, hG⟩ := exists_generator (F := F) Assets.range 84 (by
    rw [show Assets.range = Set.Ico (-2 ^ 51) (2 ^ 51) ×ˢ Set.Iio (2 ^ 32) from rfl, Set.ncard_prod, card_values,
      ← coe_range, Set.ncard_coe_finset, card_range, ← pow_add])
  let H : OracleA sp (Bits 600) Unit Unit := fun
    | .base ξ => by cases ξ <;> exact 0
    | .lab .. | .ctx .. => ()
    | .γ .. | .x .. | .c _ => (2 ^ 32 : ℕ)
  have ne : ∀ t : ℕ, t < 2 ^ 32 → ((2 ^ 32 : ℕ) : F) ≠ t := fun t ht e => by
    have := hr.char
    exact ht.ne' (CharP.natCast_injOn_Iio F (ringChar F) (by simp; omega) (by simp; omega) e)
  have r : ∀ i, ![(1, 1), (-1, 2)] i ∈ Assets.range := fun i => by fin_cases i <;> simp [Assets.range]
  obtain ⟨cl, -, -, -, -, a, b⟩ := plays_assets_two (A := 0) h1 hr n1 n2 H () () (V := ⟨∅, 0⟩) (by simp [Public.Ok])
    (fun _ _ => ne) hk (fun _ _ _ e => ne 0 (by norm_num) (e.trans Nat.cast_zero.symm)) _ 0 ![(1, 1), (-1, 2)] 0
    (fun i => ⟨(r i).1, (r i).2, by simp, G.commits 0 (r i) (hG (G.G2 0))⟩) (by simp [Public.at]) (.inr fun _ => rfl)
  obtain ⟨Dom, T, c, e⟩ := can_win (S := Setup sp.toScheme 84 0) (fun s => Assets.Output.Reads s.1)
    (fun s H a => a.Wins s.1 (G.Commits s.2) H) (s := (0, 0)) (a 1 (by decide)) fun s => b s.1
  exact e.trans_le (h _ _ _ G H Dom _ T c)
end bounds

section sets
open Fields Certificates
/-- the bounds leave room for rounding on every row, beside any z₁ with |z₁|² ≤ 1000 s_z² -/
def Scheme.Room (sp : Scheme P F) : Prop := (∀ r, (sp.ty r).Room d) ∧ sp.edge.Room d ∧
  1000 + sp.M * (d / (2 * (sp.key.m : ℕ) * sp.key.β) ^ 2) ≤ sp.B ^ 2

theorem Table.ready (t : Table) {g : P.R} {φ : P.R →+* F} (hv : (t.scheme g φ).Valid) (G : ℕ) (hg : P.nrm g = √G)
    (h : 0 < G ∧ d * G / 4 ≤ t.τ2 ∧ 0 ≤ t.edge.β) : (t.scheme g φ).Ready :=
  ⟨hv, short_of hv.toValid G (by exact_mod_cast h.1) hg (Real.sqrt_le_sqrt (by simpa using (Rat.cast_le (K := ℝ)).2 h.2.1)),
    Real.sqrt_nonneg _, by change (0 : ℝ) ≤ t.edge.β; exact_mod_cast h.2.2, by simp [Table.scheme]⟩

omit [NeZero d] in
theorem Table.room (t : Table) (g : P.R) (φ : P.R →+* F)
    (h : (∀ e ∈ t.edge :: t.t2.map (·.2), 0 < e.β ∧ d ≤ (2 * (e.2.1 : ℕ) * e.β) ^ 2) ∧ 0 ≤ t.B2 ∧
      1000 + t.M * (d / (2 * (t.key.2.1 : ℕ) * t.key.β) ^ 2) ≤ t.B2) : (t.scheme g φ).Room := by
  have row : ∀ e ∈ t.edge :: t.t2.map (·.2), ∀ b, (e.ty b).Room d := fun e he b => by
    obtain ⟨x, y⟩ := h.1 e he
    rify at x y
    have := e.2.1.pos
    change √d / (2 * (e.2.1 : ℕ)) ≤ (e.β : ℝ)
    rw [div_le_iff₀' (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨by positivity, y⟩
  refine ⟨fun r => row _ (.tail _ (List.mem_map_of_mem (List.get_mem _ _))) _, row _ (.head _) _, ?_⟩
  change 1000 + (t.M : ℝ) * (d / (2 * (t.key.2.1 : ℕ) * (t.key.β : ℝ)) ^ 2) ≤ √t.B2 ^ 2
  rw [Real.sq_sqrt (by exact_mod_cast h.2.1)]; exact_mod_cast h.2.2

omit [NeZero d] in
theorem nrm_eq (x : K) (n : Fin d → ℤ) (h : ∀ i, P.b.repr x i = n i) (G : ℕ) (e : ∑ i, n i ^ 2 = G) : P.nrm x = √G := by
  simp only [Neg.nrm, h]; exact_mod_cast congrArg (fun z : ℤ => √z) e

theorem nrm_g {K' : Type} [CommRing K'] [Algebra ℝ K'] (P : Neg 128 K) (P' : Neg 64 K') :
    P.nrm (gA P) = √(5 : ℕ) ∧ P'.nrm (gB P') = √(19 : ℕ) ∧ P'.nrm (gC P') = √(19 : ℕ) := by
  have a : ((gA P : P.R) : K) = P.b 0 + P.b 1 + P.b 31 - P.b 32 - P.b 64 := by simp [gA, XR, P.hb]
  have b : ((gB P' : P'.R) : K') = (4 : ℝ) • P'.b 0 - P'.b 9 - P'.b 55 + P'.b 60 := by
    simp [gB, XR, P'.hb, Algebra.smul_def, map_ofNat]; rfl
  have c : ((gC P' : P'.R) : K') = (4 : ℝ) • P'.b 0 + P'.b 2 + P'.b 6 + P'.b 62 := by
    simp [gC, XR, P'.hb, Algebra.smul_def, map_ofNat]; rfl
  refine ⟨nrm_eq _ (Pi.single 0 1 + Pi.single 1 1 + Pi.single 31 1 - Pi.single 32 1 - Pi.single 64 1) ?_ _ (by decide +kernel),
    nrm_eq _ (4 • Pi.single 0 1 - Pi.single 9 1 - Pi.single 55 1 + Pi.single 60 1) ?_ _ (by decide +kernel),
    nrm_eq _ (4 • Pi.single 0 1 + Pi.single 2 1 + Pi.single 6 1 + Pi.single 62 1) ?_ _ (by decide +kernel)⟩ <;>
    simp [a, b, c, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- All seven sets meet the conditions of the theorems above, and six of them those of all_answered. -/
theorem ready {K' : Type} [CommRing K'] [Algebra ℝ K'] {P : Neg 128 K} {P' : Neg 64 K'} {φ : P.R →+* ZMod pA}
    {φ' : P'.R →+* ZMod pB} {φ'' : P'.R →+* FC} (h : IsQuot P (gA P) φ) (h' : IsQuot P' (gB P') φ')
    (h'' : IsQuot P' (gC P') φ'') :
    (∀ t ∈ [set2, set3, set2a], (t.scheme (gA P) φ).Ready) ∧ (∀ t ∈ [set5, set8, set5a], (t.scheme (gB P') φ').Ready) ∧
    (set16.scheme (gC P') φ'').Ready ∧ (∀ t ∈ [set2, set3], (t.scheme (gA P) φ).Room) ∧
    (∀ t ∈ [set5, set8, set5a], (t.scheme (gB P') φ').Room) ∧ (set16.scheme (gC P') φ'').Room ∧ listType.Room 64 := by
  obtain ⟨a, b, c⟩ := nrm_g P P'
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨⟨set2.ready (sets128 h).1.1 _ a (by decide +kernel), set3.ready (sets128 h).2.1.1 _ a (by decide +kernel),
      set2a.ready (sets128 h).2.2.1 _ a (by decide +kernel)⟩,
    ⟨set5.ready (sets64 h').1.1 _ b (by decide +kernel), set8.ready (sets64 h').2.1.1 _ b (by decide +kernel),
      set5a.ready (sets64 h').2.2.1 _ b (by decide +kernel)⟩, set16.ready (set64sq h'').1 _ c (by decide +kernel),
    ⟨set2.room _ _ (by decide +kernel), set3.room _ _ (by decide +kernel)⟩, ⟨set5.room _ _ (by decide +kernel),
      set8.room _ _ (by decide +kernel), set5a.room _ _ (by decide +kernel)⟩, set16.room _ _ (by decide +kernel),
    by norm_num [listType, RowType.Room]⟩
end sets

section instances
open Fields Certificates Tied
/-- every word has one encoding, and G₂ takes every value -/
def Generator.Full {Val} {range : Set Val} {nv nw} (G : Generator F range nv nw) : Prop :=
  (∀ w, ∃! x, G.word x = some w) ∧ Surjective G.G2

theorem Generator.Full.commits {Val} {range : Set Val} {nv nw} {G : Generator F range nv nw} (h : G.Full) (M) {v}
    (hv : v ∈ range) (w) : ∃ cw, G.Commits M cw v w := by
  obtain ⟨x, hx, -⟩ := h.1 w
  obtain ⟨sd, rfl⟩ := h.2 x
  exact ⟨_, G.commits M hv hx⟩

theorem full_generator [Finite F] (hF : Nat.card F ≤ 2 ^ 192) {Val} (range : Set Val) (nv) (h : range.ncard = 2 ^ nv)
    (G1) : ∃ G : Generator F range nv (Nat.clog 2 (Nat.card F)), G.G1 = G1 ∧ G.Full := by
  classical
  obtain ⟨G, -⟩ := exists_generator (F := F) range nv h
  have := Fintype.ofFinite F
  obtain ⟨e⟩ : Nonempty (F ↪ Bits (Nat.clog 2 (Nat.card F))) := Embedding.nonempty_of_card_le (by
    simpa using Nat.le_pow_clog (b := 2) one_lt_two _)
  exact ⟨⟨G1, (· ∘ Fin.castLE (Nat.clog_le_of_le_pow hF)), G.enc, G.enc_inj, partialInv e⟩, rfl,
    fun w => ⟨e w, (partialInv_of_injective e.injective _ _).2 rfl,
      fun x hx => ((partialInv_of_injective e.injective _ _).1 hx).symm⟩,
    (Fin.castLE_injective _).surjective_comp_right⟩

theorem card_assets : Assets.range.ncard = 2 ^ 84 := by
  rw [show Assets.range = Set.Ico (-2 ^ 51) (2 ^ 51) ×ˢ Set.Iio (2 ^ 32) from rfl, Set.ncard_prod, card_values,
    ← coe_range, Set.ncard_coe_finset, card_range, ← pow_add]

/-- The conditions of Theorem 1 hold together at the set of class 3, for any G₁: an attacker in the general form
with three parties stays within 81 queries and wins with positive probability. -/
theorem balance_premises (G1) : ∃ φ : _ →+* ZMod pA, let sp := set3.scheme (gA (std 128)) φ
    sp.Valid ∧ ∃ G : Generator (ZMod pA) (Set.Ico (-2 ^ 51 : ℤ) (2 ^ 51)) 52 (Nat.clog 2 (Nat.card (ZMod pA))),
      G.G1 = G1 ∧ G.Full ∧ ∃ (H0 : Oracle sp (Bits 568) (Bits 256) Unit) (Dom : _) (T : Setup sp 52 _ → Alg _ _ _),
        (∀ s, (T s).Within Dom 81 (Output.Reads s.1)) ∧
        0 < dens {p : Setup sp 52 _ × Oracles H0 Dom | ((T p.1).run p.2.1).Wins p.1.1 (G.Commits p.1.2) p.2.1} := by
  obtain ⟨φ, h⟩ := fieldA (std 128)
  obtain ⟨_, h'⟩ := fieldB (std 64)
  obtain ⟨_, h''⟩ := fieldC (std 64)
  have hr := (ready h h' h'').1 set3 (by simp)
  refine ⟨φ, hr.base, ?_⟩
  have g := full_generator (F := ZMod pA) (by rw [Nat.card_zmod]; decide +kernel) _ 52 card_values G1
  generalize Nat.clog 2 (Nat.card (ZMod pA)) = nw at g ⊢
  obtain ⟨G, a, hG⟩ := g
  obtain ⟨cw, hc⟩ := hG.commits 0 (v := 0) (by simp) 0
  have := hr.finite
  have : ∀ ξ : Query (set3.scheme (gA _) φ) (Bits 568) (Bits 256) Unit, Finite ξ.Out := fun ξ => by
    cases ξ <;> infer_instance
  let H : Oracle (set3.scheme (gA _) φ) (Bits 568) (Bits 256) Unit := fun ξ => by cases ξ <;> exact 0
  obtain ⟨cl, e, -, -, -, -, w, b⟩ := plays_general (F := ZMod pA) (A := 0) (k := 3) () 0 (fun _ => cw) 1 0 0
    (fun _ => ⟨by simp, hc⟩) (by simp) hr le_rfl le_rfl H (.inr fun _ => rfl)
  exact ⟨G, a, hG, H, can_win (S := Setup _ 52 _) (fun s => Output.Reads s.1)
    (fun s H a => a.Wins s.1 (G.Commits s.2) H) (s := (0, 0)) (w (by simp)) fun s => b s.1⟩

/-- The same for Theorem 4 at the set of class 5 with assets, with three parties and 99 queries. -/
theorem assets_premises (G1) : ∃ φ : _ →+* ZMod pB,
    let sp : Assets.AScheme _ _ := ⟨set5a.scheme (gB (std 64)) φ, (2 : Fin 4), 16⟩
    sp.Valid ∧ ∃ G : Generator (ZMod pB) Assets.range 84 (Nat.clog 2 (Nat.card (ZMod pB))),
      G.G1 = G1 ∧ G.Full ∧ ∃ (H0 : Assets.OracleA sp (Bits 600) (Bits 256) Unit) (Dom : _)
        (T : Setup sp.toScheme 84 _ → Alg _ _ _), (∀ s, (T s).Within Dom 99 (Assets.Output.Reads s.1)) ∧
        0 < dens {p : Setup sp.toScheme 84 _ × Oracles H0 Dom |
          ((T p.1).run p.2.1).Wins p.1.1 (G.Commits p.1.2) p.2.1} := by
  obtain ⟨_, h⟩ := fieldA (std 128)
  obtain ⟨φ, h'⟩ := fieldB (std 64)
  obtain ⟨_, h''⟩ := fieldC (std 64)
  have hr := (ready h h' h'').2.1 set5a (by simp)
  refine ⟨φ, ?_⟩
  intro sp
  have hv : sp.Valid := ⟨hr.base, hr.v⟩
  have g := full_generator (F := ZMod pB) (by rw [Nat.card_zmod]; decide +kernel) _ 84 card_assets G1
  generalize Nat.clog 2 (Nat.card (ZMod pB)) = nw at g ⊢
  obtain ⟨G, a, hG⟩ := g
  let v : Fin 3 → ℤ × ℕ := ![(1, 1), (-1, 2), (0, 0)]
  have r : ∀ i, v i ∈ Assets.range := fun i => by fin_cases i <;> simp [v, Assets.range]
  choose cw hc using fun i => hG.commits 0 (r i) 0
  have := hr.finite
  have : ∀ ξ : Assets.QueryA sp (Bits 600) (Bits 256) Unit, Finite ξ.Out := fun ξ => by
    rcases ξ with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;> infer_instance
  let H : Assets.OracleA sp (Bits 600) (Bits 256) Unit := fun
    | .base ξ => by cases ξ <;> exact 0
    | .lab .. | .ctx .. => 0
    | .γ .. | .x .. | .c _ => (2 ^ 32 : ℕ)
  have ne : ∀ t : ℕ, t < 2 ^ 32 → ((2 ^ 32 : ℕ) : ZMod pB) ≠ t := fun t ht e => by
    have := sizes.2.2.1.2.1
    exact ht.ne' (CharP.natCast_injOn_Iio _ pB (by simp; omega) (by simp; omega) e)
  obtain ⟨cl, e, -, -, -, -, w, b⟩ := plays_assets (A := 0) hv hr (show (2 : Fin 4) ≠ 0 by decide)
    (show (1 : Fin 4) ≠ 2 by decide) H () 0 (V := ⟨∅, 0⟩) (by simp [Assets.Public.Ok]) (fun _ _ => ne) (k := 3)
    le_rfl (show 3 ≤ 5 by decide) cw 0 v 0
    (fun i => ⟨(r i).1, (r i).2, by simp, hc i⟩) (by simp [Assets.Public.at]) (.inr fun _ => rfl)
  exact ⟨hv, G, a, hG, H, can_win (S := Setup sp.toScheme 84 _) (fun s => Assets.Output.Reads s.1)
    (fun s H a => a.Wins s.1 (G.Commits s.2) H) (s := (0, 0)) (w 1 (by decide)) fun s => b s.1⟩

/-- the oracle that returns 0 everywhere -/
def zeroT {k0 : Type} [Field k0] [Algebra k0 F] (sp : TScheme P F k0) : OracleT sp (Bits 568) (Bits 256) Unit
  | .base ξ => by cases ξ <;> exact 0
  | .χ _ | .χ' _ | .dg _ | .x _ | .γ _ => 0

theorem finite_out [Finite F] {k0 : Type} [Field k0] [Algebra k0 F] {sp : TScheme P F k0} (hv : sp.Valid)
    (ξ : QueryT sp (Bits 568) (Bits 256) Unit) : Finite ξ.Out := by
  have := hv.finite
  have : Finite k0 := Finite.of_injective _ (algebraMap k0 F).injective
  rcases ξ with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ <;>
    first | infer_instance | exact Finite.of_injective _ DFunLike.coe_injective

/-- The same for Theorem 5 at the set of class 8, with ties, eight parties and any layout. -/
theorem ties_premises (G1) : ∃ φ : _ →+* ZMod pB, ∀ rows name pad blinder,
    let sp : TScheme _ _ (ZMod pB) := ⟨set8.scheme (gB (std 64)) φ, listType, 4, rows, name, pad, blinder⟩
    sp.Valid ∧ ∃ G : Generator (ZMod pB) (Set.Ico (-2 ^ 51 : ℤ) (2 ^ 51)) 52 (Nat.clog 2 (Nat.card (ZMod pB))),
      G.G1 = G1 ∧ G.Full ∧ ∃ (H0 : OracleT sp (Bits 568) (Bits 256) Unit) (Dom : _)
        (T : Setup sp.toScheme 52 _ → Alg _ _ _), (∀ s, (T s).Within Dom (88 * (13 + rows 8)) (orReads readsT s.1)) ∧
        0 < dens {p : Setup sp.toScheme 52 _ × Oracles H0 Dom |
          orWins winsT p.1.1 (G.Commits p.1.2) p.2.1 ((T p.1).run p.2.1)} := by
  obtain ⟨_, h⟩ := fieldA (std 128)
  obtain ⟨φ, h'⟩ := fieldB (std 64)
  obtain ⟨_, h''⟩ := fieldC (std 64)
  have hr := (ready h h' h'').2.1 set8 (by simp)
  refine ⟨φ, fun rows name pad blinder => ?_⟩
  intro sp
  have hv : sp.Valid := ⟨hr.base, rfl, by norm_num [sp, listType]⟩
  have g := full_generator (F := ZMod pB) (by rw [Nat.card_zmod]; decide +kernel) _ 52 card_values G1
  generalize Nat.clog 2 (Nat.card (ZMod pB)) = nw at g ⊢
  obtain ⟨G, a, hG⟩ := g
  obtain ⟨cw, hc⟩ := hG.commits 0 (v := 0) (by simp) 0
  have := hr.finite
  have := finite_out hv
  obtain ⟨cl, e, -, -, -, -, w, b⟩ := plays_ties (F := ZMod pB) (A := 0) (k := 8) () 0 (fun _ => cw) 1 0 0
    (fun _ => ⟨by simp, hc⟩) (by simp) hv hr (by norm_num [sp, listType]) le_rfl (zeroT sp) (.inr fun _ => rfl)
  exact ⟨hv, G, a, hG, zeroT sp, can_win (S := Setup sp.toScheme 52 _) (fun s => orReads readsT s.1)
    (fun s H a => orWins winsT s.1 (G.Commits s.2) H a) (s := (0, 0)) (w (by simp)) (n := 88 * (13 + rows 8))
    fun s => by convert b s.1 using 1; simp only [sp]; ring⟩

/-- The same for Theorem 6 at the set of class 16, with digits, sixteen parties and any layout. -/
theorem digits_premises (G1) : ∃ φ : _ →+* FC, ∀ rows name pad blinder,
    let sp : TScheme _ _ (ZMod pC) := ⟨set16.scheme (gC (std 64)) φ, listType, 4, rows, name, pad, blinder⟩
    let b := QuadraticAlgebra.basis (rC : ZMod pC) 0
    sp.Valid ∧ b 0 = 1 ∧ ∃ G : Generator FC (Set.Ico (-2 ^ 51 : ℤ) (2 ^ 51)) 52 (Nat.clog 2 (Nat.card FC)),
      G.G1 = G1 ∧ G.Full ∧ ∃ (H0 : OracleT sp (Bits 568) (Bits 256) Unit) (Dom : _)
        (T : Setup sp.toScheme 52 _ → Alg _ _ _),
        (∀ s, (T s).Within Dom (192 * (23 + rows 16)) (orReads (readsD b) s.1)) ∧
        0 < dens {p : Setup sp.toScheme 52 _ × Oracles H0 Dom |
          orWins (winsD b) p.1.1 (G.Commits p.1.2) p.2.1 ((T p.1).run p.2.1)} := by
  obtain ⟨_, h⟩ := fieldA (std 128)
  obtain ⟨_, h'⟩ := fieldB (std 64)
  obtain ⟨φ, h''⟩ := fieldC (std 64)
  have hr := (ready h h' h'').2.2.1
  refine ⟨φ, fun rows name pad blinder => ?_⟩
  intro sp b
  have hv : sp.Valid := ⟨hr.base, rfl, by norm_num [sp, listType]⟩
  have hb : b 0 = 1 := by ext <;> simp [b]
  have g := full_generator (F := FC) (by rw [Nat.card_eq_fintype_card, card_FC]; decide +kernel) _ 52
    card_values G1
  generalize Nat.clog 2 (Nat.card FC) = nw at g ⊢
  obtain ⟨G, a, hG⟩ := g
  obtain ⟨cw, hc⟩ := hG.commits 0 (v := 0) (by simp) 0
  have := hr.finite
  have := finite_out hv
  obtain ⟨cl, e, -, -, -, -, w, c⟩ := plays_digits (A := 0) (k := 16) () 0 (fun _ => cw) 1 0 0
    (fun _ => ⟨by simp, hc⟩) (by simp) hv hr (by norm_num [sp, listType]) hb le_rfl (zeroT sp) (.inr fun _ => rfl)
  exact ⟨hv, hb, G, a, hG, zeroT sp, can_win (S := Setup sp.toScheme 52 _) (fun s => orReads (readsD b) s.1)
    (fun s H a => orWins (winsD b) s.1 (G.Commits s.2) H a) (s := (0, 0)) (w (by simp)) (n := 192 * (23 + rows 16))
    fun s => by convert c s.1 using 1; simp only [sp]; ring⟩

theorem nrm_one : P.nrm ((1 : P.R) : K) = 1 := by
  rw [show ((1 : P.R) : K) = P.b 0 by simp [P.hb], Neg.nrm]; simp [Finsupp.single_apply]

/-- the key and the rows that the secret s posts with noise 0 -/
noncomputable def Params.posted (pp : Params P F) {ρ : Type} (A : Fin pp.M → pp.Vec) (ty : ρ → RowType)
    (a : ρ → pp.Vec) (s : Fin pp.n → P.R) : Rows pp ρ :=
  ⟨A, fun j => pp.u pp.key.D (pp.G pp.key * ∑ k, pp.lift (A j k) * s k),
    fun r => ⟨ty r, a r, pp.u (ty r).D (pp.G (ty r) * ∑ k, pp.lift (a r k) * s k)⟩⟩

omit [NeZero d] in
theorem nrm_nat (κ : ℕ) (x : K) : P.nrm (κ * x) = κ * P.nrm x := by
  rw [← co_norm, ← co_norm, ← nsmul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul]; simp

/-- A short secret opens its rows with c = 1 and gives them their words, and its responses to the challenges
0, …, N under the mask 0 pass the norm checks. -/
theorem posted_opens {pp : Params P F} (hv : pp.Valid) {ρ : Type} (A) (ty : ρ → RowType) (a s) (N : ℕ) (N1 : 1 ≤ N)
    (τ1 : N ≤ pp.τ) (B0 : 0 ≤ pp.B) (BB : pp.B ≤ pp.B')
    (hr : ∀ r, (ty r).list = false ∧ N * (√d / (2 * ((ty r).D : ℕ))) ≤ (ty r).β)
    (hz : N ^ 2 * (∑ k, P.nrm (s k : P.R) ^ 2 / pp.sz ^ 2 + pp.M * (d / (2 * (pp.key.D : ℕ) * pp.key.β) ^ 2)) ≤
      pp.B ^ 2) :
    (∀ κ : ℕ, κ ≤ N → ((pp.posted A ty a s).proof s 0 (0 + (κ : P.R) • (1, s, 0))).Norms (pp.posted A ty a s)) ∧
    ∃ o : Opening (pp.posted A ty a s), o.c = 1 ∧ o.z = s ∧
      (∀ r, o.word r = pp.μ (ty r).D ((pp.posted A ty a s).Γ s 0 (.inr r))) ∧
      ∀ r, P.nrm (o.f (.inr r)) ≤ √d / (2 * ((ty r).D : ℕ)) := by
  set S := pp.posted A ty a s
  have hu : ∀ r, (S.all r).u = pp.u (S.all r).ty.D (S.Γ s 0 r) := by
    rintro (r | r) <;> simp [S, Rows.Γ, Rows.all, Params.posted]
  have hl : ∀ r, (S.all r).lin s = (pp.q : ℝ)⁻¹ • (S.Γ s 0 r : K) := fun r => by simp [Row.lin, Rows.Γ]
  let f := fun r => (((S.all r).ty.D : ℕ) : ℝ)⁻¹ • (pp.scale (S.all r).ty.D (S.Γ s 0 r) : K) - (S.all r).lin s
  have e : ∀ r, (S.all r).frac = (S.all r).lin s + f r - pp.ψ (S.all r).ty.D (S.Γ s 0 r) := fun r => by
    have D0 : (((S.all r).ty.D : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (S.all r).ty.D.ne_zero
    simp only [f, Row.frac, hu r, Params.u, Params.ψ]
    generalize pp.scale _ _ = x
    conv_rhs => enter [1, 2, 1, 2]; rw [← md_add_dv (S.all r).ty.D x]
    simp only [← nsmul_eq_mul, AddMemClass.coe_add, AddSubmonoidClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_add,
      smul_smul, inv_mul_cancel₀ D0, one_smul]
    ring
  have h2 : ∀ r, P.nrm (f r) ^ 2 ≤ d / (2 * ((S.all r).ty.D : ℕ)) ^ 2 := fun r => by
    have h1 : ∀ i, |P.b.repr (f r) i| ≤ 1 / (2 * ((S.all r).ty.D : ℕ)) := fun i => by
      simp only [f, hl]; exact rnd_close _ _ i
    rw [Neg.nrm, Real.sq_sqrt (by positivity)]
    exact (sum_le_card_nsmul _ _ _ fun i _ => sq_le_sq' (abs_le.1 (h1 i)).1 (abs_le.1 (h1 i)).2).trans
      (le_of_eq (by simp [div_eq_mul_inv, mul_pow, mul_comm]))
  have h3 : ∀ r, P.nrm (f (.inr r)) ≤ √d / (2 * ((ty r).D : ℕ)) := fun r =>
    (Real.le_sqrt_of_sq_le (h2 (.inr r))).trans_eq (by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]; rfl)
  have h4 : ∀ κ : ℕ, κ ≤ N → pp.star ((κ : P.R) • s) (fun j => κ * f (.inl j)) ≤ pp.B := fun κ hκ => by
    refine Real.sqrt_le_iff.2 ⟨B0, le_trans ?_ hz⟩
    simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul, SubringClass.coe_natCast, nrm_nat, mul_pow,
      mul_div_assoc, ← mul_sum, ← mul_add]
    gcongr
    refine (sum_le_card_nsmul _ _ (d / (2 * (pp.key.D : ℕ)) ^ 2 / pp.key.β ^ 2) fun j _ =>
      div_le_div_of_nonneg_right (h2 (.inl j)) (sq_nonneg _)).trans (le_of_eq ?_)
    simp [mul_pow, div_div]
  have bd : ∀ κ : ℕ, κ ≤ N → ∀ r t, (ty r).β ≤ t → (S.row r).Bd t (κ * f (.inr r)) := fun κ hκ r t ht => by
    rw [Row.Bd, if_neg (by simp [S, Params.posted, hr]), nrm_nat]
    exact le_trans (mul_le_mul (Nat.cast_le.2 hκ) (h3 r) (Real.sqrt_nonneg _) (by positivity)) ((hr r).2.trans ht)
  have z0 : ∀ κ, (S.proof s 0 (0 + (κ : P.R) • (1, s, 0))).z0 = κ := by simp [Rows.proof]
  have z1 : ∀ κ, (S.proof s 0 (0 + (κ : P.R) • (1, s, 0))).z1 = κ • s := by simp [Rows.proof]
  have hf : ∀ (κ : ℕ) r, (S.proof s 0 (0 + (κ : P.R) • (1, s, 0))).f S r = κ * f r := fun κ r => by
    have m0 : (((S.all r).ty.m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (S.all r).ty.m.ne_zero
    have : S.h s 0 0 r = 0 := by simp [Rows.h, Rows.Γ, Params.scale, rnd_zero]
    rw [Proof.f, proof_h S s 0 hv, this, Proof.hbar, z0, z1, e, Row.lin_smul, zero_add, ← nsmul_eq_mul,
      AddSubmonoidClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ m0, one_smul]
    push_cast; ring
  have β2 : ∀ r, (ty r).β ≤ 2 * (S.row r).ty.β := fun r => by
    have := le_trans (by positivity) (hr r).2
    change _ ≤ 2 * (ty r).β; linarith
  refine ⟨fun κ hκ => ⟨?_, by simp only [z1, hf]; exact h4 κ hκ, fun r => hf _ _ ▸ bd κ hκ r _ le_rfl⟩,
    ⟨1, s, f, fun r => pp.ψ (S.all r).ty.D (S.Γ s 0 r), fun r => by simpa using e r, by simp, nrm_one.trans_le hv.τ'_ge,
      le_trans (by simpa using h4 1 N1) BB, fun r => by simpa using bd 1 N1 r _ (β2 r)⟩, rfl, rfl,
    fun r => by simp [Opening.word, Params.μ]; rfl, h3⟩
  have := nrm_nat (P := P) κ ((1 : P.R) : K)
  rw [nrm_one] at this
  rw [z0, show P.nrm ((κ : P.R) : K) = κ by simpa using this]
  exact (Nat.cast_le.2 hκ).trans τ1

theorem set2_opens {φ : _ →+* ZMod pA} (h : IsQuot (std 128) (gA _) φ) {ρ : Type} (A) (ty : ρ → RowType) (a)
    (hr : ∀ r, (ty r).list = false ∧ 12 / (2 * ((ty r).D : ℕ)) ≤ (ty r).β) :
    let R := (set2.scheme (gA _) φ).posted A ty a 1
    (R.proof 1 0 (0 + (1 : (std 128).R) • (1, 1, 0))).Norms R ∧ ∃ o : Opening R, o.c = 1 ∧ o.z = 1 ∧
      (∀ r, o.word r = (set2.scheme (gA _) φ).μ (ty r).D (R.Γ 1 0 (.inr r))) ∧
      ∀ r, (std 128).nrm (o.f (.inr r)) ≤ (ty r).β := by
  have s : ∀ r, √(128 : ℕ) / (2 * ((ty r).D : ℕ)) ≤ (ty r).β := fun r =>
    le_trans (by gcongr; exact Real.sqrt_le_iff.2 (by norm_num)) (hr r).2
  obtain ⟨n, o, c, z, w, f⟩ := posted_opens (sets128 h).1.1.toValid A ty a 1 1 le_rfl
    (Nat.cast_one.trans_le (Real.one_le_sqrt.2 (by norm_num [set2]))) (Real.sqrt_nonneg _)
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 (by norm_num)))
    (fun r => ⟨(hr r).1, by simpa using s r⟩)
    (by simp only [Pi.one_apply, nrm_one]; norm_num [Table.scheme, set2, Entry.ty, Entry.β])
  exact ⟨by simpa only [Nat.cast_one] using n 1 le_rfl, o, c, z, w, fun r => (f r).trans (s r)⟩

/-- The conditions of correctness and of Lemma B9 hold at the set of class 2, for every matrix, every vector and
every map L, with the secret (1, …, 1): its proof passes the norm checks, and two statements that share only the key
and the row for v have openings with one slope. -/
theorem secret_premises : ∃ φ : _ →+* ZMod pA, let sp := set2.scheme (gA (std 128)) φ
    sp.Valid ∧ ∀ A (a : Fin sp.M2 → sp.Vec) (b : sp.Vec) (L : (Fin sp.M2 → ZMod pA) →ₗ[ZMod pA] ZMod pA),
      let R := sp.posted A sp.ty a 1
      let R' := sp.posted A sp.ty (update a sp.iw b) 1
      let μ := fun r => sp.μ (R.row r).ty.D (R.Γ 1 0 (.inr r))
      (∃ S : Stmt sp.toParams (Fin sp.M2) (ZMod pA), S = ⟨R, L, L μ⟩ ∧
        (S.proof 1 0 (0 + (1 : (std 128).R) • ((1, 1, 0) : Point sp.toParams (Fin sp.M2)))).Norms S.toRows) ∧
      ∃ (o : Opening R) (o' : Opening R'), o.z = 1 ∧ o.word = μ ∧ o.OneSlope o' ∧ R.row sp.iv = R'.row sp.iv ∧
        (R.row sp.iv).ty.Precise sp.τ' := by
  obtain ⟨φ, h⟩ := fieldA (std 128)
  refine ⟨φ, ?_⟩
  intro sp
  have hv : sp.Valid := (sets128 h).1.1
  have k := fun A a => set2_opens h A sp.ty a fun r => by
    rw [show sp.ty r = set2.word.ty true by fin_cases r <;> rfl]; norm_num [set2, Entry.ty, Entry.β]
  refine ⟨hv, fun A a b L => ?_⟩
  obtain ⟨n, o, c, z, w, -⟩ := k A a
  obtain ⟨-, o', c', z', -⟩ := k A (update a sp.iw b)
  exact ⟨⟨_, rfl, n⟩, o, o', z, funext w, by rw [Opening.OneSlope, c, c', z, z'],
    by simp only [Params.posted, update_of_ne (show sp.iv ≠ sp.iw from Fin.zero_ne_one)], hv.v⟩

/-- The conditions of two_words hold at the set of class 2, on a word row with the bound 1. -/
theorem two_words_premises : ∃ φ : _ →+* ZMod pA, let sp := set2.scheme (gA (std 128)) φ
    sp.Valid ∧ ∀ A a, let R := sp.posted A (fun _ : Unit => { sp.ty sp.iv with β := 1 }) a 1
      ∃ o : Opening R, o.z = 1 ∧ (R.row ()).ty.list = false ∧ (std 128).nrm (o.f (.inr ())) + 1 ≤ 2 * (R.row ()).ty.β := by
  obtain ⟨φ, h⟩ := fieldA (std 128)
  refine ⟨φ, (sets128 h).1.1, fun A a => ?_⟩
  obtain ⟨-, o, -, z, -, f⟩ := set2_opens h A (fun _ : Unit => { set2.word.ty true with β := 1 }) a fun r => by
    norm_num [Table.scheme, set2, Table.t2, Entry.ty, Entry.β]
  exact ⟨o, z, rfl, (add_le_add_left (f ()) _).trans_eq (by norm_num [Params.posted])⟩

/-- The conditions of Lemma B7 hold at the set of class 2: under the zero key, with any matrix, vectors and map L,
all challenges are answered at one input with z₁ = (1, …, 1). -/
theorem extraction_premises : ∃ φ : _ →+* ZMod pA, let sp := set2.scheme (gA (std 128)) φ
    sp.Valid ∧ ∀ A (a : Fin sp.M2 → sp.Vec) (L : (Fin sp.M2 → ZMod pA) →ₗ[ZMod pA] ZMod pA),
      ∃ S : Stmt sp.toParams (Fin sp.M2) (ZMod pA), S = ⟨⟨A, 0, fun r => ⟨sp.ty r, a r, 0⟩⟩, L, 0⟩ ∧
        ∃ W Θ, ∃ (C : Finset (ZMod pA)) (π : ZMod pA → Proof sp.toParams _),
          (∀ c ∈ C, (π c).z1 = 1 ∧ (π c).Answers S W Θ c) ∧ sp.nstar ≤ #C := by
  obtain ⟨φ, h⟩ := fieldA (std 128)
  obtain ⟨_, h'⟩ := fieldB (std 64)
  obtain ⟨_, h''⟩ := fieldC (std 64)
  have hr := (ready h h' h'').1 set2 (by simp)
  have room := (ready h h' h'').2.2.2.1 set2 (by simp)
  refine ⟨φ, hr.base, fun A a L => ⟨_, rfl, ?_⟩⟩
  obtain ⟨W, Θ, e⟩ := all_answered hr.short ⟨⟨A, 0, fun r => ⟨_, a r, 0⟩⟩, L, 0⟩ (by rintro (_ | _) <;> rfl) rfl 1
    room.1 hr.B0 (le_trans (add_le_add_left (by
      simp only [Pi.one_apply, nrm_one]; norm_num [Table.scheme, set2]) _) room.2.2)
  choose κ hκ using e
  exact ⟨W, Θ, univ, _, fun c _ => ⟨rfl, hκ c⟩, by rw [card_univ, ZMod.card]; exact (by decide +kernel : 165 ≤ pA)⟩

/-- The same at the set of class 5 with the secret (1, …, 1): for every matrix, vectors and map L, and the target
U = L μ of its words μ, the n* = 17 challenges 0, …, 16 are answered at one input. -/
theorem extraction_secret : ∃ φ : _ →+* ZMod pB, let sp := set5.scheme (gB (std 64)) φ
    sp.Valid ∧ ∀ A (a : Fin sp.M2 → sp.Vec) (L : (Fin sp.M2 → ZMod pB) →ₗ[ZMod pB] ZMod pB),
      let R := sp.posted A sp.ty a 1
      ∃ S : Stmt sp.toParams (Fin sp.M2) (ZMod pB),
        S = ⟨R, L, L fun r => sp.μ (R.row r).ty.D (R.Γ 1 0 (.inr r))⟩ ∧
        ∃ W Θ, ∃ (C : Finset (ZMod pB)) (π : ZMod pB → Proof sp.toParams _),
          (∀ c ∈ C, (π c).z1 = (π c).z0 • 1 ∧ (π c).Answers S W Θ c) ∧ sp.nstar ≤ #C := by
  obtain ⟨φ, h⟩ := fieldB (std 64)
  refine ⟨φ, ?_⟩
  intro sp
  have hv : sp.Valid := (sets64 h).1.1
  refine ⟨hv, fun A a L => ⟨_, rfl, ?_⟩⟩
  obtain ⟨n, -⟩ := posted_opens hv.toValid A sp.ty a 1 16 (by norm_num)
    (Real.le_sqrt_of_sq_le (by norm_num [set5])) (Real.sqrt_nonneg _)
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 (by norm_num))) (fun r => by
      rw [show √((64 : ℕ) : ℝ) = 8 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
      rcases (show sp.ty r = set5.word.ty true ∨ sp.ty r = Entry.ty (670943, 18940, 2.780) false by
        fin_cases r; exacts [.inl rfl, .inl rfl, .inr rfl]) with e | e <;> rw [e] <;> norm_num [set5, Entry.ty, Entry.β])
    (by simp only [Pi.one_apply, nrm_one]; norm_num [sp, Table.scheme, set5, Entry.ty, Entry.β])
  have lt : ∀ κ < 17, ((κ : ℕ) : ZMod pB).val = κ := fun κ hκ =>
    ZMod.val_cast_of_lt (hκ.trans_le (by decide +kernel))
  let R := sp.posted A sp.ty a 1
  refine ⟨R.W 1 0 0, L (R.wd 1 0 0), (range 17).image Nat.cast,
    fun c => R.proof 1 0 (0 + (c.val : (std 64).R) • (1, 1, 0)), fun c hc => ?_, ?_⟩
  · obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hc
    have := correct hv.toValid ⟨R, L, L fun r => sp.μ (R.row r).ty.D (R.Γ 1 0 (.inr r))⟩ 1 0 0
      (((κ : ZMod pB).val : ℕ) : (std 64).R) (map_zero _) rfl (n _ (by rw [lt κ (mem_range.1 hκ)]; exact Nat.le_of_lt_succ (mem_range.1 hκ)))
    rw [map_natCast, ZMod.natCast_zmod_val] at this
    exact ⟨by simp [Rows.proof], this⟩
  · rw [card_image_of_injOn fun x hx y hy e => by
      rw [← lt x (mem_range.1 hx), e, lt y (mem_range.1 hy)], card_range]; rfl

/-- The conditions of few_answers hold at the set of class 2: some key has no opening, and under it the challenge 0
has an answer for all rows and systems. -/
theorem few_answers_premises : ∃ φ : _ →+* ZMod pA, let sp := set2.scheme (gA (std 128)) φ
    sp.Valid ∧ ∃ A t1, IsEmpty (Opening (keyRows (pp := sp.toParams) A t1)) ∧
      ∀ (a : Fin sp.M2 → sp.Vec) (u : Fin sp.M2 → _) (L : (Fin sp.M2 → ZMod pA) →ₗ[ZMod pA] ZMod pA) U,
        ∃ S : Stmt sp.toParams (Fin sp.M2) (ZMod pA), S = ⟨⟨A, t1, fun r => ⟨sp.ty r, a r, u r⟩⟩, L, U⟩ ∧
          ∃ π : Proof sp.toParams _, π.Answers S 0 0 0 := by
  obtain ⟨φ, h⟩ := fieldA (std 128)
  obtain ⟨hv, -, -, ⟨M0, op⟩, -⟩ := (sets128 h).1
  refine ⟨φ, ?_⟩
  intro sp
  have := hv.finite
  obtain ⟨p, hp⟩ : ∃ p : _ × (Fin sp.M → sp.Vec), ¬ Nonempty (Opening (keyRows p.2 (sp.keyOf p.1))) := by
    by_contra! c
    have := (no_opening hv.toValid M0).trans op
    rw [Set.eq_univ_of_forall (s := {_p | _}) c, dens, Set.ncard_univ, div_self (Nat.cast_pos.2 Nat.card_pos).ne'] at this
    exact this.not_gt (by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by decide))
  refine ⟨hv, _, _, not_nonempty_iff.1 hp, fun a u L U => ⟨_, rfl, ⟨0, 0, 0⟩, ?_⟩⟩
  generalize hS : (⟨⟨_, _, _⟩, L, U⟩ : Stmt sp.toParams (Fin sp.M2) (ZMod pA)) = S
  have hh : ∀ r, (⟨0, 0, 0⟩ : Proof sp.toParams _).hbar S.toRows r = 0 := fun r => by simp [Proof.hbar, Row.lin]
  have hf : ∀ r, (⟨0, 0, 0⟩ : Proof sp.toParams _).f S.toRows r = 0 := fun r => by simp [Proof.f, Proof.h, hh, rnd_zero]
  refine ⟨⟨by simp [Neg.nrm]; exact Real.sqrt_nonneg _, by simp [Params.star, hf, Neg.nrm]; exact Real.sqrt_nonneg _,
    fun r => by rw [hf]; simpa [Row.Bd, Neg.nrm, ← hS] using (hv.t2 r).2.le⟩, by simp,
    funext fun r => by simp [Proof.W, Proof.h, hh, rnd_zero, md], ?_⟩
  rw [Proof.Θ, show Proof.ζ _ S.toRows = 0 from funext fun r => by simp [Proof.ζ, Proof.h, hh, rnd_zero, dv]]; simp

/-- Whatever the words of the rows are, offsets, tags and edge values exist that make the relations honest. -/
theorem honest_of_words {k0 : Type} [Field k0] [Algebra k0 F] {sp : TScheme P F k0} (ne : sp.iw ≠ sp.iv)
    (H : OracleT sp CW Dg Msg) {k} (hk : k ≤ sp.cls) (msg : Msg) (pk : Dg) (cw : Fin k → CW) (u : Fin k → ℤ)
    (hV : |∑ i, u i| < 2 ^ 63) (w : Fin k → F)
    (μ : Fin k → Fin sp.M2 ⊕ Fin (sp.rows k) ⊕ Option (Fin sp.T0) → F) :
    ∃ adv tag off off' p Υ Y Z, Core.Honest ⟨k, ∑ i, u i, msg, adv, tag, 0, 0, off, 0, off', p, Υ, Y, Z⟩ H μ
      (fun i => u i) w := by
  let l := fun i r => μ i (.inr (.inl r))
  let adv : Fin k → Advert sp.toScheme CW Dg := fun i => ⟨0, 0, fun r =>
    if r = sp.iv then algebraMap k0 F (u i) - μ i (.inl sp.iv) else w i - μ i (.inl sp.iw), cw i, pk⟩
  let cl := fun off off' Y => (⟨k, ∑ i, u i, msg, adv, fun i => w i + H (.base (.x0 (adv i))) * algebraMap k0 F (u i),
    0, 0, off, 0, off', fun i j => sp.pad _ i j (l i) + sp.pad _ j i (l j),
    fun i j => sp.blinder _ i j (l i) + sp.blinder _ j i (l j), Y,
    fun i => u i + ∑ j with j ≠ i, sp.pad _ i j.1 (l i)⟩ : Core sp CW Dg Msg)
  let off := fun i t => H (.χ ((cl 0 0 0).Φ H i).toLists) (l i) t - μ i (.inr (.inr (some t)))
  let off' := fun i => H (.χ' ((cl off 0 0).Φ H i).toTies) (l i) - μ i (.inr (.inr none))
  exact ⟨_, _, _, _, _, _, _, _, show (cl off off' fun i j => sp.blinder _ i j (l i) +
      (cl off off' 0).x H i j * algebraMap k0 F (sp.pad _ i j (l i))).Honest H μ _ w from
    ⟨hk, hV, (Int.cast_sum ..).symm, fun _ => if_pos rfl, fun _ => if_neg ne, fun _ => rfl,
      by rintro i (_ | t) <;> rfl, fun _ => rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩⟩

theorem zero_ties {sp : TScheme P F F} (A) (hr : sp.Ready) (β0 : 0 ≤ sp.lst.β) (H : OracleT sp CW Dg Msg) (k msg pk cw u w) :
    ∃ π, let cl : CloseT sp CW Dg Msg := ⟨zeroCore H k msg pk cw u w, π⟩
      (∀ i, Proves A H.base (cl.input A H i) 0 0 (cl.π i)) ∧ ∀ i, (cl.input A H i).words A H.base 0 0 = 0 := by
  let cl := fun π => (⟨zeroCore H k msg pk cw u w, π⟩ : CloseT sp CW Dg Msg)
  choose κ a b using fun i => hr.short (H.base (.c { (cl fun _ => ⟨0, 0, 0⟩).input A H i with W := 0, Θ := 0 }))
  have := fun i => proves_zero (A := A) (H := H.base) hr ((cl fun i => ⟨κ i, 0, 0⟩).input A H i) rfl rfl
    (by rintro (_ | _ | _); exacts [⟨rfl, β0⟩, ⟨rfl, hr.β0⟩, ⟨rfl, hr.β0⟩])
    ((a i).trans (by simp only [CloseT.input, CInput.fill]; rfl)) (b i)
  exact ⟨_, fun i => (this i).2, fun i => (this i).1⟩

theorem zero_digits [Finite F] {k0 : Type} [Field k0] [Algebra k0 F] {sp : TScheme P F k0} (b : Module.Basis (Fin 2) k0 F)
    (A) (hr : sp.Ready) (β0 : 0 ≤ sp.lst.β) (H : OracleT sp CW Dg Msg) (k msg pk cw u w) :
    ∃ π, let cl : CloseD sp CW Dg Msg := ⟨zeroCore H k msg pk cw u w, fun _ => pk, 0, 0, 0, π⟩
      (∀ i, Proves A H.base (cl.input b A H i) 0 0 (cl.π i)) ∧ (∀ i, (cl.input b A H i).words A H.base 0 0 = 0) ∧
      (∀ i t, cl.T i t = Algebra.trace k0 F 0) ∧
      ∀ i t, cl.h i t = 0 + ∑ r, cl.γ b H i t r • traceForm (cl.rel b H i r) 0 := by
  let cl := fun π => (⟨zeroCore H k msg pk cw u w, fun _ => pk, 0, 0, 0, π⟩ : CloseD sp CW Dg Msg)
  have e : ∀ π π' i, (cl π).rel b H i = (cl π').rel b H i ∧ (cl π).val b H i = (cl π').val b H i :=
    fun _ _ _ => ⟨funext (by rintro (_ | _) <;> rfl), funext (by rintro (_ | _) <;> rfl)⟩
  have g : ∀ π π' i, (cl π).γ b H i = (cl π').γ b H i := fun π π' i => by
    unfold CloseD.γ CloseD.G; rw [(e π π' i).1, (e π π' i).2]
  choose κ a c using fun i => hr.short (H.base (.c { (cl fun _ => ⟨0, 0, 0⟩).input b A H i with W := 0, Θ := 0 }))
  have := fun i => proves_zero (A := A) (H := H.base) hr ((cl fun i => ⟨κ i, 0, 0⟩).input b A H i) rfl rfl
    (by rintro ((_ | _ | _) | _); exacts [⟨rfl, β0⟩, ⟨rfl, hr.β0⟩, ⟨rfl, hr.β0⟩, ⟨rfl, hr.β0⟩])
    ((a i).trans (by
      simp only [CloseD.input, CInput.fill]; congr 3
      rw [g (fun _ => ⟨0, 0, 0⟩) fun i => ⟨κ i, 0, 0⟩, (e (fun _ => ⟨0, 0, 0⟩) (fun i => ⟨κ i, 0, 0⟩) i).1])) (c i)
  exact ⟨_, fun i => (this i).2, fun i => (this i).1, fun _ _ => (map_zero _).symm,
    fun _ _ => ((zero_add _).trans (sum_eq_zero fun r _ => by rw [map_zero, smul_zero])).symm⟩

/-- At the set of class 8, with eight parties, the values 0, …, 7 and any layout and oracle: the honest relations
hold for any words, and under the zero key they hold together with the proofs that CloseT.complete assumes. -/
theorem ties_honest : ∃ φ : _ →+* ZMod pB, ∀ rows name pad blinder,
    let sp : TScheme _ _ (ZMod pB) := ⟨set8.scheme (gB (std 64)) φ, listType, 4, rows, name, pad, blinder⟩
    sp.Valid ∧ ∀ (H : OracleT sp CW Dg Msg) msg pk (cw : Fin 8 → CW) (w : Fin 8 → _),
      (∀ μ : Fin 8 → _ ⊕ Fin (rows 8) ⊕ Option (Fin 4) → _, ∃ adv tag off off' p Υ Y Z, Core.Honest
        ⟨8, ∑ i : Fin 8, i, msg, adv, tag, 0, 0, off, 0, off', p, Υ, Y, Z⟩ H μ (fun i : Fin 8 => (i : ℤ)) w) ∧
      ∀ A, ∃ π, let cl : CloseT sp CW Dg Msg := ⟨zeroCore H 8 msg pk cw (fun i => i) w, π⟩
        (∀ i, Proves A H.base (cl.input A H i) 0 0 (cl.π i)) ∧ (∀ i, (cl.input A H i).words A H.base 0 0 = 0) ∧
        cl.Honest H 0 (fun i : Fin 8 => (i : ℤ)) w := by
  obtain ⟨_, h⟩ := fieldA (std 128)
  obtain ⟨φ, h'⟩ := fieldB (std 64)
  obtain ⟨_, h''⟩ := fieldC (std 64)
  have hr := (ready h h' h'').2.1 set8 (by simp)
  refine ⟨φ, fun rows name pad blinder => ?_⟩
  intro sp
  have hV : |∑ i : Fin 8, (i : ℤ)| < 2 ^ 63 := by decide
  exact ⟨⟨hr.base, rfl, by norm_num [sp, listType]⟩, fun H msg pk cw w =>
    ⟨honest_of_words (sp := sp) hr.ne H le_rfl msg pk cw _ hV w, fun A =>
      (zero_ties (sp := sp) A hr (by norm_num [sp, listType]) H 8 msg pk cw _ w).imp fun _ c =>
        ⟨c.1, c.2, zeroCore_honest (sp := sp) hr H le_rfl msg pk cw _ w hV⟩⟩⟩

/-- The same at the set of class 16, with sixteen parties and digits, for CloseD.complete. -/
theorem digits_honest : ∃ φ : _ →+* FC, ∀ rows name pad blinder,
    let sp : TScheme _ _ (ZMod pC) := ⟨set16.scheme (gC (std 64)) φ, listType, 4, rows, name, pad, blinder⟩
    let b := QuadraticAlgebra.basis (rC : ZMod pC) 0
    sp.Valid ∧ b 0 = 1 ∧ ∀ (H : OracleT sp CW Dg Msg) msg pk (cw : Fin 16 → CW) (w : Fin 16 → _),
      (∀ μ : Fin 16 → _ ⊕ Fin (rows 16) ⊕ Option (Fin 4) → _, ∃ adv tag off off' p Υ Y Z, Core.Honest
        ⟨16, ∑ i : Fin 16, i, msg, adv, tag, 0, 0, off, 0, off', p, Υ, Y, Z⟩ H μ (fun i : Fin 16 => (i : ℤ)) w) ∧
      ∀ A, ∃ π, let cl : CloseD sp CW Dg Msg := ⟨zeroCore H 16 msg pk cw (fun i => i) w, fun _ => pk, 0, 0, 0, π⟩
        (∀ i, Proves A H.base (cl.input b A H i) 0 0 (cl.π i)) ∧ (∀ i, (cl.input b A H i).words A H.base 0 0 = 0) ∧
        cl.Honest H 0 (fun i : Fin 16 => (i : ℤ)) w ∧ (∀ i t, cl.T i t = Algebra.trace _ FC 0) ∧
        ∀ i t, cl.h i t = 0 + ∑ r, cl.γ b H i t r • traceForm (cl.rel b H i r) 0 := by
  obtain ⟨_, h⟩ := fieldA (std 128)
  obtain ⟨_, h'⟩ := fieldB (std 64)
  obtain ⟨φ, h''⟩ := fieldC (std 64)
  have hr := (ready h h' h'').2.2.1
  refine ⟨φ, fun rows name pad blinder => ?_⟩
  intro sp b
  have hV : |∑ i : Fin 16, (i : ℤ)| < 2 ^ 63 := by decide
  exact ⟨⟨hr.base, rfl, by norm_num [sp, listType]⟩, by ext <;> simp [b], fun H msg pk cw w =>
    ⟨honest_of_words (sp := sp) hr.ne H le_rfl msg pk cw _ hV w, fun A =>
      (zero_digits (sp := sp) b A hr (by norm_num [sp, listType]) H 16 msg pk cw _ w).imp fun _ c =>
        ⟨c.1, c.2.1, zeroCore_honest (sp := sp) hr H le_rfl msg pk cw _ w hV, c.2.2⟩⟩⟩
end instances

#print axioms all_answered
#print axioms plays_general
#print axioms plays_two
#print axioms plays_ties
#print axioms plays_digits
#print axioms plays_assets
#print axioms plays_assets_two
#print axioms late_choice
#print axioms range_needed
#print axioms Bound.pos
#print axioms BoundTied.pos
#print axioms BoundAssets.pos
#print axioms ready
#print axioms balance_premises
#print axioms assets_premises
#print axioms ties_premises
#print axioms digits_premises
#print axioms secret_premises
#print axioms two_words_premises
#print axioms extraction_premises
#print axioms extraction_secret
#print axioms few_answers_premises
#print axioms ties_honest
#print axioms digits_honest
end FieldChallenge
