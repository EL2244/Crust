import Model.Lighter.BrBlock
/-! The true law from above, the simulator from below. -/
set_option exponentiation.threshold 600
namespace Lighter.Br
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo Sm.prodTo expPow vecE sumVec sumSub
open Skel (Dist prodF)
open Rej.Br (DG_int sumLe_mean)
attribute [local instance low] Classical.propDecidable
attribute [local irreducible] Row.Ex
variable {R : Row} {f : Nat} {F p0 : Rat} {s : Nat → Int} {c : Nat → NP Int × NP Int}

noncomputable def cc (R : Row) (s : Nat → Int) (c : Nat → NP Int × NP Int) (x : XI) : Bool → XR := fun j => R.ctr (R.nu s c j) x
noncomputable def aP (R : Row) (s : Nat → Int) (c : Nat → NP Int × NP Int) (x : XI) (v : Vs) (b : Pat) : ℝ :=
  prodTo 32 fun a => aw (R.acc s c) a (v a) x (b a)
noncomputable def piP (R : Row) (p0 : Rat) (v : Vs) (b : Pat) : ℝ := prodTo 32 fun a => wt (R.pv p0) (v a) (b a)
noncomputable def D0 (R : Row) (s : Nat → Int) (c : Nat → NP Int × NP Int) (f : Nat) (z : Nat → Row.Out) : ℝ :=
  R.Ex fun x => iq ^ 32 * (aP R s c x (vOf z) (bOf z) * prodTo 32 fun a => Dz R.d (DC R f (cc R s c x)) a (z a).2)
noncomputable def S0 (R : Row) (p0 : Rat) (f : Nat) (z : Nat → Row.Out) : ℝ :=
  R.Ex fun x => iq ^ 32 * (piP R p0 (vOf z) (bOf z) * prodTo 32 fun a => Dz R.d (DC R f fun _ => R.xh x) a (z a).2)
def ZB (R : Row) (z : Nat → Row.Out) : Prop := ∀ a, a < 32 → ∀ j Z, (z a).2 = some (j, Z) → ∀ t, t < R.d → (Z t).natAbs ≤ 2 ^ 71
def PR (R : Row) (p0 : Rat) : Prop := ∀ v, v < 𝐩ₙ → 0 < R.pq p0 v ∧ 2 * R.pq p0 v < 1

theorem aP_nonneg (x : XI) (v : Vs) (b : Pat) : 0 ≤ aP R s c x v b := prodTo_nonneg (fun _ _ => aw_nonneg _ _ _ _ _ _)
theorem pv_range (hp : PR R p0) {v : Nat} (hv : v < 𝐩ₙ) : 0 < R.pv p0 v ∧ 2 * R.pv p0 v < 1 := by
  have a := Real.ofRat_lt.2 (hp v hv).2
  rw [Real.ofRat_mul] at a
  exact ⟨Real.ofRat_lt.2 (hp v hv).1, a⟩
theorem wt_pos (hp : PR R p0) {v : Nat × Nat} (hv : In2 v) (b : Option Bool) : 0 < wt (R.pv p0) v b := by
  have a := pv_range hp hv.1
  have a' := pv_range hp hv.2
  match b with
  | none => show 0 < 1 - R.pv p0 v.1 - R.pv p0 v.2; grind
  | some false => exact a.1
  | some true => exact a'.1
theorem piP_pos (hp : PR R p0) {v : Vs} (hv : ∀ a, a < 32 → In2 (v a)) (b : Pat) : 0 < piP R p0 v b :=
  prodTo_pos (fun a ha => wt_pos hp (hv a ha) _)
theorem range_vOf {z : Nat → Row.Out} (hz : Valid R.d 32 z) : ∀ a, a < 32 → In2 (vOf z a) := fun a ha => (hz.2 a ha).1
theorem prod4 (G I : ℝ) (a d : Nat → ℝ) :
    prodTo 32 (fun j => G * (I * (a j * d j))) = G ^ 32 * (I ^ 32 * (prodTo 32 a * prodTo 32 d)) := by
  rw [prodTo_mul, prodTo_mul, prodTo_mul, prodTo_const, prodTo_const]

theorem Wt_le (H : Deg R F f) (x : XI) {a : Nat} (ha : a < 32) (o : Ans) :
    ofRat (Wt (R.eLaw f) R.d (offR R s (c a) (R.nonce x a)) o) ≤ ofRat F * Dz R.d (DC R f (cc R s c x)) a o := by
  match o with
  | none => show (1 : ℝ) ≤ ofRat F * 1; have := H.one; grind
  | some (j, Z) =>
    have e := H.le (cut R.d fun t => Z t - offR R s (c a) (R.nonce x a) j t)
    rw [pm_eq] at e
    refine Std.le_trans e (Std.le_of_eq ?_)
    congr 1
    refine prodTo_congr (fun t ht => ?_)
    unfold DC cc
    rw [cut_lt _ ht, cen_ctr H.ok s c x ha ht, DG_int _ (H.t_pos _)]
theorem core_le (H : Deg R F f) {z : Nat → Row.Out} (hz : Valid R.d 32 z) : pm (R.rej s f c) z ≤ ofRat F ^ 32 * D0 R s c f z := by
  unfold Row.rej D0
  rw [pm_bind_block, ← mean_REx.smul]
  refine mean_REx.mono _ _ (fun x => ?_)
  rw [pm_prodF _ (((0, 0), none) : Row.Out) 32 hz.1]
  refine Std.le_trans (prodTo_le (g := fun a => ofRat F * (iq * (aw (R.acc s c) a (z a).1 x ((z a).2.map Prod.fst) *
    Dz R.d (DC R f (cc R s c x)) a (z a).2))) (fun _ _ => pm_nonneg _ _) (fun a ha => ?_)) ?_
  · rw [pm_rej1 s c f a x _ (hz.2 a ha)]
    have := mul_le_left (mul_nonneg' (Std.le_of_lt iq_pos) (aw_nonneg (R := R) s c a (z a).1 x ((z a).2.map Prod.fst)))
      (Wt_le (s := s) (c := c) H x ha (z a).2)
    grind
  · rw [prod4]; exact Std.le_refl _

theorem shift_le (h : R.Ok) (hi : R.Input s c) {a n : Nat} (ha : a < 32) (hn : n < R.d) (j : Bool) :
    (Row.shift s (Row.ch (c a) j) n).natAbs ≤ 1024 := by
  have e := h.dims.2.2.2.1
  have h1 : ∀ i, i < 256 → -1 ≤ (Row.ch (c a) j).coeff i ∧ (Row.ch (c a) j).coeff i ≤ 1 := fun i hi' => by
    rcases hi.2.2 a ha with g | g
    · have : IsChallenge R.tau (Row.ch (c a) j) := by
        cases j
        · exact g.1.1
        · exact g.2.1.1
      have := this.1 i hi'; omega
    · have : (Row.ch (c a) j).coeff i = 0 := by rw [g]; cases j <;> exact NP.zero_f _
      omega
  have h2 : ∀ i, i < 256 → -4 ≤ (E2E.polys s (n / 256)).coeff i ∧ (E2E.polys s (n / 256)).coeff i ≤ 4 := fun i hi' => by
    unfold E2E.polys
    rw [NP.coeff_ofCoeffs _ hi']
    have := hi.1 (256 * (n / 256) + i) (by unfold Level.d Level.d1 Level.d2 at *; omega)
    omega
  have := coeff_mul_abs_le h1 h2 (n % 256)
  unfold Row.shift; omega
theorem rej1_supp (H : Deg R F f) (hi : R.Input s c) {x : Nat → Int} (hx : ∀ n, (x n).natAbs ≤ 1073741824) {a : Nat} (ha : a < 32)
    {o : Row.Out} (ho : (R.rej1 s f (c a) x).Supp o) : okO R.d o ∧ ∀ j Z, o.2 = some (j, Z) → ∀ t, t < R.d → (Z t).natAbs ≤ 2 ^ 71 := by
  obtain ⟨e, -, ho⟩ := Dist.supp_bind ho
  obtain ⟨v, hv, ho⟩ := Dist.supp_bind ho
  obtain ⟨v', hv', ho⟩ := Dist.supp_bind ho
  obtain ⟨w, hw, rfl⟩ := Dist.supp_map ho
  have k : ∀ (b : Option Bool) (G : Bool → Nat → Int) j Z, b.map (fun j => (j, G j)) = some (j, Z) → Z = G j := fun b G j Z q => by
    cases b with
    | none => cases q
    | some i => cases q; rfl
  refine ⟨⟨⟨unif_supp hv, unif_supp hv'⟩, fun j Z q i hi' => ?_⟩, fun j Z q t ht => ?_⟩
  · rw [k _ _ _ _ q]; exact if_neg (by omega)
  · rw [k _ _ _ _ q]
    have b1 := H.supp w hw t
    have b2 := offS_le H.ok hx j t
    have b3 := shift_le H.ok hi ha ht j
    unfold offS at b2
    unfold Row.ch at b3
    dsimp only
    rw [if_pos ht]
    omega
theorem core_supp (H : Deg R F f) (hi : R.Input s c) {z : Nat → Row.Out} (h : (R.rej s f c).Supp z) : Valid R.d 32 z ∧ ZB R z := by
  obtain ⟨x, hx, hs⟩ := Dist.supp_bind h
  obtain ⟨x1, h1, hx⟩ := Dist.supp_bind hx
  obtain ⟨x2, h2, rfl⟩ := Dist.supp_map hx
  have one := fun a (ha : a < 32) => rej1_supp H hi (nonce_le (x := (x1, x2)) H.ok ⟨law_supp H.ok.p1 h1, law_supp H.ok.p2 h2⟩ a) ha
    (Skel.prodF_supp hs a (List.mem_range.2 ha))
  exact ⟨⟨fun i hi => prodF_range_off hs i hi, fun a ha => (one a ha).1⟩, fun a ha => (one a ha).2⟩

theorem Wt_ge (H : Deg R F f) {x : XI} (hx : XB R x) (a : Nat) (o : Ans)
    (hb : ∀ j Z, o = some (j, Z) → ∀ t, t < R.d → (Z t).natAbs ≤ 2 ^ 71) :
    Dz R.d (DC R f fun _ => R.xh x) a o ≤ k3 ^ R.d * ofRat (Wt (R.ratE f) R.d (offS R (R.nonce x a)) o) := by
  match o, hb with
  | none, _ => show (1 : ℝ) ≤ k3 ^ R.d * 1; have := Noise.one_le_pow' one_le_k3 R.d; grind
  | some (j, Z), hb =>
    have e : ofRat (Wt (R.ratE f) R.d (offS R (R.nonce x a)) (some (j, Z)))
        = pm (R.ratE f) (cut R.d fun t => Z t - offS R (R.nonce x a) j t) := (pm_eq _ _).symm
    rw [e]
    unfold Row.ratE
    rw [pm_prodF _ _ R.d (supp_cut _ _), ← prodTo_const, ← prodTo_mul]
    refine prodTo_le (fun _ _ => Std.le_of_lt (DG_pos (H.t_pos _) _ _)) (fun t ht => ?_)
    unfold DC
    rw [cut_lt _ ht, cen_xh H.ok x a ht j, DG_int _ (H.t_pos _)]
    refine DG_le_rat (H.t_ge t) ?_
    have b1 := hb j Z rfl t ht
    have b2 := offS_le H.ok (nonce_le H.ok hx a) j t
    omega
noncomputable def F3 (R : Row) : ℝ := (k3 ^ R.d) ^ 32
theorem sim_ge (H : Deg R F f) (hp : PR R p0) {z : Nat → Row.Out} (hz : Valid R.d 32 z) (hb : ZB R z) :
    S0 R p0 f z ≤ F3 R * pm (R.sim p0 f) z := by
  unfold Row.sim S0 F3
  rw [pm_bind_block, ← mean_REx.smul]
  refine REx_mono H.ok (fun x hx => ?_)
  rw [pm_prodF _ (((0, 0), none) : Row.Out) 32 hz.1, ← prodTo_const 32 (k3 ^ R.d), ← prodTo_mul]
  refine Std.le_trans ?_ (prodTo_le (f := fun a => 1 * (iq * (wt (R.pv p0) (z a).1 ((z a).2.map Prod.fst) *
    Dz R.d (DC R f fun _ => R.xh x) a (z a).2))) (fun a ha => ?_) (fun a ha => ?_))
  · rw [prod4, Semiring.one_pow, Semiring.one_mul]; exact Std.le_refl _
  · exact Std.le_of_lt (mul_pos' (by grind) (mul_pos' iq_pos (mul_pos' (wt_pos hp (hz.2 a ha).1 _) (H.DC_pos _ _ _))))
  · rw [pm_sim1 hp f _ _ (hz.2 a ha)]
    have := mul_le_left (Std.le_of_lt (mul_pos' iq_pos (wt_pos hp (hz.2 a ha).1 ((z a).2.map Prod.fst))))
      (Wt_ge H hx a (z a).2 (hb a ha))
    generalize k3 ^ R.d = κ at *
    grind

theorem AV_aP (x : XI) : AV 32 (aP R s c x) = 1 := AV_one 32 (fun a v b => aw (R.acc s c) a v x b) (fun a v => aw_sum _ a v x)
theorem D0_sum (H : Deg R F f) : SumLe (Valid R.d 32) (D0 R s c f) 1 :=
  sumLe_mean mean_REx (fun x => by
    have := (zsum (B := R.d) (D := DC R f (cc R s c x)) (fun _ _ _ => DG_hasSum (H.t_pos _) _) 32 (aP R s c x)
      (fun v b _ => aP_nonneg x v b)).ub
    rwa [AV_aP] at this)
end Lighter.Br
