import Adaptive.ManyEnd
import Model.PM.Main
/-! From refinement to the strong form. -/
namespace Threshold.Moulin.Adaptive
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AG E2E.PM E2E.Fig Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {Z : Size} {ν : Nat} {γ : Rat}

theorem advF_pack (A : AdvA (Cmd XQ) Many) :
    advF code room W (A.map pack) = advLate code room W A fun _ _ o x => .ret (forgery (pack o) x.s) := by
  funext E
  simp only [advF, advLate, Prog.map, Moulin.via_bind, bind_bind, via, Prog.bind]
theorem joinM (hR : Refines code room Rep) (hB : Blind Rep) {A : AdvA (Cmd XQ) Many} (h : Within some W A Z ν γ) {G l ok} (hG : Meets G l ok)
    (hl : l ≤ Z.n + 2) : JoinedA (chance (stepMA (codeMachine code)) (W, start _, [])
      (fun o s => wonM (codeMachine code) Fips.verify (ok o s) o s) A) W Z 0 (advF code room W (A.map pack)) (rforgedN G) := by
  obtain ⟨hW, hs, hq, hn, h0, h1, h2, h3, h4, h5⟩ := h
  refine .of (N := Z.q + 2 ^ 32 * Z.n + 0 + 2 ^ 15 * (2 * Z.n + 0)) (m := Z.q + 2 ^ 31 * Z.n + 487 * l + 31) ?_ (by unfold Size.all; omega)
    (by unfold Size.all; omega) (advF_within (ν := ν) hR ⟨hW, hs, hq, hn, budget_map h0 _, budget_map h1 _, budget_map h2 _, budget_map h3 _,
      budget_map h4 _, budget_map h5 _⟩)
  rw [stepMA_eq, advF_pack]
  obtain ⟨s1, s2⟩ := strict_leM (codeMachine code) _ (W, start _, []) A ok (fun o s a => (hG o s a).1)
    (late_budget (over1 noteM) code _ A hR.cost_le h0 h1 _)
  refine Rat.le_trans s1 (Rat.add_le_add_right.2 (Rat.le_trans (to_ptA _ code W [] A (fun d => (hW d).1) _ s2) (Rat.add_le_add_right.2
    (times_le (by omega) ?_))))
  obtain ⟨I, hI⟩ := axiomOfChoice fun y : Env × Orc.Pad × (Pt → Big) => (show ∃ I, envLaw.Supp y.1 → Orc.goodPads.Supp y.2.1 → _ from
    if c : envLaw.Supp y.1 ∧ Orc.goodPads.Supp y.2.1 then (listed (Ω := y.2.2) (L := Z.lim) hR c.1 c.2).imp fun _ a _ _ => a
    else ⟨fun _ _ _ _ _ => True, fun a b => absurd ⟨a, b⟩ c⟩)
  exact to_typed hR hB (hopsU K).count (fun d => (hW d).1) (I := fun E pad Ω => I (E, pad, Ω))
    (fun E pad Ω a b => ⟨(hI (E, pad, Ω) a b).1, (hI (E, pad, Ω) a b).2.1 W⟩) A (e := 0) (Nat.le_refl _) h0 h1 h2 h3 h4 h5 _ _ BorneA
    (onlyH_forgedN G) (fun _ _ _ _ => ⟨trivial, trivial⟩)
    fun E pad Ω o w t x h0 z b gs fs u v hE hp r _ _ _ i => many_le hE hp r hG o ((hI (E, pad, Ω) hE hp).2.2 r i)

theorem bound_of (hR : Refines code room Rep) (hB : Blind Rep) : BoundA code (reduceB code room) := fun _ _ _ _ _ h =>
  have e : rforgedN (K := K) .one = rforgedA := by funext E o U s; exact rforgedN_one ..
  bounds_of (hopsA K) h.1 h.2.1 h.2.2.1 h.2.2.2.1 (e ▸ joinM hR hB h meets_one (by omega))
theorem arMany {t c g a b s n p d d' e : Rat} (hg : 0 ≤ g) (hn : 0 ≤ n * p) (h : t - c ≤ g * (153 / 100 * (a + b + s + n * p) + e + d))
    (l : d ≤ d') : t ≤ g * (153 / 100 * (a + b) + e + d') + c + g * (153 / 100 * s + n * (2 * p)) := by
  have := Rat.mul_le_mul_of_nonneg_left l hg
  have := Rat.mul_nonneg hg hn
  grind
attribute [local irreducible] callers koAllM in
theorem strong_of (hR : Refines code room Rep) (hB : Blind Rep) : StrongA code (reduceM code room) := fun W A z ν γ h => by
  have J := joinM hR hB h (meets_many (z.n + 1)) (by omega)
  obtain ⟨hW, hγ, hq, hn, -⟩ := h
  obtain ⟨b, ε, s, t⟩ := parts_of (hopsA K) hW hn J.2 (ends.1 (z.n + 1))
  have u := stTail a1025 holds1025 _ _ _ tier62 (z.n + 1) z.cap.blk z.cap.kg _ _ (by simp only [Size.cap]; omega) (by omega) _ b _ ε s t
  rw [show z.cap.blk / 8 = z.n by simp only [Size.cap]; omega, Rat.div_def (z.n : Rat)] at u
  refine ⟨below_of (hopsA K).store hγ hn (onlyH_forgedN _) J ?_,
    fun sb M v => (asksM a1025 _ _ _ _ _ b sb M v).1.mono (by unfold Size.all; omega)⟩
  rw [Rat.div_def (z.n : Rat), show ((2 : Rat) ^ 209)⁻¹ = 2 * ((2 : Rat) ^ 210)⁻¹ by decide +kernel]
  exact arMany Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)) u
    (seeds3_le (by unfold Size.all; omega))
theorem arTwin {t c g x y s v v' p d d' : Rat} (hg : 0 ≤ g) (h1 : t - c ≤ x) (h2 : x ≤ y + g * p) (h3 : y ≤ g * (s + v)) (l1 : v ≤ v')
    (l2 : 0 ≤ d - p) (l3 : d ≤ d') : t ≤ g * (s + v' + d') + c := by
  have := Rat.mul_le_mul_of_nonneg_left l1 hg
  have := Rat.mul_le_mul_of_nonneg_left l3 hg
  have := Rat.mul_nonneg hg l2
  grind
theorem sq_le {a b c : Nat} (h : a + 101 * b + 6 ≤ c) : ((a : Rat) + 101 * b + 6) ^ 2 / 2 ^ 384 ≤ (c : Rat) ^ 2 / 2 ^ 384 := by
  have e : (a : Rat) + 101 * b + 6 = (a + 101 * b + 6 : Nat) := by simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
  rw [e, Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (pow_le_pow_left Rat.natCast_nonneg (Rat.natCast_le_natCast.2 h) _) (by decide +kernel)
attribute [local irreducible] callers sisOne succ3 envLaw in
theorem single_of (hR : Refines code room Rep) (hB : Blind Rep) : SingleA code (reduceC code room) := fun W A z ν γ h => by
  have J := joinM hR hB h meets_single (by omega)
  obtain ⟨hW, hγ, hq, hn, -⟩ := h
  obtain ⟨b, ε, s, t⟩ := parts_of (hopsA K) hW hn J.2 ends.2
  have v := lsum_le (u := List.range z.cap.kg) fun j _ => t j
  rw [Skel.lsum_add, Skel.lsum_const, List.length_range] at v
  exact below_of (hopsA K).store hγ hn (onlyH_forgedN _) J (arTwin Rat.natCast_nonneg s v (singleTail _ _ _ _ _ b)
    (sq_le (by unfold Size.all; omega)) (rest_nonneg ..) (Rat.le_trans (E2E.δ2_le ..) (seeds3_le (by unfold Size.all; omega))))
end Threshold.Moulin.Adaptive
