import Model.Lighter.Part
import Model.Lighter.Inst
import Model.Lighter.BrSum
import Model.Reject.Laws
/-! The laws of one attempt, point by point. -/
namespace Lighter.Br
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo Sm.prodTo expPow vecE sumVec sumSub
open Skel (Dist prodF ind)
open E2E (unifNat draws)
open Rej.LawsB (mass_map mass_draws range_ne gauss_mass unif_single)
attribute [local instance low] Classical.propDecidable
variable {R : Row}

theorem blockLaw_E (g : XI → Rat) : ofRat (R.blockLaw.E g) = R.Ex fun x => ofRat (g x) := by
  unfold Row.blockLaw Row.Ex
  rw [Dist.E_bind, Part.law_E]; congr 1; funext x; rw [Dist.E_map, Part.law_E]
theorem pm_bind_block {β : Type} (k : XI → Dist β) (z : β) : pm (R.blockLaw.bind k) z = R.Ex fun x => pm (k x) z := by
  simp only [pm_eq]
  unfold Dist.pmf
  rw [Dist.E_bind, blockLaw_E]
theorem law_supp {p : Part} {L : Rat} (hp : p.Ok L) {x : Nat → Int} (h : p.law.Supp x) : Bdd p.n (p.n * p.zb) x :=
  Classical.byContradiction fun hn => by
    have a := pm_pos h
    rw [pm_eq] at a
    unfold Dist.pmf at a
    rw [Part.law_E] at a
    have b := Part.Ex_mono hp (G := fun _ => 0) (F := fun y => ofRat (if y = x then 1 else 0))
      (fun y hy => by rw [if_neg (fun e : y = x => hn (e ▸ hy))]; exact Std.le_refl _)
    rw [(Part.mean_Ex p).const] at b
    grind
theorem unif_supp {N v : Nat} (h : (unifNat N).Supp v) : v < N := Classical.byContradiction fun hn => by
  have a := pm_pos h
  unfold unifNat at a
  rw [pm_unif_zero (fun m => hn (List.mem_range.1 m))] at a
  grind

theorem mass_bind {α β : Type} {d : Dist α} {k : α → Dist β} (h : d.mass = 1) (hk : ∀ x, (k x).mass = 1) : (d.bind k).mass = 1 := by
  unfold Dist.mass at *
  rw [Dist.E_bind, d.E_congr hk, h]
theorem unif_mass {N : Nat} (h : 0 < N) : (unifNat N).mass = 1 := Dist.mass_unif (range_ne h)
theorem fine_mass : R.fine.mass = 1 :=
  mass_bind (unif_mass (by decide)) (fun _ => by rw [mass_map]; exact mass_draws (unif_mass (by decide)) _ _)
theorem noise_mass : R.noiseLaw.mass = 1 :=
  mass_bind (unif_mass (by decide)) (fun _ => mass_bind fine_mass (fun _ => by rw [mass_map]; exact fine_mass))
theorem eLaw_mass (f : Nat) : (R.eLaw f).mass = 1 := Skel.prodF_mass _ (fun n => by
  rw [mass_map]; refine mass_draws ?_ _ _
  unfold Row.dither; rw [mass_map]; exact mass_draws gauss_mass _ _) _
theorem eLaw_off (f : Nat) (e : Nat → Int) (h : (R.eLaw f).Supp e) : Supp R.d e := fun i hi => prodF_range_off h i hi
theorem ratE_mass (f : Nat) : (R.ratE f).mass = 1 := Skel.prodF_mass _ (fun _ => ratGauss_mass _ _) _
theorem ratE_off (f : Nat) (e : Nat → Int) (h : (R.ratE f).Supp e) : Supp R.d e := fun i hi => prodF_range_off h i hi

def att (De : Dist (Nat → Int)) (B : Nat) (off : Bool → Nat → Int) (o : Option Bool) (u : Nat × Nat) : Dist Row.Out :=
  De.map fun z => (u, o.map fun j => (j, fun n => if n < B then off j n + z n else 0))
noncomputable def Wt (De : Dist (Nat → Int)) (B : Nat) (off : Bool → Nat → Int) : Ans → Rat
  | some (j, Z) => De.pmf (cut B fun t => Z t - off j t)
  | none => 1
theorem shift_iff {B : Nat} {off e Z : Nat → Int} (he : Supp B e) (hZ : Supp B Z) :
    (fun n => if n < B then off n + e n else 0) = Z ↔ e = cut B fun t => Z t - off t := by
  constructor
  · intro hq; funext i; unfold cut
    by_cases hi : i < B
    · rw [if_pos hi, ← hq]; simp only [if_pos hi]; omega
    · rw [if_neg hi]; exact he i (by omega)
  · intro ce; funext i
    by_cases hi : i < B
    · rw [if_pos hi, ce]; unfold cut; rw [if_pos hi]; show off i + (Z i - off i) = Z i; omega
    · rw [if_neg hi]; exact (hZ i (by omega)).symm
theorem att_pmf {De : Dist (Nat → Int)} {B : Nat} (hm : De.mass = 1) (hs : ∀ e, De.Supp e → Supp B e) (off : Bool → Nat → Int)
    (o : Option Bool) (v v' : Nat) (a : Row.Out) (ha : okA B a.2) : (att De B off o (v, v')).pmf a =
      if v = a.1.1 then if v' = a.1.2 then if o = a.2.map Prod.fst then Wt De B off a.2 else 0 else 0 else 0 := by
  obtain ⟨⟨w, w'⟩, r⟩ := a
  unfold att Dist.pmf
  rw [Dist.E_map]
  have z : ∀ P : (Nat → Int) → Prop, (∀ e, ¬ P e) → ∀ i : ∀ e, Decidable (P e), De.E (fun e => @ite _ (P e) (i e) 1 0) = 0 :=
    fun P h i => by rw [De.E_congr (g := fun _ => 0) (fun e => if_neg (h e)), Dist.E_zero]
  by_cases h1 : v = w
  · by_cases h2 : v' = w'
    · subst h1 h2
      rw [if_pos rfl, if_pos rfl]
      by_cases h3 : o = r.map Prod.fst
      · rw [if_pos h3]; subst h3
        match r, ha with
        | none, _ => exact (De.E_congr (g := fun _ => 1) (fun _ => if_pos rfl)).trans hm
        | some (j, Z), ha =>
          show _ = De.E (fun e => if e = cut B (fun t => Z t - off j t) then 1 else 0)
          refine Dist.E_congr_supp (fun e he => ?_)
          have k := shift_iff (off := off j) (hs e he) (ha j Z rfl)
          by_cases c : e = cut B fun t => Z t - off j t
          · rw [if_pos c, if_pos (by show (_, some (j, _)) = _; rw [k.2 c])]
          · rw [if_neg c]
            exact if_neg (fun q => c (k.1 (Prod.mk.inj (Option.some.inj (Prod.mk.inj q).2)).2))
      · rw [if_neg h3]
        refine z _ (fun e q => h3 ?_) _
        rw [← (Prod.mk.inj q).2]; cases o <;> rfl
    · rw [if_pos h1, if_neg h2]; exact z _ (fun e q => h2 (Prod.mk.inj (Prod.mk.inj q).1).2) _
  · rw [if_neg h1]; exact z _ (fun e q => h1 (Prod.mk.inj (Prod.mk.inj q).1).1) _

theorem two_unif {a b : Nat} (ha : a < 𝐩ₙ) (hb : b < 𝐩ₙ) (c : Nat → Nat → Rat) :
    (unifNat 𝐩ₙ).E (fun v => (unifNat 𝐩ₙ).E fun v' => if v = a then if v' = b then c v v' else 0 else 0)
      = 1 / ((𝐩ₙ : Nat) : Rat) * (1 / ((𝐩ₙ : Nat) : Rat) * c a b) := by
  have e : ∀ v, (unifNat 𝐩ₙ).E (fun v' => if v = a then if v' = b then c v v' else 0 else 0)
      = if v = a then 1 / ((𝐩ₙ : Nat) : Rat) * c v b else 0 := fun v => by
    split
    · rw [unif_single, iv_true hb]
    · exact Dist.E_zero _
  rw [funext e, unif_single, iv_true ha]
theorem ofRat_iq (x : Rat) : ofRat (1 / ((𝐩ₙ : Nat) : Rat) * (1 / ((𝐩ₙ : Nat) : Rat) * x)) = iq * ofRat x := by
  rw [Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_div, Real.ofRat_one, Real.ofRat_natCast, Field.div_eq_mul_inv]
  unfold iq; grind

/-- The probability of an outcome. -/
noncomputable def aw (A : Acc) (a : Nat) (v : Nat × Nat) (x : XI) : Option Bool → ℝ
  | some j => A a j v x
  | none => 1 - A a false v x - A a true v x
theorem aw_sum (A : Acc) (a : Nat) (v : Nat × Nat) (x : XI) : sum3 (aw A a v x) = 1 := by
  show (1 - A a false v x - A a true v x) + A a false v x + A a true v x = 1; grind
theorem sel_E {α : Type} (d : Dist α) (g : α → Option Bool) (b : Option Bool) (W : Rat) :
    d.E (fun e => if g e = b then W else 0) = d.Pr (fun e => g e == b) * W := by
  unfold Dist.Pr
  rw [← Dist.E_mul_right]
  refine d.E_congr (fun e => ?_)
  unfold ind
  by_cases h : g e = b
  · rw [if_pos h, if_pos (by simp [h]), Rat.one_mul]
  · rw [if_neg h, if_neg (by simp [h]), Rat.zero_mul]
theorem pr_none {α : Type} {d : Dist α} (hm : d.mass = 1) (g : α → Option Bool) :
    d.Pr (fun e => g e == none) = 1 - d.Pr (fun e => g e == some false) - d.Pr (fun e => g e == some true) := by
  unfold Dist.Pr
  rw [← hm]; unfold Dist.mass
  rw [← Dist.E_sub, ← Dist.E_sub]
  refine d.E_congr (fun e => ?_)
  dsimp only
  generalize g e = o
  rcases o with _ | _ | _ <;> decide +kernel
variable (s : Nat → Int) (c : Nat → NP Int × NP Int)
theorem aw_acc (a : Nat) (v : Nat × Nat) (x : XI) (b : Option Bool) : aw (R.acc s c) a v x b = ofRat (R.noiseLaw.Pr fun e =>
    Row.pick (R.bit (R.tj s c a false x) e.1 v.1) (R.bit (R.tj s c a true x) e.2 v.2) == b) := by
  cases b with
  | some j => rfl
  | none => rw [pr_none noise_mass, Real.ofRat_sub, Real.ofRat_sub]; rfl
theorem aw_nonneg (a : Nat) (v : Nat × Nat) (x : XI) (b : Option Bool) : 0 ≤ aw (R.acc s c) a v x b := by
  rw [aw_acc]; exact ofRat_nonneg (Dist.E_nonneg _ (fun _ => Skel.ind_nonneg _))

def offR (R : Row) (s : Nat → Int) (c : NP Int × NP Int) (x : Nat → Int) (j : Bool) (n : Nat) : Int :=
  𝐪 * R.lam n * x n + 𝐩 * Row.shift s (Row.ch c j) n
theorem pm_rej1 (f a : Nat) (x : XI) (o : Row.Out) (ho : okO R.d o) : pm (R.rej1 s f (c a) (R.nonce x a)) o
    = iq * (aw (R.acc s c) a o.1 x (o.2.map Prod.fst) * ofRat (Wt (R.eLaw f) R.d (offR R s (c a) (R.nonce x a)) o.2)) := by
  have e : (R.rej1 s f (c a) (R.nonce x a)).pmf o = R.noiseLaw.E fun e => (unifNat 𝐩ₙ).E fun v => (unifNat 𝐩ₙ).E fun v' =>
      (att (R.eLaw f) R.d (offR R s (c a) (R.nonce x a))
        (Row.pick (R.bit (R.tj s c a false x) e.1 v) (R.bit (R.tj s c a true x) e.2 v')) (v, v')).pmf o := by
    unfold Row.rej1 Dist.pmf
    simp only [Dist.E_bind]
    rfl
  rw [pm_eq, e]
  simp only [att_pmf (eLaw_mass f) (eLaw_off f) _ _ _ _ o ho.2, two_unif ho.1.1 ho.1.2]
  rw [Dist.E_mul_left, Dist.E_mul_left, ofRat_iq, sel_E, Real.ofRat_mul, aw_acc]

theorem three_E {a b : Rat} (h : 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1) (g : Option Bool → Rat) :
    (three a b).E g = a * g (some false) + (b * g (some true) + (1 - a - b) * g none) := by
  unfold three Dist.E
  rw [dif_pos h]
  simp only [Skel.lsum]; grind
def offS (R : Row) (x : Nat → Int) (_ : Bool) (n : Nat) : Int := 𝐪 * R.lam n * x n
theorem pm_sim1 {p0 : Rat} (hp : ∀ v, v < 𝐩ₙ → 0 < R.pq p0 v ∧ 2 * R.pq p0 v < 1) (f : Nat) (x : Nat → Int) (o : Row.Out)
    (ho : okO R.d o) : pm (R.sim1 p0 f x) o = iq * (wt (R.pv p0) o.1 (o.2.map Prod.fst) * ofRat (Wt (R.ratE f) R.d (offS R x) o.2)) := by
  have e : (R.sim1 p0 f x).pmf o = (unifNat 𝐩ₙ).E fun v => (unifNat 𝐩ₙ).E fun v' => (three (R.pq p0 v) (R.pq p0 v')).E fun b =>
      (att (R.ratE f) R.d (offS R x) b (v, v')).pmf o := by
    unfold Row.sim1 Dist.pmf
    simp only [Dist.E_bind]
    rfl
  have e2 : ∀ v v', (three (R.pq p0 v) (R.pq p0 v')).E (fun b => if v = o.1.1 then if v' = o.1.2 then
      if b = o.2.map Prod.fst then Wt (R.ratE f) R.d (offS R x) o.2 else 0 else 0 else 0) = if v = o.1.1 then if v' = o.1.2 then
      (three (R.pq p0 v) (R.pq p0 v')).E (fun b => if b = o.2.map Prod.fst then Wt (R.ratE f) R.d (offS R x) o.2 else 0) else 0 else 0 :=
    fun v v' => by
      split
      · split
        · rfl
        · exact Dist.E_zero _
      · exact Dist.E_zero _
  have h1 := hp _ ho.1.1
  have h2 := hp _ ho.1.2
  rw [pm_eq, e]
  simp only [att_pmf (ratE_mass f) (ratE_off f) _ _ _ _ o ho.2, e2, two_unif ho.1.1 ho.1.2]
  rw [ofRat_iq, three_E ⟨by grind, by grind, by grind⟩]
  refine congrArg (iq * ·) ?_
  generalize Wt (R.ratE f) R.d (offS R x) o.2 = W
  simp only [Real.ofRat_add, Real.ofRat_mul, Real.ofRat_sub, Real.ofRat_one]
  match o.2.map Prod.fst with
  | none =>
    rw [if_neg (by simp), if_neg (by simp), if_pos rfl, Real.ofRat_zero]
    show _ = (1 - ofRat (R.pq p0 o.1.1) - ofRat (R.pq p0 o.1.2)) * _; grind
  | some false =>
    rw [if_pos rfl, if_neg (by simp), if_neg (by simp), Real.ofRat_zero]
    show _ = ofRat (R.pq p0 o.1.1) * _; grind
  | some true =>
    rw [if_neg (by simp), if_pos rfl, if_neg (by simp), Real.ofRat_zero]
    show _ = ofRat (R.pq p0 o.1.2) * _; grind
end Lighter.Br
