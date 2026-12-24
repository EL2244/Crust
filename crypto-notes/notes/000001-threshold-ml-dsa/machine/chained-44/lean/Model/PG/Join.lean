import Model.PG.E
import Model.PG.C
import Model.PG.A1
import Model.PG.Seed
namespace E2E.PG
open MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local irreducible] unifT

/-- **The forger for Q key generations**: it picks j below Q and runs the forger for the adversary T j. -/
def _root_.E2E.koAll (ko : KoMap) (H : AnaL) (n Q : Nat) (T : Nat → Env → Adv2) : Forger :=
  fun sb M => .coin (Dist.unif (List.range Q)) fun j => ko H n (T j) sb M

theorem _root_.E2E.koAll_budget (ko : KoMap) (H : AnaL) (n Q : Nat) (T : Nat → Env → Adv2) (sb : Sb) (M : Mat) (m : Nat)
    (h : ∀ j, Budget isH (ko H n (T j) sb M) m) : Budget isH (koAll ko H n Q T sb M) m := fun j _ => h j

theorem out_coin {Q A α β : Type} (d : Dist β) (k : β → Prog Q A α) (S : Sys Q A) (g : α → Rat) :
    ((Prog.coin d k).out S).E g = d.E fun x => ((k x).out S).E g := by
  simp only [Prog.out, E_map, E_bind, Prog.run]
  exact E_comm _ _ _

theorem succKL_koAll (ko : KoMap) (H : AnaL) (n Q : Nat) (T : Nat → Env → Adv2) :
    succKL (koAll ko H n Q T) = (Dist.unif (List.range Q)).E fun j => succKL (ko H n (T j)) := by
  simp only [succKL, shifted, koAll, Prog.via, Prog.bind, Dist.Pr, out_coin]
  rw [E_comm (Dist.unif (List.range Q))]
  refine E_congr _ fun E => ?_
  rw [E_comm (Dist.unif (List.range Q))]
  refine E_congr _ fun ρ => ?_
  rw [E_comm (Dist.unif (List.range Q))]

theorem succKL_nonneg (B : Forger) : 0 ≤ succKL B :=
  E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _

theorem C_nonneg {H : AnaL} (h : H.Holds) (n : Nat) : 0 ≤ H.C n := by
  obtain ⟨-, -, a, b, -, -, c, d⟩ := Lighter.Ana.Holds.pos h
  have one : ∀ x : Rat, 1 ≤ x → 0 ≤ x := fun x hx => Rat.le_trans zero_le_one' hx
  exact Rat.mul_nonneg (Rat.mul_nonneg (one _ c) (one _ d))
    (Rat.pow_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (Rat.pow_nonneg (one _ b))) (one _ a)))

theorem sum_bound {ko : KoMap} (hF : StmtG ko) {H : AnaL} (hH : H.Holds) (n qH qS Q : Nat) (T : Nat → Env → Adv2)
    (hb : ∀ j E, Budget Q2.isHash (T j E) qH ∧ Budget Q2.isMsg (T j E) qS) {x η : Rat}
    (hx : x ≤ Skel.lsum (List.range Q) fun j => envLaw.E fun E => succF2 E n (T j E)) (h0 : 0 ≤ η)
    (hη : η ≤ x - Q * H.δs n qH qS) :
    η ^ (H.b + 1) ≤ (Q : Rat) ^ (H.b + 1) * H.C n * succKL (koAll ko H n Q T) ^ H.b := by
  have hC := C_nonneg hH n
  have one := fun j => hF H hH n qH qS (T j) (fun E => (hb j E).1) fun E => (hb j E).2
  obtain ⟨b, e⟩ : ∃ b, H.b = b + 1 := ⟨H.b - 1, by have : 1 ≤ H.b := (Lighter.Ana.Holds.pos hH).1; omega⟩
  rw [e] at one ⊢
  generalize H.δs n qH qS = δ at one hη
  generalize H.C n = C at one hC
  let ε : Nat → Rat := fun j => envLaw.E fun E => succF2 E n (T j E)
  let y : Nat → Rat := fun j => if δ ≤ ε j then ε j - δ else 0
  have hy0 : ∀ j, 0 ≤ y j := fun j => by simp only [y]; split <;> grind
  have h1 := multi_key (List.range Q) y (fun j => succKL (ko H n (T j))) (b := b) (C := C)
    (fun j _ => hy0 j) (fun j _ => succKL_nonneg _) (fun j _ => by
      simp only [y]; split
      · exact one j ‹_›
      · rw [zero_pow']; exact Rat.mul_nonneg hC (Rat.pow_nonneg (succKL_nonneg _))) hC
  have h2 : η ≤ Skel.lsum (List.range Q) y := by
    have a : Skel.lsum (List.range Q) ε ≤ Skel.lsum (List.range Q) fun j => y j + δ :=
      lsum_le fun j _ => by simp only [y]; split <;> grind
    rw [Skel.lsum_add, Skel.lsum_const, List.length_range] at a
    have hx' : x ≤ Skel.lsum (List.range Q) ε := hx
    grind
  refine Rat.le_trans (pow_le_pow_left h0 h2 _) (Rat.le_trans h1 (le_of_eq' ?_))
  rw [succKL_koAll, lsum_eq_length_mul_unif (List.range Q) fun j => succKL (ko H n (T j)), List.length_range,
    mul_pow', Rat.pow_succ (Q : Rat) (b + 1)]
  grind

theorem shift_le {η x y r k : Rat} (e : x ≤ y + r) (h : η ≤ x - (r + k)) : η ≤ y - k := by grind
theorem weaken_le {η x y k : Rat} (e : x ≤ y) (h : η ≤ x - k) : η ≤ y - k := by grind

structure _root_.E2E.Hops (ko : KoMap) : Prop where
  EB : StmtEB
  EP : StmtEP
  EK : StmtEK
  ER : StmtER
  A2 : StmtA2
  Z : StmtZ
  B : StmtB
  F : StmtG ko

/-- The adversaries against the functionality, one for each key generation. -/
noncomputable def _root_.E2E.advF (U : Setup) (cap : Caps) (named : Bool) {α : Type} (A : Adv α) (fin : α → World → Prog VQ VA Bool)
    (j : Nat) (E : Env) : Adv2 := simAdv E j (prog U cap named A fin E)
def _root_.E2E.AnaL.loss (H : AnaL) (cap : Caps) (qH qM : Nat) : Rat :=
  cap.run * (1 / 2 ^ 249) + cap.kg * H.δs cap.blk (qH + 512 * qM + 3) (8 * qM)

section
variable {ko : KoMap} (hp : Hops ko) {H : AnaL} (hH : H.Holds) (U : Setup) (cap : Caps) {qH qM : Nat} {η : Rat}
include hp hH

theorem game_bound (named : Bool) {α : Type} (A : Adv α) (fin : α → World → Prog VQ VA Bool)
    (hA : ∀ E, ((prog U cap named A fin E).out (vaultSys E engI cap.run)).Pr id ≤
      Skel.lsum (List.range cap.kg) fun j => wonAt E cap (vaultSys E engI cap.run) j (prog U cap named A fin E))
    (hb : ∀ j E, Budget Q2.isHash (advF U cap named A fin j E) (qH + 512 * qM + 3) ∧
      Budget Q2.isMsg (advF U cap named A fin j E) (8 * qM))
    (h0 : 0 ≤ η) (hη : η ≤ play U cap named A (fun _ => fin) eng - H.loss cap qH qM) :
    η ^ (H.b + 1) ≤ (cap.kg : Rat) ^ (H.b + 1) * H.C cap.blk *
      succKL (koAll ko H cap.blk cap.kg (advF U cap named A fin)) ^ H.b := by
  have e := hopE hp.EB hp.EP hp.EK hp.ER U cap named α A fun _ => fin
  have s : play U cap named A (fun _ => fin) engI ≤
      Skel.lsum (List.range cap.kg) fun j => envLaw.E fun E => succF2 E cap.blk (advF U cap named A fin j E) := by
    rw [← E_lsum]
    exact E_mono _ fun E => Rat.le_trans (hA E) (lsum_le fun j _ => hp.B hp.Z E cap j _ _)
  exact sum_bound hp.F hH cap.blk _ _ cap.kg _ hb s h0 (shift_le e hη)

theorem _root_.E2E.uf_bound (named : Bool) (A : Adv (Key × Bytes × Bytes)) (h1 : ∀ E, Budget Cmd.isHash (A E) qH)
    (h2 : ∀ E, Budget Cmd.isMsg (A E) qM) (h0 : 0 ≤ η) (hη : η ≤ succUF U cap named (Signed U) A - H.loss cap qH qM) :
    η ^ (H.b + 1) ≤ (cap.kg : Rat) ^ (H.b + 1) * H.C cap.blk *
      succKL (koAll ko H cap.blk cap.kg (advF U cap named A (forged (Signed U)))) ^ H.b :=
  game_bound hp hH U cap named A _ (fun E => (hp.A2 U cap named E _ (hopA1 E cap)).1 A)
    (fun j E => (hopC U cap named E j qH qM).1 A (h1 E) (h2 E)) h0 hη

theorem _root_.E2E.share_bound (A : Adv (Party × Vec)) (h1 : ∀ E, Budget Cmd.isHash (A E) qH) (h2 : ∀ E, Budget Cmd.isMsg (A E) qM)
    (h0 : 0 ≤ η) (hη : η ≤ succShare U cap A - H.loss cap qH qM) :
    η ^ (H.b + 1) ≤ (cap.kg : Rat) ^ (H.b + 1) * H.C cap.blk *
      succKL (koAll ko H cap.blk cap.kg (advF U cap false A guessed)) ^ H.b :=
  game_bound hp hH U cap false A _ (fun E => (hp.A2 U cap false E _ (hopA1 E cap)).2 A)
    (fun j E => (hopC U cap false E j qH qM).2 A (h1 E) (h2 E)) h0 hη

theorem _root_.E2E.level1_bound (hL : StmtL) (named : Bool) (A : Adv (Key × Bytes × Bytes)) (h1 : ∀ E, Budget Cmd.isHash (A E) qH)
    (h2 : ∀ E, Budget Cmd.isMsg (A E) qM) (h0 : 0 ≤ η) (hη : η ≤ succUF U cap named (Level1 U) A - H.loss cap qH qM) :
    η ^ (H.b + 1) ≤ (cap.kg : Rat) ^ (H.b + 1) * H.C cap.blk *
      succKL (koAll ko H cap.blk cap.kg (advF U cap named A (forged (Signed U)))) ^ H.b :=
  uf_bound hp hH U cap named A h1 h2 h0 (weaken_le ((hL U cap A).1 named) hη)

theorem _root_.E2E.level4_bound (hL : StmtL) (A : Adv (Key × Bytes × Bytes)) (h1 : ∀ E, Budget Cmd.isHash (A E) qH)
    (h2 : ∀ E, Budget Cmd.isMsg (A E) qM) (h0 : 0 ≤ η) (hη : η ≤ succUF U cap true (Level4 U) A - H.loss cap qH qM) :
    η ^ (H.b + 1) ≤ (cap.kg : Rat) ^ (H.b + 1) * H.C cap.blk *
      succKL (koAll ko H cap.blk cap.kg (advF U cap true A (forged (Signed U)))) ^ H.b :=
  uf_bound hp hH U cap true A h1 h2 h0 (weaken_le (hL U cap A).2 hη)

theorem _root_.E2E.key_bound (hK : StmtKey) (A : Adv (Key × (Nat → Int))) (h1 : ∀ E, Budget Cmd.isHash (A E) qH)
    (h2 : ∀ E, Budget Cmd.isMsg (A E) qM) (h0 : 0 ≤ η) (hη : η ≤ succKey U cap A - H.loss cap (qH + 3) qM) :
    η ^ (H.b + 1) ≤ (cap.kg : Rat) ^ (H.b + 1) * H.C cap.blk *
      succKL (koAll ko H cap.blk cap.kg (advF U cap false (keyToForge A) (forged (Signed U)))) ^ H.b :=
  have k := hK hp.Z U cap A
  uf_bound hp hH U cap false _ (fun E => (k.2 E qH qM (h1 E) (h2 E)).1) (fun E => (k.2 E qH qM (h1 E) (h2 E)).2) h0
    (weaken_le k.1 hη)
end

theorem _root_.E2E.to_lattice (hK : ∀ B, succKL B ≤ hard B) (B : Forger) {x c : Rat} {b : Nat} (hc : 0 ≤ c) (h : x ≤ c * succKL B ^ b) :
    x ≤ c * hard B ^ b :=
  Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left (pow_le_pow_left (succKL_nonneg B) (hK B) b) hc)

end E2E.PG
