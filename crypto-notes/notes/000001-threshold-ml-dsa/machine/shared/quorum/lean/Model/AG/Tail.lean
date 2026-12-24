import Model.SK.Top
/-! From callers of the functionality with the call chalIx to the lattice problems. -/
namespace E2E.AG
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.U PF2 E2E.Fig
attribute [local irreducible] unifT draws keyLaw matLaw xaLaw tab

/-- The chance of A over the true pool of seeds. -/
noncomputable def win2 (E : Env) (n : Nat) (A : Adv2) : Rat :=
  fkey.E fun k => if k.pass then win ((pool n).realGame (prog3 E k n A)) [] else 0
/-- **The forger for Q key generations.** -/
noncomputable def koAll2 (H : AnaL) (n Q : Nat) (T : Nat → Env → Adv2) : Forger :=
  fun sb M => .coin (Dist.unif (List.range Q)) fun j => ko2 H n (T j) sb M
def Within2 (T : Nat → Env → Adv2) (qH qM : Nat) : Prop := ∀ j E, Budget Q2.isHash (T j E) qH ∧ Budget Q2.isMsg (T j E) qM

theorem succKL_koAll2 (H : AnaL) (n Q : Nat) (T : Nat → Env → Adv2) :
    succKL (koAll2 H n Q T) = (Dist.unif (List.range Q)).E fun j => succKL (ko2 H n (T j)) := by
  simp only [succKL, shifted, koAll2, Prog.via, Prog.bind, Dist.Pr, PG.out_coin]
  rw [E_comm (Dist.unif (List.range Q))]
  refine E_congr _ fun E => ?_
  rw [E_comm (Dist.unif (List.range Q))]
  refine E_congr _ fun ρ => ?_
  rw [E_comm (Dist.unif (List.range Q))]
theorem plus_const {α : Type} (d : Dist α) {f g : α → Rat} {c : Rat} (c0 : 0 ≤ c) (h : ∀ x, f x ≤ g x + c) : d.E f ≤ d.E g + c := by
  refine Rat.le_trans (E_mono _ h) ?_
  rw [E_add]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)
theorem ar3 {a e f u v w : Rat} (h4 : a ≤ e + u) (h5 : e ≤ f + v) (h6 : 2 * u ≤ w) : a ≤ f + (w + v - u) := by grind
theorem ar4 {u w v : Rat} (h0 : 0 ≤ u) (h6 : 2 * u ≤ w) (h : 0 ≤ v) : 0 ≤ w + v - u := by grind
theorem rest_nonneg (n qH qM : Nat) : 0 ≤ δ2 n qH qM - poolLoss n qH qM :=
  ar4 (poolLoss_nonneg n qH qM) (pool_le n qH qM) (div_nonneg' (Rat.pow_nonneg (Rat.add_nonneg (Rat.add_nonneg Rat.natCast_nonneg
    (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)) (by decide))) (Rat.pow_nonneg (by decide)))
theorem win2_le (E : Env) (n qH qM : Nat) (A : Adv2) (a : Budget Q2.isHash A qH) (b : Budget Q2.isMsg A qM) :
    win2 E n A ≤ (fkey.E fun k => if k.pass then winF E k n A else 0) + (δ2 n qH qM - poolLoss n qH qM) := by
  refine plus_const _ (rest_nonneg n qH qM) fun k => ?_
  split
  · obtain ⟨c1, c2, -⟩ := count E k n _ qH qM a b
    have s4 := Skel.hopPool _ _ _ _ _ (pool n) (univ Y) _ _ _ nodup_univ mem_univ ⟨[]⟩ ⟨fun _ => 0⟩ (good n) (prog3 E k n _) (qH + 101 * qM + 3)
      (128 * qM) (c1.mono (by omega)) (c2.mono (by omega)) [] ind fun x => ⟨ind_nonneg x, ind_le_one x⟩
    rw [List.length_nil, Nat.add_zero] at s4
    exact ar3 s4 (blocks E k n _ qH qM a b) (pool_le n qH qM)
  · rw [Rat.zero_add]; exact rest_nonneg n qH qM
theorem ar5 {y x w p d e : Rat} (h1 : y ≤ w + p) (h2 : w ≤ x + (e - p)) (h3 : d + e ≤ y) :
    d ≤ x ∧ 0 ≤ y - (d + e) ∧ y - (d + e) ≤ x - d := by grind
theorem one_key {H : AnaL} (hH : H.Holds) (n qH qM : Nat) (A : Env → Adv2) (hb : ∀ E, Budget Q2.isHash (A E) qH ∧ Budget Q2.isMsg (A E) qM)
    {y : Rat} (hy : y ≤ envLaw.E (fun E => win2 E n (A E)) + poolLoss n qH qM) (hδ : H.δs n qH qM ≤ y) :
    (y - H.δs n qH qM) ^ (H.b + 1) ≤ H.C n * succKL (ko2 H n A) ^ H.b := by
  obtain ⟨b1, b2, b3⟩ := ar5 hy (plus_const envLaw (rest_nonneg n qH qM) fun E => win2_le E n qH qM (A E) (hb E).1 (hb E).2) hδ
  exact Rat.le_trans (pow_le_pow_left b2 b3 _) (PF2.low H hH n _ A (fun E ρ t =>
    (count E ⟨fun _ => 0, fun _ => 0⟩ n _ qH qM (hb E).1 (hb E).2).2.2 ρ t) b1)
/-- The sum over the keys, for any values s j that bound the parts as succKL does. -/
theorem sum_keys {b Q : Nat} {C δ x η : Rat} (hC : 0 ≤ C) (ε s : Nat → Rat) (s0 : ∀ j, 0 ≤ s j)
    (one : ∀ j, δ ≤ ε j → (ε j - δ) ^ (b + 1 + 1) ≤ C * s j ^ (b + 1)) (hx : x ≤ Skel.lsum (List.range Q) ε) (h0 : 0 ≤ η)
    (hη : η ≤ x - Q * δ) : η ^ (b + 1 + 1) ≤ (Q : Rat) ^ (b + 1 + 1) * C * ((Dist.unif (List.range Q)).E s) ^ (b + 1) := by
  let y : Nat → Rat := fun j => if δ ≤ ε j then ε j - δ else 0
  have hy0 : ∀ j, 0 ≤ y j := fun j => by simp only [y]; split <;> grind
  have h1 := multi_key (List.range Q) y s (b := b) (C := C) (fun j _ => hy0 j) (fun j _ => s0 j) (fun j _ => by
      simp only [y]; split
      · exact one j ‹_›
      · rw [zero_pow']; exact Rat.mul_nonneg hC (Rat.pow_nonneg (s0 j))) hC
  have h2 : η ≤ Skel.lsum (List.range Q) y := by
    have a : Skel.lsum (List.range Q) ε ≤ Skel.lsum (List.range Q) fun j => y j + δ :=
      lsum_le fun j _ => by simp only [y]; split <;> grind
    rw [Skel.lsum_add, Skel.lsum_const, List.length_range] at a
    grind
  refine Rat.le_trans (pow_le_pow_left h0 h2 _) (Rat.le_trans h1 (le_of_eq' ?_))
  rw [lsum_eq_length_mul_unif (List.range Q) s, List.length_range, mul_pow', Rat.pow_succ (Q : Rat) (b + 1)]
  grind
theorem ar6 {x q δ s v φ a : Rat} (d : q * (δ + φ) ≤ q * a) (h : x - q * (δ + s) ≤ q * (v + φ)) : x ≤ q * (v + a + s) := by grind
theorem ar7 {x q δ s v φ a : Rat} (d : q * (δ + φ) ≤ q * a) (p : 0 ≤ q * (v + φ)) (c : ¬ 0 ≤ x - q * (δ + s)) : x ≤ q * (v + a + s) := by grind
/-- From the powers to the sum. -/
theorem flat {H : AnaL} (hH : H.Holds) {N : Nat} {κ a : Rat} (R : Tier H N κ a) {n q Q : Nat} (hn : n ≤ N) (hq : q ≤ 2 ^ 255) {q' : Nat} (l : q ≤ q') {d x v : Rat}
    (ε s : Nat → Rat) (s0 : ∀ j, 0 ≤ s j) (one : ∀ j, H.δ n q + d ≤ ε j → (ε j - (H.δ n q + d)) ^ (H.b + 1) ≤ H.C n * s j ^ H.b)
    (hx : x ≤ Skel.lsum (List.range Q) ε) (hv : (Dist.unif (List.range Q)).E s ≤ v) : x ≤ Q * (κ * v + (a + q' / 2 ^ 437) + d) := by
  obtain ⟨φ, f0, hC, hδ⟩ := R.2 n q hn hq
  have e0 : 0 ≤ (Dist.unif (List.range Q)).E s := E_nonneg _ s0
  have q0 : (0 : Rat) ≤ (Q : Rat) := Rat.natCast_nonneg
  have dd := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hδ (Rat.add_le_add_left.2 (Lighter.overH_le l).2)) q0
  have up : (Q : Rat) * (κ * (Dist.unif (List.range Q)).E s + φ) ≤ Q * (κ * v + φ) :=
    Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left hv R.1)) q0
  by_cases c : 0 ≤ x - Q * (H.δ n q + d)
  · obtain ⟨b, e⟩ : ∃ b, H.b = b + 1 := ⟨H.b - 1, by have : 1 ≤ H.b := (Lighter.Ana.Holds.pos hH).1; omega⟩
    have c0 := PG.C_nonneg hH n
    rw [e] at one hC
    exact ar6 dd (Rat.le_trans (add_form (sum_keys c0 ε s s0 one hx c Rat.le_refl) e0 R.1 f0 hC) up)
  · exact ar7 dd (Rat.le_trans (Rat.mul_nonneg q0 (Rat.add_nonneg (Rat.mul_nonneg R.1 e0) f0)) up) c
/-- **The tail.** Each part may lose poolLoss above the pool of seeds. -/
theorem tail {H : AnaL} (hH : H.Holds) {N : Nat} {κ a : Rat} (R : Tier H N κ a) {n Q qH qM : Nat} (hn : n ≤ N)
    (hq : qH + 2 * qM + 2 ≤ 2 ^ 255) (T : Nat → Env → Adv2) (hb : Within2 T qH qM) {x : Rat} (ε : Nat → Rat)
    (hx : x ≤ Skel.lsum (List.range Q) ε) (hε : ∀ j, ε j ≤ envLaw.E (fun E => win2 E n (T j E)) + poolLoss n qH qM) :
    x ≤ Q * (κ * hard (koAll2 H n Q T) + a + δ3 n qH qM) := by
  rw [δ3_eq]
  exact flat hH R hn hq (by omega) ε (fun j => succKL (ko2 H n (T j))) (fun _ => PG.succKL_nonneg _)
    (fun j h => one_key hH n qH qM (T j) (hb j) (hε j) h) hx (succKL_koAll2 H n Q T ▸ hopKL _)
theorem asks2 (H : AnaL) (n Q : Nat) {T : Nat → Env → Adv2} {a b m : Nat} (hb : Within2 T a b) (le : a + 1026 * b + 2 ≤ m) :
    RO.Asks (koAll2 H n Q T) m :=
  have x : ∀ sb M, Budget isH (koAll2 H n Q T sb M) m := fun sb M j _ =>
    (asks H n _ a b (fun E => (hb j E).1) (fun E => (hb j E).2) sb M).mono le
  ⟨x, fun sb M t => (solveOf_budget _ x sb M t).mono (by omega), fun sb M t => (shifted_budget _ x sb M t).mono (by omega)⟩

end E2E.AG
