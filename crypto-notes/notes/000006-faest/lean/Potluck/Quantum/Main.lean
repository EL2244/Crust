import Potluck.Quantum.Advance
import Potluck.Quantum.Sim
import Potluck.Quantum.NoKey
import Potluck.Quantum.Resources
import Potluck.BlackBox.PredTables
import Faest.QProof.QSanityExt
import Faest.QProof.ConcreteA
import Faest.Proof.Tables.OK
/-! The theorems of `Potluck/Spec/QuantumStatement.lean`. -/
namespace Faest
namespace Quantum.Final
open Ctx (sumTo)
variable {C : Ctx}

theorem sumTo_eq (n f) : sumTo n f = lsum (List.range n) f := by
  unfold sumTo; induction List.range n <;> simp [lsum_nil, lsum_cons, *]

theorem max0 (x : Rat) : 0 ≤ max 0 x ∧ x ≤ max 0 x := by rw [Rat.max_def]; split <;> grind

theorem prpSum_nonneg (A qp) : 0 ≤ prpSum C A qp := by
  simp only [prpSum, sumTo_eq]
  exact lsum_nonneg fun _ _ => lsum_nonneg fun _ _ => Rat.add_nonneg (max0 _).1 (max0 _).1

theorem ite_nn (c : Prop) [Decidable c] {x : Rat} (h : 0 ≤ x) : 0 ≤ if c then x else 0 := by split <;> simp [h]

theorem keyTerms_nonneg (strong A qp) : 0 ≤ keyTerms C strong A qp :=
  Rat.add_nonneg (Rat.add_nonneg (max0 _).1 (ite_nn _ (probQROM_nonneg _))) (ite_nn _ (probQROM_nonneg _))

def total (P : Params) : Rat :=
  let n : Rat := (2 ^ (P.lam / 2) + 2 ^ 96 : Nat)
  (2 ^ 64 : Nat) + 8 * ((n + 2) * (n + 2)) * n

structure Facts (C : Ctx) : Prop where
  lam : (128 : Rat) ≤ C.P.lam
  tau : (11 : Rat) ≤ C.P.tau
  u : (0 : Rat) ≤ 1 / 2 ^ C.P.lam
  root : ((2 ^ (C.P.lam / 2) : Nat) : Rat) * (2 ^ (C.P.lam / 2) : Nat) * (1 / 2 ^ C.P.lam) = 1
  guess : 0 ≤ total C.P / 2 ^ (5 * C.P.lam) ∧ 18 * ((2 ^ 64 : Nat) * (total C.P / 2 ^ (5 * C.P.lam))) ≤ 1 / 2 ^ C.P.lam
  iso : 0 ≤ 16 * ((C.P.lam : Rat) + 1) / 3 / (1 - (1 + 1 / 2 ^ 10) * C.qRho) ∧
    16 * ((C.P.lam : Rat) + 1) / 3 / (1 - (1 + 1 / 2 ^ 10) * C.qRho) ≤ 216 / 10 * C.P.lam
  blocks : C.P.tau * 2 ^ 64 * C.muBlocks ^ 2 ≤ 2 ^ 100
  levels : (1 + 1 / 2 ^ 20 : Rat) ^ C.nh ≤ 1 + 1 / 2 ^ 10

theorem facts (s T b) : Facts (faest s T b) := by
  constructor <;> simp only [Ctx.qRho, Ctx.muBlocks, Ctx.nh, Ctx.D, show (faest s T b).P = s.params from rfl] <;>
    clear T <;> cases s <;> decide +kernel

theorem arith_tests {r g S x p u : Rat} (h : r ≤ 2 * g + 625 / 72 * S) (hS : S ≤ 51 / 50 * (p + 2 * x))
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hu : 18 * x ≤ u) : r ≤ 2 * g + 9 * p + u := by grind

theorem arith_ideal {I e c P prg b Z l u n : Rat} (h : I ≤ e + c * ((1 + 1 / 1024) * P + prg)) (he : e ≤ n + 524288 * u)
    (hP : P ≤ b + 15 * Z) (c0 : 0 ≤ c) (hc : c ≤ 216 / 10 * l) (hl : 128 ≤ l) (hb : 0 ≤ b) (hg : 0 ≤ prg)
    (hu : 0 ≤ u) (hn : 0 ≤ n) (hZ : 11 * (1089 * u + n) ≤ Z) :
    2 * (1 + 1 / 1024) * I + u ≤ 44 * l * (prg + b + 16 * Z) := by
  have Z0 : 0 ≤ Z := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left (show (1 + 1 / 1024) * P + prg ≤ (1 + 1 / 1024) * (prg + b + 15 * Z) by grind) c0
  have h2 := Rat.mul_le_mul_of_nonneg_right hc (show 0 ≤ prg + b + 15 * Z by grind)
  have := Rat.mul_le_mul_of_nonneg_right hl Z0
  have := Rat.mul_le_mul_of_nonneg_right hl hb
  have := Rat.mul_le_mul_of_nonneg_right hl hg
  grind

theorem stat_ge (F : Facts C) (q qp : Nat) {x : Rat} (x0 : 0 ≤ x) (hx : x ≤ q + 33) :
    11 * (x * x * (1 / 2 ^ C.P.lam) + qp * (1 / 2 ^ C.P.lam)) ≤ stat C q qp / 16 := by
  have := F.tau
  have p0 : (0 : Rat) ≤ qp := Rat.natCast_nonneg
  have a : x ≤ q + 3 * C.P.tau := by grind
  have h := Rat.mul_le_mul_of_nonneg_right (mul_le_mul' F.tau (Rat.add_le_add_right (c := (qp : Rat)).2 (mul_le_mul' a a x0 (by grind)))
    (Rat.add_nonneg (sq_pos x) p0) (by grind)) F.u
  unfold stat; generalize (2 : Rat) ^ C.P.lam = D at h ⊢
  simp only [Rat.div_def] at h ⊢; grind

/-- The bound, for any way of bounding the real tree by the ideal one. -/
theorem core (s T b strong) (hT : (faest s T b).TablesOK) (hW : (faest s T b).WtreeInjective) {A q qp}
    (hA : (faest s T b).QPreBounded A q 0 qp) (hp : qp ≤ 2 ^ 64) {E : Rat} (E0 : 0 ≤ E)
    (hE : probQROM ((treeAdv _ strong A qp).lift (faest s T b).treeReal) ≤
      (1 + 1 / 1024) * probQROM ((treeAdv _ strong A qp).lift (faest s T b).treeIdeal) + E) :
    probQROM ((faest s T b).qPreGame strong A) ≤
      44 * (faest s T b).P.lam * (keyTerms _ strong A qp + stat (faest s T b) q qp) + 2 * E + 9 * prpSum _ A qp := by
  have F := facts s T b
  have hC := faest_OK s T b hT
  have hM : Marked.OK (faest s T b).P := Marked.ok s
  have hN := fun hq => pNoKey_le s T b hT hA hq hp strong
  have hG : _ ≤ _ / (2 : Rat) ^ (faest s T b).P.lam := epsGate_le s T b hp
  have hρ := qRho_lt s T b (η := 1 / 2 ^ 10) (by decide +kernel) (by decide +kernel)
  dsimp only at hN
  generalize faest s T b = C at *
  have n0 := Rat.mul_nonneg (Rat.natCast_nonneg (a := qp)) F.u
  have q0 : (0 : Rat) ≤ q := Rat.natCast_nonneg
  have P0 := prpSum_nonneg A qp
  by_cases hq : q ≤ 2 ^ (C.P.lam / 2)
  case neg =>
    have h := stat_ge F q qp (x := (2 ^ (C.P.lam / 2) : Nat)) Rat.natCast_nonneg (by
      have := Rat.natCast_le_natCast.2 (show 2 ^ (C.P.lam / 2) ≤ q + 33 by omega); simpa using this)
    rw [F.root] at h
    have big : ∀ {r l k z n E p : Rat}, r ≤ 1 → 128 ≤ l → 0 ≤ k → 11 * (1 + n) ≤ z / 16 → 0 ≤ n → 0 ≤ E → 0 ≤ p →
        r ≤ 44 * l * (k + z) + 2 * E + 9 * p := by
      clear h hN hG hE hρ n0 P0 hq
      intro r l k z n E p _ hl _ _ _ _ _
      have := Rat.mul_le_mul_of_nonneg_right hl (show 0 ≤ k + z by grind); grind
    exact big (probQROM_le_one _) F.lam (keyTerms_nonneg ..) h n0 E0 P0
  have tests : ∀ w j, probQROM (realTest C w A qp j) ≤ 51 / 50 *
      (sumTo C.nMarked (fun J => C.advQPRP (1 / 2 ^ 14) (prpAdv C A qp w j J)) + total C.P / 2 ^ (5 * C.P.lam)) := fun w j =>
    Marked.marked_hop_abstract hC.params hM hT hW (test C w A qp j) fun H k pk pub =>
      Rat.le_trans (test_sum hA (n := 2 ^ (C.P.lam / 2) + 2 ^ 96) (by omega) w j H k pk pub)
        (Rat.add_le_add_right.2 (Rat.natCast_le_natCast.2 hp))
  have h1 := arith_tests (p := prpSum C A qp) (x := qp * (total C.P / 2 ^ (5 * C.P.lam))) (advance_le strong A qp) (by
    refine Rat.le_trans (lsum_mono fun j _ => Rat.le_trans (Rat.add_le_add_right.2 (tests false j)) (Rat.add_le_add_left.2 (tests true j))) ?_
    simp only [prpSum, sumTo_eq, lsum_add, lsum_mul_left, lsum_const, List.length_range]
    clear tests hN hG hE hρ n0 P0 hq; grind) P0 (Rat.mul_nonneg Rat.natCast_nonneg F.guess.1)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hp) F.guess.1) (by decide)) F.guess.2)
  rw [← real_eq_advance hA, advance_eq_treeReal hC] at h1
  have hI := treeIdeal_le hC strong A qp (by decide +kernel) hρ
  have hZ := stat_ge F q qp (x := 33) (by decide) (by simpa using Rat.add_le_add_right (c := 33).2 q0)
  have hN := hN hq
  have e1 : ∀ a x d : Rat, a * x / d = a / d * x := fun a x d => by simp only [Rat.div_def]; rw [Rat.mul_assoc, Rat.mul_comm x, ← Rat.mul_assoc]
  have e2 : ∀ n D : Rat, (n + 2 ^ 19) / D = n * (1 / D) + 524288 * (1 / D) := fun n D => by
    simp only [Rat.div_def, Rat.one_mul, Rat.add_mul]; rfl
  have e3 : ∀ t x D : Rat, 15 * t * x / D = 15 * (16 * t * x / D / 16) := fun t x D => by
    clear tests h1 hI hZ hN hG hE hρ n0 P0 hq e1 e2; simp only [Rat.div_def]; grind
  rw [e1 (16 * _ / 3)] at hI; rw [e2] at hG; rw [e3] at hN
  rw [show (33 * 33 : Rat) = 1089 by decide +kernel] at hZ
  have h2 := arith_ideal (Z := stat C q qp / 16) hI hG hN F.iso.1 F.iso.2 F.lam
    (Rat.add_nonneg (ite_nn _ (probQROM_nonneg _)) (ite_nn _ (probQROM_nonneg _))) (max0 _).1 F.u n0 hZ
  have last : ∀ {r g I u l a b c z E p : Rat}, r ≤ 2 * g + 9 * p + u → g ≤ (1 + 1 / 1024) * I + E →
      2 * (1 + 1 / 1024) * I + u ≤ 44 * l * (a + (b + c) + 16 * (z / 16)) → r ≤ 44 * l * (a + b + c + z) + 2 * E + 9 * p := by
    clear tests h1 h2 hI hZ hN hG hE hρ n0 P0 hq e1 e2 e3; intros; grind
  exact last h1 hE h2

theorem pow_mono {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ]; exact mul_le_mul' ih h h0 (Rat.pow_nonneg (Rat.le_trans h0 h))

theorem ratio_le {x : Rat} (h : x ≤ 1 / 2 ^ 28) : 0 ≤ 1 / (1 - x) ∧ 1 / (1 - x) ≤ 1 + 1 / 2 ^ 20 := by
  have p : 0 < 1 - x := by grind
  have y := one_div_pos p
  have e : 1 / (1 - x) * (1 - x) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt p)
  generalize 1 / (1 - x) = z at *
  have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt y)
  grind

end Quantum.Final
open Quantum Quantum.Final

theorem qPreUnforgeable : QPreUnforgeable := fun s T b strong hT hW A q qp hA hp => by
  refine core s T b strong hT hW hA hp (max0 _).1 ?_
  have : ∀ r i : Rat, r ≤ (1 + 1 / 1024) * i + max 0 (r - (1 + 1 / 2 ^ 10) * i) := fun r i => by
    have := (max0 (r - (1 + 1 / 2 ^ 10) * i)).2; grind
  exact this _ _

theorem qPreUnforgeablePRP : QPreUnforgeablePRP := fun s T b strong hT hW A q qp hA hp => by
  have F := facts s T b
  have hP := (faest_OK s T b hT).params
  have h := fun E => core s T b strong hT hW hA hp (E := E)
  show probQROM ((faest s T b).qPreGame strong A) ≤ (faest s T b).qPreBoundPRP strong A q qp
  generalize faest s T b = C at *
  have hx := Nat.le_trans (Nat.mul_le_mul_right (C.muBlocks ^ 2) (Nat.mul_le_mul_left C.P.tau hp)) F.blocks
  have ht := Ctx.qtree_le_prp hP (Res.tree_calls strong A qp) (η := 0) Rat.le_refl (by omega)
  have r := ratio_le (Rat.le_trans (div_le_div_right' (c := 2 ^ 128) (by decide +kernel) (Rat.natCast_le_natCast.2 hx))
    (show ((2 ^ 100 : Nat) : Rat) / 2 ^ 128 ≤ 1 / 2 ^ 28 by decide +kernel))
  have one : ∀ n : Nat, (1 + 0 : Rat) ^ n = 1 := fun n => by induction n <;> simp_all [Rat.pow_succ, Rat.add_zero]
  rw [one, Rat.one_mul] at ht
  have fac : C.renyi qp ^ C.nh ≤ _ := Rat.le_trans (pow_mono r.1 r.2 _) F.levels
  unfold Ctx.qPreBoundPRP
  generalize hS : Ctx.sumTo C.nh _ = S at ht ⊢
  have S0 : 0 ≤ S := by
    rw [← hS]; simp only [sumTo_eq]; exact lsum_nonneg fun _ _ => lsum_nonneg fun _ _ => (max0 _).1
  have ht := Rat.le_trans ht (Rat.mul_le_mul_of_nonneg_right fac (Rat.add_nonneg (probQROM_nonneg _) S0))
  have a : ∀ r i : Rat, r ≤ (1 + 1 / 2 ^ 10) * (i + S) → r ≤ (1 + 1 / 1024) * i + 3 / 2 * S := by clear h hS r fac one hx; grind
  have := h (3 / 2 * S) (Rat.mul_nonneg (by decide +kernel) S0) (a _ _ ht)
  rwa [← Rat.mul_assoc 2, show (2 * (3 / 2) : Rat) = 3 by decide +kernel] at this

theorem Quantum.Final.paper_arith {X h t m v n ε : Rat} (hv : 3 * h * t + 18 * m ≤ 20 * v) (hn : 0 ≤ n) (he : 0 ≤ ε) :
    X + 3 * (h * (t * n * ε)) + 9 * (n * (m * (ε + ε))) ≤ X + 20 * v * n * ε := by
  have := Rat.mul_le_mul_of_nonneg_right hv (Rat.mul_nonneg hn he); grind

theorem qPrePaperForm : QPrePaperForm := fun s T b strong hT hW A q qp hA hp ε ht hj => by
  refine Rat.le_trans (qPreUnforgeablePRP s T b strong hT hW A q qp hA hp) ?_
  have add : ∀ {a b c e : Rat}, a ≤ b → c ≤ e → a + c ≤ b + e := fun h k =>
    Rat.le_trans (Rat.add_le_add_right.2 h) (Rat.add_le_add_left.2 k)
  refine Rat.le_trans (add (add Rat.le_refl
    (Rat.mul_le_mul_of_nonneg_left (cc_sumTo fun l _ => cc_sumTo fun J _ => ht l J) (by decide)))
    (Rat.mul_le_mul_of_nonneg_left (cc_sumTo fun j _ => cc_sumTo fun J _ => add (hj false j J) (hj true j J)) (by decide))) ?_
  rw [Rat.natCast_mul]
  refine paper_arith ?_ Rat.natCast_nonneg (Rat.le_trans (max0 _).1 (ht 0 0))
  simp only [Ctx.nh, Ctx.D, Ctx.nMarked, show (faest s T b).P = s.params from rfl]
  clear ht hj hA hp A hT hW T
  cases s <;> decide +kernel

theorem qPreExtends : QPreExtends := fun C strong A q qs qp => by
  refine ⟨?_, fun h pk => ⟨fun t => ext_atMost _ ((h pk).1 t), ext_atMost _ (h pk).2.1, ext_atMost _ (h pk).2.2⟩⟩
  rw [← probQROM_ofProg]
  simp only [Ctx.qPreGame, ext_ofProg_simulate, ext_ofProg_bind]; rfl

theorem qPreNumbers : QPreNumbers := fun s T b strong hT hW A q qp hA hp hq hk ht hj => by
  refine Rat.le_trans (qPreUnforgeablePRP s T b strong hT hW A q qp hA hp) ?_
  have add : ∀ {a b c e : Rat}, a ≤ b → c ≤ e → a + c ≤ b + e := fun h k =>
    Rat.le_trans (Rat.add_le_add_right.2 h) (Rat.add_le_add_left.2 k)
  refine Rat.le_trans (add (add
    (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 hk) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))
    (Rat.mul_le_mul_of_nonneg_left (cc_sumTo fun l _ => cc_sumTo fun J _ => ht l J) (by decide)))
    (Rat.mul_le_mul_of_nonneg_left (cc_sumTo fun j _ => cc_sumTo fun J _ => add (hj false j J) (hj true j J)) (by decide))) ?_
  simp only [stat, Ctx.nh, Ctx.D, Ctx.nMarked, show (faest s T b).P = s.params from rfl, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at hq ⊢
  clear hk ht hj hA hp A hT hW T
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases s <;> decide +kernel

end Faest
