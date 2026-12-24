import Faest.QProof.Tri
import Faest.QProof.HopKey
import Faest.QProof.HopChal
import Faest.QProof.HopGate
import Faest.QProof.HopSim
import Faest.QProof.HopCap
import Faest.QProof.TreeMuQCount
import Faest.QProof.QRes0
import Faest.QProof.QBnd
import Faest.Proof.EufAux
/-! The arithmetic of the chain G1 … G5. -/
namespace Faest
open Prog Ctx
variable {C : Ctx} {q : Tag → Nat} {qs d : Nat} {α : Type} {rt : Rat → Rat}
  {F : C.QFam d α} {fin : C.Final α}

noncomputable def EK (C : Ctx) (f : C.Key → PK C.P → Rat) : Rat :=
  (C.keyGen (S := Sig.empty)).expect fun kp => f kp.1 kp.2

theorem q_lift_bind {S S' : Sig} {m d : Nat} {α β : Type} (g : (q : S.Q) → Prog S' (S.R q))
    (p : QProg S m d α) (f : α → QProg S m d β) :
    (p.bind f).lift g = (p.lift g).bind fun a => (f a).lift g := by
  have assoc : ∀ {γ δ ε : Type} (p : Prog S' γ) (f : γ → QProg S' m d δ) (h : δ → QProg S' m d ε),
      ((QProg.ofProg p).bind f).bind h = (QProg.ofProg p).bind fun a => (f a).bind h := by
    intro γ δ ε p f h
    induction p with
    | pure a => rfl
    | unif n k ih => simp only [QProg.ofProg, QProg.bind, ih]
    | query q k ih => simp only [QProg.ofProg, QProg.bind, ih]
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [QProg.bind, QProg.lift, ih]
  | query q k ih => simp only [QProg.bind, QProg.lift, ih, assoc]
  | gate U h k ih => simp only [QProg.bind, QProg.lift, ih]
  | measure b k ih => simp only [QProg.bind, QProg.lift, ih]
  | qquery x p h k ih => simp only [QProg.bind, QProg.lift, ih]

theorem tree_lift (g : (q : C.TreeSig.Q) → Prog C.O (C.TreeSig.R q)) :
    probQROM ((C.qTreeAdv F fin).lift g) =
      EK C fun k pk => probQROM ((C.treeGame k pk (F (· == k) pk) (fin pk)).lift g) := by
  have e : (C.qTreeAdv F fin).lift g =
      (QProg.ofProg C.keyGen).bind fun kp => (C.treeGame kp.1 kp.2 (F (· == kp.1) kp.2) (fin kp.2)).lift g := by
    unfold qTreeAdv
    rw [q_lift_bind]
    rfl
  rw [e, hk_keyGen]; rfl

theorem rt_pos (hrt : IsRoot rt) {x : Rat} (h : 0 ≤ x) : 0 ≤ rt x := Rat.le_of_lt (hrt x h).1
theorem qdiv_nn {a : Rat} (h : 0 ≤ a) (n : Nat) : 0 ≤ a / 2 ^ n := by
  rw [Rat.div_def]; exact Rat.mul_nonneg h (Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide))))
theorem unguess_nn {g : Rat} (hg : C.Unguessable g) : 0 ≤ g :=
  Rat.le_trans (expect_nonneg _ fun b => by split <;> decide) (hg 0 0)
theorem qR2_nn (hrt : IsRoot rt) {g} (hg : C.Unguessable g) : 0 ≤ C.qR2 rt q qs g :=
  have n : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  Rat.mul_nonneg (Rat.mul_nonneg (by decide) (n _))
    (Rat.add_nonneg (Rat.add_nonneg (rt_pos hrt (qdiv_nn (Rat.mul_nonneg (n _) (unguess_nn hg)) _))
      (rt_pos hrt (qdiv_nn (n _) _))) (rt_pos hrt (qdiv_nn (n _) _)))
theorem qR5_nn (hrt : IsRoot rt) : 0 ≤ C.qR5 rt q qs :=
  have n : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  Rat.mul_nonneg (Rat.mul_nonneg (by decide) (n _)) (rt_pos hrt (qdiv_nn (Rat.mul_nonneg (n _) (n _)) _))
theorem EK_nn (f : C.Key → PK C.P → QProg C.O C.P.M d Bool) : 0 ≤ EK C fun k pk => probQROM (f k pk) :=
  expect_nonneg _ fun _ => hk_nonneg _

theorem treeStep_le (hP : ParamsOK C.P) {mode} (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128)
    {η w : Rat} (h0 : 0 ≤ η) {B : QProg C.TreeSig C.P.M d Bool} (hB : B.AtMost C.isTree (fun _ => false) qs)
    (hw : probQROM (B.lift C.treeIdeal) ≤ w) : probQROM (B.lift C.treeReal) ≤ C.treeStep qs mode η B w := by
  have e : 0 ≤ 1 + η := by grind
  cases mode with
  | tree =>
    have := Rat.mul_le_mul_of_nonneg_left hw e
    simp only [treeStep, advQTree]; rw [Rat.max_def]; split <;> grind
  | mu =>
    exact Rat.le_trans (qtree_le_mu hP B h0)
      (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 hw) (Rat.pow_nonneg e))
  | prp =>
    have hq := hm rfl
    refine Rat.le_trans (qtree_le_prp hP hB h0 hq)
      (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 hw) (Rat.pow_nonneg (Rat.mul_nonneg (Rat.pow_nonneg e) ?_)))
    have h1 : ((C.P.tau * qs * C.muBlocks ^ 2 : Nat) : Rat) < ((2 ^ 128 : Nat) : Rat) := Rat.natCast_lt_natCast.2 hq
    have h2 : ((2 ^ 128 : Nat) : Rat) = 2 ^ 128 := by decide +kernel
    rw [h2] at h1
    have p : (0 : Rat) < 2 ^ 128 := Rat.pow_pos (by decide)
    have h3 : ((C.P.tau * qs * C.muBlocks ^ 2 : Nat) : Rat) / 2 ^ 128 < 1 := by
      rw [Rat.div_lt_iff p, Rat.one_mul]; exact h1
    exact Rat.le_of_lt (one_div_pos (by grind))

/-- From the simulated game with the real key to the advantage against A1. -/
theorem sim_bound (hC : C.OK) (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) {η ε : Rat} (h0 : 0 ≤ η)
    (hρ : (1 + η) * C.qRho < 1)
    (hε : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (fin ⟨x, y⟩))) ≤ ε) :
    (EK C fun k pk => probQROM (C.qSimGame (C.override (· == k)) pk (F (· == k) pk) (fin pk))) ≤
      C.epsMult qs + 16 * (C.P.lam + 1) / 3 * ((1 + η) * ε + C.advQPrg η (C.qPrgAdv F fin))
        / (1 - (1 + η) * C.qRho) := by
  have a := expect_mono (C.keyGen (S := Sig.empty)) fun kp =>
    hop_cap (pk := kp.2) (fin := fin kp.2) hC (hF (· == kp.1) kp.2) (· == kp.1)
  rw [expect_add, expect_const] at a
  exact Rat.le_trans a (Rat.add_le_add_left.2 (hop_key hC h0 hρ hε))

/-- From G1 to the simulated game. -/
theorem omega_of_sim (hC : C.OK) (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) (hrt : IsRoot rt)
    {mode} (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128)
    {η g w5 : Rat} (h0 : 0 ≤ η) (hg : C.Unguessable g)
    (t5 : (EK C fun k pk => probQROM (C.qSimGame (C.override (· == k)) pk (F (· == k) pk) (fin pk))) ≤ w5) :
    let ω := rt (C.treeStep qs mode η (C.qTreeAdv F fin)
        (C.qEpsK + qs / 2 ^ C.P.lam + (rt w5 + C.qR5 rt q qs) ^ 2)) + C.qR2 rt q qs g
    0 < ω ∧ (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin pk))) ≤ ω ^ 2 := by
  intro ω
  have t3 : Tri ((EK C fun k pk => probQROM (C.G3 k pk (F (· == k) pk) (fin pk))) - (C.qEpsK + qs / 2 ^ C.P.lam))
      (EK C fun k pk => probQROM (C.qSimGame (C.override (· == k)) pk (F (· == k) pk) (fin pk)))
      (C.qR5 rt q qs) 1 := by
    intro t ht
    have := expect_mono_on (p := C.keyGen (S := Sig.empty)) keyGen_valid
      (f := fun kp => probQROM (C.G3 kp.1 kp.2 (F (· == kp.1) kp.2) (fin kp.2)))
      (g := fun kp => (1 + t) * probQROM (C.qSimGame (C.override (· == kp.1)) kp.2 (F (· == kp.1) kp.2) (fin kp.2))
        + ((C.qEpsK + qs / 2 ^ C.P.lam) + (1 + 1 / t) * (C.qR5 rt q qs * C.qR5 rt q qs * 1))) fun kp hk => by
        obtain ⟨x, h1, h2⟩ := hop_gate (fin := fin kp.2) hC (hF (· == kp.1) kp.2) hrt hk
        have := h2 t ht
        rw [hop_sim hC hk] at this
        grind
    rw [expect_add, expect_mul_left, expect_const] at this
    unfold EK; grind
  have b3 := t3.root hrt (EK_nn _) t5 (qR5_nn hrt)
  have t1 : Tri (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin pk)))
      (EK C fun k pk => probQROM (C.G2 k pk (F (· == k) pk) (fin pk))) (C.qR2 rt q qs g) 1 := by
    have := Tri.expect (C.keyGen (S := Sig.empty)) (h := fun _ => 1) fun kp =>
      hop_chal (fin := fin kp.2) hC (hF (· == kp.1) kp.2) hrt hg kp.1 kp.2
    rwa [expect_const] at this
  have := treeStep_le hC.params hm h0 (qTreeAdv_trees (fin := fin) hF) (w := C.qEpsK + qs / 2 ^ C.P.lam + (rt w5 + C.qR5 rt q qs) ^ 2)
    (by rw [tree_lift]; unfold G3 at b3; grind)
  rw [tree_lift] at this
  have p := (hrt _ (Rat.le_trans (EK_nn _) this)).1
  have p2 := qR2_nn (q := q) (qs := qs) hrt hg
  exact ⟨by show 0 < _ + _; grind, t1.root hrt (EK_nn _) this p2⟩

theorem omega_bound (hC : C.OK) (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) (hrt : IsRoot rt)
    {mode} (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128)
    {η g ε : Rat} (h0 : 0 ≤ η) (hρ : (1 + η) * C.qRho < 1) (hg : C.Unguessable g)
    (hε : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (fin ⟨x, y⟩))) ≤ ε) :
    0 < C.qOmega rt q qs mode η g F fin ε ∧
    (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin pk))) ≤
      C.qOmega rt q qs mode η g F fin ε ^ 2 :=
  omega_of_sim hC hF hrt hm h0 hg (sim_bound hC hF h0 hρ hε)

/-- `√a ≤ √b + c √m` with `b ≤ x²` and `m ≤ y²`. -/
theorem Tri.finish {a b c m x y : Rat} (h : Tri a b c m) (hb : 0 ≤ b) (hx : 0 < x) (hbx : b ≤ x ^ 2)
    (hc : 0 ≤ c) (hy : 0 ≤ y) (hm : m ≤ y ^ 2) : a ≤ (x + c * y) ^ 2 := by
  have h1 : Tri a b (c * y) 1 := h.scale (by
    have := Rat.mul_le_mul_of_nonneg_left hm (sq_pos c); grind)
  exact h1.le_sq hb hx (by grind) (Rat.mul_nonneg hc hy)

/-- Average a per-key step and subtract the collision term. -/
theorem EK_tri {f g h : C.Key → PK C.P → Rat} {e c : Rat}
    (k : ∀ a b, ∃ x, f a b ≤ e + x ∧ Tri x (g a b) c (h a b)) : Tri (EK C f - e) (EK C g) c (EK C h) := by
  intro t ht
  have := expect_mono (C.keyGen (S := Sig.empty)) (f := fun kp => f kp.1 kp.2)
    (g := fun kp => (1 + t) * g kp.1 kp.2 + ((1 + 1 / t) * (c * c) * h kp.1 kp.2 + e)) fun kp => by
      obtain ⟨x, h1, h2⟩ := k kp.1 kp.2
      have := h2 t ht
      grind
  rw [expect_add, expect_add, expect_mul_left, expect_mul_left, expect_const] at this
  unfold EK; grind

end Faest
