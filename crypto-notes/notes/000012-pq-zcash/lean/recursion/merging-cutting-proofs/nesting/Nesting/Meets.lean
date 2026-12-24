import Nesting.Sound
import MainLines.TreeAcceptance
/-! The two types meet (L), (N) and (Wt). -/
open Finset Classical
open Polynomial hiding funext
set_option linter.unusedSectionVars false
namespace TapeTheorems.Nesting
open NodeRounds CompiledLine CompiledLine.Car
variable {B K' K J I1 I2 A2 E σ Q : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [Algebra B K'] [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype J]
  [Fintype I1] [Fintype I2] [Nonempty I1] [Nonempty I2] [Fintype A2] [Fintype E] [Fintype σ] [Fintype Q] {k1 k2 : ℕ}
  {S : NodeRounds.Sys F2 B K J (I1 × I2) (Fin (k1 + 1)) A2 (Fin (k2 + 1)) E σ Q}
namespace Kit
variable {F : Fmt K' S} (N : Kit S F) {Lk : Type} [Fintype Lk] [Nonempty Lk] (n : Num K)
theorem uP {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) : (Law.uniform α).P P = #{a | P a} / Fintype.card α := by
  simp only [Law.P, Law.E, Law.uniform, ← mul_sum, sum_ind]
  rw [one_div_mul_eq_div]
theorem unif_id {α : Type} [Fintype α] [Nonempty α] : Unif (Law.uniform α) id := fun _ => (uP _).trans (by congr!)
theorem unif_equiv {α β γ δ : Type} {i : Fintype α} [Nonempty α] [Fintype β] [Fintype γ] [Nonempty γ] [Nonempty β] [Fintype δ]
    (e : α ≃ β × γ) {c : β → δ} (h : Unif (Law.uniform β) c) : Unif (Law.uniform α) fun a => c (e a).1 := fun P => by
  have g : (Fintype.card γ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have k : #{a | ¬ P (c (e a).1)} = #{b | ¬ P (c b)} * Fintype.card γ := by
    rw [← card_univ (α := γ), ← card_product]; exact card_equiv e (by simp)
  rw [← h P, uP, uP, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, ← mul_div_mul_right _ (Fintype.card β : ℝ) g,
    ← Nat.cast_mul (#_)]
  congr 2; convert k
/-- The conditions on the numbers. -/
structure _root_.TapeTheorems.Nesting.Num.OK (n : Num K) (k1 k2 k r Θ : ℕ) : Prop where
  (i1 : Function.Injective n.z1) (i2 : Function.Injective n.z2) (i3 : Function.Injective n.z3)
  (n1 : k1 + 1 ≤ n.l1) (n2 : k2 + 1 ≤ n.l2) (n3 : (k1 + 1) * (k2 + 1) ≤ n.l3)
  (α0 : 0 ≤ n.α0) (δ0 : 0 ≤ n.δ)
  read : ∀ Ψ : ℝ, 0 ≤ Ψ → let a := (n.α0 + n.δ * Ψ) / (1 + Ψ); 6 ≤ n.ν1 a ∧ 6 ≤ n.ν2 a ∧ 6 ≤ n.ν3 a ∧
    RP.α ⟨k1, k2, n.l1, n.l2, n.l3, n.ν1 a, n.ν2 a, n.ν3 a, n.z1, n.z2, n.z3⟩ ≤ a
  e : k + 2 * r + 2 * n.e ≤ Θ + 1
  wL : 1 + ((Θ + 1 : ℕ) : ℝ) / (n.e + 1) ≤ n.wb
  wN : 1 + n.α0 + (1 + n.δ) * (n.α0 * n.Nb * (1 + n.δ) ^ n.hb) ≤ n.wb
  (W0 : 0 < n.W) (W0' : 0 < n.W')
variable {n} (o : n.OK k1 k2 S.k S.r S.Θ)
include o in
theorem Ψ0 (hd : F.Hd Lk) (c) : 0 ≤ Ψ n hd c := by have := o.α0; have := o.δ0; unfold Ψ; positivity
variable (n) in
theorem six_ok (id) : Six.OK (S := N.sys Lk n) (N.six Lk id) id where
  ok _ := ⟨N.ok, N.r1⟩
  last := rfl
  unif _ := by
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ : F.Chal := default
    haveI := Nonempty.intro a4; haveI := Nonempty.intro a5
    have k : ∀ {β γ : Type} {i : Fintype β} [Fintype γ] [Nonempty β] [Nonempty γ] (e : F.Chal ≃ β × γ),
      Unif (Law.uniform F.Chal) fun a => (e a).1 := fun e => unif_equiv e unif_id
    exact ⟨k (.refl _), k ⟨fun x => (x.2.1, x.1, x.2.2), fun x => (x.2.1, x.1, x.2.2), fun _ => rfl, fun _ => rfl⟩,
      k ⟨fun x => (x.2.2.1, x.1, x.2.1, x.2.2.2), fun x => (x.2.1, x.2.2.1, x.1, x.2.2.2), fun _ => rfl, fun _ => rfl⟩,
      k ⟨fun x => (x.2.2.2.1, x.1, x.2.1, x.2.2.1, x.2.2.2.2), fun x => (x.2.1, x.2.2.1, x.2.2.2.1, x.1, x.2.2.2.2),
        fun _ => rfl, fun _ => rfl⟩,
      k ⟨fun x => (x.2.2.2.2.1, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2),
        fun x => (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.1, x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩,
      k ⟨fun x => (x.2.2.2.2.2, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1),
        fun x => (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.1), fun _ => rfl, fun _ => rfl⟩⟩
  eps _ := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  ε0 i := by
    show 0 ≤ ε i
    unfold ε Sys.e3 Sys.e4 Sys.e5 Sys.e6; split <;> positivity
  bad p c R e := by subst e; rfl
variable (n) in
theorem six_node : Six.Node (S := N.sys Lk n) (N.six Lk false) false id fun _ _ w z => w z.1 z.2 where
  io := rfl
  ev := rfl
  V r b f c e _ a := by
    have := ((N.accepts_iff n r b f).mp a).2 c
    rwa [nv, e] at this
  nat _ _ _ := rfl
  Ω p _ _ e := by rw [← e]
  eval _ _ _ _ := rfl
  EQ hd c R y W _ := N.slot_sound n hd c R y W
include o in
theorem six_leaf : Six.Leaf (S := N.sys Lk n) (N.six Lk true) true
    fun _ W => F.strs F.le (N.parse F.c0 fun z => S.word W F.c0 z.1 z.2) where
  V r b f c nv ρ e _ a := by
    have := ((N.V_iff n r b f nv ρ).mp a).2 c
    rwa [Kit.nv, show ({ r with nv := nv } : (F.car Lk).Rec).id = true from e] at this
  ix _ := F.ix.injective
  pos _ _ := rfl
  v _ := ⟨rfl, o.e⟩
  Dec _ _ _ _ _ := rfl
  EQ hd c y W hc := by obtain rfl := mem_singleton.mp hc; exact N.leaf_sound hd.x y W
include o in
/-- The leaf meets (L), the node meets (N), and the shapes and constants are those of Theorem 1. -/
theorem sys_ok : (N.sys Lk n).OK where
  leaf_inj a b e := Prod.ext rfl (F.blocks_inj _ _ e)
  node_inj := F.pair_inj 0
  two _ := Nat.succ_pos 4
  pos_ne _ _ := ⟨_, mem_image_of_mem _ (mem_univ (F.lf (.inr 0)).1)⟩
  pos_sub _ _ a h := by obtain ⟨q, -, rfl⟩ := mem_image.mp h; exact mem_range.mpr (F.ix_lt _)
  pos_card _ _ := card_image_le
  one_slot _ e := by subst e; rfl
  V_local r b f f' e a := (N.accepts_iff n r b f').mpr (((N.accepts_iff n r b f).mp a).imp id fun a c =>
    N.acc_local (fun q => e _ (mem_image_of_mem _ (mem_univ q))) (a c))
  B_small p c R := Six.small (N.six_ok n p.id) p c R rfl
  ε0 := fun id => (N.six_ok n id).ε0
  ev _ := by have := o.e; have := N.ok.k1; show n.e < S.Θ + 1; omega
  L r b f c l := Six.hasL (N.six_ok n true) (N.six_leaf o) r b f c l
  cov id A l := by subst l; exact Six.cov (N.six_ok n true) (N.six_leaf o) ⟨0, fun _ => Classical.arbitrary _, 0, 0, 0⟩ A
  io _ := show 1 < 5 by omega
  pt id hd c p p' _ := by
    have u : Unif (Law.uniform F.Chal) fun ρ => ρ.2.1.2 := by
      obtain ⟨a0, a1, a2, a3, a4, a5⟩ : F.Chal := default
      haveI := Nonempty.intro a4; haveI := Nonempty.intro a5
      exact unif_equiv ⟨fun x : F.Chal => (x.2.1.2, x.1, x.2.1.1, x.2.2), fun x => (x.2.1, (x.2.2.1, x.1), x.2.2.2),
        fun _ => rfl, fun _ => rfl⟩ unif_id
    have := fun p => u (· ≠ p)
    simp only [ne_eq, not_not, filter_eq', mem_univ, if_true, card_singleton] at this
    exact (this p).trans (this p').symm
  shape _ _ _ := rfl
  N r b f c R l := Six.hasN (N.six_ok n false) (N.six_node n) r b f c R (Bool.eq_false_iff.mpr l)
  rp _ hd c := by
    obtain ⟨a, b, d, e⟩ := o.read _ (Ψ0 o hd c)
    haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
    exact ⟨⟨o.i1, o.i2, o.i3, o.n1, o.n2, o.n3, a, b, d, .inr ⟨CharTwo.two_eq_zero, le_rfl⟩⟩, e⟩
  wn1 _ hd c := by have := Ψ0 o hd c; have := o.α0; have := o.δ0; show 1 ≤ 1 + _ + _; nlinarith
  wb id hd c al := by
    cases id
    · obtain ⟨a, b, -⟩ := al rfl
      have := o.α0; have := o.δ0
      have s : hd.sz c ≤ n.Nb := (single_le_sum (f := hd.sz) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans (by omega)
      simp only [Sys.wh, CompiledLine.Sys.w, Bool.false_eq_true, if_false, Ψ]
      refine le_trans ?_ o.wN
      gcongr; linarith
    · simpa only [Sys.wh, if_true] using o.wL
  W0 := o.W0
  W0' := o.W0'
include o in
/-- Declared sizes and heights meet (Wt). -/
theorem weights : (N.sys Lk n).Weights fun _ => Ψ n where
  Ψ0 _ := Ψ0 o
  w_eq _ hd c := by have := Ψ0 o hd c; simp only [α]; field_simp; ring
  W _ hd c R := by
    rintro ⟨r, rfl, h⟩
    cases e : r.id
    · obtain ⟨a, b⟩ := h e
      have := W_heights o.α0 o.δ0 (List.ofFn fun c' => (r.hd.sz c', r.hd.ht)) (sz := hd.sz c) (ht := hd.ht)
        (by simpa [List.map_ofFn, List.sum_ofFn] using b) (by simpa [List.forall_mem_ofFn_iff] using fun _ => a)
      simpa [List.map_ofFn, List.sum_ofFn, e, CompiledLine.Sys.w, Ψ] using this
    · simpa [e, CompiledLine.Sys.w] using Ψ0 o hd c
end Kit
end TapeTheorems.Nesting
