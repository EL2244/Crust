import Block.Engine.Proof.FactsMapsQuad
import Block.Engine.Proof.SoundLaneSize
import Block.Engine.Proof.Witness.CtlPlot
import Block.Engine.Proof.Witness.SumB3
import Block.Engine.Proof.Witness.SumKo
import MoulinUnaided.Proof.EngineWitness.OwnNum
open MoulinBlock.Engine
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (cell_add cell_congr cell_mul cong_cen)
export MoulinUnaided.Engine (Witness.reach_lk)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup}

def soloZ (D : Scene G) (m : Field G → O) (γ : O) : Part G → O :=
  ({ D with V := fun | .ka r => D.V (.ka r) | .kb r => D.V (.kb r) | f => m f } : Scene G).answer γ
structure Last (D : Scene G) (j : Party G) (τ : Tape G) (c : Coin3) (Δ : Field G → O) : Prop where
  setup : G.Ok
  task : D.t.Ok
  lay : D.L.Fits D.t
  rings : D.s.Rings
  two : D.T = 2
  mem : j ∈ D.t.old
  least : ∀ i ∈ D.t.old, j ≤ i
  ranged : τ.Ranged j
  goes : τ.Goes D j (challenge c)
  V : ∀ f, D.V f = τ.sent D j (challenge c) f + Δ f
  ct : ∀ i, Δ (.ct i) = 0
  kb : ∀ r, Δ (.kb r) = 0
  x : ∀ p, Δ (.x p) = 0
  ka : ∀ r, len1 (Δ (.ka r)) ≤ 2 ^ 27
def slip (D : Scene G) (γ : O) (Δ : Field G → O) (dz : Part G → O) (l : Relation G) : O :=
  Δ (.tau l) + γ * D.b Δ l - D.map dz l
variable {D : Scene G} {j : Party G} {τ : Tape G} {c : Coin3} {Δ : Field G → O} (hO : OwnR) (h : Last D j τ c Δ)
include hO h

theorem Last.own : let m := τ.sent D j (challenge c); let k : Keys := ⟨τ.w .sk, τ.w .uk, fun e => τ.w (.rk j e)⟩
    Shaped j m ∧ Item1 D j m k ∧ Item2 D m k ∧ Item3 D j m k ∧ Item4 D m k ∧
      (∀ i ∈ D.cts, read D j m k (.ph i) = D.phase τ.x i) ∧ (∀ p ∈ D.pairs, cell (hm D j m k p) = cell (τ.hm D p)) ∧
      (τ.E4 (challenge c) → D.Binds {j} 1 (challenge c) m (τ.z (challenge c)) → Lines D j m (challenge c) (τ.pr D)) ∧
      ∀ r, lk D m k r = τ.w (.lk r) :=
  hO G D j τ c h.setup h.task h.rings h.mem h.ranged
theorem Last.shaped : Shaped j (τ.sent D j (challenge c)) := (h.own hO).1
theorem Last.lines : Lines D j (τ.sent D j (challenge c)) (challenge c) (τ.pr D) :=
  (h.own hO).2.2.2.2.2.2.2.1 h.goes.2.2.1 h.goes.2.2.2
theorem Last.hV : D.V = τ.sent D j (challenge c) + Δ := funext h.V
theorem Last.ko_own (r : Fin 1) : size (τ.os r + τ.w (.lk r)) ≤ 54 * 2 ^ 37 ∧ ∃ B, size B ≤ 54 * 2 ^ 37 ∧
    Cong QK (τ.sent D j (challenge c) (.line (.ko r))) (Γ • (τ.os r + τ.w (.lk r)) + B) := by
  obtain ⟨-, ⟨hk, h1⟩, h2, -, -, -, -, -, hlk⟩ := h.own hO
  set m := τ.sent D j (challenge c)
  set k : Keys := ⟨τ.w .sk, τ.w .uk, fun e => τ.w (.rk j e)⟩
  refine ⟨?_, ?_⟩
  · rw [show τ.os r + τ.w (.lk r) = τ.ga 0 r from add_sub_cancel _ _]
    exact (h.ranged.ga 0 r).trans (by rw [reach_lk]; norm_num)
  have ka : Cong QK (D.V (.ka r)) (D.s.ka r * k.sk + (read D j m k (.e0 r) + Δ (.ka r))) := by
    have := Sum.ka_sum D (fun _ => m) (fun _ => k) {j} r
    simp only [sum_singleton] at this
    rw [h.V, ← add_assoc]; exact this.add (Cong.refl _ _)
  have kb : Cong QK (D.V (.kb r)) (Γ • k.sk - D.s.ka r * k.uk + read D j m k (.e1 r)) := by
    have := Sum.kb_sum D (fun _ => m) (fun _ => k) {j} r
    simp only [sum_singleton] at this
    rw [h.V, h.kb, add_zero]; exact this
  have ko := Sum.ko_sum D (fun _ => m) (fun _ => k) {j} r
  simp only [sum_singleton] at ko
  refine ⟨read D j m k (.e1 r) * k.sk + (read D j m k (.e0 r) + Δ (.ka r)) * k.uk + (gap D m k r - Γ • lk D m k r), ?_, ?_⟩
  · have e0 : size (read D j m k (.e0 r)) ≤ 48 := h1 1 (.e0 r) rfl
    have e1 : size (read D j m k (.e1 r)) ≤ 48 := h1 1 (.e1 r) rfl
    have sk : size k.sk ≤ 48 := hk .sk
    have uk : size k.uk ≤ 48 := hk .uk
    have a1 := Sum.size_mul_small e1 sk
    have a2 := Sum.size_mul_small e0 uk
    have a3 : size (Δ (.ka r) * k.uk) ≤ 2 ^ 27 * 48 := (size_mul_le _ _).trans (Nat.mul_le_mul (h.ka r) uk)
    have a4 := size_add_le (read D j m k (.e0 r) * k.uk) (Δ (.ka r) * k.uk)
    have a5 := size_add_le (read D j m k (.e1 r) * k.sk) ((read D j m k (.e0 r) + Δ (.ka r)) * k.uk)
    have a6 := size_add_le (read D j m k (.e1 r) * k.sk + (read D j m k (.e0 r) + Δ (.ka r)) * k.uk)
      (gap D m k r - Γ • lk D m k r)
    have a7 := (h2 r).2
    rw [← add_mul] at a4
    omega
  · refine ko.trans (((Sum.ko_split D.s r ka kb).add (Cong.refl _ _)).trans (Sound.cong_of_eq ?_))
    rw [hlk, smul_add]
    show Γ • τ.os r + _ + _ = _
    abel
theorem Last.t14 (h0 : ∀ r, Δ (.line (.ko r)) = 0) : D.E1 ∧ ∀ r, D.Ω r = τ.os r + τ.w (.lk r) := by
  choose hA B hB hc using h.ko_own hO
  refine Sum.t14_of D (by rw [h.two]; norm_num) (B := B) (fun r => ?_) (fun r => ?_) fun r => ?_
  · rw [h.V, h0, add_zero]; exact hc r
  · rw [h.two]; exact (hA r).trans (by norm_num)
  · rw [h.two]; exact (hB r).trans (by norm_num)
theorem Last.phase {i : Fin 656} (hi : i ∈ D.cts) :
    size (D.phase τ.x i) ≤ 9 * 2 ^ 48 ∧ Cong Q (D.ct i - D.s.a i * τ.w .sk) (D.phase τ.x i) := by
  obtain ⟨-, ⟨-, h1⟩, -, -, -, hp, -⟩ := h.own hO
  rw [← hp i hi]
  refine ⟨h1 0 (.ph i) ⟨rfl, hi⟩, ?_⟩
  rw [Scene.ct, h.V, h.ct, add_zero, sub_eq_add_neg]
  exact (cong_cen _ _).symm
omit hO h in
theorem J_zero (p : Fin 728) (μ : Fin 1 → O) : D.J 0 μ p = -D.quad p μ := by
  simp only [Scene.J, Scene.dot, mul_zero, zero_mul, neg_zero, sub_zero, zero_sub]
theorem Last.J_sum {ω : Fin 1 → O} (hΩ : ∀ r, D.Ω r = τ.os r + τ.w (.lk r) + ω r) (μ : Fin 1 → O) {p : Fin 728}
    (hp : p ∈ D.pairs) : Cong Q (D.J0 p + D.J (τ.w .sk) ((fun r => τ.w (.lk r)) + μ) p)
      (τ.ow D p + D.quad p (ω - μ)) := by
  have a := J0_add_J D p (τ.w .sk) (ph := D.phase τ.x) fun i hi => by
    rcases hi with rfl | rfl
    exacts [(h.phase hO (Sound.pair_cts h.lay hp).1).2.symm, (h.phase hO (Sound.pair_cts h.lay hp).2).2.symm]
  have e : (fun r => D.Ω r - τ.w .sk * (τ.w .sk)) = (fun r => τ.w (.lk r)) + μ + (ω - μ) := by
    funext r
    rw [hΩ]
    show τ.os r + _ + _ - τ.os r = τ.w (.lk r) + μ r + (ω r - μ r)
    abel
  have e' := J_add D p (τ.w .sk) 0 ((fun r => τ.w (.lk r)) + μ) (ω - μ)
  rw [add_zero, J_zero] at e'
  rw [e, e'] at a
  refine (Sound.cong_of_eq ?_).trans (a.add (Cong.refl _ (D.quad p (ω - μ))))
  abel
theorem Last.size_ow {p : Fin 728} (hp : p ∈ D.pairs) : size (τ.ow D p) ≤ 16384 * (9 * 2 ^ 48) * (9 * 2 ^ 48) :=
  (size_mul_le _ _).trans (Nat.mul_le_mul ((len1_le _).trans (Nat.mul_le_mul_left _
    (h.phase hO (Sound.pair_cts h.lay hp).1).1)) (h.phase hO (Sound.pair_cts h.lay hp).2).1)
omit hO h in
theorem cell_ow (p : Fin 728) (x : Cell) :
    cell (τ.ow D p) x = D.L.exact (fun y => cell (D.phase τ.x y.1) y.2) (.inr (p, x)) := by
  rw [Tape.ow, Scene.dot, cell_mul, Layout.exact, Sum.elim_inr, Scene.pair]
theorem Last.cells {ω : Fin 1 → O} {κ : Fin 728 → O} (hΩ : ∀ r, D.Ω r = τ.os r + τ.w (.lk r) + ω r)
    (hκ : ∀ p ∈ D.pairs, Cong Q (D.quad p ω) (κ p) ∧ size (κ p) ≤ 2 ^ 90) {p : Fin 728} (hp : p ∈ D.pairs) (x : Cell) :
    cellsOf D p x - cell (τ.hm D p) x =
      D.L.exact (fun y => cell (D.phase τ.x y.1) y.2) (.inr (p, x)) + cell (κ p) x := by
  obtain ⟨-, -, -, h3, -, -, hh, -, hlk⟩ := h.own hO
  set m := τ.sent D j (challenge c)
  set k : Keys := ⟨τ.w .sk, τ.w .uk, fun e => τ.w (.rk j e)⟩
  have hJ : Cong Q (Sum.Jof D j m k p) (τ.ow D p + κ p) := by
    have a := h.J_sum hO hΩ 0 hp
    rw [add_zero, sub_zero] at a
    rw [Sum.Jof, if_pos h.least, show lk D m k = fun r => τ.w (.lk r) from funext hlk, add_comm]
    exact a.trans ((Cong.refl _ _).add (hκ p hp).1)
  have hw : size (τ.ow D p + κ p) ≤ 2 ^ 131 := by
    have := size_add_le (τ.ow D p) (κ p); have := h.size_ow hO hp; have := (hκ p hp).2; omega
  have a := Sum.products_cong (S := {()}) D.T (by rw [h.two]; simp) (by rw [h.two]; norm_num) (fun _ => m (.x p))
    (fun _ => Sum.Jof D j m k p) _ (by simpa using hJ) hw fun _ _ n hn => by
      rw [← (Sum.δ_eq D j m k p n).1, ← (Sum.δ_eq D j m k p n).2]; exact (h3 p hp).2 n hn
  simp only [sum_singleton, ← (Sum.δ_eq D j m k p _).2] at a
  rw [cellsOf, h.V, h.x, add_zero, cell_congr a, cell_add, cell_add, cell_ow, ← hh p hp]
  exact add_sub_cancel_right _ _
end MoulinBlock.Engine.Witness.Ctl
