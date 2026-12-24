-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.AlgTerms`.
import MoulinHelped.Adaptive.Static.Proof.AlgZero
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgShort
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
variable {G : Setup} {t : Task G} (p : ReadyBatch)

def tryPair (t : Task G) (o o' : OutputShares) (τ : ℕ) : Vals := cat (1508, 8) (ofP (fun k => (o .macKeys (k / 377)).1 * authenticated t p.maskedKey τ o' (k % 377)) +
  inner (o .macKeys) (ofQ (imaged p.A τ o'))) (macTimes t τ o (MacField.wide (macOf t τ o')))
def depositPair (t : Task G) (o o' : OutputShares) : Vals := let n := 8 + 8 * #t.signers
  cat (512, 0) (ofP fun k => (o .macKeys (k / 128)).1 * (o' .key (2816 + k % 128)).1)
    fun k => ((tryPair p t o o' (k / 2788) (k % 2788)).1, (tryPair p t o o' (k / n) (k % n)).2)
theorem lin_tryPair_left (o' : OutputShares) (τ : ℕ) : Lin (tryPair p t · o' τ) :=
  .cat _ (.plus (.ofP fun _ => (Half.fst _ _).times _) ((Lin.name _).inner _)) (lin_guarded t τ _)
theorem lin_tryPair_right (o : OutputShares) (τ : ℕ) : Lin (tryPair p t o · τ) := by
  have h : Lin fun o' => inner (o .macKeys) (ofQ (imaged p.A τ o')) := by
    simp only [inner_comm (o .macKeys)]; exact (Lin.ofQ fun k => half_imaged p.A τ k).inner _
  exact .cat _ (.plus (.ofP fun _ => (half_moving t p.maskedKey τ _).mul _) h) (.byCoefM _ fun _ => (lin_guardOf t τ).wideM.mul _)
theorem Lin.blocks {x : OutputShares → ℕ → Vals} (h : ∀ τ, Lin (x · τ)) (m n : ℕ) :
    Lin fun o k => ((x o (k / m) (k % m)).1, (x o (k / n) (k % n)).2) := .of fun _ => ⟨(h _).fst _, (h _).snd _⟩
theorem lin_depositPair_left (o' : OutputShares) : Lin (depositPair p t · o') := by
  unfold depositPair
  exact .cat _ (.ofP fun _ => (Half.fst _ _).times _) (.blocks (lin_tryPair_left p o') _ _)
theorem lin_depositPair_right (o : OutputShares) : Lin (depositPair p t o) := by
  unfold depositPair
  exact .cat _ (.ofP fun _ => (Half.fst _ _).mul _) (.blocks (lin_tryPair_right p o) _ _)
theorem depositPair_left {o o₁ : OutputShares} (o' : OutputShares) (h : o .macKeys = o₁ .macKeys) : depositPair p t o o' = depositPair p t o₁ o' := by
  simp only [depositPair, tryPair, macTimes, macOf, h]
theorem deposited_bilinear (t : Task G) : ∃ B : OutputShares →ₗ[Twin] OutputShares →ₗ[Twin] Vals, (∀ o, depositProducts t p o = B o o) ∧
    (∀ o o', o .macKeys = 0 → B o o' = 0) ∧ ∀ o o₁ o', o .macKeys = o₁ .macKeys → B o o' = B o₁ o' := by
  refine ⟨LinearMap.mk₂ Twin (depositPair p t) (fun a b c => (lin_depositPair_left p c).1 a b) (fun a b c => (lin_depositPair_left p c).2 a b)
    (fun a => (lin_depositPair_right p a).1) (fun a b => (lin_depositPair_right p b).2 a), fun _ => rfl, fun o o' h => ?_,
    fun _ _ o' h => depositPair_left p o' h⟩
  exact (depositPair_left p (o₁ := 0) o' h).trans (lin_depositPair_left p o').map_zero
theorem deposited_zero {o : OutputShares} (h : o .macKeys = 0) : depositProducts t p o = 0 :=
  let ⟨_, h1, h2, _⟩ := deposited_bilinear p t; (h1 o).trans (h2 o o h)
def SameOn (o o' : OutputShares) : Prop := o .macKeys = o' .macKeys ∧ o .key = o' .key ∧
  ∀ τ, o (.nonce τ) = o' (.nonce τ) ∧ o (.cross τ) = o' (.cross τ) ∧ o (.noise τ) = o' (.noise τ)
theorem deposited_congr {o o' : OutputShares} (h : SameOn o o') : depositProducts t p o = depositProducts t p o' := by
  simp only [depositProducts, attemptProducts, macTimes, macOf, authenticated, imaged, h.1, h.2.1, fun τ => (h.2.2 τ).1, fun τ => (h.2.2 τ).2.1,
    fun τ => (h.2.2 τ).2.2]
theorem deposited_pool {p' : ReadyBatch} (A : p.A = p'.A) (d : p.maskedKey = p'.maskedKey) (o : OutputShares) : depositProducts t p o = depositProducts t p' o := by
  simp only [depositProducts, attemptProducts, A, d]
theorem deg_single {V : Type} [AddCommGroup V] [Module Twin V] {m F : ℕ} (h : m ≤ F) (v : V) : Deg F fun e : ℕ => (e : Twin) ^ m • v :=
  ⟨fun k => if k = m then v else 0, fun e => by
    rw [curve, sum_eq_single m (fun k _ hk => by rw [if_neg hk, smul_zero]) (fun hk => absurd (mem_range.2 (by omega)) hk),
      if_pos rfl]⟩
theorem deg_bilinear {U V W : Type} [AddCommGroup U] [Module Twin U] [AddCommGroup V] [Module Twin V] [AddCommGroup W] [Module Twin W]
    (B : U →ₗ[Twin] V →ₗ[Twin] W) {f f' : ℕ} {g : ℕ → U} {g' : ℕ → V} (h : Deg f g) (h' : Deg f' g') :
    Deg (f + f') fun e => B (g e) (g' e) := by
  obtain ⟨c, hc⟩ := h; obtain ⟨c', hc'⟩ := h'
  have e : (fun e => B (g e) (g' e)) = ∑ k ∈ range (f + 1), ∑ l ∈ range (f' + 1), fun e : ℕ => (e : Twin) ^ (k + l) • B (c k) (c' l) := by
    funext e
    simp only [hc, hc', curve, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, smul_sum, smul_smul,
      pow_add]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]
  rw [e]
  exact Deg.sum _ fun k hk => Deg.sum _ fun l hl => deg_single (by have := mem_range.1 hk; have := mem_range.1 hl; omega) _
theorem deposited_deg' {f : ℕ} {g : ℕ → OutputShares} (h : Deg f g) : Deg (2 * f) fun e => depositProducts t p (g e) := by
  obtain ⟨B, h1, -⟩ := deposited_bilinear p t
  simp only [h1, two_mul]; exact deg_bilinear B h h
theorem curve_nought {V : Type} [AddCommGroup V] [Module Twin V] (f : ℕ) (c : ℕ → V) : curve f c 0 = c 0 := by
  simp [curve, sum_range_succ']
theorem sum_weightIn_deg {V : Type} [AddCommGroup V] [Module Twin V] (hG : G.Ok) {ρ F : ℕ} {s : Finset (Party G)} (hs : s ⊆ G.members ρ)
    (hF : F + 1 ≤ #s) {g : ℕ → V} (hg : Deg F g) : ∑ j ∈ s, weightIn s j • g (G.point j) = g 0 :=
  (sum_congr rfl fun j hj => by rw [weightIn, if_pos hj]).trans
    (through_deg ((point_injOn hG ρ).mono hs) (fun j _ => (point_le hG j).2) hF hg 0)

variable (hG : G.Ok) (ht : t.Ok)
include hG ht
section Base
variable (hn : t.receivers = ∅)
include hn
theorem sum_deposited' {g : ℕ → OutputShares} (hg : Deg t.f g) :
    ∑ j ∈ t.dealers.toFinset, weightIn t.dealers.toFinset j • depositProducts t p (g (G.point j)) = depositProducts t p (g 0) :=
  sum_weightIn_deg hG ((dealers_subset t).trans ht.1) (by rw [(dealers_card hG ht).1]; exact dealers_ge hG ht hn) (deposited_deg' p hg)
theorem sum_deposited (c : ℕ → OutputShares) :
    ∑ j ∈ t.dealers.toFinset, weightIn t.dealers.toFinset j • depositProducts t p (curve t.f c (G.point j)) = depositProducts t p (c 0) := by
  rw [sum_deposited' p hG ht hn (.of_curve _ c), curve_nought]
theorem terms_gap {c : ℕ → OutputShares} {E : Party G → OutputShares} {s : Finset (Party G)} (hs : t.dealers.toFinset \ G.corrupt ⊆ s) (hc : Disjoint s G.corrupt)
    (h : ∀ j ∈ t.dealers.toFinset \ G.corrupt, SameOn (E j) (curve t.f c (G.point j))) (σ : OutputShares) :
    ∑ j ∈ s, weightIn t.dealers.toFinset j • (depositProducts t p (E j) - depositProducts t p (E j - vanishing t.committee j • σ)) =
      depositProducts t p (c 0) - depositProducts t p (c 0 - σ) := by
  have hz : Deg t.f fun e => curve t.f c e - zAt G t.committee e • σ :=
    (Deg.of_curve _ c).sub ((zAt_deg hG t.committee).map (LinearMap.toSpanSingleton Twin OutputShares σ))
  have e := sum_deposited' p hG ht hn hz
  rw [curve_nought, zAt_zero, one_smul] at e
  rw [← e, ← sum_deposited p hG ht hn c, ← sum_sub_distrib, ← sum_subset hs fun j hj hj' => by
    rw [weightIn, if_neg fun hd => hj' (mem_sdiff.2 ⟨hd, disjoint_left.1 hc hj⟩), zero_smul]]
  refine (sum_congr rfl fun j hj => ?_).trans (sum_subset sdiff_subset fun j hj hj' => ?_)
  · obtain ⟨h1, h2, h3⟩ := h j hj
    rw [smul_sub, deposited_congr p ⟨h1, h2, h3⟩, deposited_congr p (o := E j - _) (o' := curve t.f c (G.point j) - zAt G t.committee (G.point j) • σ)
      ⟨congrArg (· - _) h1, congrArg (· - _) h2, fun τ => ⟨congrArg (· - _) (h3 τ).1, congrArg (· - _) (h3 τ).2.1, congrArg (· - _) (h3 τ).2.2⟩⟩]
  · have hjc : j ∈ G.corrupt := not_not.1 fun hn' => hj' (mem_sdiff.2 ⟨hj, hn'⟩)
    rw [← Z_eq, Z_corrupt hG (mem_inter.2 ⟨ht.1 (dealers_subset t hj), hjc⟩), zero_smul, sub_zero, sub_self]
end Base
variable {S : Finset (Party G)} {key : KeyInfo} {K : Size} (hb : t = .batch S key K)
include hb
theorem keepers_card : #t.signers = G.threshold t.committee ∧ t.f < #t.signers ∧ #t.signers ≤ 128 ∧ (t.signers \ G.corrupt).Nonempty := by
  subst hb
  have h1 := ht.keepers_card hG
  obtain ⟨j, hj⟩ := ht.2.1
  have h2 : G.f key.committee < G.threshold key.committee := ((hG.2 key.committee).2.2.resolve_left (ne_empty_of_mem (ht.1 hj))).1.2
  have h3 := card_sdiff_add_card_inter (Task.batch S key K : Task G).signers G.corrupt
  have h4 : #((Task.batch S key K : Task G).signers ∩ G.corrupt) ≤ G.f key.committee :=
    (card_le_card (inter_subset_inter_right ((Task.keepers_old _).trans ht.1))).trans (hG.2 _).2.1
  exact ⟨h1, h1 ▸ h2, Task.keepers_le hG ht, card_pos.1 (by omega)⟩
theorem sum_keepers_Z : ∑ j ∈ t.signers \ G.corrupt, weightIn t.signers j * vanishing t.committee j = 1 := by
  have e := sum_weightIn_deg hG (t.keepers_old.trans ht.1) (keepers_card hG ht hb).2.1 (zAt_deg hG t.committee)
  rw [zAt_zero] at e
  rw [← e]
  refine sum_subset sdiff_subset fun j hj hj' => ?_
  rw [Z_corrupt hG (mem_inter.2 ⟨ht.1 (t.keepers_old hj), not_not.1 fun hn => hj' (mem_sdiff.2 ⟨hj, hn⟩)⟩), mul_zero]
theorem sum_shares_Z (σ : OutputShares) (y : Party G → Vals) : ∑ j ∈ t.signers \ G.corrupt, additiveShares t j (update (vanishing t.committee j • σ) .part (y j)) =
    update σ .part (∑ j ∈ t.signers \ G.corrupt, y j) := by
  funext x
  rw [Finset.sum_apply]
  by_cases hx : x = .part
  · subst hx; simp only [additiveShares, if_true, update_self]
  · simp only [additiveShares, if_neg hx, update_of_ne hx, Pi.smul_apply, smul_smul]
    rw [← sum_smul, sum_keepers_Z hG ht hb, one_smul]
end MoulinHelped.Adaptive
