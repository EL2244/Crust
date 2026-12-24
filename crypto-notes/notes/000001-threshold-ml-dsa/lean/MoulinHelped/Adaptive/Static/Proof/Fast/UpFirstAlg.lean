-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpFirstAlg`.
import Moulin.Proof.Signer.Whole.FrameMean
import MoulinHelped.Adaptive.Static.Proof.AlgPad
import MoulinHelped.Adaptive.Static.Proof.AlgZero
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTag
import MoulinHelped.Adaptive.Static.Proof.Fast.UpHooks
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Fast.First
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

def padOn (S : Finset (Party G)) (π : Table G) (j : Party G) : Vals := padOver j S (fun i => (π j i, π i j)) .online
theorem padOn_congr {S : Finset (Party G)} {π π' : Table G} {j : Party G} (h : j ∈ S → ∀ i ∈ S, π j i = π' j i ∧ π i j = π' i j) :
    padOn S π j = padOn S π' j := by
  unfold padOn padOver
  refine if_ctx_congr Iff.rfl (fun hj => sum_congr rfl fun i hi => ?_) fun _ => rfl
  obtain ⟨a, b⟩ := h hj i (mem_of_mem_erase hi)
  simp only [a, b]
theorem padOn_shift {S : Finset (Party G)} (hS : Disjoint S G.corrupt) {h : Party G} (hh : h ∈ S) (v : Party G → Vals) : ∃ c : Table G,
    (∀ i j, ¬ (i ∈ S ∧ j ∈ S) → c i j = 0) ∧ ∀ π, ∀ j ∈ S,
      padOn S (π + c) j = padOn S π j + cut (2 ^ 21, 2 ^ 21) (if j = h then -∑ i ∈ S.erase h, v i else v j) := by
  have e : S \ G.corrupt = S := sdiff_eq_self_of_disjoint hS
  obtain ⟨move, -, H⟩ := padsMove G S .online h (e.symm ▸ hh)
  let X : SessionView G := ⟨.keygen 0, (Task.keygen 0 : Task G).plan, fun _ => (⟨fun _ => none, 0, ∅⟩, 0)⟩
  have p (T : Table G) (j) : padOver j S (X.holds T j).streams .online = padOn S T j := by
    unfold padOn padOver
    refine if_congr Iff.rfl (sum_congr rfl fun i hi => ?_) rfl
    simp only [X, SessionView.holds, Option.getD_none, if_neg (disjoint_left.1 hS (mem_of_mem_erase hi))]
  refine ⟨fun i j => if i ∈ S ∧ j ∈ S then move v i j else 0, fun i j c => if_neg c, fun π j hj => ?_⟩
  have := H X (fun _ _ _ _ _ => ⟨rfl, rfl⟩) π v j (e.symm ▸ hj)
  rw [p, p, e] at this
  rw [← this]
  exact padOn_congr fun _ i hi => ⟨congrArg (π j i + ·) (if_pos ⟨hj, hi⟩), congrArg (π i j + ·) (if_pos ⟨hi, hj⟩)⟩
theorem padOn_zero {S : Finset (Party G)} (hS : Disjoint S G.corrupt) (hne : S.Nonempty) (v : Party G → Vals) (hv : ∑ i ∈ S, v i = 0) :
    ∃ c : Table G, (∀ i j, ¬ (i ∈ S ∧ j ∈ S) → c i j = 0) ∧ ∀ π, ∀ j ∈ S,
      padOn S (π + c) j = padOn S π j + cut (2 ^ 21, 2 ^ 21) (v j) := by
  obtain ⟨h, hh⟩ := hne
  obtain ⟨c, h0, H⟩ := padOn_shift hS hh v
  refine ⟨c, h0, fun π j hj => (H π j hj).trans ?_⟩
  split_ifs with e
  · subst e; rw [← add_sum_erase _ _ hh] at hv; rw [neg_eq_of_add_eq_zero_left hv]
  · rfl

theorem mean_range {A B V : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B] [AddCommGroup V] (f : A →+ V) (f' : B →+ V)
    (h : ∀ a, ∃ b, f' b = f a) (h' : ∀ b, ∃ a, f a = f' b) (F : V → ℝ≥0∞) :
    avg (unif A) (fun a => F (f a)) = avg (unif B) fun b => F (f' b) := by
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  let _ : Fintype f.range := .ofFinite _
  let g' : B →+ f.range := f'.codRestrict _ h'
  have onto : Surjective g' := fun ⟨_, a, rfl⟩ => let ⟨b, e⟩ := h a; ⟨b, Subtype.ext e⟩
  exact (Up.mean_unif_onto f.rangeRestrict f.rangeRestrict_surjective fun x => F x).trans
    (Up.mean_unif_onto g' onto fun x => F x).symm
theorem mean_alike {A B V : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B] [AddCommGroup V] {f : A → V} {f' : B → V}
    (add : ∀ x y, f (x + y) = f x + f y) (add' : ∀ x y, f' (x + y) = f' x + f' y) (h : ∀ a, ∃ b, f' b = f a) (h' : ∀ b, ∃ a, f a = f' b)
    (F : V → ℝ≥0∞) : avg (unif A) (fun a => F (f a)) = avg (unif B) fun b => F (f' b) :=
  mean_range (.mk' f add) (.mk' f' add') h h' F
def nthA (n : ℕ) : (Fin n → Twin) →+ Vals where
  toFun := nth
  map_zero' := funext fun k => by rw [nth_eq]; split_ifs <;> rfl
  map_add' x y := funext fun k => by simp only [nth_eq, Pi.add_apply]; split_ifs <;> simp
def catA (n : ℕ × ℕ) : Vals × Vals →+ Vals := ⟨⟨fun x => cat n x.1 x.2, cat_zero n⟩, fun _ _ => cat_add ..⟩
def onlyA (p : ℕ → Prop × Prop) : Vals →+ Vals where
  toFun := only p
  map_zero' := funext fun k => by simp [only, cut]
  map_add' x y := funext fun k => Prod.ext (by simp only [only, cut, Pi.add_apply, Prod.fst_add]; split_ifs <;> simp)
    (by simp only [only, cut, Pi.add_apply, Prod.snd_add]; split_ifs <;> simp)
theorem testMasks_sub (x y : Vals) : testMasks (x - y) = testMasks x - testMasks y :=
  (onlyA fun e => (e ∈ [2, 5, 6, 7], e ∈ [2, 5, 6, 7])).map_sub x y
theorem testMasks_add (x y : Vals) : testMasks (x + y) = testMasks x + testMasks y :=
  (onlyA fun e => (e ∈ [2, 5, 6, 7], e ∈ [2, 5, 6, 7])).map_add x y
theorem nth_plus {n : ℕ} (x y : Fin n → Twin) : nth (x + y) = nth x + nth y := (nthA n).map_add x y
theorem cut_plus (n : ℕ × ℕ) (x y : Vals) : cut n (x + y) = cut n x + cut n y := (cutL n).map_add x y
theorem skip_plus (n : ℕ × ℕ) (x y : Vals) : skip n (x + y) = skip n x + skip n y := (skipL n).map_add x y
theorem cat_plus (n : ℕ × ℕ) (x y : Vals) : cat n 0 (x + y) = cat n 0 x + cat n 0 y := by rw [← cat_add, add_zero]
def upTo (n : ℕ) (x : Vals) : Fin n → Twin := fun k => x k
theorem cut_upTo {n : ℕ} {m : ℕ × ℕ} (h1 : m.1 ≤ n) (h2 : m.2 ≤ n) (x : Vals) : cut m (nth (upTo n x)) = cut m x := by
  funext k
  refine Prod.ext (if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl) (if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl)
  · rw [nth_eq, dif_pos (c.trans_le h1)]; rfl
  · rw [nth_eq, dif_pos (c.trans_le h2)]; rfl
theorem testMasks_cut (x : Vals) : testMasks (cut (64, 128) x) = testMasks x := funext fun k => Prod.ext
  (by simp only [testMasks, only, cut]; split_ifs <;> rfl) (by simp only [testMasks, only, cut]; split_ifs <;> rfl)
theorem skip_cut (n m : ℕ × ℕ) (x : Vals) : skip n (cut (n.1 + m.1, n.2 + m.2) x) = cut m (skip n x) := by
  funext k; simp only [skip, cut, add_lt_add_iff_left]
theorem skip_cut_self (n : ℕ × ℕ) (x : Vals) : skip n (cut n x) = 0 := funext fun k => Prod.ext
  (if_neg (by simp)) (if_neg (by simp))
theorem cat_cut (n : ℕ × ℕ) (x y : Vals) : cat n (cut n x) y = cat n x y := funext fun k => Prod.ext
  (by simp only [cat, cut]; split_ifs <;> rfl) (by simp only [cat, cut]; split_ifs <;> rfl)
theorem element_masks {e : ℕ} (he : e < 7) (x : Vals) : element (testMasks (cut (56, 112) x) - testMasks x) e = 0 := by
  rw [← testMasks_sub, element, ← wide_cut (n := (8, 16)) le_rfl le_rfl, ← wide_zero]
  refine congrArg wide (funext fun k => Prod.ext ?_ ?_) <;>
    simp only [testMasks, only, cut, skip, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] <;>
    split_ifs <;> first | rfl | exact sub_self _ | omega

theorem curve_zero {V : Type} [AddCommGroup V] [Module Twin V] (f : ℕ) (c : ℕ → V) : curve f c 0 = c 0 := by
  simp [curve, sum_range_succ']
theorem curve_less (hG : G.Ok) (ρ : ℕ) (c : ℕ → OutputShares) (σ : OutputShares) : ∃ c' : ℕ → OutputShares,
    ∀ e, curve (G.f ρ) c' e = curve (G.f ρ) c e - zAt G ρ e • σ := by
  obtain ⟨z, hz⟩ := zAt_deg hG ρ
  refine ⟨fun k => c k - z k • σ, fun e => ?_⟩
  simp only [hz, curve, smul_sub, sum_sub_distrib, sum_smul, smul_eq_mul, mul_smul]
theorem quad_gap (hG : G.Ok) {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) {φ : OutputShares → Vals}
    (deg : ∀ c, Deg (2 * t.f) fun e => φ (curve t.f c e)) (c : ℕ → OutputShares) (σ : OutputShares) {x x' : Party G → Vals}
    (h : ∀ j ∈ t.parties \ G.corrupt, x j = φ (curve t.f c (G.point j)) ∧ x' j = φ (curve t.f c (G.point j) - vanishing t.committee j • σ)) :
    ∑ j ∈ t.parties \ G.corrupt, weightIn t.dealers.toFinset j • (x j - x' j) = φ (c 0) - φ (c 0 - σ) := by
  obtain ⟨c', hc⟩ := curve_less hG t.committee c σ
  have hD := dealers_subset t
  have card : 2 * t.f + 1 ≤ #t.dealers.toFinset := by
    obtain ⟨h1, h2⟩ := dealers_card hG ht
    rw [h1, h2, if_pos hn]
  have inj : Set.InjOn G.point t.dealers.toFinset := (point_injOn hG t.committee).mono fun a ha => ht.1 (hD ha)
  have sum (c : ℕ → OutputShares) : ∑ j ∈ t.dealers.toFinset, MoulinMajority.weight G.point t.dealers.toFinset j 0 • φ (curve t.f c (G.point j)) = φ (c 0) :=
    (through_deg inj (fun a _ => (point_le hG a).2) card (deg c) 0).trans (congrArg φ (curve_zero ..))
  have e0 : c' 0 = c 0 - σ := by
    have := hc 0
    rwa [curve_zero, curve_zero, zAt_zero, one_smul] at this
  rw [← e0, ← sum c, ← sum c', ← sum_sub_distrib, sum_congr rfl fun j hj => by rw [(h j hj).1, (h j hj).2],
    sum_subset sdiff_subset fun j hj hc => by
      rw [Z_corrupt hG (mem_inter.2 ⟨ht.1 hj, by simpa [hj] using hc⟩), zero_smul, sub_zero, sub_self, smul_zero],
    ← sum_subset hD fun j _ hj => by rw [weightIn, if_neg hj, zero_smul]]
  exact sum_congr rfl fun j hj => by
    rw [weightIn, if_pos hj, smul_sub, Z_eq, show curve t.f c' (G.point j) = _ from hc _]; rfl
theorem triples_less {o σ : OutputShares} (h : ∀ e < 6, element (σ .tagTest) e = 0) : triples (o - σ) = triples o := by
  simp only [triples, Pi.sub_apply, element_sub, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), sub_zero]
theorem tagKey_held (o : OutputShares) : tagKey (keyWithMasks o) = element (o .macKeys) 1 := by
  rw [tagKey, element, keyWithMasks, show ((2952, 1296) : ℕ × ℕ) = (2944 + 8, 1280 + 16) from rfl, ← skip_skip (8, 16) (2944, 1280), skip_cat]
theorem tagAt_held (o : OutputShares) (b : ℕ) : tagAt (keyWithMasks o) b = coefAt (369, 81) (skip (16, 32) (o .macKeys)) b := by
  rw [tagAt_eq, keyWithMasks, show ((2960, 1312) : ℕ × ℕ) = (2944 + 16, 1280 + 32) from rfl, ← skip_skip (16, 32) (2944, 1280), skip_cat]
theorem tagClaims_less {o σ : OutputShares} (tk : element (o .macKeys) 1 = 0) (hg : σ .macKeys = 0) (h : ∀ e < 6, element (σ .tagTest) e = 0) :
    tagRelations (o - σ) = tagRelations o := by
  have e : (o - σ) .macKeys = o .macKeys := by rw [Pi.sub_apply, hg, sub_zero]
  simp only [tagRelations, triples_less h, tagKey_held, tagAt_held, e, tk, mul_zero]
theorem tagClaims_congr {o o' : OutputShares} (h : ∀ x, x ≠ .pad → x ≠ .wideMask → o x = o' x) : tagRelations o = tagRelations o' := by
  simp only [tagRelations, triples, keyWithMasks, h .key nofun nofun, h .tieMask nofun nofun, h .macKeys nofun nofun, h .tagTest nofun nofun]
end MoulinHelped.Adaptive.Fast.First
