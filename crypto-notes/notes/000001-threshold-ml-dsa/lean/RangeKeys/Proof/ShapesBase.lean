import RangeKeys.Statement.Shapes
import RangeKeys.Proof.ListsRun
/-! # New numbers of lots, and decisions at the largest shape -/
noncomputable section
namespace RangeKeys.Shapes
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting} {Y : Pool G} {sh : Fin G.U → Shape G} {Z : Kinds} {κ : Fin G.U}

namespace Shape
variable (S : Shape G)
theorem anew_inj : Injective S.anew := fun b b' e => by
  have e := congrArg Fin.val e
  have := S.room; have := S.keys; have := S.inside
  simp only [anew] at e
  apply Fin.ext; split_ifs at e <;> omega
theorem lift_val (a : Fin S.Λ) : (S.lift a).val = if a.val < S.ks then a.val else a.val + (G.ks - S.ks) := by
  show (if a.val < S.ks then a.val else if a.val < S.Λ then a.val + (G.ks - S.ks) else _) = _
  rw [if_pos a.2]
theorem lift_inj : Injective S.lift := fun a a' e => Fin.ext (congrArg (fun b : Lot G => b.val) (S.anew_inj e))
theorem lift_kind (a : Fin S.Λ) : (S.lift a).val < G.ks ↔ a.val < S.ks := by
  have := S.keys; rw [lift_val]; split_ifs <;> omega
theorem keep_low {k : ℕ → Fin S.Λ} {n} (h : n < S.ny) : S.keep k n = S.lift (k n) := by
  rw [keep, dif_neg (by omega), if_pos h]
theorem keep_high (k : ℕ → Fin S.Λ) {n} (h : S.ny ≤ n) : S.keep k (n - S.ny + G.ny) = S.lift (k n) := by
  have := S.kept
  rw [keep, dif_neg (by omega), if_neg (by omega)]; congr 2; omega
theorem keep_extra {k : ℕ → Fin S.Λ} {n} (h : S.ny ≤ n) (h' : n < G.ny) : (S.keep k n).val = G.ks + (S.Λ - S.ks) + (n - S.ny) := by
  rw [keep, dif_pos ⟨h, h'⟩]
theorem lift_lt (a : Fin S.Λ) : (S.lift a).val < G.ks + (S.Λ - S.ks) := by
  have := S.keys; have := a.2; rw [lift_val]; split_ifs <;> omega
theorem keep_inj {k k' : ℕ → Fin S.Λ} (e : S.keep k = S.keep k') : k = k' := funext fun n => S.lift_inj <| by
  by_cases h : n < S.ny
  · rw [← S.keep_low h, ← S.keep_low h, e]
  · rw [← S.keep_high k (not_lt.1 h), ← S.keep_high k' (not_lt.1 h), e]
theorem keep_nonce {k : ℕ → Fin S.Λ} : (∀ n, G.ks ≤ (S.keep k n).val) ↔ ∀ n, S.ks ≤ (k n).val := by
  have q (a : Fin S.Λ) : G.ks ≤ (S.lift a).val ↔ S.ks ≤ a.val := by rw [← not_lt, ← not_lt, lift_kind]
  refine ⟨fun h n => (q _).1 ?_, fun h n => ?_⟩
  · by_cases c : n < S.ny
    · rw [← S.keep_low c]; exact h _
    · rw [← S.keep_high k (not_lt.1 c)]; exact h _
  · rw [keep]; split
    · simp only; omega
    · exact (q _).2 (h _)
theorem keep_injOn {k : ℕ → Fin S.Λ} : Set.InjOn (S.keep k) (Set.Iio G.ny) ↔ Set.InjOn k (Set.Iio S.ny) := by
  have := S.kept
  refine ⟨fun h n hn m hm e => h (lt_of_lt_of_le hn this) (lt_of_lt_of_le hm this) (by rw [S.keep_low hn, S.keep_low hm, e]),
    fun h n hn m hm e => ?_⟩
  have e' := congrArg Fin.val e
  by_cases a : n < S.ny <;> by_cases b : m < S.ny
  · rw [S.keep_low a, S.keep_low b] at e; exact h a b (S.lift_inj e)
  · rw [S.keep_low a, S.keep_extra (not_lt.1 b) hm] at e'; have := S.lift_lt (k n); omega
  · rw [S.keep_low b, S.keep_extra (not_lt.1 a) hn] at e'; have := S.lift_lt (k m); omega
  · rw [S.keep_extra (not_lt.1 a) hn, S.keep_extra (not_lt.1 b) hm] at e'; omega
theorem keep_ne {k : ℕ → Fin S.Λ} (a : Fin S.Λ) : (∀ n < G.ny, S.lift a ≠ S.keep k n) ↔ ∀ n < S.ny, a ≠ k n := by
  have := S.kept
  refine ⟨fun h n hn e => h n (by omega) (by rw [S.keep_low hn, e]), fun h n hn e => ?_⟩
  by_cases c : n < S.ny
  · rw [S.keep_low c] at e; exact h n c (S.lift_inj e)
  · have e' := congrArg Fin.val e
    rw [S.keep_extra (not_lt.1 c) hn] at e'; have := S.lift_lt a; omega
theorem extend_inj {β : Type} {u u' : Fin S.Λ → β} {x x'} (e : extend S.lift u x = extend S.lift u' x') : u = u' :=
  funext fun a => by simpa only [S.lift_inj.extend_apply] using congrFun e (S.lift a)
end Shape

variable {x x' : Party G → Lot G → Dig}
theorem wideDeal_inj {d d' : Deal (small Y sh κ)} (e : wideDeal x d = wideDeal x' d') : d = d' := by
  obtain ⟨a, b, c, k⟩ := d; obtain ⟨a', b', c', k'⟩ := d'
  simp only [wideDeal, Deal.mk.injEq] at e ⊢
  exact ⟨e.1, funext fun i => (sh κ).extend_inj (congrFun e.2.1 i), funext fun i => (sh κ).lift_inj (congrFun e.2.2.1 i),
    funext fun i => (sh κ).keep_inj (congrFun e.2.2.2 i)⟩
theorem wideDeal_congr {d : Deal (small Y sh κ)} (h : ∀ i ∈ d.counted, x i = x' i) : wideDeal x d = wideDeal x' d := by
  simp only [wideDeal, Deal.mk.injEq, true_and, and_true]
  funext i; split
  · rw [h i ‹_›]
  · rfl
theorem widePlan_inj {π π' : Plan (small Y sh κ)} (e : widePlan x π = widePlan x' π') : π = π' := by
  obtain ⟨d, r, P, K, u⟩ := π; obtain ⟨d', r', P', K', u'⟩ := π'
  obtain ⟨e1, rfl, e3, rfl, rfl⟩ := Plan.mk.inj e
  obtain rfl := wideDeal_inj e1
  obtain rfl := eq_of_heq e3
  rfl
theorem wide_ok (d : Deal (small Y sh κ)) : (wideDeal x d).Ok ↔ d.Ok :=
  and_congr Iff.rfl (forall_congr' fun _ => and_congr ((sh κ).lift_kind _) (and_congr (sh κ).keep_nonce (sh κ).keep_injOn))
theorem wide_spare (d : Deal (small Y sh κ)) (i a) : (wideDeal x d).Spare i ((sh κ).lift a) ↔ d.Spare i a :=
  and_congr Iff.rfl (and_congr (sh κ).lift_inj.ne_iff ((sh κ).keep_ne a))
theorem wide_cm (d : Deal (small Y sh κ)) (i a) : (wideDeal x d).cm i ((sh κ).lift a) = d.cm i a := (sh κ).lift_inj.extend_apply ..
theorem size_le (π : Plan (small Y sh κ)) : π.size ≤ (widePlan x π).size :=
  min_le_min (sh κ).nonces (Nat.div_le_div_right (Nat.mul_le_mul_left _ (sh κ).kept))
theorem wide_place (π : Plan (small Y sh κ)) (u : Option ℕ) (h : ∀ v ∈ u, v < π.size) (i) :
    (widePlan x π).place u i = ((π.place u i).1, (sh κ).lift (π.place u i).2) := by
  cases u with
  | none => rfl
  | some v => exact Prod.ext rfl ((sh κ).keep_low (Plan.row_lt (π := π) (h v rfl) i))

def wideReq (r : Request (small Y sh κ)) : Request (list Y κ).on := ⟨r.msg, r.mu, r.sum⟩
def wideProc (x : Party G → Lot G → Dig) (p : Process (small Y sh κ)) : Process (list Y κ).on :=
  ⟨fun i => (p.got i).map (extend (sh κ).lift · (x i)), p.deal.map (wideDeal x), p.plan.map (widePlan x), p.t,
    fun v => (p.req v).map wideReq, p.known⟩
theorem map_some {α β : Type} {f : α → β} (h : Injective f) {o : Option α} {a} : o.map f = some (f a) ↔ o = some a := by
  cases o <;> simp [h.eq_iff]
theorem wideReq_inj : Injective (wideReq (Y := Y) (sh := sh) (κ := κ)) := fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by
  simpa [wideReq] using e
section Holds
variable {s : RangeKeys.State (small Y sh κ)} {c : RangeKeys.State (list Y κ).on} (h : ∀ l, c.proc κ l = wideProc x (s.proc κ l))
theorem quorum_iff {p : Party G → Prop} {p' : Party G → Prop} (e : ∀ j, p j ↔ p' j) :
    Quorum (G := (list Y κ).on) p ↔ Quorum (G := small Y sh κ) p' := by
  rw [show p = p' from funext fun j => propext (e j)]; rfl
include h
theorem holdsDeal_iff (l d) : c.HoldsDeal κ l (wideDeal x d) ↔ s.HoldsDeal κ l d := by
  have e (j) : (c.proc κ j).deal = some (wideDeal x d) ↔ (s.proc κ j).deal = some d := by
    rw [h]; exact map_some fun _ _ => wideDeal_inj
  exact and_congr (e l) (quorum_iff e)
theorem plan_iff (j π) : (c.proc κ j).plan = some (widePlan x π) ↔ (s.proc κ j).plan = some π := by
  rw [h]; exact map_some fun _ _ => widePlan_inj
theorem holdsPlan_iff (l π) : c.HoldsPlan κ l (widePlan x π) ↔ s.HoldsPlan κ l π :=
  and_congr (plan_iff h l π) (quorum_iff fun j => plan_iff h j π)
theorem holdsRequest_iff (l π v r) : c.HoldsRequest κ l (widePlan x π) v (wideReq r) ↔ s.HoldsRequest κ l π v r := by
  refine and_congr (plan_iff h l π) (and_congr (by rw [h]; exact map_some wideReq_inj) (quorum_iff fun j => ?_))
  refine and_congr (plan_iff h j π) ?_
  rw [h]; simp only [wideProc]
  cases (s.proc κ j).req v <;> simp [wideReq]
theorem holdsRequest_ex (l v) {P : Bytes → Prop} :
    (∃ π r, c.HoldsRequest κ l π v r ∧ P r.msg) ↔ ∃ π r, s.HoldsRequest κ l π v r ∧ P r.msg := by
  refine ⟨fun ⟨π, r, k, q⟩ => ?_, fun ⟨π, r, k, q⟩ => ⟨_, _, (holdsRequest_iff h ..).2 k, q⟩⟩
  have k1 := k.1; have k2 := k.2.1
  rw [h] at k1 k2
  obtain ⟨π', -, rfl⟩ := Option.map_eq_some_iff.1 k1
  obtain ⟨r', -, rfl⟩ := Option.map_eq_some_iff.1 k2
  exact ⟨π', r', (holdsRequest_iff h ..).1 k, q⟩
end Holds
theorem load_eq {p : Process (small Y sh κ)} (k : ∀ u, p.known u ≠ none → u < (sh κ).L) {v} (hv : v ≤ (sh κ).L) (j) :
    (wideProc x p).load v j = p.load v j := by
  refine (sum_subset (range_subset_range.2 (sh κ).nonces) fun u _ hu => ?_).symm
  have hu : (sh κ).L ≤ u := by simpa using hu
  have : p.known u = none := by by_contra c; have := k u c; omega
  show (p.known u).elim _ _ = 0
  rw [this, Option.elim_none, if_neg (by omega)]
theorem fits : Fits := by
  refine ⟨fun G L ks ny x x' e l1 h1 k1 h2 n1 h3 h4 =>
      ⟨⟨L, ks + ny + x, ks, ny, h1, h2, h3, by omega, by omega, ⟨l1, k1, n1, by omega⟩⟩, rfl, rfl, rfl, rfl⟩,
    fun G l1 k1 n1 h => ⟨⟨G.L, G.Λ, G.ks, G.ny, le_rfl, le_rfl, le_rfl, by omega, by omega, ⟨l1, k1, n1, h⟩⟩, rfl, rfl, rfl, rfl,
      fun b => Fin.ext ?_⟩,
    fun r n => ⟨⟨n, Sampler.Blocks, Sampler.shapeOf r.s1 r.s2, Sampler.shapeOf r.y1 r.y2⟩, fun G => ?_⟩⟩
  · have := b.2; simp only [Shape.anew]; split_ifs <;> omega
  · simp only [Sampler.dealing, Kinds.dealing]; congr 1; funext a b; split <;> rfl
theorem plain : Plain := fun G S h b => by
  apply Fin.ext; have := b.2; have := S.keys; simp only [Shape.anew, h, Nat.sub_self, Nat.add_zero]; split_ifs <;> omega
end RangeKeys.Shapes
