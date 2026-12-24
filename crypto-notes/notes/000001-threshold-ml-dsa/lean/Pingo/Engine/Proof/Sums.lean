import Pingo.Engine.Proof.Basic
/-! Points of forms sum to values. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}

open Pingo.Seeds.Proof

section Forms
variable {T T' : ℕ} {F : Type} [Field F] [CharP F 2] {π : Places T F} {d : ℕ} {C : Circuit T'}
  {x : Fin T → In C.Fair T' → F} {x₀ : In C.Fair T' → F} {μ : Fin T → C.P → F} {μ₀ : C.P → F} {e : C.P → Bit}

omit [CharP F 2] in
theorem shares_list {ι : Type} (l : List ι) {y : ι → Fin T → F} {v : ι → F} (h : ∀ k, π.Shares univ d (y k) (v k)) :
    π.Shares univ d (fun j => (l.map fun k => y k j).sum) (l.map v).sum := by
  induction l with
  | nil => exact shares_const _ _ _
  | cons a l ih => simpa only [List.map_cons, List.sum_cons] using shares_add (h a) ih

theorem shares_mask (hμ : ∀ p, π.Shares univ d (μ · p) (μ₀ p)) (p : C.P) :
    π.Shares univ d (fun j => C.mask (μ j) p) (C.mask μ₀ p) := by
  unfold Circuit.mask
  split_ifs
  · exact shares_const _ _ _
  · exact hμ p

theorem shares_wire (hx : ∀ i, π.Shares univ d (x · i) (x₀ i)) (hμ : ∀ p, π.Shares univ d (μ · p) (μ₀ p))
    (w : Wire (In C.Fair T') C.P) : π.Shares univ d (fun j => C.wire (x j) (μ j) e w) (C.wire x₀ μ₀ e w) :=
  shares_list w fun s => by
    cases s with
    | one => exact shares_const _ _ _
    | drawn i => exact hx i
    | shown p => exact shares_add (shares_const _ _ _) (shares_mask hμ p)

theorem shares_linear (hx : ∀ i, π.Shares univ d (x · i) (x₀ i)) (hμ : ∀ p, π.Shares univ d (μ · p) (μ₀ p)) (p : C.P) :
    π.Shares univ d (fun j => C.linear (x j) (μ j) e p) (C.linear x₀ μ₀ e p) :=
  shares_add (shares_wire hx hμ _) (shares_list _ fun s => shares_smul _ (shares_wire hx hμ s.2))

theorem shares_opened (hx : ∀ i, π.Shares univ d (x · i) (x₀ i)) (hμ : ∀ p, π.Shares univ d (μ · p) (μ₀ p)) (p : C.P) :
    π.Shares univ (d + d) (fun j => C.opened (x j) (μ j) e p) (C.opened x₀ μ₀ e p) :=
  shares_add (shares_add (shares_list _ fun t => shares_mul (shares_wire hx hμ t.1) (shares_wire hx hμ t.2))
    (shares_mono (shares_linear hx hμ p) (Nat.le_add_right _ _))) (shares_mono (shares_mask hμ p) (Nat.le_add_right _ _))

omit [CharP F 2] in
theorem shares_fold (ν : ℕ → F) (b B : ℕ) {X : Fin T → ℕ → F} {X₀ : ℕ → F} (h : ∀ i, π.Shares univ d (X · i) (X₀ i)) (z : F)
    (k : ℕ) : π.Shares univ d (fun j => fold ν b B (X j) z k) (fold ν b B X₀ z k) := by
  unfold fold
  split_ifs
  · exact shares_sum _ fun m _ => shares_smul _ (h _)
  · exact shares_const _ _ _
end Forms

variable (G) in
/-- Each drawn value lies on a polynomial of degree `f` through the points. -/
structure Spread (I : Fin G.T → G.Inputs) (J : G.Inputs) : Prop where
  x : ∀ a i, G.place.Shares univ G.f (fun j => (I j).x a i) (J.x a i)
  μ : ∀ a p, G.place.Shares univ G.f (fun j => (I j).μ a p) (J.μ a p)
  level : ∀ i m, G.place.Shares univ G.f (fun j => (I j).level i m) (J.level i m)
  last : G.place.Shares univ G.f (fun j => (I j).last) J.last

theorem spread_points (L : G.Lay) (t : G.Table) (pid : G.Dg) : Spread G (points L · t pid) (values L t pid) :=
  ⟨fun _ i => by rcases i with i | ⟨s, l⟩ <;> exact shares_point _ _, fun _ _ => shares_point _ _,
    fun _ _ => shares_point _ _, shares_point _ _⟩

variable {I : Fin G.T → G.Inputs} {J : G.Inputs}

theorem shares_claim (h : Spread G I J) (L : G.Lay) (v : G.Seen) (i : ℕ) :
    (∀ k, G.place.Shares univ G.f (fun j => (claim L v (I j) i).X k) ((claim L v J i).X k)) ∧
    (∀ k, G.place.Shares univ G.f (fun j => (claim L v (I j) i).Y k) ((claim L v J i).Y k)) ∧
    G.place.Shares univ G.f (fun j => (claim L v (I j) i).Z) (claim L v J i).Z := by
  induction i with
  | zero =>
    refine ⟨fun k => ?_, fun k => ?_, ?_⟩
    · simp only [claim, batch]
      cases (pairs L)[k]? with
      | none =>
        simp only
        split_ifs
        · exact h.last
        · exact shares_const _ _ _
      | some q => exact shares_smul _ (shares_wire (h.x _) (h.μ _) _)
    · simp only [claim, batch]
      cases (pairs L)[k]? with
      | none => exact shares_const _ _ _
      | some q => exact shares_wire (h.x _) (h.μ _) _
    · exact shares_sum _ fun p _ => shares_sum _ fun a _ => shares_smul _
        (shares_add (shares_add (shares_linear (h.x a) (h.μ a) p) (shares_mask (h.μ a) p)) (shares_const _ _ _))
  | succ i ih =>
    refine ⟨fun k => shares_fold _ _ _ ih.1 _ k, fun k => shares_fold _ _ _ ih.2.1 _ k, ?_⟩
    simp only [claim, Triple.next]
    refine shares_sum _ fun m _ => shares_smul _ ?_
    have s : ∀ m, G.place.Shares univ G.f (fun j => entry (reply v (G.circ.depth + i + 1)).2 (m - 1) + (I j).level (i + 1) m)
        (entry (reply v (G.circ.depth + i + 1)).2 (m - 1) + J.level (i + 1) m) := fun m =>
      shares_add (shares_const _ _ _) (h.level _ _)
    unfold Triple.told
    split_ifs
    · exact shares_add ih.2.2 (shares_sum _ fun k _ => s k)
    · exact s m

theorem shares_element (h : Spread G I J) (L : G.Lay) (r : ℕ) (v : G.Seen) (k : Fin 14) :
    G.place.Shares univ (G.f + G.f) (fun j => element L r v (I j) k) (element L r v J k) := by
  unfold element
  split_ifs
  · exact shares_mono ((shares_claim h L v _).1 0) (Nat.le_add_right _ _)
  · obtain ⟨a, b, -⟩ := shares_claim h L v (r - G.circ.depth - 1)
    simp only [Triple.psi, inner]
    exact shares_add (shares_sum _ fun m _ => shares_mul (shares_fold _ _ _ a _ m) (shares_fold _ _ _ b _ m))
      (shares_mono (h.level _ _) (Nat.le_add_right _ _))

theorem shares_delta (h : Spread G I J) (L : G.Lay) (v : G.Seen) :
    G.place.Shares univ G.f (fun j => delta L v (I j)) (delta L v J) := by
  obtain ⟨a, b, c⟩ := shares_claim h L v (levels (count L))
  exact shares_add (shares_add (shares_smul _ (shares_add (a 0) (shares_const _ _ _))) (shares_smul _ (b 0))) c

theorem sum_term (ok : G.Ok) (h : Spread G I J) (L : G.Lay) (r : ℕ) (v : G.Seen) :
    ∑ j, term (G.place.weight j) L r v (I j) = truth L r v J := by
  have lt : G.f + G.f < G.T := by have := ok.majority; omega
  unfold truth term
  rw [← keep_sum]
  congr 1
  refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_)
  · simp only [Prod.fst_sum, Finset.sum_apply]
    rw [← map_sum, shares_weight (shares_opened (h.x a) (h.μ a) p) lt, one_mul]
  · simp only [Prod.snd_sum, Finset.sum_apply]
    rw [shares_weight (shares_element h L r v k) lt, one_mul]

/-- The pads of pairs inside a set cancel. -/
theorem sum_symm {ι β : Type} [DecidableEq ι] [AddCommMonoid β] (two : ∀ x : β, x + x = 0) (H : Finset ι) {p : ι → ι → β}
    (hp : ∀ j l, p j l = p l j) : ∑ j ∈ H, ∑ l ∈ H.erase j, p j l = 0 := by
  have : ∑ j ∈ H, ∑ l ∈ H.erase j, p j l = ∑ x ∈ H ×ˢ H, if x.2 = x.1 then 0 else p x.1 x.2 := by
    rw [sum_product]
    refine sum_congr rfl fun j _ => ?_
    rw [← filter_ne' H j, sum_filter]
    exact sum_congr rfl fun l _ => by simp
  rw [this]
  refine sum_involution (fun x _ => x.swap) (fun x _ => ?_) (fun x _ h e => h (if_pos (congrArg Prod.fst e)))
    (fun x hx => by simpa [and_comm] using hx) fun x _ => rfl
  by_cases e : x.2 = x.1
  · simp [e]
  · simp only [Prod.fst_swap, Prod.snd_swap, if_neg e, if_neg (Ne.symm e), hp x.2 x.1, two]

theorem sum_padded {β : Type} [AddCommMonoid β] (two : ∀ x : β, x + x = 0) (L : G.Lay) (a : Fin G.T → β)
    {p : Fin G.T → Fin G.T → β} (hp : ∀ j l, p j l = p l j) :
    ∑ j with Honest L j, (a j + ∑ l ∈ univ.erase j, p j l) =
      ∑ j, a j + ∑ l with ¬ Honest L l, (a l + ∑ j with Honest L j, p j l) := by
  have split : ∀ j ∈ univ.filter (Honest L), ∑ l ∈ univ.erase j, p j l =
      ∑ l ∈ (univ.filter (Honest L)).erase j, p j l + ∑ l with ¬ Honest L l, p j l := fun j hj => by
    rw [← sum_filter_add_sum_filter_not (univ.erase j) (Honest L)]
    congr 2
    · ext l; simp
    · ext l
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, and_iff_right_iff_imp]
      rintro h rfl
      exact h (mem_filter.1 hj).2
  rw [sum_add_distrib, sum_congr rfl split, sum_add_distrib, sum_symm two _ hp, zero_add, sum_add_distrib,
    ← sum_filter_add_sum_filter_not univ (Honest L) a, sum_comm, ← add_assoc, add_assoc _ _ (∑ l with ¬ Honest L l, a l), two,
    add_zero]

theorem points_mix (L : G.Lay) {l : Fin G.T} (hl : ¬ Honest L l) (hid t : G.Table) (pid : G.Dg) :
    points L l (hid.mix t) pid = points L l t pid :=
  points_congr fun A hA => by
    have : ¬ G.Secret A := fun s => disjoint_left.1 s hA (not_not.1 hl)
    simp [Table.mix, pick, this]

theorem sums : Sums := fun G ok L v t => by
  have lt : G.f + G.f < G.T := by have := ok.majority; omega
  have one := sum_term ok (spread_points L t v.pid) L (v.len + 1) v.seen
  have two : ∀ w, ∑ j, blinded L v t w j = blindValue L v t w * delta L v.seen (values L t v.pid) := fun w => by
    simp only [blinded, mul_assoc]
    exact shares_weight (shares_mul (shares_point _ _) (shares_delta (spread_points L t v.pid) L v.seen)) lt
  refine ⟨one, ?_, two, fun w => ?_, fun hid => ⟨?_, fun w => ?_⟩⟩
  · rw [← one]
    exact sum_padded msg_add_self L _ fun j l => by simp only [padOf, pair_comm L j l]
  · rw [← two]
    exact sum_padded CharTwo.add_self_eq_zero L _ fun j l => by rw [pair_comm L j l]
  · refine sum_congr rfl fun l hl => ?_
    have hl : ¬ Honest L l := (mem_filter.1 hl).2
    rw [termOf, termOf, points_mix L hl]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    have : ¬ G.Secret (pair L j l) := fun s => hl ((secret_pair L j l).1 s).2
    simp [padOf, Table.mix, pick, this]
  · refine sum_congr rfl fun l hl => ?_
    have hl : ¬ Honest L l := (mem_filter.1 hl).2
    rw [blinded, blinded, points_mix L hl, point_congr G.place (p' := fun U => t.blind v.now (group L U) w) fun U hU => ?_]
    · refine congrArg _ (sum_congr rfl fun j _ => ?_)
      have : ¬ G.Secret (pair L j l) := fun s => hl ((secret_pair L j l).1 s).2
      simp [Table.mix, pick, this]
    · have : ¬ G.Secret (group L U) := fun s => hU ((secret_group L U).1 s l hl)
      simp [Table.mix, pick, this]

end Pingo.Engine.Proof
