import Model.PF2.Defs
import Model.PF.FilterB
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PF
attribute [local instance] Semiring.natCast Ring.intCast
set_option exponentiation.threshold 600

theorem nodup_flat {α β : Type} {l : List α} (f : α → List β) (g : β → α) (hn : l.Nodup) (h1 : ∀ a, (f a).Nodup)
    (h2 : ∀ a, ∀ b ∈ f a, g b = a) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨h1 a, ih hn.2, fun x hx y hy e => ?_⟩
    obtain ⟨c, hc, hy⟩ := List.mem_flatMap.1 hy
    subst e
    exact hn.1 (by rw [← h2 a x hx, h2 c x hy]; exact hc)
theorem length_flat {α β : Type} (l : List α) (f : α → List β) (m : Nat) (h : ∀ a, (f a).length = m) :
    (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem nodup_map' {α β : Type} {l : List α} (f : α → β) (hn : l.Nodup) (h : ∀ a b, f a = f b → a = b) : (l.map f).Nodup :=
  List.Pairwise.map f (fun a b ne e => ne (h a b e)) hn

theorem prod_nodup {α β : Type} {l : List α} {m : List β} (hl : l.Nodup) (hm : m.Nodup) : (l.flatMap fun a => m.map (a, ·)).Nodup :=
  nodup_flat _ (·.1) hl (fun _ => nodup_map' _ hm fun _ _ e => congrArg Prod.snd e) fun _ _ hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; rfl
theorem prod_length {α β : Type} (l : List α) (m : List β) : (l.flatMap fun a => m.map (a, ·)).length = l.length * m.length :=
  length_flat _ _ _ fun _ => List.length_map ..
theorem ix_nodup (n : Nat) : (pool n).ix.Nodup := prod_nodup List.nodup_range List.nodup_range
theorem ix_length (n : Nat) : (pool n).ix.length = n * 32 := (prod_length ..).trans (by rw [List.length_range, List.length_range])

theorem digits_inj {a b : FP} (h : (tab 5 fun k => a.val / 256 ^ k % 256) = tab 5 fun k => b.val / 256 ^ k % 256) : a = b := by
  have ha : a.val < 16291530649 := a.val_lt
  have hb : b.val < 16291530649 := b.val_lt
  have e : a.val = b.val := by
    simp only [tab, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at h
    omega
  exact Fin.ext e
theorem six_inj {a b : List FP} (hl : a.length = b.length) (h : six a = six b) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => cases hl
  | cons x a ih =>
    cases b with
    | nil => cases hl
    | cons y b =>
      simp only [six, List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp [tab])
      rw [digits_inj h1, ih (Nat.succ.inj hl) h2]
theorem pts_core {n : Nat} {i : Ix2} {k : List FP} {x : Bytes} (h : x ∈ (pool n).pts i k) : x.tail.dropLast = six k := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 h
  simp [gPt]

theorem Pr_mono' {α : Type} (d : Dist α) {p q : α → Prop} {i : ∀ a, Decidable (p a)} {i' : ∀ a, Decidable (q a)} (h : ∀ a, p a → q a) :
    d.Pr (fun a => @decide (p a) (i a)) ≤ d.Pr (fun a => @decide (q a) (i' a)) :=
  E_mono _ fun a => @ind_mono _ _ (i a) (i' a) (h a)
theorem ind_no {p : Prop} {i : Decidable p} {c : Rat} (h : ¬ p) (hc : 0 ≤ c) : ind (@decide p i) ≤ c := by
  rw [@decide_eq_false p i h]; exact hc
theorem pts_ok {g : Nat → Bytes} (m : Nat) (h : ∀ a b, g a = g b → a = b) : (tab m g).length = m ∧ (tab m g).Nodup :=
  ⟨by simp [tab], nodup_map' _ List.nodup_range h⟩
attribute [local irreducible] unifT unifNat
def ρ : Rat := 1 / 16291530649
theorem ρ_nonneg : 0 ≤ ρ := by unfold ρ; decide +kernel
theorem unifP_point (c : FP) : unifP.Pr (fun x => decide ((x : FP) = c)) ≤ ρ := by
  let p : Fin 16291530649 → Prop := fun a => (a.val : FP) = c
  have a : cnt p ≤ 1 := by
    have := cnt_le_of_inj (p := p) (q := fun _ : Unit => True) (fun _ => ()) (fun _ _ => trivial) fun a b ha hb _ =>
      Fin.ext (nat_inj (p := 16291530649) a.isLt b.isLt (ha.trans hb.symm))
    rwa [cnt_true] at this
  have e := Pr_unifT p
  rw [card_fin] at e
  refine Rat.le_trans (le_of_eq' (unifNat_fin 16291530649 fun x => ind (decide ((x : FP) = c))))
    (Rat.le_trans (Pr_mono' (unifT (Fin 16291530649)) (p := p) (q := p) fun _ h => h) (Rat.le_trans (le_of_eq' e) ?_))
  unfold ρ
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 a) (inv_nonneg' Rat.natCast_nonneg)
theorem key10_mass : key10.mass = 1 := (mass_map _ _).trans (draws_mass (unifNat_mass (by decide)) _ _)
theorem key10_once (p : List FP → Prop) [DecidablePred p] (h : ∀ a b, a.length = 10 → b.length = 10 → p a → p b → a = b) :
    key10.Pr (fun k => decide (p k)) ≤ ρ ^ 10 := by
  unfold Pr key10
  rw [E_map]
  by_cases ex : ∃ a, a.length = 10 ∧ p a
  · obtain ⟨a, la, pa⟩ := ex
    refine Rat.le_trans (Pr_mono' (draws unifP 0 10) (p := fun x => p (tab 10 fun e => (x e : FP))) fun x hx j hj => ?_)
      (prodF_all_le (fun _ => unifP) (fun _ => 0) (fun j x => (x : FP) = a.getD j 0) ρ_nonneg (u := List.range 10) List.nodup_range
        fun j _ => Rat.le_trans (Pr_mono' _ fun _ h => h) (unifP_point (a.getD j 0)))
    rw [← h _ a (by simp [tab]) la hx pa]
    simp [tab, List.mem_range.1 hj]
  · refine E_le_const _ (Rat.pow_nonneg ρ_nonneg) fun x _ => ?_
    exact ind_no (fun hx => ex ⟨tab 10 fun e => (x e : FP), by simp [tab], hx⟩) (Rat.pow_nonneg ρ_nonneg)

theorem num2 : ρ ^ 10 ≤ 1 / 2 ^ 339 := by unfold ρ; decide +kernel
theorem ar_hit {n c r u : Rat} (hn : 0 ≤ n) (hu : 0 ≤ u) (h : c * r ≤ u) : n * c * r ≤ (n + 1) * u := by
  have := Rat.mul_le_mul_of_nonneg_left h hn
  grind
theorem ar_meet {n c r u : Rat} (hn : 0 ≤ n) (hu : 0 ≤ u) (h : c * (c * r) ≤ u) : n * c * (n * c * r) ≤ (n + 1) ^ 2 * u := by
  have a := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg hn hn)
  have b := Rat.mul_nonneg hn hu
  grind
theorem div_as (a b : Rat) : a / b = a * (1 / b) := by rw [Rat.div_def, Rat.div_def, Rat.one_mul]

theorem ar_sq {L x u : Rat} (L0 : 0 ≤ L) (h : L ≤ x) (u0 : 0 ≤ u) : L * (L * u) ≤ x * (x * u) :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right h u0) L0)
    (Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg (Rat.le_trans L0 h) u0))
/-- A pool of n c keys of ten values: a point fixes the key of an index, and the points of two indices meet with chance u. -/
theorem good_of {I : Type} {_ : DecidableEq I} {_ : DecidableEq (List FP)} {_ : DecidableEq Bytes} (P : Pool I (List FP) Bytes)
    (hl : P.law = key10) (nd : P.ix.Nodup) (hp : ∀ i k, (P.pts i k).length = P.len i ∧ (P.pts i k).Nodup) {u : Rat} (u0 : 0 ≤ u)
    (h1 : ∀ i x a b, a.length = 10 → b.length = 10 → x ∈ P.pts i a → x ∈ P.pts i b → a = b)
    (h2 : ∀ i j a (p : List FP → Prop) (d : ∀ k, Decidable (p k)), (∀ k, p k → ∃ x ∈ P.pts i a, x ∈ P.pts j k) →
      P.law.E (fun k => ind (@decide (p k) (d k))) ≤ u)
    (n c : Nat) (hc : P.ix.length ≤ n * c) (he : (c : Rat) * ρ ^ 10 ≤ 1 / 2 ^ 325) (hm : (c : Rat) * (c * u) ≤ 1 / 2 ^ 308) :
    P.Good (((n : Rat) + 1) / 2 ^ 325) (1 / 2 ^ 339) (((n : Rat) + 1) ^ 2 / 2 ^ 308) := by
  have n0 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have cast : ((P.ix.length : Nat) : Rat) ≤ (n : Rat) * c := by rw [← Rat.natCast_mul]; exact Rat.natCast_le_natCast.2 hc
  refine ⟨nd, by rw [hl]; exact key10_mass, hp, fun x => ?_, fun x => ?_, ?_⟩
  · refine Rat.le_trans (Skel.lsum_le (g := fun _ => ρ ^ 10) fun i _ => ?_) ?_
    · rw [hl]
      exact Rat.le_trans (Pr_mono' key10 fun _ h => h) (key10_once (fun k => x ∈ P.pts i k) (h1 i x))
    · rw [Skel.lsum_const, div_as]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right cast (Rat.pow_nonneg ρ_nonneg)) (ar_hit n0 (by decide +kernel) he)
  · rw [hl]
    exact Rat.le_trans (Pr_mono' key10 fun _ h => h) (Rat.le_trans (key10_once (fun k => x = k) fun a b _ _ ha hb => ha.symm.trans hb) num2)
  · let h := fun (i j : I) (κ : I → List FP) => ind (decide (i ≠ j ∧ ∃ x ∈ P.pts i (κ i), x ∈ P.pts j (κ j)))
    have h0 : ∀ i j κ, 0 ≤ h i j κ := fun _ _ _ => ind_nonneg _
    have pair : ∀ i, ∀ j ∈ P.ix, P.keys.E (h i j) ≤ u := fun i j hj => by
      unfold Pool.keys
      rw [prodF_extract _ _ nd hj [], E_comm]
      refine E_le_const _ u0 fun e _ => h2 i j (e i) _ _ fun k ⟨ne, x, a, b⟩ => ?_
      rw [setAt_ne _ _ ne] at a
      rw [setAt_self] at b
      exact ⟨x, a, b⟩
    refine Rat.le_trans (E_mono _ (g := fun κ => Skel.lsum P.ix fun i => Skel.lsum P.ix fun j => h i j κ) fun κ => ?_) ?_
    · by_cases c : ∃ i ∈ P.ix, ∃ j ∈ P.ix, i ≠ j ∧ ∃ x ∈ P.pts i (κ i), x ∈ P.pts j (κ j)
      · obtain ⟨i, hi, j, hj, c⟩ := c
        have e : h i j κ = 1 := by simp only [h]; rw [decide_eq_true c]; rfl
        refine Rat.le_trans (ind_le_one _) (Rat.le_trans ?_
          (le_lsum_of_mem (f := fun i => Skel.lsum P.ix fun j => h i j κ) (fun _ _ => lsum_nonneg fun _ _ => h0 _ _ _) hi))
        exact e ▸ le_lsum_of_mem (f := fun j => h i j κ) (fun _ _ => h0 _ _ _) hj
      · exact ind_no c (lsum_nonneg fun _ _ => lsum_nonneg fun _ _ => h0 _ _ _)
    · rw [E_lsum]
      refine Rat.le_trans (Skel.lsum_le (g := fun _ => (P.ix.length : Rat) * u) fun i _ => ?_) ?_
      · rw [E_lsum]
        refine Rat.le_trans (Skel.lsum_le (g := fun _ => u) fun j hj => pair i j hj) ?_
        rw [Skel.lsum_const]; exact Rat.le_refl
      · rw [Skel.lsum_const, div_as]
        exact Rat.le_trans (ar_sq Rat.natCast_nonneg cast u0) (ar_meet n0 (by decide +kernel) hm)

theorem good : StGood := fun n =>
  good_of (pool n) rfl (ix_nodup n) (fun _ k => pts_ok (g := gPt k) 3 fun a b e => by simpa [gPt] using e) (Rat.pow_nonneg ρ_nonneg (n := 10))
    (fun _ _ _ _ la lb ha hb => six_inj (la.trans lb.symm) ((pts_core ha).symm.trans (pts_core hb)))
    (fun _ _ _ p d h => @key10_once p d fun a b la lb ha hb => by
      obtain ⟨x, x1, x2⟩ := h a ha
      obtain ⟨y, y1, y2⟩ := h b hb
      exact six_inj (la.trans lb.symm) (((pts_core x2).symm.trans (pts_core x1)).trans ((pts_core y1).symm.trans (pts_core y2))))
    n 32 (Nat.le_of_eq (ix_length n)) (by unfold ρ; decide +kernel) (by unfold ρ; decide +kernel)

end E2E.PF2
