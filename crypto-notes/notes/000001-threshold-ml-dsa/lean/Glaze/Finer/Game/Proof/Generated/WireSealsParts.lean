import Glaze.Finer.Game.Proof.Generated.WireSealsPlan
-- A copy of `Glaze.Game.Proof.Generated.WireSealsParts` for cells of 11 bits and more signers.
/-! # Pads and masks of honest pairs move to a table apart

A state of level 3 and values for the keys of the pairs in use give a state of level 2. A public call may hit one of these keys, and a new key may meet a point of the table. -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
namespace Parting
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {z : Stock π R₀} {Q n : ℕ} {t : Tabs Γ} {ω : Name Γ → B32} {x : Name Γ}

section
variable {Z : Type} {V : Z → Type} {T : Tab V} {y y' : Z} {v : V y}
def put (T : Tab V) (y : Z) (v : V y) : Tab V := update T y (some v)
@[simp] theorem put_self : put T y v y = some v := update_self ..
theorem put_ne (h : y' ≠ y) : put T y v y' = T y' := update_of_ne h ..
theorem put_same (h : T y = some v) : put T y v = T := by rw [put, ← h, update_eq_self]
end
theorem mean_ro {Z : Type} {V : Z → Type} (ν : (y : Z) → PMF (V y)) (y : Z) (T : Tab V) (φ : V y × Tab V → ℝ≥0∞) :
    mean (ro ν y T) φ = mean ((T y).elim (ν y) pure) fun v => φ (v, put T y v) := by
  rcases e : T y with _ | v
  · rw [ro_none ν e, mean_map]; rfl
  · rw [ro_some ν e, mean_pure, Option.elim_some, mean_pure', put_same e]
/-- The key that a point names. -/
def sec : Ora₆ Γ.ρ → Option B32 | .link .. => none | .pad κ _ | .mask κ .. => some κ
def merged (t : Tabs Γ) (ω : Name Γ → B32) : Tab (Ora₆.Ans (ρ := Γ.ρ))
  | .link v a b lo hi => t.six (.link v a b lo hi)
  | .pad κ U => (anyOf fun x => x ∈ t.names ∧ ω x = κ).elim (t.six (.pad κ U)) fun x => t.apart (x, some U)
  | .mask κ v a b => if (v, a, b) ∈ t.names ∧ ω (v, a, b) = κ then t.apart ((v, a, b), none) else t.six (.mask κ v a b)
/-- The state of level 2. -/
def lift (t : Tabs Γ) (ω : Name Γ → B32) : Tabs Γ := { t with
  six := merged t ω, keys y := if y.1 ∈ t.names ∧ y.2 = 0 then some (ω y.1) else t.keys y, apart y := if y.1 ∈ t.names then none else t.apart y }
def Apart (t : Tabs Γ) (ω : Name Γ → B32) : Prop := Set.InjOn ω t.names
theorem anyOf_none {β : Type} {P : β → Prop} (h : ∀ a, ¬ P a) : anyOf P = none := dif_neg fun ⟨a, b⟩ => h a b
theorem anyOf_one {β : Type} {P : β → Prop} {a : β} (h : P a) (u : ∀ b, P b → b = a) : anyOf P = some a := by
  have e : ∃ a, P a := ⟨a, h⟩
  rw [anyOf, dif_pos e, u _ e.choose_spec]
theorem anyOf_mem {β : Type} {P : β → Prop} {a : β} (h : anyOf P = some a) : P a := by
  unfold anyOf at h; split_ifs at h with e; cases h; exact e.choose_spec
theorem merged_free {y : Ora₆ Γ.ρ} (h : ∀ x ∈ t.names, sec y ≠ some (ω x)) : merged t ω y = t.six y := by
  cases y with
  | link => rfl
  | pad κ U => rw [merged, anyOf_none fun x a => h x a.1 (by rw [a.2]; rfl)]; rfl
  | mask κ v a b => rw [merged, if_neg fun a => h _ a.1 (by rw [a.2]; rfl)]
theorem lift_six {y : Ora₆ Γ.ρ} (h : ∀ x ∈ t.names, sec y ≠ some (ω x)) (v : y.Ans) :
    lift { t with six := put t.six y v } ω = { lift t ω with six := put (lift t ω).six y v } := by
  unfold lift; congr 1; funext y'
  by_cases e : y' = y
  · subst e; rw [merged_free (t := { t with six := put t.six y' v }) h]; simp
  · rw [put_ne e]; cases y' <;> simp only [merged, put_ne e]
theorem lift_keys (h : x ∉ t.names) (s) (v : B32) :
    lift { t with keys := put t.keys (x, s) v } ω = { lift t ω with keys := put (lift t ω).keys (x, s) v } := by
  unfold lift; congr 1
  funext y
  by_cases e : y = (x, s)
  · subst e; simp [h]
  · simp only [put_ne e]
theorem lift_apart (h : x ∉ t.names) (j : Use Γ) (v : j.Ans) :
    lift { t with apart := put t.apart (x, j) v } ω = { lift t ω with apart := put (lift t ω).apart (x, j) v } := by
  have ne {x' : Name Γ} {j'} (a : x' ∈ t.names) : (x', j') ≠ (x, j) := fun e => h ((Prod.mk.inj e).1 ▸ a)
  unfold lift; congr 1
  · funext y; cases y with
    | link => rfl
    | pad κ U =>
      simp only [merged]
      rcases e : anyOf fun x => x ∈ t.names ∧ ω x = κ with _ | x'
      · rfl
      · simp only [Option.elim_some, put_ne (ne (anyOf_mem e).1)]
    | mask κ v a b =>
      simp only [merged]; split_ifs with e
      · rw [put_ne (ne e.1)]
      · rfl
  funext y
  by_cases e : y = (x, j)
  · subst e; simp [h]
  · simp only [put_ne e]
theorem lift_pad (g : Apart t ω) (h : x ∈ t.names) (U) (v : B32) :
    (lift t ω).six (.pad (ω x) U) = t.apart (x, some U) ∧
    lift { t with apart := put t.apart (x, some U) v } ω = { lift t ω with six := put (lift t ω).six (.pad (ω x) U) v } := by
  have one : (anyOf fun x' => x' ∈ t.names ∧ ω x' = ω x) = some x := anyOf_one ⟨h, rfl⟩ fun b a => g a.1 h a.2
  refine ⟨by simp only [lift, merged, one, Option.elim_some], ?_⟩
  unfold lift; congr 1
  · funext y
    by_cases e : y = .pad (ω x) U
    · subst e; simp only [merged, one, Option.elim_some, put_self]
    rw [put_ne e]; cases y with
    | link => rfl
    | pad κ U' =>
      simp only [merged]
      rcases e' : anyOf fun x => x ∈ t.names ∧ ω x = κ with _ | x'
      · rfl
      · have : (x', some U') ≠ (x, some U) := fun a => e (by cases a; rw [(anyOf_mem e').2])
        simp only [Option.elim_some, put_ne this]
    | mask κ v a b => have : ((v, a, b), (none : Use Γ)) ≠ (x, some U) := by simp
                      simp only [merged, put_ne this]
  funext y; dsimp only
  split_ifs with e
  · rfl
  · exact put_ne fun a => e (by rw [a]; exact h)
theorem lift_mask (h : x ∈ t.names) (v : Part) :
    (lift t ω).six (.mask (ω x) x.1 x.2.1 x.2.2) = t.apart (x, none) ∧
    lift { t with apart := put t.apart (x, none) v } ω = { lift t ω with six := put (lift t ω).six (.mask (ω x) x.1 x.2.1 x.2.2) v } := by
  refine ⟨if_pos ⟨h, rfl⟩, ?_⟩
  unfold lift; congr 1
  · funext y
    by_cases e : y = .mask (ω x) x.1 x.2.1 x.2.2
    · subst e; rw [put_self]; exact (if_pos ⟨h, rfl⟩).trans put_self
    rw [put_ne e]; cases y with
    | link => rfl
    | pad κ U' =>
      have (x' : Name Γ) : (x', some U') ≠ (x, (none : Use Γ)) := by simp
      simp only [merged, put_ne (this _)]
    | mask κ v a b =>
      simp only [merged]; split_ifs with e'
      · rw [put_ne fun a => e (by cases a; rw [e'.2])]
      · rfl
  funext y; dsimp only
  split_ifs with e
  · rfl
  · exact put_ne fun a => e (by rw [a]; exact h)
/-- A new key that meets no point and no other key. -/
theorem lift_new (g : Apart t ω) (h : x ∉ t.names) (a : ∀ j, t.apart (x, j) = none) {κ : B32} (f : ∀ x' ∈ t.names, ω x' ≠ κ)
    (f' : ∀ y, sec y = some κ → t.six y = none) : Apart { t with names := insert x t.names } (update ω x κ) ∧
    lift { t with names := insert x t.names } (update ω x κ) =
      { lift t ω with names := insert x t.names, keys := put (lift t ω).keys (x, 0) κ } := by
  have old {x'} (m : x' ∈ t.names) : update ω x κ x' = ω x' := update_of_ne (by rintro rfl; exact h m) ..
  refine ⟨fun b hb c hc e => ?_, ?_⟩
  · simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hb hc
    rcases hb with rfl | hb <;> rcases hc with rfl | hc
    · rfl
    · rw [old hc, update_self] at e; exact absurd e.symm (f _ hc)
    · rw [old hb, update_self] at e; exact absurd e (f _ hb)
    · rw [old hb, old hc] at e; exact g hb hc e
  unfold lift; congr 1
  · funext y; cases y with
    | link => rfl
    | pad κ' U =>
      by_cases e : κ' = κ
      · subst e; dsimp only
        rw [merged_free (t := t) (ω := ω) (y := .pad κ' U) fun x' m e => f x' m (Option.some.inj e).symm, f' _ rfl, merged, anyOf_one (a := x) ⟨mem_insert_self .., update_self ..⟩ fun b hb =>
          (mem_insert.1 hb.1).resolve_right fun m => f b m ((old m).symm.trans hb.2)]
        exact a _
      · simp only [merged]; congr 2; funext b; refine propext ⟨fun hb => ?_, fun hb => ⟨mem_insert_of_mem hb.1, (old hb.1).trans hb.2⟩⟩
        rcases mem_insert.1 hb.1 with rfl | m
        · exact absurd ((update_self ..).symm.trans hb.2).symm e
        · exact ⟨m, (old m).symm.trans hb.2⟩
    | mask κ' v b c =>
      by_cases e : (v, b, c) = x
      · subst e; simp only [merged, mem_insert_self, update_self, true_and, h, false_and, if_false]
        split_ifs with e
        · rw [a, f' _ (by rw [e]; rfl)]
        · rfl
      · simp only [merged, mem_insert, e, false_or, update_of_ne e]
  · funext y
    by_cases e : y = (x, 0)
    · subst e; simp
    rw [put_ne e]
    by_cases e' : y.1 = x
    · have : y.2 ≠ 0 := fun b => e (Prod.ext e' b)
      simp [this]
    · simp only [mem_insert, e', false_or, update_of_ne e']
  · funext y
    by_cases e' : y.1 = x
    · obtain ⟨x', j⟩ := y; cases e'; simp [a]
    · simp only [mem_insert, e', false_or]

/-! ## The bound along a run -/
variable (C z Q) in
structure Inv (n : ℕ) (t : Tabs Γ) : Prop where
  keys : ∀ (x : Name Γ) s, x.2.1 ∉ C ∧ x.2.2 ∉ C → t.keys (x, s) = none
  names : ∀ x ∈ t.names, (x.2.1 ∉ C ∧ x.2.2 ∉ C) ∧ Hidden C z x
  apart : ∀ x j, x ∉ t.names → #t.names < cap Γ R₀ → t.apart (x, j) = none
  room : #t.names ≤ cap Γ R₀
  size : Tab.size t.six + (#t.names + n : ℕ) ≤ Q
def Spread (μ : PMF (Name Γ → B32)) (t : Tabs Γ) : Prop := ∀ x ∈ t.names, ∀ κ, mean μ (fun ω => ind (ω x = κ)) ≤ (2 ^ 256)⁻¹
def pot (R₀ Q n : ℕ) (t : Tabs Γ) : ℝ≥0∞ := (n * cap Γ R₀ + (cap Γ R₀ - #t.names) * Q : ℕ) * (2 ^ 256)⁻¹
variable (C z Q) in
/-- The value at level 2, in the mean over the keys in use, against the value at level 3. -/
def Below (n : ℕ) (F G : Tabs Γ → ℝ≥0∞) : Prop := (∀ t, F t ≤ 1) ∧ ∀ t μ, Inv C z Q n t → Spread μ t →
  mean μ (fun ω => ind (Apart t ω) * F (lift t ω)) ≤ G t + pot R₀ Q n t
theorem Inv.mono {m : ℕ} (h : Inv C z Q n t) (l : m ≤ n) : Inv C z Q m t :=
  { h with size := le_trans (by gcongr) h.size }
variable {F G : Tabs Γ → ℝ≥0∞} {β : Type} {φ ψ : β × Tabs Γ → ℝ≥0∞}
theorem Below.mono {m : ℕ} (h : Below C z Q m F G) (l : m ≤ n) : Below C z Q n F G :=
  ⟨h.1, fun t μ i s => (h.2 t μ (i.mono l) s).trans (by unfold pot; gcongr)⟩
/-- A common draw, after which the states correspond again. -/
theorem common {μ : PMF (Name Γ → B32)} (h : ∀ b, Below C z Q n (fun t => φ (b, t)) fun t => ψ (b, t)) (s : Spread μ t) (l : PMF β) (f : β → Tabs Γ)
    (e : ∀ b, (f b).names = t.names) (i : ∀ b, Inv C z Q n (f b)) :
    mean μ (fun ω => ind (Apart t ω) * mean l fun b => φ (b, lift (f b) ω)) ≤ (mean l fun b => ψ (b, f b)) + pot R₀ Q n t := by
  simp only [← mean_mul]
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun b _ => ?_
  have := (h b).2 (f b) μ (i b) (by simpa only [Spread, e] using s)
  simpa only [Apart, pot, e] using this
theorem card_key : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by
  simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
theorem mean_read (t : Tabs Γ) (y : Ora₆ Γ.ρ) (φ : y.Ans × Tabs Γ → ℝ≥0∞) :
    mean (t.read y) φ = mean ((t.six y).elim y.law pure) fun v => φ (v, { t with six := put t.six y v }) := by
  rw [Tabs.read, mean_map, mean_ro]
theorem read (y : Ora₆ Γ.ρ) {φ ψ : y.Ans × Tabs Γ → ℝ≥0∞} (h : ∀ b, Below C z Q n (fun t => φ (b, t)) fun t => ψ (b, t)) :
    Below C z Q (n + 1) (fun t => mean (t.read y) φ) fun t => mean (t.read y) ψ := by
  have one (t : Tabs Γ) : mean (t.read y) φ ≤ 1 := mean_le_one _ fun r => (h r.1).1 r.2
  refine ⟨one, fun t μ i s => ?_⟩
  have step (ω) : ind (Apart t ω) * mean ((lift t ω).read y) φ ≤ ind (Apart t ω) * (mean ((t.six y).elim y.law pure) fun v =>
      φ (v, lift { t with six := put t.six y v } ω)) + ind (∃ x ∈ t.names, sec y = some (ω x)) := by
    by_cases b : ∃ x ∈ t.names, sec y = some (ω x)
    · rw [ind_pos b]; exact (mul_le_one' (ind_le_one _) (one _)).trans le_add_self
    · push_neg at b
      refine le_trans (le_of_eq ?_) le_self_add
      rw [mean_read, show (lift t ω).six y = t.six y from merged_free b]; simp only [lift_six b]
  refine (mean_mono _ fun ω _ => step ω).trans ?_
  beta_reduce; rw [mean_add, mean_read]
  refine (add_le_add (common h s _ (fun v => { t with six := put t.six y v }) (fun _ => rfl) fun v =>
    { i with size := ?_ }) ((mean_ind_exists_le ..).trans (sum_le_card_nsmul _ _ (2 ^ 256)⁻¹ fun x m => ?_))).trans ?_
  · refine le_trans ?_ i.size
    refine (add_le_add (Tab.size_update_le ..) le_rfl).trans (le_of_eq ?_); push_cast; ring
  · rcases sec y with _ | κ
    · simp
    · simpa only [Option.some.injEq, eq_comm] using s x m κ
  · rw [add_assoc, nsmul_eq_mul, pot, pot, ← add_mul]; gcongr; norm_cast
    have := i.room; rw [add_mul n]; omega
/-- A pair in use reads its cell apart. -/
theorem old (j : Use Γ) {φ ψ : j.Ans × Tabs Γ → ℝ≥0∞} (h : ∀ b, Below C z Q n (fun t => φ (b, t)) fun t => ψ (b, t)) {μ} (i : Inv C z Q n t) (s : Spread μ t)
    (m : x ∈ t.names) : mean μ (fun ω => ind (Apart t ω) * mean ((lift t ω).under (ω x) x j) φ) ≤
      (mean ((t.apart (x, j)).elim j.law pure) fun v => ψ (v, { t with apart := put t.apart (x, j) v })) + pot R₀ Q n t := by
  refine le_trans (mean_mono _ fun ω _ => le_of_eq ?_) (common h s _ (fun v => { t with apart := put t.apart (x, j) v }) (fun _ => rfl) fun v =>
    { i with apart := fun x' j' a b => (put_ne fun e => a (by cases e; exact m)).trans (i.apart x' j' a b) })
  by_cases g : Apart t ω
  · congr 1; rcases j with _ | U
    · rw [Tabs.under, mean_read, (lift_mask m 0).1]; simp only [fun v => (lift_mask (ω := ω) m v).2]; rfl
    · rw [Tabs.under, mean_read, (lift_pad g m U 0).1]; simp only [fun v => (lift_pad g m U v).2]; rfl
  · simp only [ind_neg g, zero_mul]
theorem mean_keyAt {k : ℕ} (c : k = 2 ∨ k = 3) (H : Hidden C z x) (t : Tabs Γ) (s) (φ : B32 × Tabs Γ → ℝ≥0∞) : mean (t.keyAt C k z x s) φ =
    mean ((t.keys (x, s)).elim (Common.unif B32) pure) fun v => φ (v, { t with keys := put t.keys (x, s) v }) := by
  rw [show t.keyAt C k z x s = _ from if_pos ⟨c, H⟩, mean_map, mean_ro]
theorem keyAt (s) (a : ¬ (x.2.1 ∉ C ∧ x.2.2 ∉ C) ∨ ¬ Hidden C z x) {φ ψ : B32 × Tabs Γ → ℝ≥0∞} (h : ∀ b, Below C z Q n (fun t => φ (b, t)) fun t => ψ (b, t)) :
    Below C z Q (n + 1) (fun t => mean (t.keyAt C 2 z x s) φ) fun t => mean (t.keyAt C 3 z x s) ψ := by
  by_cases H : Hidden C z x
  · have a := a.resolve_right (not_not.2 H)
    refine Below.mono ⟨fun t => mean_le_one _ fun r => (h r.1).1 r.2, fun t μ i sp => ?_⟩ (Nat.le_succ n)
    have m : x ∉ t.names := fun m => a (i.names x m).1
    simp only [mean_keyAt (.inl rfl) H, mean_keyAt (.inr rfl) H]
    refine le_trans (le_of_eq ?_) (common h sp ((t.keys (x, s)).elim (Common.unif B32) pure) (fun v => { t with keys := put t.keys (x, s) v }) (fun _ => rfl) fun v =>
      { i with keys := fun x' s' b => (put_ne fun e => a (by cases e; exact b)).trans (i.keys x' s' b) })
    simp only [lift_keys m, show ∀ ω, (lift t ω).keys (x, s) = t.keys (x, s) from fun ω => if_neg fun b => m b.1]
  · simp only [Tabs.keyAt, H, and_false, if_false]; exact read (point C z x s) h
section
variable {j : Use Γ} (a : ¬ (x.2.1 ∈ C ∨ x.2.2 ∈ C)) (H : Hidden C z x) (t : Tabs Γ) (φ : j.Ans × Tabs Γ → ℝ≥0∞)
include a H
theorem hid_full {k : ℕ} (c : 1 ≤ k) (f : x ∉ t.names ∧ cap Γ R₀ ≤ #t.names) : mean (low C k z (.hid x j) t) φ =
    mean ((t.apart (x, j)).elim j.law pure) fun v => φ (v, { t with apart := put t.apart (x, j) v }) := by
  rw [low, if_neg a]; dsimp only
  rw [if_pos ⟨H, .inr ⟨c, f⟩⟩, if_neg fun b => b.2 f, mean_map, mean_ro]
theorem hid_three (f : ¬ (x ∉ t.names ∧ cap Γ R₀ ≤ #t.names)) : mean (low C 3 z (.hid x j) t) φ =
    mean ((t.apart (x, j)).elim j.law pure) fun v => φ (v, { t with names := insert x t.names, apart := put t.apart (x, j) v }) := by
  rw [low, if_neg a]; dsimp only
  rw [if_pos ⟨H, .inl le_rfl⟩, if_pos ⟨H, f⟩, mean_map, mean_ro]
theorem hid_two (f : ¬ (x ∉ t.names ∧ cap Γ R₀ ≤ #t.names)) : mean (low C 2 z (.hid x j) t) φ =
    mean ((t.keys (x, 0)).elim (Common.unif B32) pure) fun κ =>
      mean (Tabs.under { t with names := insert x t.names, keys := put t.keys (x, 0) κ } κ x j) φ := by
  rw [low, if_neg a]; dsimp only
  rw [if_neg fun b => b.2.elim (by decide) fun b => f b.2, if_pos ⟨H, f⟩, mean_bind, mean_keyAt (.inl rfl) H]
end
theorem step (y : Chan Γ) {φ ψ : y.Ans × Tabs Γ → ℝ≥0∞} (h : ∀ b, Below C z Q n (fun t => φ (b, t)) fun t => ψ (b, t)) :
    Below C z Q (n + cost y) (fun t => mean (low C 2 z y t) φ) fun t => mean (low C 3 z y t) ψ := by
  have one (t : Tabs Γ) : mean (low C 2 z y t) φ ≤ 1 := mean_le_one _ fun r => (h r.1).1 r.2
  rcases y with y | y | ⟨x, s⟩ | ⟨x, j⟩
  · refine ⟨one, fun t μ i s => ?_⟩
    simp only [low, mean_map, mean_ro]
    exact common h s ((t.five y).elim (laws₅ y) pure) (fun v => { t with five := put t.five y v }) (fun _ => rfl) fun v => { i with }
  · exact read y h
  · by_cases a : x.2.1 ∉ C ∧ x.2.2 ∉ C
    · simp only [low, a, not_false_eq_true, and_self, if_true, mean_pure']; exact (h 0).mono (Nat.le_succ n)
    · simp only [low, if_neg a]; exact keyAt s (.inl a) h
  by_cases a : x.2.1 ∈ C ∨ x.2.2 ∈ C
  · simp only [low, if_pos a, mean_pure']; exact (h _).mono (Nat.le_add_right ..)
  by_cases H : Hidden C z x
  swap
  · simp only [low, if_neg a, H, false_and, if_false, mean_bind]
    refine keyAt (n := n + 1) 0 (.inr H) fun κ => ?_
    rcases j with _ | U
    · exact read (.mask κ x.1 x.2.1 x.2.2) h
    · exact read (.pad κ U) h
  refine ⟨one, fun t μ i s => ?_⟩
  have i₀ := i.mono (Nat.le_add_right n _)
  have grow : pot R₀ Q n t ≤ pot R₀ Q (n + cost (.hid x j : Chan Γ)) t := by unfold pot; gcongr; exact Nat.le_add_right ..
  by_cases m : x ∈ t.names
  · have f : ¬ (x ∉ t.names ∧ cap Γ R₀ ≤ #t.names) := fun b => b.1 m
    beta_reduce
    rw [hid_three a H t ψ f, insert_eq_of_mem m]
    refine le_trans (le_of_eq ?_) ((old j h i₀ s m).trans (add_le_add le_rfl grow))
    refine mean_congr _ fun ω _ => ?_
    have e : (lift t ω).keys (x, 0) = some (ω x) := if_pos ⟨m, rfl⟩
    rw [hid_two a H (lift t ω) φ f, e, Option.elim_some, mean_pure', put_same e, insert_eq_of_mem (s := (lift t ω).names) m]
  by_cases full : cap Γ R₀ ≤ #t.names
  · beta_reduce
    rw [hid_full a H t ψ (by decide) ⟨m, full⟩]
    refine le_trans (le_of_eq ?_) ((common h s ((t.apart (x, j)).elim j.law pure) (fun v => { t with apart := put t.apart (x, j) v }) (fun _ => rfl) fun v =>
      { i₀ with apart := fun _ _ _ b => absurd full (not_le.2 b) }).trans (add_le_add le_rfl grow))
    refine mean_congr _ fun ω _ => ?_
    rw [hid_full a H (lift t ω) φ (by decide) ⟨m, full⟩, show (lift t ω).apart (x, j) = t.apart (x, j) from if_neg m]
    simp only [lift_apart m]
  have f : ¬ (x ∉ t.names ∧ cap Γ R₀ ≤ #t.names) := fun b => full b.2
  beta_reduce
  rw [hid_three a H t ψ f]
  have lt := not_le.1 full
  have hh : x.2.1 ∉ C ∧ x.2.2 ∉ C := not_or.1 a
  have i' : Inv C z Q n { t with names := insert x t.names } := ⟨i.keys, fun x' b => (mem_insert.1 b).elim (· ▸ ⟨hh, H⟩) (i.names x'),
    fun x' j' b c => i.apart x' j' (fun d => b (mem_insert_of_mem d)) lt, (card_insert_of_notMem m).trans_le lt,
    le_trans (add_le_add le_rfl (Nat.cast_le.2 (by simp only [card_insert_of_notMem m, cost]; omega))) i.size⟩
  have s' : Spread (μ.bind fun ω => (Common.unif B32).map (update ω x)) { t with names := insert x t.names } := fun x' b κ => by
    simp only [mean_bind, mean_map]
    rcases eq_or_ne x' x with rfl | e
    · exact mean_le _ fun ω _ => by simp only [update_self]; rw [mean_ind_eq, unif_apply, card_key]
    · simpa only [update_of_ne e, mean_const] using s x' ((mem_insert.1 b).resolve_left e) κ
  have main := old j h i' s' (mem_insert_self ..)
  simp only [mean_bind, mean_map, update_self] at main
  let S (ω : Name Γ → B32) : Set B32 := ω '' t.names ∪ (fun y => (sec y).getD 0) '' Tab.dom t.six
  have small (ω) : mean (Common.unif B32) (fun κ => ind (κ ∈ S ω)) ≤ Q * (2 ^ 256)⁻¹ := by
    refine mean_ind_mem_le _ (fun κ => by rw [unif_apply, card_key]) _ _ ((Set.encard_union_le ..).trans (le_trans ?_ i.size))
    rw [add_comm]
    refine add_le_add (Set.encard_image_le ..) ((Set.encard_image_le ..).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast Nat.le_add_right ..
  refine le_trans (mean_mono _ fun ω _ => ?_) (le_trans (le_of_eq (mean_add_const μ _ (Q * (2 ^ 256)⁻¹))) ((add_le_add main le_rfl).trans ?_))
  · have e : (lift t ω).keys (x, 0) = none := (if_neg fun b => m b.1).trans (i.keys x 0 hh)
    rw [hid_two a H (lift t ω) φ f, e, Option.elim_none, ← mean_mul]
    refine le_trans (mean_le_add_bad (Common.unif B32) (B := fun κ => κ ∈ S ω) (g' := fun κ => ind (Apart { t with names := insert x t.names } (update ω x κ)) *
      mean ((lift { t with names := insert x t.names } (update ω x κ)).under κ x j) φ)
      (fun κ => mul_le_one' (ind_le_one _) (mean_le_one _ fun r : j.Ans × Tabs Γ => (h r.1).1 r.2)) fun κ _ b => ?_) (add_le_add le_rfl (small ω))
    by_cases g : Apart t ω
    · obtain ⟨g', e'⟩ := lift_new g m (fun j => i.apart x j m lt) (κ := κ) (fun x' c d => b (.inl ⟨x', c, d⟩))
        fun y c => by_contra fun d => b (.inr ⟨y, d, by simp only [c, Option.getD_some]⟩)
      rw [ind_pos g, ind_pos g', e']; rfl
    · simp only [ind_neg g, zero_mul, zero_le]
  · rw [add_assoc, pot, pot, ← add_mul]; gcongr; norm_cast
    simp only [card_insert_of_notMem m, cost]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt lt
    rw [hk, show #t.names + k + 1 - (#t.names + 1) = k by omega, show #t.names + k + 1 - #t.names = k + 1 by omega]; nlinarith
theorem run {D : OnChan Γ Prop} (h : Hybrid.Paid cost D n) : Below C z Q n (fun t => mean (lawWith (low C 2 z) D t) fun r => ind r.1)
    fun t => mean (lawWith (low C 3 z) D t) fun r => ind r.1 := by
  induction D generalizing n with
  | ret a => exact ⟨fun _ => mean_ind_le_one .., fun t μ _ _ => by
      simp only [lawWith, mean_pure]
      exact mean_le _ fun ω _ => le_trans (mul_le_of_le_one_left' (ind_le_one _)) le_self_add⟩
  | draw l k ih =>
    refine ⟨fun _ => mean_ind_le_one .., fun t μ i s => ?_⟩
    simp only [lawWith, mean_bind, ← mean_mul]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun b hb => by simpa only [← mean_mul] using (ih b (h b hb)).2 t μ i s
  | ask y k ih =>
    simp only [lawWith, mean_bind]
    exact (step y (φ := fun r => mean (lawWith (low C 2 z) (k r.1) r.2) fun r => ind r.1) (ψ := fun r => mean (lawWith (low C 3 z) (k r.1) r.2) fun r => ind r.1)
      fun b => ih b (h.2 b)).mono (by have := h.1; omega)
end Parting
open Parting in
theorem parts : Parts := fun Γ π R₀ C z D Q h => by
  rw [value, value, ← mean_add_const]
  refine mean_mono _ fun u _ => ?_
  have := (Parting.run (C := C) (z := rekey z u) (Q := Q) h).2 {} (pure 0) ⟨fun _ _ _ => rfl, by simp, fun _ _ _ _ => rfl, by simp, by simp [Tab.size, Tab.dom]⟩ (by simp [Spread])
  have e : lift ({} : Tabs Γ) 0 = {} := by
    unfold lift; congr 1
    funext y; exact merged_free (by simp)
  rw [mean_pure', ind_pos (by simp [Apart]), one_mul, e] at this
  refine this.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [pot, div_eq_mul_inv, cap]; congr 2; simp; ring

end Glaze.Game.Generated.Seal
