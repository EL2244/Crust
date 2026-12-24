import Glaze.Finer.Game.Proof.Generated.WireSealsPlan
import Glaze.Finer.Game.Proof.Generated.WireServiceKem
-- A copy of `Glaze.Game.Proof.Generated.WireSealsHides` for cells of 11 bits and more signers.
/-! # Keys at hidden points may lie apart -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
namespace Hide

/-- Two hosts that agree through the map `Φ ω` of states, but at calls that hit the hidden value `ω`, give close chances in both directions. -/
theorem both {Q Ω σ τ α : Type} {R : Q → Type} {μ : PMF Ω} {h : Ω → (x : Q) → σ → PMF (R x × σ)} {g : (x : Q) → τ → PMF (R x × τ)} {Φ : Ω → τ → σ}
    {Bad : Ω → Q → Prop} {c : Q → ℕ} {ε : ℝ≥0∞} (e : ∀ ω x t, ¬ Bad ω x → h ω x (Φ ω t) = (g x t).map fun r => (r.1, Φ ω r.2))
    (b : ∀ x, mean μ (fun ω => ind (Bad ω x)) ≤ c x * ε) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) {p : Prog Q R α} {n : ℕ} (hp : Hybrid.Paid c p n) (t : τ) :
    (mean μ fun ω => mean (lawWith (h ω) p (Φ ω t)) fun r => φ r.1) ≤ mean (lawWith g p t) (fun r => φ r.1) + n * ε ∧
    mean (lawWith g p t) (fun r => φ r.1) ≤ (mean μ fun ω => mean (lawWith (h ω) p (Φ ω t)) fun r => φ r.1) + n * ε := by
  induction p generalizing n t with
  | ret a => simp only [lawWith, mean_pure, mean_const]; exact ⟨le_self_add, le_self_add⟩
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm, ← mean_add_const, ← mean_add_const]
    exact ⟨mean_mono _ fun a ha => (ih a (hp a ha) t).1, mean_mono _ fun a ha => (ih a (hp a ha) t).2⟩
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have split : (n : ℝ≥0∞) * ε = ((n - c x : ℕ) : ℝ≥0∞) * ε + c x * ε := by
      rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hp.1]
    have one (ω s) (y : R x) : mean (lawWith (h ω) (k y) s) (fun r => φ r.1) ≤ 1 := mean_le_one _ fun r => hφ r.1
    let F (ω : Ω) := mean (g x t) fun r => mean (lawWith (h ω) (k r.1) (Φ ω r.2)) fun r => φ r.1
    let G (ω : Ω) := mean (h ω x (Φ ω t)) fun r => mean (lawWith (h ω) (k r.1) r.2) fun r => φ r.1
    have same (ω) (a : ¬ Bad ω x) : G ω = F ω := by simp only [G, F, e ω x t a, mean_map]
    have up : mean μ G ≤ mean μ F + c x * ε :=
      (mean_le_add_bad μ (fun ω => mean_le_one _ fun r => one ω _ _) fun ω _ a => (same ω a).le).trans (add_le_add le_rfl (b x))
    have down : mean μ F ≤ mean μ G + c x * ε :=
      (mean_le_add_bad μ (fun ω => mean_le_one _ fun r => one ω _ _) fun ω _ a => (same ω a).ge).trans (add_le_add le_rfl (b x))
    rw [split, ← add_assoc, ← add_assoc]
    refine ⟨up.trans (add_le_add ?_ le_rfl), ?_⟩
    · rw [mean_comm, ← mean_add_const]
      exact mean_mono _ fun r _ => (ih r.1 (hp.2 r.1) r.2).1
    · rw [add_right_comm]
      refine le_trans ?_ (add_le_add down le_rfl)
      rw [mean_comm, ← mean_add_const]
      exact mean_mono _ fun r _ => (ih r.1 (hp.2 r.1) r.2).2

variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {z : Stock π R₀}

/-! ## Listed keys -/
theorem find_first {ι β : Type} {L L' : List ι} {P : ι → Bool} {S : ι → Prop} {y : ι} (m : y ∈ L) (h : P y) (i : ∀ x ∈ L, S x) :
    ∃ x, S x ∧ ∀ κ : ι → β, ((L ++ L').find? P).map κ = some (κ x) := by
  rcases s : L.find? P with _ | x
  · exact absurd h (by simpa using List.find?_eq_none.1 s y m)
  · exact ⟨x, i x (List.mem_of_find?_eq_some s), fun κ => by rw [List.find?_append, s]; rfl⟩
theorem got_lesser {l c} (h : Lesser C z l c) : ∃ x, ∀ u, got C (rekey z u) l c = u x := by
  obtain ⟨y, a, b, e, f⟩ := h
  have : ∃ x : Link Γ R₀, x.2.1 < x.2.2 ∧ ∀ κ, ({ z with key := κ } : Stock π R₀).listed C True l (π.ofBytes c) = some (κ x) := by
    refine (find_first (S := fun x : Link Γ R₀ => x.2.1 < x.2.2) (β := Shared32) (y := y) (L := univ.toList.filter fun x : Link Γ R₀ => x.2.1 < x.2.2)
      (L' := univ.toList) (P := fun x => True ∧ x.2.1 ∉ C ∧ x.2.2 = l ∧ (z.link x).1 = π.ofBytes c) (by simp [b, e]) (by simp [a, e, f])
      (by simp)).imp fun x hx => ⟨hx.1, fun κ => Eq.trans ?_ (hx.2 κ)⟩
    unfold Stock.listed
    congr 2; funext x; exact decide_eq_decide.2 Iff.rfl
  obtain ⟨x, lt, s⟩ := this
  exact ⟨x, fun u => by simp only [got, rekey, s, Option.getD_some, if_pos lt]⟩
theorem got_other {l c} (h : ¬ Lesser C z l c) (u u') : got C (rekey z u) l c = got C (rekey z u') l c := by
  have : (rekey z u).listed C True l (π.ofBytes c) = (rekey z u').listed C True l (π.ofBytes c) := by
    refine Option.map_congr fun x hx => ?_
    have f := List.find?_some hx
    obtain ⟨-, a, b, e⟩ := @of_decide_eq_true _ (_) f
    have : ¬ x.2.1 < x.2.2 := fun lt => h ⟨x, a, b ▸ lt, b, e⟩
    simp [rekey, this]
  simp only [got, this]; rfl
theorem point_other {x : Name Γ} (h : ¬ Hidden C z x) (u u' s) : point C (rekey z u) x s = point C (rekey z u') x s := by
  simp only [Hidden, not_or, not_and] at h
  unfold point
  congr 1
  · split
    · rfl
    · exact got_other (h.1 ‹_›) u u'
  · split
    · rfl
    · exact got_other (h.2 ‹_›) u u'

/-! ## The public table with the hidden keys in it -/
/-- The key that went to a corrupt party, read off a point. -/
def outer (C : Finset (Party Γ.ρ)) (a b : Party Γ.ρ) (lo hi : Shared32) : Shared32 := if b ∈ C then lo else if a ∈ C then hi else 0
variable (C z) in
/-- The point is that of a hidden key. -/
def Hit : Ora₆ Γ.ρ → Prop
  | .link v a b lo hi => Hidden C z (v, a, b) ∧ point C z (v, a, b) (outer C a b lo hi) = .link v a b lo hi
  | _ => False
variable (C z) in
def merge (t : Tabs Γ) : Tab (Ora₆.Ans (ρ := Γ.ρ))
  | .link v a b lo hi => if Hit C z (.link v a b lo hi) then t.keys ((v, a, b), outer C a b lo hi) else t.six (.link v a b lo hi)
  | y => t.six y
variable (C z) in
def join (t : Tabs Γ) : Tabs Γ := { t with six := merge C z t, keys := fun _ => none }
theorem merge_miss {y} (h : ¬ Hit C z y) (t : Tabs Γ) : merge C z t y = t.six y := by
  cases y <;> simp only [merge, if_neg h]
theorem read_miss {y} (h : ¬ Hit C z y) (t : Tabs Γ) : (join C z t).read y = (t.read y).map fun r => (r.1, join C z r.2) := by
  have up (v) : merge C z { t with six := update t.six y (some v) } = update (merge C z t) y (some v) := by
    funext y'
    by_cases e : y' = y
    · subst e; rw [merge_miss h]; simp only [update_self]
    · rw [update_of_ne e]
      cases y' <;> simp only [merge, update_of_ne e]
  unfold Tabs.read
  rcases e : t.six y with _ | v
  · rw [ro_none _ e, ro_none (T := (join C z t).six) _ ((merge_miss h t).trans e)]
    simp only [PMF.map_comp, join, Function.comp_def, up]
  · rw [ro_some _ e, ro_some (T := (join C z t).six) _ ((merge_miss h t).trans e)]
    simp only [PMF.pure_map, join]
theorem read_hidden {x : Name Γ} {s} (h : Hidden C z x) (c : x.2.1 ∉ C → x.2.2 ∉ C → s = 0) (t : Tabs Γ) : (join C z t).read (point C z x s) =
    (ro (fun _ => Common.unif B32) (x, s) t.keys).map fun r => (r.1, join C z { t with keys := r.2 }) := by
  obtain ⟨v, a, b⟩ := x
  have o : outer C a b (if b ∈ C then s else got C z b ((v a).tag.1 b)) (if a ∈ C then s else got C z a ((v b).tag.1 a)) = s := by
    unfold outer
    split
    · rfl
    · split
      · rfl
      · exact (c ‹_› ‹_›).symm
  have hit : Hit C z (point C z (v, a, b) s) := ⟨h, by rw [o]; rfl⟩
  have at' (t : Tabs Γ) : merge C z t (point C z (v, a, b) s) = t.keys ((v, a, b), s) := (if_pos hit).trans (by rw [o])
  have up (κ) : merge C z { t with keys := update t.keys ((v, a, b), s) (some κ) } = update (merge C z t) (point C z (v, a, b) s) (some κ) := by
    funext y
    by_cases e : y = point C z (v, a, b) s
    · subst e; rw [at']; simp only [update_self]; rfl
    · rw [update_of_ne e]
      cases y with
      | link v' a' b' lo hi =>
        simp only [merge]
        split
        · rename_i k
          refine update_of_ne (fun q => e ?_) ..
          rw [← k.2, (Prod.mk.inj q).1, (Prod.mk.inj q).2]
        · rfl
      | _ => rfl
  unfold Tabs.read
  rcases e : t.keys ((v, a, b), s) with _ | κ
  · rw [ro_none _ e, ro_none (T := (join C z t).six) (z := point C z (v, a, b) s) _ ((at' t).trans e)]
    rw [PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · (Common.unif B32)) (funext fun κ => congrArg (fun T => (κ, ({ join C z t with six := T } : Tabs Γ))) (by convert (up κ).symm; rfl))
  · rw [ro_some _ e, ro_some (T := (join C z t).six) (z := point C z (v, a, b) s) _ ((at' t).trans e), PMF.pure_map, PMF.pure_map]; rfl
theorem key_public {k : ℕ} {x : Name Γ} (h : ¬ ((k = 2 ∨ k = 3) ∧ Hidden C z x)) (s) (t : Tabs Γ) : t.keyAt C k z x s = t.read (point C z x s) := if_neg h
theorem key_apart {k : ℕ} {x : Name Γ} (h : (k = 2 ∨ k = 3) ∧ Hidden C z x) (s) (t : Tabs Γ) : t.keyAt C k z x s =
    (ro (fun _ => Common.unif B32) (x, s) t.keys).map fun r => (r.1, { t with keys := r.2 }) := if_pos h
theorem key_join {j k : ℕ} (hj : ¬ (j = 2 ∨ j = 3)) (hk : k = 2 ∨ k = 3) {x : Name Γ} {s} (c : x.2.1 ∉ C → x.2.2 ∉ C → s = 0) (t : Tabs Γ) :
    (join C z t).keyAt C j z x s = (t.keyAt C k z x s).map fun r => (r.1, join C z r.2) := by
  rw [key_public fun h => hj h.1]
  by_cases h : Hidden C z x
  · rw [key_apart ⟨hk, h⟩, PMF.map_comp]; exact read_hidden h c t
  · rw [key_public fun a => h a.2]
    exact read_miss (y := point C z x s) (fun a => h a.1) t
theorem low_join {j k : ℕ} (hj : ¬ (j = 2 ∨ j = 3)) (hk : k = 2 ∨ k = 3) (e : 3 ≤ j ↔ 3 ≤ k) (e' : 1 ≤ j) (y : Chan Γ) (t : Tabs Γ)
    (h : ¬ ∃ x, y = .pub x ∧ Hit C z x) : low C j z y (join C z t) = (low C k z y t).map fun r => (r.1, join C z r.2) := by
  cases y with
  | hash y => simp only [low, PMF.map_comp]; rfl
  | pub y => exact read_miss (fun a => h ⟨y, rfl, a⟩) t
  | key x s =>
    simp only [low]
    split
    · exact (PMF.pure_map (fun r : B32 × Tabs Γ => (r.1, join C z r.2)) (0, t)).symm
    · exact key_join hj hk (fun a b => absurd (And.intro a b) ‹_›) t
  | hid x i =>
    simp only [low]
    split
    · exact (PMF.pure_map (fun r : i.Ans × Tabs Γ => (r.1, join C z r.2)) (i.zero, t)).symm
    · have one : 1 ≤ k := by omega
      have n : (join C z t).names = t.names := rfl
      have s : (if Hidden C z x ∧ ¬ (x ∉ t.names ∧ cap Γ R₀ ≤ #t.names) then { join C z t with names := insert x t.names } else join C z t) =
          join C z (if Hidden C z x ∧ ¬ (x ∉ t.names ∧ cap Γ R₀ ≤ #t.names) then { t with names := insert x t.names } else t) := by split <;> rfl
      simp only [n, s, e, e', one]
      generalize (if Hidden C z x ∧ ¬ (x ∉ t.names ∧ cap Γ R₀ ≤ #t.names) then { t with names := insert x t.names } else t : Tabs Γ) = t'
      split
      · rw [PMF.map_comp]; rfl
      · rw [key_join hj hk (fun _ _ => rfl), PMF.bind_map, PMF.map_bind]
        congr 1; funext r
        rcases i with _ | U
        · exact read_miss (y := .mask r.1 x.1 x.2.1 x.2.2) (fun a => a) r.2
        · exact read_miss (y := .pad r.1 U) (fun a => a) r.2
/-- At the levels 2 and 3 the host does not read the uniform keys. -/
theorem low_blind {k : ℕ} (hk : k = 2 ∨ k = 3) (u u') : low C k (rekey z u) = low C k (rekey z u') := by
  have key (t : Tabs Γ) (x s) : t.keyAt C k (rekey z u) x s = t.keyAt C k (rekey z u') x s := by
    by_cases h : Hidden C z x
    · rw [key_apart (z := rekey z u) ⟨hk, h⟩, key_apart (z := rekey z u') ⟨hk, h⟩]
    · rw [key_public (z := rekey z u) fun a => h a.2, key_public (z := rekey z u') fun a => h a.2]
      have := point_other h u u' s
      simp only [point, Ora₆.link.injEq, true_and] at this
      exact congrArg₂ (γ := PMF (B32 × Tabs Γ)) (fun lo hi => t.read (.link x.1 x.2.1 x.2.2 lo hi)) this.1 this.2
  funext y t
  cases y <;> simp only [low, key] <;> rfl
theorem hit_rare (y : Ora₆ Γ.ρ) : mean (Common.unif (Link Γ R₀ → Shared32)) (fun u => ind (Hit C (rekey z u) y)) ≤ R₀ / 2 ^ 256 := by
  have guess (x : Link Γ R₀) (κ : Shared32) : mean (Common.unif (Link Γ R₀ → Shared32)) (fun u => ind (u x = κ)) ≤ R₀ / 2 ^ 256 := by
    rw [WireService.mean_entry x]
    simp only [update_self, mean_const, mean_ind_eq, unif_apply]
    have : (1 : ℝ≥0∞) ≤ R₀ := by exact_mod_cast x.1.pos
    have c : (Fintype.card Shared32 : ℝ≥0∞) = 2 ^ 256 := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
    rw [c, ← one_div]; gcongr
  cases y with
  | link v a b lo hi =>
    by_cases h : Hidden C z (v, a, b)
    · rcases h with ⟨m, h⟩ | ⟨m, h⟩ <;> obtain ⟨x, e⟩ := got_lesser h
      · refine le_trans (mean_mono _ fun u _ => ind_mono fun k => ?_) (guess x lo)
        have := k.2
        simp only [point, Ora₆.link.injEq, if_neg m] at this
        exact (e u).symm.trans this.2.2.2.1
      · refine le_trans (mean_mono _ fun u _ => ind_mono fun k => ?_) (guess x hi)
        have := k.2
        simp only [point, Ora₆.link.injEq, if_neg m] at this
        exact (e u).symm.trans this.2.2.2.2
    · exact (mean_le _ fun u _ => (ind_neg fun k => h k.1).le).trans zero_le'
  | _ => exact (mean_le _ fun u _ => (ind_neg fun k => k).le).trans zero_le'
theorem close {j k : ℕ} (hj : ¬ (j = 2 ∨ j = 3)) (hk : k = 2 ∨ k = 3) (e : 3 ≤ j ↔ 3 ≤ k) (e' : 1 ≤ j) {D : OnChan Γ Prop} {Q : ℕ} (hD : Hybrid.Paid cost D Q) :
    value C j z D ≤ value C k z D + (R₀ * Q : ℕ) / 2 ^ 256 ∧ value C k z D ≤ value C j z D + (R₀ * Q : ℕ) / 2 ^ 256 := by
  have start (u) : join C (rekey z u) ({} : Tabs Γ) = {} := by
    have : merge C (rekey z u) ({} : Tabs Γ) = fun _ => none := by funext y; cases y <;> simp [merge]
    simp only [join, this]
  have := both (μ := Common.unif (Link Γ R₀ → Shared32)) (h := fun u => low C j (rekey z u)) (g := low C k (rekey z 0)) (Φ := fun u => join C (rekey z u))
    (Bad := fun u y => ∃ x, y = .pub x ∧ Hit C (rekey z u) x) (c := cost) (ε := R₀ / 2 ^ 256)
    (fun u y t a => by rw [low_blind hk 0 u]; exact low_join hj hk e e' y t a) (fun y => ?_) ind_le_one hD {}
  · simp only [start] at this
    have b : value C k z D = mean (lawWith (low C k (rekey z 0)) D {}) fun r => ind r.1 := by
      simp only [value, low_blind hk _ (0 : Link Γ R₀ → Shared32), mean_const]
    rw [b, Nat.cast_mul, mul_comm (R₀ : ℝ≥0∞), mul_div_assoc]
    exact this
  · cases y with
    | pub y => simpa [cost] using hit_rare y
    | _ => exact (mean_le _ fun u _ => (ind_neg fun ⟨_, k, _⟩ => nomatch k).le).trans zero_le'
end Hide

theorem hides : Hides := fun _ _ _ _ _ _ _ h => (Hide.close (by simp) (by simp) (by simp) le_rfl h).1
theorem shows : Shows := fun _ _ _ _ _ _ _ h => (Hide.close (by simp) (by simp) (by simp) (by simp) h).2

end Glaze.Game.Generated.Seal
