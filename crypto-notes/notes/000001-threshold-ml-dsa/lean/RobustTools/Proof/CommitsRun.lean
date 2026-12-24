import RobustTools.Proof.CommitsDefs
/-! A run of calls of the hash on the hidden table follows the run on the public table, but for a guessed salt, and each new digest is
rarely one that was seen. -/
noncomputable section
namespace RobustTools.Proof.Commit
open Finset Function Classical Common Committing
open scoped ENNReal
variable {H : Type} [Fintype H] {S : Committing H}

def isLeaf : S.Hash → Bool | .commit .. => true | _ => false
def isTop : S.Hash → Bool | .root .. => true | _ => false

namespace Pub
variable {p : Pub S} {T T₀ : Tb S} {w w' : Draws S} {κ : S.Key}

omit [Fintype H] in
theorem val_congr (e : ∀ l, (w (κ, l)).1 = (w' (κ, l)).1) (j a) : p.val w κ j a = p.val w' κ j a := by simp only [val, e]

/-- A salt that has not shown is a guess. -/
theorem salt_guess {j : H} (hs : p.Shut κ j) (σ : S.Salt) : mean (unif (Draws S)) (fun w => ind (p.Knows w ∧ (w (κ, j)).2 = σ)) ≤
    1 / Fintype.card S.Salt * mean (unif (Draws S)) fun w => ind (p.Knows w) := by
  let t (d : S.Salt) (w : Draws S) : Draws S := update w (κ, j) ((w (κ, j)).1, Equiv.swap σ d (w (κ, j)).2)
  have tt (d w) : t d (t d w) = w := by simp [t]
  have one (d w i) : (t d w i).1 = (w i).1 := by
    by_cases e : i = (κ, j)
    · simp [t, e]
    · simp [t, e]
  have keeps (d w) (k : p.Knows w) : p.Knows (t d w) := fun κ' => by
    have v := val_congr (p := p) (κ := κ') fun l => one d w (κ', l)
    refine ⟨fun l x hx => ⟨fun ρ z hz => ?_, fun m hm => (v ..).trans (((k κ').1 l x hx).2 m hm)⟩, fun m hm => ?_⟩
    · have ne : (κ', l) ≠ (κ, j) := fun e => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        simp [hs x hx] at hz
      rw [v, show t d w (κ', l) = w (κ', l) from update_of_ne ne ..]
      exact ((k κ').1 l x hx).1 ρ z hz
    · simp only [total, v]; exact (k κ').2 m hm
  refine guess (fun d => ⟨t d, t d, tt d, tt d⟩) (fun d w => ⟨fun k => tt d w ▸ keeps d _ k, keeps d w⟩) fun w d d' _ a b => ?_
  simp only [Equiv.coe_fn_mk, t, update_self, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at a b
  rw [← a, ← b]

omit [Fintype H] in
theorem seen_mono (h : ∀ z g, T₀ z = some g → T z = some g) : p.Seen T₀ ⊆ p.Seen T := by
  rintro g (⟨z, e⟩ | ⟨κ, hs, l, e, e'⟩ | e)
  · exact .inl ⟨z, h _ _ e⟩
  · obtain ⟨g', e⟩ := Option.ne_none_iff_exists'.1 e
    exact .inr (.inl ⟨κ, hs, l, by simp [h _ _ e], e'⟩)
  · exact .inr (.inr e)

theorem seen_update (z : S.Hash) (g : S.Dg) : (p.Seen (update T z (some g))).encard ≤
    (p.Seen T).encard + ((isLeaf z).toNat + (Fintype.card H + 1) * (isTop z).toNat : ℕ) := by
  have sub (N : Set S.Dg) (hN : ∀ κ hs l g, z = .root κ hs → hs l = some g → g ∈ N) :
      p.Seen (update T z (some g)) ⊆ p.Seen T ∪ insert g N := by
    rintro g' (⟨z', e⟩ | ⟨κ, hs, l, e, e'⟩ | e)
    · by_cases c : z' = z
      · subst c; rw [update_self] at e; exact .inr (.inl (Option.some.inj e).symm)
      · rw [update_of_ne c] at e; exact .inl (.inl ⟨_, e⟩)
    · by_cases c : Hash.root κ hs = z
      · exact .inr (.inr (hN κ hs l _ c.symm e'))
      · rw [update_of_ne c] at e; exact .inl (.inr (.inl ⟨κ, hs, l, e, e'⟩))
    · exact .inl (.inr (.inr e))
  cases z with
  | commit κ j m σ =>
    refine (Set.encard_le_encard (sub ∅ fun _ _ _ _ e => nomatch e)).trans ((Set.encard_union_le _ _).trans ?_)
    simp [isLeaf, isTop]
  | root κ hs =>
    refine (Set.encard_le_encard (sub (Set.range fun l => (hs l).getD g) ?_)).trans ((Set.encard_union_le _ _).trans ?_)
    · rintro _ _ l g' ⟨⟩ e; exact ⟨l, by simp [e]⟩
    · gcongr
      refine (Set.encard_insert_le _ _).trans ?_
      rw [← Set.image_univ]
      refine (add_le_add_left (Set.encard_image_le _ _) _).trans ?_
      simp [isLeaf, isTop, Set.encard_univ]

omit [Fintype H] in
theorem Tidy.update (t : p.Tidy T₀ T) {z : S.Hash} {g : S.Dg} (hz : T z = none) (hg : g ∉ p.Seen T) : p.Tidy T₀ (update T z (some g)) := by
  have ne {z' g'} (e : T z' = some g') : z' ≠ z := fun c => by subst c; rw [hz] at e; cases e
  refine ⟨fun z' g' e => by rw [update_of_ne (ne (t.1 _ _ e))]; exact t.1 _ _ e, ⟨fun z₁ z₂ g' a b => ?_, fun z' κ j x hx e => ?_⟩,
    fun z' g' e e' => ?_⟩
  · by_cases c : z₁ = z <;> by_cases c' : z₂ = z
    · rw [c, c']
    · subst c; rw [update_self] at a; rw [update_of_ne c'] at b; cases a; exact absurd (.inl ⟨_, b⟩) hg
    · subst c'; rw [update_self] at b; rw [update_of_ne c] at a; cases b; exact absurd (.inl ⟨_, a⟩) hg
    · rw [update_of_ne c] at a; rw [update_of_ne c'] at b; exact t.2.1.1 _ _ _ a b
  · by_cases c : z' = z
    · subst c; rw [update_self] at e; exact hg (.inr (.inr ⟨κ, j, x, hx, .inl (Option.some.inj e).symm⟩))
    · rw [update_of_ne c] at e; exact t.2.1.2 _ κ j x hx e
  · by_cases c : z' = z
    · subst c; rw [update_self] at e'; cases e'; exact fun a => hg (seen_mono t.1 a)
    · rw [update_of_ne c] at e'; exact t.2.2 _ _ e e'

omit [Fintype H] in
theorem Clean.tidy (c : p.Clean T) : p.Tidy T T := ⟨fun _ _ => id, c, fun _ _ a b => by simp [a] at b⟩

omit [Fintype H] in
theorem rare {A : ℕ} (h : (p.Seen T).encard ≤ A) : mean (unif S.Dg) (fun g => ind (g ∈ p.Seen T)) ≤ A / Fintype.card S.Dg :=
  mean_unif_set _ _ h

theorem run {β : Type} (q : S.Code β) {a b r A : ℕ} (ha : q.Calls isLeaf a) (hb : q.Calls isTop b) (tidy : p.Tidy T₀ T)
    (size : (p.Seen T).encard + (a + (Fintype.card H + 1) * b + r : ℕ) ≤ A) {X : Draws S → Prop} {g : β × Tb S → Draws S → ℝ≥0∞}
    (g1 : ∀ y w, g y w ≤ 1) {c : ℝ≥0∞} (hg : ∀ y ∈ (lawWith p.pub q T).support, p.Tidy T₀ y.2 → (p.Seen y.2).encard + r ≤ A →
      p.Small (fun w => X w ∧ ¬ p.Hit y.2 w) (fun w => g (y.1, p.table y.2 w) w) c) :
    p.Small (fun w => X w ∧ ¬ p.Hit T w) (fun w => mean (lawWith (rom S) q (p.table T w)) fun y => g y w)
      (c + (a + b) * (A / Fintype.card S.Dg) + a / Fintype.card S.Salt) := by
  induction q generalizing a b T with
  | ret y =>
    refine (hg (y, T) (by simp [lawWith]) tidy (le_trans (by gcongr; omega) size)).mono (le_self_add.trans le_self_add) fun w _ x => ⟨x, ?_⟩
    exact (mean_pure _ _).le
  | draw l k ih =>
    have := Small.draw (p := p) l (Bad := fun _ => False) (ε := 0) (fun _ _ => mean_le_one _ fun _ => g1 ..)
      (fun y hy _ => ih y (ha y) (hb y) tidy size fun z hz => hg z ((PMF.mem_support_bind_iff _ _ _).2 ⟨y, hy, hz⟩)) (by simp)
    exact this.mono (add_zero _).le fun w _ x => ⟨x, (mean_bind ..).le⟩
  | ask z k ih =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb.1
    have ha' := ha.2; have hb' := hb.2
    simp only [Nat.add_sub_cancel] at ha' hb'
    have one : (isLeaf z).toNat + (isTop z).toNat = 1 := by cases z <;> rfl
    let E (w : Draws S) : Prop := ∃ κ j m, z = .commit κ j m (w (κ, j)).2 ∧ p.Shut κ j
    have hE : mean (unif (Draws S)) (fun w => ind (p.Knows w ∧ E w)) ≤
        (isLeaf z).toNat / Fintype.card S.Salt * mean (unif (Draws S)) fun w => ind (p.Knows w) := by
      cases z with
      | root => simp [E]
      | commit κ j m σ =>
        by_cases s : p.Shut κ j
        · refine le_trans (mean_ind_mono _ ?_) ((salt_guess s σ).trans (by simp [isLeaf]))
          rintro w - ⟨k, _, _, _, e, -⟩
          obtain ⟨rfl, rfl, -, e⟩ := Hash.commit.inj e
          exact ⟨k, e.symm⟩
        · refine le_trans (mean_le _ fun w _ => (ind_neg ?_).le) zero_le
          rintro ⟨-, _, _, _, e, s'⟩
          obtain ⟨rfl, rfl, -⟩ := Hash.commit.inj e
          exact s s'
    have same {w} (k : p.Knows w) (e : ¬ E w) : p.table T w z = p.look T z := table_eq k z fun κ j m h s => e ⟨κ, j, m, h, s⟩
    refine Small.mono (Small.cut (E := E) (c := c + (a + b) * (A / Fintype.card S.Dg) + a / Fintype.card S.Salt + A / Fintype.card S.Dg)
      (fun _ => mean_le_one _ fun _ => g1 ..) ?_ hE) (le_of_eq ?_) fun w _ x => ⟨x, le_rfl⟩
    swap
    · have : ((a + (isLeaf z).toNat : ℕ) : ℝ≥0∞) + (b + (isTop z).toNat : ℕ) = a + b + 1 := by norm_cast; omega
      rw [this, Nat.cast_add, ENNReal.add_div]; ring
    rcases e : p.look T z with _ | v
    · have hz := laid_none e
      refine (Small.draw (unif S.Dg) (Bad := (· ∈ p.Seen T)) (fun _ _ => mean_le_one _ fun _ => g1 ..)
        (X := fun w => (X w ∧ ¬ p.Hit T w) ∧ ¬ E w) (fun v _ hv => (ih v (ha' v) (hb' v) (tidy.update hz hv) ?_ fun y hy => hg y ?_).mono le_rfl
          fun w _ x => ⟨⟨x.1.1, ?_⟩, le_rfl⟩) (rare (le_self_add.trans size))).mono le_rfl fun w k x => ⟨x, le_of_eq ?_⟩
      · refine le_trans ?_ size
        refine (add_le_add_left (seen_update z v) _).trans (le_of_eq ?_)
        rw [add_assoc]; congr 1; push_cast; ring
      · refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(v, update T z (some v)), ?_, hy⟩
        simp [pub, e]
      · rintro ⟨κ, j, m, h, s⟩
        by_cases c : Hash.commit κ j m (w (κ, j)).2 = z
        · exact x.2 ⟨κ, j, m, c.symm, s⟩
        · rw [update_of_ne c] at h; exact x.1.2 ⟨κ, j, m, h, s⟩
      · have n : p.table T w z = none := (same k x.2).trans e
        simp only [lawWith, mean_bind, ro_none _ n, mean_map]
        exact mean_congr _ fun v _ => by rw [table, laid_update v n]; rfl
    · refine (ih v (ha' v) (hb' v) tidy (le_trans (by gcongr <;> omega) size) fun y hy => hg y ?_).mono le_self_add
        fun w k x => ⟨x.1, le_of_eq ?_⟩
      · refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(v, T), ?_, hy⟩
        simp [pub, e]
      · simp only [lawWith, mean_bind, ro_some _ ((same k x.2).trans e), mean_pure]
end Pub
end RobustTools.Proof.Commit
