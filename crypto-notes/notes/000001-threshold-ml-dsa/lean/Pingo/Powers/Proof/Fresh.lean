import Pingo.Powers.Proof.Struct
/-! One call of the oracles: the chance of a collision or of lucky weights. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
variable {T : Tb G} {x : G.Name} {L : G.Lay} {v : G.View} {z : G.Hash}

theorem mean_tsum {α ι : Type} (p : PMF α) (f : ι → α → ℝ≥0∞) : mean p (fun a => ∑' i, f i a) = ∑' i, mean p (f i) := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm

theorem ind_exists_le {ι : Type} (E : ι → Prop) : ind (∃ i, E i) ≤ ∑' i, ind (E i) := by
  by_cases h : ∃ i, E i
  · obtain ⟨i, hi⟩ := h
    exact (ind_le_one _).trans (le_trans (by exact (ind_pos hi).ge) (ENNReal.le_tsum i))
  · rw [ind_neg h]; exact zero_le

/-- The number of calls in the table. -/
def sz (T : Tb G) : ℝ≥0∞ := ∑' z, ind (T z ≠ none)

theorem sz_empty : sz (fun _ => none : Tb G) = 0 := by simp [sz, ind]

theorem sz_update (T : Tb G) (z : G.Hash) (a : Hash.Ans G z) : sz (update T z (some a)) ≤ sz T + 1 := by
  unfold sz
  calc ∑' y, ind (update T z (some a) y ≠ none) ≤ ∑' y, (ind (T y ≠ none) + if y = z then 1 else 0) :=
        ENNReal.tsum_le_tsum fun y => by
          by_cases e : y = z
          · rw [if_pos e]; exact (ind_le_one _).trans le_add_self
          · rw [update_of_ne e]; exact le_self_add
    _ = _ := by rw [ENNReal.tsum_add, tsum_ite_eq]

theorem sz_ro {r : Hash.Ans G z × Tb G} (hr : r ∈ (ro (Hash.law G) z T).support) : sz r.2 ≤ sz T + 1 := by
  rw [(mem_ro _ hr).1]; exact sz_update ..

theorem names_le_sz (T : Tb G) : ∑' x, ind (T (.name x) ≠ none) ≤ sz T :=
  ENNReal.tsum_comp_le_tsum_of_injective (f := Hash.name) (fun _ _ => Hash.name.inj) fun z => ind (T z ≠ none)

/-- Each view that the table holds, on a name outside `E`, is caught. -/
def Safe (T : Tb G) (E : G.Name → Prop) (I : G.Lay → G.Dg → G.Inputs) : Prop :=
  ∀ x L v, Chain T x L v → ¬ E x → Caught L v.seen (I L v.pid)

/-- The call gave the digest `g`, or names it. -/
def Holds (T : Tb G) (z : G.Hash) (g : G.Dg) : Prop := ∃ a, T z = some a ∧ dig z a = g
def Names (T : Tb G) (z : G.Hash) (g : G.Dg) : Prop := T z ≠ none ∧ ∃ r e, z = .chain r g e

theorem mean_dig (z : G.Hash) (f : G.Dg → ℝ≥0∞) : mean (Hash.law G z) (fun a => f (dig z a)) = mean (unif G.Dg) f := by
  cases z with
  | name x => rfl
  | chain r g e => exact (mean_unif_prod _).trans (mean_congr _ fun a _ => mean_const _ (f a))

theorem mean_old (T : Tb G) : mean (unif G.Dg) (fun g => ind ((∃ z, Holds T z g) ∨ ∃ z, Names T z g)) ≤
    2 * sz T / Fintype.card G.Dg := by
  have one : ∀ (E : G.Hash → G.Dg → Prop), (∀ z g, E z g → T z ≠ none) → (∀ z g g', E z g → E z g' → g = g') →
      mean (unif G.Dg) (fun g => ind (∃ z, E z g)) ≤ sz T / Fintype.card G.Dg := fun E h1 h2 => by
    refine (mean_mono _ fun g _ => ind_exists_le _).trans ?_
    rw [mean_tsum, sz, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun z => ?_
    by_cases h : ∃ g, E z g
    · obtain ⟨g, hg⟩ := h
      rw [ind_pos (h1 z g hg), one_mul, ← unif_apply g, ← mean_ind_eq]
      exact mean_ind_mono _ fun g' _ h' => h2 z _ _ h' hg
    · exact mean_le _ fun g _ => (ind_neg fun k => h ⟨g, k⟩).le.trans zero_le
  refine (mean_ind_or_le _ _ _).trans ?_
  rw [two_mul, ENNReal.add_div]
  refine add_le_add (one _ ?_ ?_) (one _ (fun _ _ h => h.1) ?_)
  · rintro z g ⟨a, h, -⟩; simp [h]
  · rintro z g g' ⟨a, h, rfl⟩ ⟨a', h', rfl⟩; rw [h] at h'; cases h'; rfl
  · rintro z g g' ⟨-, r, e, rfl⟩ ⟨-, r', e', h⟩; exact (Hash.chain.inj h).2.1

/-- The views that a new call adds: the name itself, or one step from a view that the table held. -/
theorem chain_update {a : Hash.Ans G z} (new : ¬ ∃ z', Names T z' (dig z a)) (c : Chain (update T z (some a)) x L v) :
    Chain T x L v ∨ (v.len = 0 ∧ v.now = dig z a) ∨ ∃ (v₀ : G.View) (e : G.Str) (m : G.Msg) (g : G.Dg) (k : G.Coins),
      Chain T x L v₀ ∧ v₀.len < 31 ∧ G.read L (v₀.len + 1) e = some m ∧ g = dig z a ∧
        (⟨z, a⟩ : Σ z, Hash.Ans G z) = ⟨.chain (v₀.len + 1) v₀.now e, (g, k)⟩ ∧ v = v₀.snoc (keep L (v₀.len + 1) m) k g := by
  induction c with
  | @base pid list h1 h2 =>
    by_cases e : Hash.name x = z
    · subst e
      rw [update_self] at h2
      exact .inr (.inl ⟨rfl, (Option.some.inj h2).symm⟩)
    · rw [update_of_ne e] at h2; exact .inl (.base h1 h2)
  | @step v e m g k c lt hm h ih =>
    by_cases e' : Hash.chain (v.len + 1) v.now e = z
    · subst e'
      rw [update_self] at h
      obtain rfl := Option.some.inj h
      rcases ih with c₀ | ⟨z0, z1⟩ | ⟨v₀, e₀, m₀, g₀, k₀, -, -, -, -, h1, rfl⟩
      · exact .inr (.inr ⟨v, e, m, g, k, c₀, lt, hm, rfl, rfl, rfl⟩)
      · have := c.name
        rw [update_of_ne (by simp)] at this
        obtain ⟨list, hp⟩ := c.parse
        rw [eq_of_len_zero z0]
        exact .inr (.inr ⟨⟨v.pid, []⟩, e, m, g, k, .base hp this, by rwa [← eq_of_len_zero z0], by rwa [← eq_of_len_zero z0],
          rfl, by rw [← eq_of_len_zero z0], rfl⟩)
      · have := (Hash.chain.inj (congrArg Sigma.fst h1)).1
        rw [snoc_len] at this
        omega
    · rw [update_of_ne e'] at h
      have old : v.now ≠ dig z a := fun k => new ⟨.chain (v.len + 1) v.now e, by rw [h]; exact Option.some_ne_none _, v.len + 1, e, by rw [k]⟩
      rcases ih with c₀ | ⟨-, z1⟩ | ⟨v₀, e₀, m₀, g₀, k₀, -, -, -, h0, -, rfl⟩
      · exact .inl (.step c₀ lt hm h)
      · exact absurd z1 old
      · exact absurd ((snoc_now ..).trans h0) old

theorem clean_update {a : Hash.Ans G z} (hc : Clean T) (new : ¬ ∃ z', Holds T z' (dig z a)) : Clean (update T z (some a)) := by
  intro z₁ z₂ a₁ a₂ h₁ h₂ e
  by_cases e₁ : z₁ = z <;> by_cases e₂ : z₂ = z
  · rw [e₁, e₂]
  · subst e₁
    rw [update_self] at h₁; rw [update_of_ne e₂] at h₂
    exact absurd ⟨z₂, a₂, h₂, by rw [← e, Option.some.inj h₁]⟩ new
  · subst e₂
    rw [update_self] at h₂; rw [update_of_ne e₁] at h₁
    exact absurd ⟨z₁, a₁, h₁, by rw [e, Option.some.inj h₂]⟩ new
  · rw [update_of_ne e₁] at h₁; rw [update_of_ne e₂] at h₂
    exact hc _ _ _ _ h₁ h₂ e

variable (G) in
/-- The bound on one lucky call. -/
def Rounds : Prop := ∀ (L : G.Lay) (v : G.Seen) (I : G.Inputs) (m : G.Msg), v.length < 31 → Caught L v I →
  mean (unif G.Coins) (fun c => ind (¬ Caught L (v ++ [(keep L (v.length + 1) m, c)]) I)) ≤ 1 / 2 ^ 254

/-- The words of the call leave a view that is not caught. -/
def Lucks (T : Tb G) (E : G.Name → Prop) (I : G.Lay → G.Dg → G.Inputs) : (z : G.Hash) → Hash.Ans G z → Prop
  | .name _, _ => False
  | .chain r g e, a => ∃ x L v m, Chain T x L v ∧ ¬ E x ∧ v.len + 1 = r ∧ v.now = g ∧ v.len < 31 ∧
      G.read L r e = some m ∧ ¬ Caught L (v.seen ++ [(keep L r m, a.2)]) (I L v.pid)

theorem mean_lucky (rr : Rounds G) {E I} (hc : Clean T) (hs : Safe T E I) (z : G.Hash) :
    mean (Hash.law G z) (fun a => ind (Lucks T E I z a)) ≤ 1 / 2 ^ 254 := by
  cases z with
  | name x => exact mean_le _ fun a _ => (ind_neg id).le.trans zero_le
  | chain r g e =>
    refine (mean_unif_prod (fun a : G.Dg × G.Coins => ind (Lucks T E I (.chain r g e) a))).le.trans (mean_le _ fun g' _ => ?_)
    by_cases h : ∃ c, Lucks T E I (.chain r g e) (g', c)
    · obtain ⟨-, x, L, v, m, c, n, rfl, rfl, lt, hm, -⟩ := h
      have := rr L v.seen (I L v.pid) m (by rwa [seen_length]) (hs x L v c n)
      rw [seen_length] at this
      refine le_trans (mean_ind_mono _ ?_) this
      rintro k - ⟨x', L', v', m', c', -, -, e1, -, hm', h⟩
      obtain ⟨-, rfl, rfl⟩ := c'.unique hc c e1
      rw [hm] at hm'; cases hm'
      exact h
    · exact mean_le _ fun c _ => (ind_neg fun k => h ⟨c, k⟩).le.trans zero_le

/-- One call leaves the table clean and safe, but for a collision, a named digest or lucky weights. -/
theorem fresh_call (rr : Rounds G) {E I} (hc : Clean T) (hs : Safe T E I) (z : G.Hash) :
    mean (ro (Hash.law G) z T) (fun r => ind ¬ (Clean r.2 ∧ Safe r.2 E I)) ≤
      1 / 2 ^ 254 + 2 * sz T / Fintype.card G.Dg := by
  cases h : T z with
  | some a => rw [ro_some _ h, mean_pure, ind_neg fun k => k ⟨hc, hs⟩]; exact zero_le
  | none =>
    rw [ro_none _ h, mean_map]
    refine le_trans (mean_ind_mono _ (E' := fun a => Lucks T E I z a ∨
      ((∃ z', Holds T z' (dig z a)) ∨ ∃ z', Names T z' (dig z a))) fun a _ bad => ?_) ((mean_ind_or_le _ _ _).trans
        (add_le_add (mean_lucky rr hc hs z) ((mean_dig z fun g => ind _).le.trans (mean_old T))))
    by_contra n
    simp only [not_or] at n
    refine bad ⟨clean_update hc n.2.1, fun x L v c ne => ?_⟩
    rcases chain_update n.2.2 c with c₀ | ⟨z0, -⟩ | ⟨v₀, e, m, g, k, c₀, lt, hm, -, h1, rfl⟩
    · exact hs x L v c₀ ne
    · exact fun k => absurd k (by rw [seen_length]; omega)
    · cases h1
      by_contra f
      exact n.1 ⟨x, L, v₀, m, c₀, ne, rfl, rfl, lt, hm, by rwa [snoc_seen] at f⟩

end Pingo.Powers.Proof
