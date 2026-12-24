import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.TossEarly
-- A copy of `MoulinUnaided.Proof.EngineWire.TossBind`, cut to what is used here, with no constant changed.
/-! # Commitments bind -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses
open Common Common.Channels Classical Function Finset
open scoped ENNReal
variable {P : Plan} {z : State P} {s : P.S} {j : P.Id} {k : P.κ} {t : ℕ}

/-- No two entries share a fingerprint, none meets a late commitment, and each settled toss stands at its total. -/
structure Good (z : State P) : Prop where
  uniq : ∀ s j r r' y y', z.com (s, j, r) = some y → z.com (s, j, r') = some y' → y.1 = y'.1 → y = y'
  pend : ∀ s j c, z.vowed (s, j) = some (c, none) → j ∈ P.late s ∧ z.done s = none ∧ ∀ r y, z.com (s, j, r) = some y → y.1 ≠ c.1
  shut : ∀ s, z.done s ≠ none → ∀ j ∈ P.late s, z.vowed (s, j) ≠ none
  fixd : ∀ s k v u, z.done s = some (k, v, u) →
    z.toss (s, z.sum s k) = some v ∧ if P.seeded s then z.crs (z.sum s k) = some u else u = default
  shown : ∀ p, z.opened p ≠ none → ∃ c r, z.vowed p = some (c, some r)
theorem extract_of (h : ∀ r r' y y', z.com (s, j, r) = some y → z.com (s, j, r') = some y' → y.1 = y'.1 → y = y') {r y}
    (e : z.com (s, j, r) = some y) (f : y.1 = (P.list s k j).1) : extract z s k j = P.enc.symm ((P.list s k j).2 - y.2) := by
  have ex : ∃ y : P.Fp × P.W, (∃ r, z.com (s, j, r) = some y) ∧ y.1 = (P.list s k j).1 := ⟨y, ⟨r, e⟩, f⟩
  obtain ⟨⟨r', e'⟩, f'⟩ := ex.choose_spec
  rw [extract, dif_pos ex, h r' r _ y e' e (f'.trans f.symm)]
theorem extract_congr {z' : State P} (h : ∀ r y, y.1 = (P.list s k j).1 → (z'.com (s, j, r) = some y ↔ z.com (s, j, r) = some y)) :
    extract z' s k j = extract z s k j := by
  have gen (p q : P.Fp × P.W → Prop) (i i') (e : p = q) (f : P.Fp × P.W → P.M) :
      @dite _ (∃ y, p y) i (fun h => f h.choose) (fun _ => 0) = @dite _ (∃ y, q y) i' (fun h => f h.choose) fun _ => 0 := by
    subst e; congr
  exact gen _ _ _ _ (funext fun y => propext (and_congr_left fun f => exists_congr fun r => h r y f)) fun y => P.enc.symm ((P.list s k j).2 - y.2)
/-- The fingerprints that a new entry must miss. -/
def Seen (z : State P) (s : P.S) (j : P.Id) : Set P.Fp := {f | (∃ r y, z.com (s, j, r) = some y ∧ y.1 = f) ∨
  (∃ c, z.vowed (s, j) = some (c, none) ∧ c.1 = f) ∨ ∃ k v, z.done s = some (k, v) ∧ (P.list s k j).1 = f}
theorem encard_seen (ht : sz z.com + 1 ≤ t) : (Seen z s j).encard ≤ (2 * t : ℕ) := by
  have h1 : {f | ∃ r y, z.com (s, j, r) = some y ∧ y.1 = f}.encard ≤ sz z.com :=
    (Set.encard_le_encard (t := (fun x => ((z.com x).getD (default, 0)).1) '' {x | z.com x ≠ none}) fun f hf => by
      obtain ⟨r, y, e, h⟩ := hf
      exact ⟨(s, j, r), by simp [e], by simp [e, h]⟩).trans (Set.encard_image_le ..)
  have h2 : {f | ∃ c, z.vowed (s, j) = some (c, none) ∧ c.1 = f}.encard ≤ 1 := Set.encard_le_one_iff.2 fun a b ⟨c, e, h⟩ ⟨c', e', h'⟩ => by
    cases e.symm.trans e'; exact h.symm.trans h'
  have h3 : {f | ∃ k v, z.done s = some (k, v) ∧ (P.list s k j).1 = f}.encard ≤ 1 := Set.encard_le_one_iff.2
    fun a b ⟨c, v, e, h⟩ ⟨c', v', e', h'⟩ => by cases e.symm.trans e'; exact h.symm.trans h'
  refine ((Set.encard_union_le ..).trans (add_le_add h1 ((Set.encard_union_le ..).trans (add_le_add h2 h3)))).trans ?_
  rw [← add_assoc, two_mul, Nat.cast_add]
  exact add_le_add ht (le_add_self.trans ht)
/-- The chance that a new fingerprint was seen. -/
def phi (P : Plan) (t : ℕ) : ℝ≥0∞ := 2 * t / Fintype.card P.Fp
theorem mean_seen (ht : sz z.com + 1 ≤ t) : mean (unif (P.Fp × P.W)) (fun y => ind (y.1 ∈ Seen z s j)) ≤ phi P t := by
  rw [mean_unif_prod]
  simp only [mean_const]
  exact (mean_unif_set _ _ (encard_seen ht)).trans_eq (by rw [phi]; push_cast; rfl)
theorem com_cases [DecidableEq (P.S × P.Id × P.Rnd)] {r y x y'} (h : update z.com (s, j, r) (some y) x = some y') :
    x = (s, j, r) ∧ y' = y ∨ x ≠ (s, j, r) ∧ z.com x = some y' := by
  by_cases e : x = (s, j, r)
  · subst e; rw [update_self] at h; cases h; exact .inl ⟨rfl, rfl⟩
  · rw [update_of_ne e] at h; exact .inr ⟨e, h⟩
theorem Good.add (h : Good z) {r y} (fresh : z.com (s, j, r) = none) (miss : y.1 ∉ Seen z s j) :
    Good { z with com := update z.com (s, j, r) (some y) } := by
  refine ⟨fun s' j' r₁ r₂ y₁ y₂ e₁ e₂ f => ?_, fun s' j' c e => ⟨(h.pend _ _ c e).1, (h.pend _ _ c e).2.1, fun r' y' e' => ?_⟩, h.shut,
    fun s' k v u e => ?_, h.shown⟩
  · rcases com_cases e₁ with ⟨a, rfl⟩ | ⟨-, a⟩ <;> rcases com_cases e₂ with ⟨b, rfl⟩ | ⟨-, b⟩
    · rfl
    · cases a; exact absurd (.inl ⟨_, _, b, f.symm⟩) miss
    · cases b; exact absurd (.inl ⟨_, _, a, f⟩) miss
    · exact h.uniq _ _ _ _ _ _ a b f
  · rcases com_cases e' with ⟨a, rfl⟩ | ⟨-, a⟩
    · cases a; exact fun f => miss (.inr (.inl ⟨c, e, f.symm⟩))
    · exact (h.pend _ _ c e).2.2 _ _ a
  · rw [show State.sum { z with com := update z.com (s, j, r) (some y) } s' k = z.sum s' k from sum_congr rfl fun i _ =>
      extract_congr fun r' y' f => ⟨fun a => ?_, fun a => ?_⟩]
    · exact h.fixd _ _ _ _ e
    · rcases com_cases a with ⟨b, b'⟩ | ⟨-, b⟩
      · cases b; exact absurd (.inr (.inr ⟨k, _, e, (b' ▸ f).symm⟩)) miss
      · exact b
    · exact (update_of_ne (fun c => by rw [c, fresh] at a; cases a) ..).trans a
theorem bad_com (h : Good z) (ht : sz z.com + 1 ≤ t) (s j r) : mean (hash (.commit s j r) z) (fun y => ind (¬ Good y.2)) ≤ phi P t := by
  rw [hash, mean_map]
  cases e : z.com (s, j, r) with
  | some y => rw [value_some_t e, mean_pure, ind_neg (not_not.2 h)]; exact zero_le
  | none =>
    rw [value_none_t e, mean_map]
    exact (mean_ind_mono _ fun y _ b => by_contra fun m => b (h.add e m)).trans (mean_seen ht)
theorem Good.tables (h : Good z) {T U} (hT : ∀ x v, z.toss x = some v → T x = some v) (hU : ∀ x v, z.crs x = some v → U x = some v) :
    Good { z with toss := T, crs := U } := ⟨h.uniq, h.pend, h.shut, fun s k v u e => by
  obtain ⟨a, b⟩ := h.fixd s k v u e
  refine ⟨hT _ _ a, ?_⟩
  split_ifs at b ⊢
  exacts [hU _ _ b, b], h.shown⟩
theorem Good.expand (h : Good z) {m y} (hy : y ∈ (expand s m z).support) : Good y.2 := by
  obtain ⟨a, -, b, c⟩ := mem_expand hy
  rw [a]; exact h.tables b c
theorem Good.vowed (h : Good z) {c o} (new : z.vowed (s, j) = none) (ok : o = none → j ∈ P.late s ∧ z.done s = none ∧ ∀ r y, z.com (s, j, r) = some y → y.1 ≠ c.1) :
    Good { z with vowed := update z.vowed (s, j) (some (c, o)) } := by
  refine ⟨h.uniq, fun s' j' c' e => ?_, fun s' d j' l => ?_, h.fixd, fun p x => ?_⟩
  · by_cases a : (s', j') = (s, j)
    · cases a; dsimp only at e; rw [update_self] at e; cases e; exact ok rfl
    · exact h.pend _ _ _ ((update_of_ne a ..).symm.trans e)
  · by_cases a : (s', j') = (s, j)
    · cases a; simp
    · exact (update_of_ne a ..).trans_ne (h.shut s' d j' l)
  · obtain ⟨c', r, e⟩ := h.shown p x
    exact ⟨c', r, (update_of_ne (fun a => by rw [a, new] at e; cases e) ..).trans e⟩
theorem bad_total (h : Good z) {r} (l : List P.Id) (m) (ht : sz z.com + l.length ≤ t) : mean (total s k r l m z)
    (fun y => ind (¬ (Good y.2 ∧ ∀ m' ∈ y.1, m' = m + (l.map (extract y.2 s k)).sum))) ≤ l.length * phi P t := by
  induction l generalizing m z with
  | nil => rw [total, mean_pure, ind_neg (not_not.2 ⟨h, fun m' e => by cases e; simp⟩)]; exact zero_le
  | cons j l ih =>
    have len : ((j :: l).length : ℕ∞) = 1 + l.length := by rw [List.length_cons]; push_cast; rw [add_comm]
    rw [total, mean_bind]
    refine (mean_le_add_bad _ (B := fun y => ¬ Good y.2) (g' := fun _ => l.length * phi P t) (fun _ => mean_ind_le_one ..)
      fun a ha g => ?_).trans ?_
    swap
    · rw [mean_const, List.length_cons]; push_cast; rw [add_mul, one_mul]
      exact add_le_add_right (bad_com h (le_trans (by rw [len, ← add_assoc]; exact le_self_add) ht) ..) _
    dsimp only
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    split_ifs with f
    · refine (mean_ind_mono _ fun y hy => mt fun ⟨g, e⟩ => ⟨g, fun m' hm => ?_⟩).trans (ih (not_not.1 g) _
        (le_trans (by rw [len, ← add_assoc]; exact add_le_add_left (sz_value hb) _) ht))
      rw [e m' hm, List.map_cons, List.sum_cons, add_assoc, extract_of (g.uniq s j)
        ((mem_total hy).2.2 (s, j, r j) b.1 (by dsimp only; rw [(mem_value_t hb).1, update_self])) f]
    · rw [mean_pure, ind_neg (not_not.2 ⟨not_not.1 g, nofun⟩)]; exact zero_le
theorem Good.opens (h : Good z) {c} (e : z.vowed (s, j) = some (c, none)) (k r pad) : Good (z.opens s j k c r pad) := by
  obtain ⟨l, d, miss⟩ := h.pend _ _ _ e
  refine ⟨fun s' j' r₁ r₂ y₁ y₂ e₁ e₂ f => ?_, fun s' j' c' e' => ?_, fun s' d j' l => ?_, fun s' k v u e => ?_, fun p x => ?_⟩
  · rcases com_cases e₁ with ⟨a, rfl⟩ | ⟨-, a⟩ <;> rcases com_cases e₂ with ⟨b, rfl⟩ | ⟨-, b⟩
    · rfl
    · cases a; exact absurd f.symm (miss _ _ b)
    · cases b; exact absurd f (miss _ _ a)
    · exact h.uniq _ _ _ _ _ _ a b f
  · by_cases a : (s', j') = (s, j)
    · cases a; simp [State.opens, State.set] at e'
    · obtain ⟨h1, h2, h3⟩ := h.pend _ _ _ ((update_of_ne a ..).symm.trans e')
      refine ⟨h1, h2, fun r' y' b => ?_⟩
      rcases com_cases b with ⟨b, -⟩ | ⟨-, b⟩
      · cases b; exact absurd rfl a
      · exact h3 _ _ b
  · by_cases a : (s', j') = (s, j)
    · cases a; simp [State.opens, State.set]
    · exact (update_of_ne a ..).trans_ne (h.shut s' d j' l)
  · have ne : s' ≠ s := fun c => by subst c; cases d.symm.trans e
    rw [show State.sum (z.opens s j _ c r pad) s' k = z.sum s' k from sum_congr rfl fun i _ => extract_congr fun r' y' f => by
      simp only [State.opens, State.set]; rw [update_of_ne fun c => ne (by cases c; rfl)]]
    exact h.fixd _ _ _ _ e
  · by_cases a : p = (s, j)
    · subst a; exact ⟨c, r, update_self ..⟩
    · obtain ⟨c', r', e'⟩ := h.shown p fun y => x ((update_of_ne a ..).trans y)
      exact ⟨c', r', (update_of_ne a ..).trans e'⟩
/-- All entries of `G`. -/
def size (z : State P) : ℕ∞ := sz z.com + (sz z.toss + sz z.crs)
theorem sum_opens (h : Good z) {c} (e : z.vowed (s, j) = some (c, none)) {r pad} (l : Last (z.opens s j k c r pad) s k) :
    (z.opens s j k c r pad).sum s k = P.enc.symm (c.2 - pad) + ∑ i ∈ (P.who s).erase j, extract z s k i := by
  have late := (h.pend _ _ _ e).1
  have hc : P.list s k j = c := by simpa [State.opens, State.set] using (l j late).2.symm
  rw [State.sum, ← add_sum_erase _ _ (P.among s late), extract_of ((h.opens e k r pad).uniq s j) (r := r) (y := (c.1, pad))
    (update_self ..) (by rw [hc]), hc]
  refine congrArg _ (sum_congr rfl fun i hi => extract_congr fun r' y _ => ?_)
  simp only [State.opens, State.set]; rw [update_of_ne fun c => (mem_erase.1 hi).1 (by cases c; rfl)]
theorem Good.settle (h : Good z) (l : Last z s k)
    (f₁ : z.toss (s, z.sum s k) = none) (f₂ : z.crs (z.sum s k) = none) (v u) :
    Good { z with toss := update z.toss (s, z.sum s k) (some v), crs := if P.seeded s then update z.crs (z.sum s k) (some u) else z.crs
                  done := update z.done s (some (k, v, if P.seeded s then u else default)) } := by
  refine ⟨h.uniq, fun s' j c e => ?_, fun s' d' j l' => ?_, fun s' k' v' u' e => ?_, h.shown⟩
  · obtain ⟨a, b, c'⟩ := h.pend _ _ _ e
    refine ⟨a, (update_of_ne (fun x => ?_) ..).trans b, c'⟩
    subst x
    obtain ⟨c₁, r, e'⟩ := h.shown (s', j) (by rw [(l j a).1]; nofun)
    cases e'.symm.trans e
  · by_cases a : s' = s
    · subst a; intro x; have := (l j l').2; rw [show z.vowed (s', j) = none from x] at this; cases this
    · exact h.shut s' (fun x => d' ((update_of_ne a ..).trans x)) j l'
  · by_cases a : s' = s
    · subst a
      dsimp only at e; rw [update_self] at e; cases e
      refine ⟨update_self .., ?_⟩
      show if P.seeded s' then (if P.seeded s' then update z.crs (z.sum s' k) (some u) else z.crs) (z.sum s' k) =
        some (if P.seeded s' then u else default) else (if P.seeded s' then u else default) = default
      split_ifs
      exacts [update_self .., rfl]
    · obtain ⟨h1, h2⟩ := h.fixd s' k' v' u' ((update_of_ne a ..).symm.trans e)
      refine ⟨(update_of_ne (fun x => a (congrArg Prod.fst x)) ..).trans h1, ?_⟩
      show if P.seeded s' then (if P.seeded s then update z.crs (z.sum s k) (some u) else z.crs) (z.sum s' k') = some u' else u' = default
      split_ifs at h2 ⊢
      exacts [(update_of_ne (fun x => by rw [x, f₂] at h2; cases h2) ..).trans h2, h2, h2]
theorem step_reveal (h : Good z) (ht : size z ≤ t) {c} (e : z.vowed (s, j) = some (c, none)) :
    Coupled (fun a b => a = b ∧ Good a.2) 1 (t / Fintype.card P.M) (hostB (.reveal s j k) z) (host false (.reveal s j k) z) := by
  intro F F' h1 hF
  simp only [hostB, host, e, opening_eq, mean_bind, mean_map, one_mul]
  rw [show ∀ g : P.V → P.U → P.Rnd → P.W → ℝ≥0∞, (mean P.μ fun v => mean P.ν fun u => mean (unif _) fun r => mean (unif _) (g v u r)) =
    mean (unif _) fun r => mean (unif _) fun pad => mean P.μ fun v => mean P.ν fun u => g v u r pad from fun g => by
      refine (mean_congr _ fun v _ => (mean_comm ..).trans (mean_congr _ fun r _ => mean_comm ..)).trans ?_
      exact (mean_comm ..).trans (mean_congr _ fun r _ => mean_comm ..), ← mean_add_const]
  refine mean_mono _ fun r _ => ?_
  by_cases l : Last (z.opens s j k c r 0) s k
  swap
  · refine le_trans (mean_mono _ fun pad _ => ?_) le_self_add
    rw [if_neg (by exact l), mean_pure]
    simp only [if_neg (show ¬ Last (z.opens s j k c r pad) s k from l), mean_const]
    exact hF _ _ ⟨rfl, h.opens e ..⟩
  let m (pad : P.W) := P.enc.symm (c.2 - pad) + ∑ i ∈ (P.who s).erase j, extract z s k i
  have inj : Injective m := fun a b x => sub_right_injective (P.enc.symm.injective (add_right_cancel x))
  refine (mean_le_add_bad _ (B := fun pad => pad ∈ {pad | z.toss (s, m pad) ≠ none} ∪ {pad | z.crs (m pad) ≠ none})
    (fun _ => mean_le_one _ h1) fun pad _ fresh => ?_).trans (add_le_add_right ((mean_unif_set _ t ?_).trans_eq ?_) _)
  · have l' : Last (z.opens s j k c r pad) s k := l
    have g := h.opens e k r pad
    have f₁ : (z.opens s j k c r pad).toss (s, (z.opens s j k c r pad).sum s k) = none := by
      rw [sum_opens h e l']; exact not_not.1 fun x => fresh (.inl x)
    have f₂ : (z.opens s j k c r pad).crs ((z.opens s j k c r pad).sum s k) = none := by
      rw [sum_opens h e l']; exact not_not.1 fun x => fresh (.inr x)
    have := g.settle l' f₁ f₂
    generalize z.opens s j k c r pad = z' at *
    simp only [if_pos l', mean_map, expand, hash, mean_bind, value_none_t f₁]
    refine mean_mono _ fun v _ => ?_
    split_ifs with sd
    · simp only [mean_map, value_none_t f₂]
      exact mean_mono _ fun u _ => hF _ _ ⟨rfl, by have := this v u; simp only [if_pos sd] at this; exact this⟩
    · rw [mean_pure, mean_const]
      exact hF _ _ ⟨rfl, by have := this v default; simp only [if_neg sd] at this; exact this⟩
  · refine (Set.encard_union_le ..).trans ((add_le_add ?_ ?_).trans (le_add_self.trans ht))
    · exact Set.encard_le_encard_of_injOn (f := fun p => (s, m p)) (fun _ x => x) fun _ _ _ _ x => inj (Prod.ext_iff.1 x).2
    · exact Set.encard_le_encard_of_injOn (f := m) (fun _ x => x) inj.injOn
  · rw [Fintype.card_congr P.enc]
theorem expand_done (h : Good z) {v} (e : z.done s = some (k, v)) : expand s (z.sum s k) z = .pure (some v, z) := by
  obtain ⟨a, b⟩ := h.fixd s k v.1 v.2 e
  simp only [expand, hash, value_some_t a, PMF.pure_map, PMF.pure_bind]
  split_ifs at b ⊢
  · rw [value_some_t b, PMF.pure_map, PMF.pure_map]
  · rw [← b]
theorem coupled_self {α : Type} {p : PMF α} {Q : α → Prop} (h : ∀ a ∈ p.support, Q a) : Coupled (fun a b => a = b ∧ Q a) 1 0 p p :=
  coupled_of_bad ((mean_ind_eq_zero ..).2 fun a ha => not_not.2 (h a ha)).le
theorem step_read (h : Good z) (ht : sz z.com + P.N ≤ t) (r) :
    Coupled (fun a b => a = b ∧ Good a.2) 1 (P.N * phi P t) (hostB (.read s k r) z) (host false (.read s k r) z) := by
  have len : (((P.who s).sort (· ≤ ·)).length : ℕ∞) ≤ P.N := Nat.cast_le.2 (length_who s)
  refine (Coupled.bind (k₂ := 1) (ε₂ := 0) (coupled_of_bad (bad_total (s := s) (k := k) (r := r) h _ 0
    ((add_le_add_right len _).trans ht))) ?_).mono (fun _ _ => id) (mul_one _).le ?_
  swap
  · rw [add_zero]; gcongr; exact_mod_cast length_who s
  rintro ⟨o, y⟩ _ ⟨rfl, g, hm⟩
  rcases o with _ | m
  · exact .pure ⟨rfl, g⟩
  have hm : m = y.sum s k := by rw [hm m rfl, zero_add, State.sum, ← sum_map_toList]; exact ((sort_perm_toList ..).map _).sum_eq
  rcases e : y.done s with _ | ⟨k', v⟩
  · exact coupled_self fun a ha => g.expand ha
  · dsimp only [Option.elim]
    split_ifs with c
    · subst c; rw [hm, expand_done g e]; exact .pure ⟨rfl, g⟩
    · exact coupled_self fun a ha => g.expand ha
end MoulinUnaided.EngineWire.Tosses
