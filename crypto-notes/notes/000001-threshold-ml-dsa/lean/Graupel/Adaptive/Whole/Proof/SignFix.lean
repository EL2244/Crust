import Graupel.Adaptive.Whole.Proof.SignEarly
open Common.Hop
/-! # Graupel under adaptive corruption: masks that are fixed when their strings are shown

The private masks of an attempt are uniform, and their sum is known from the reply to seal. One signer whose mask is not
yet fixed comes last, and its mask is solved from the others. -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof Graupel.Proof.Sign
open Common.Hop.Key (avg_bind' avg_mono avg_add avg_redraw)
open scoped ENNReal

section
variable {Q α σ τ γ W I Y : Type} {R : Q → Type}
/-- A host that reads a table drawn from w and fitted to the states, against a host with no table. Each call costs δ. -/
theorem mean_le_val (w : PMF W) {h : W → (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (Rel : σ → τ → γ → Prop) (fit : σ → τ → γ → W → W) (δ : ℝ≥0∞)
    (one : ∀ a s, fin a s ≤ 1) (last : ∀ a s t d, Rel s t d → fin a s ≤ fin' a t)
    (step : ∀ x s t d (F : W → R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t d → (∀ U r, F U r ≤ 1) →
      (∀ r s' t' d', Rel s' t' d' → avg w (fun U => F (fit s' t' d' U) (r, s')) ≤ F' (r, t')) →
      avg w (fun U => avg (h (fit s t d U) x s) (F (fit s t d U))) ≤ avg (h' x t) F' + δ) (p : Prog Q R α) :
    ∀ (n : ℕ) s t d, Law.Calls (fun _ => true) p n → Rel s t d →
      avg w (fun U => val (h (fit s t d U)) fin p s) ≤ val h' fin' p t + n * δ := by
  induction p with
  | ret a => intro n s t d _ r; simp only [val_ret, avg_const]; exact le_add_right (last a s t d r)
  | draw q k ih =>
    intro n s t d c r; simp only [val_draw]
    rw [mean_swap, ← avg_const q (n * δ), ← avg_add]
    exact avg_le_avg fun b hb => ih b n s t d (c b hb) r
  | ask x k ih =>
    intro n s t d c r; simp only [val_ask]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel c.1).symm⟩
    refine (step x s t d (fun U r => val (h U) fin (k r.1) r.2) (fun r => val h' fin' (k r.1) r.2 + m * δ) r
      (fun _ _ => mean_le_one _ fun _ => one ..) fun y s' t' d' r' => ih y m s' t' d' (c.2 y) r').trans_eq ?_
    rw [avg_add, avg_const, Nat.cast_succ, add_mul, one_mul, add_assoc]
/-- One value of a uniform function may be drawn again, through a bijection that reads the function. -/
theorem avg_again [Fintype I] [Fintype Y] [Nonempty Y] [Fintype (I → Y)] {dec : DecidableEq I} (i : I) (e : (I → Y) → Y ≃ Y)
    (F : (I → Y) → ℝ≥0∞) : avg (unif (I → Y)) F = avg (unif Y) fun y => avg (unif (I → Y)) fun U => F (update U i (e U y)) := by
  obtain rfl : dec = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  rw [Lock.unif_same _ Pi.instFintype, avg_redraw i, mean_swap, mean_swap (unif Y)]
  exact congrArg _ (funext fun U => (mean_unif_equiv (e U) fun y => F (update U i y)).symm)
end

/-- The private masks. Only the points (h, h) are read. -/
abbrev Masks := Handle × Handle → Fine
/-- The point of the mask of party j in the attempt τ. -/
abbrev own (τ : Name) (j : Party) : Handle × Handle := ((τ, j), τ, j)
/-- The fixed mask, or the one in U. -/
def free (L : Late) (U : Masks) (τ : Name) (j : Party) : Fine := ((L.fixed τ j).map (·.2)).getD (U (own τ j))
/-- The masks fitted to the state: the mask of the last signer d τ makes the masks add up to the reply less zs τ. -/
def fitted (zs : Name → Fine) (L : Late) (d : Name → Party) (U : Masks) (i : Handle × Handle) : Fine :=
  match L.sealed i.1.1 with
  | some (H, Z) => if i.1.2 = d i.1.1 ∧ L.fixed i.1.1 i.1.2 = none then Z - zs i.1.1 - ∑ k ∈ H.erase i.1.2, free L U i.1.1 k
      else free L U i.1.1 i.1.2
  | none => free L U i.1.1 i.1.2
/-- The list of shown names matches the fixed strings, and d τ is a signer whose mask is fixed last. -/
structure Led (l : List (Handle × Key)) (L : Late) (d : Name → Party) : Prop where
  lists : ∀ h n, (h, n) ∈ l ↔ (L.fixed h.1 h.2).map (·.1) = some n
  lead : ∀ τ H Z, L.sealed τ = some (H, Z) → d τ ∈ H ∧ (L.fixed τ (d τ) ≠ none → ∀ k ∈ H, L.fixed τ k ≠ none)
  empty : ∀ τ, L.sealed τ = none → ∀ j, L.fixed τ j = none
/-- L' fixes more strings of the attempt τ than L, for parties in J alone. -/
def Grows (L L' : Late) (τ : Name) (J : Party → Prop) : Prop := L' = { L with fixed := L'.fixed } ∧
  ∀ υ k, L'.fixed υ k = L.fixed υ k ∨ υ = τ ∧ J k ∧ L.fixed υ k = none
/-- The state with the string n and the mask m of party j. -/
abbrev Late.put (L : Late) (τ : Name) (j : Party) (n : Key) (m : Fine) : Late :=
  { L with fixed := update L.fixed τ (update (L.fixed τ) j (some (n, m))) }
theorem put_fixed (L : Late) (τ j n m υ k) : (L.put τ j n m).fixed υ k = if υ = τ ∧ k = j then some (n, m) else L.fixed υ k := by
  by_cases a : υ = τ
  · subst a
    by_cases b : k = j
    · subst b; simp
    · simp [b]
  · simp [a]
theorem free_put (L : Late) (U : Masks) (τ j n m υ k) :
    free (L.put τ j n m) U υ k = if υ = τ ∧ k = j then m else free L U υ k := by
  rw [free, put_fixed]; split <;> rfl
theorem free_update {L : Late} (U : Masks) {τ j} (e : L.fixed τ j = none) (m υ k) :
    free L (update U (own τ j) m) υ k = if υ = τ ∧ k = j then m else free L U υ k := by
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; rw [free, e, update_self]; rfl
  · rename_i h; rw [free, free, update_of_ne fun q => h (by cases q; exact ⟨rfl, rfl⟩)]
/-- The law of a name when it is shown. -/
def shows (h : Handle) (l : List (Handle × Key)) : PMF (Key × List (Handle × Key)) := match l.find? (·.1 = h) with
  | some p => .pure (p.2, l)
  | none => (unif Key).map fun n => (n, l ++ [(h, n)])
variable {zs : Name → Fine} {L : Late} {l : List (Handle × Key)} {d : Name → Party} {τ : Name} {H : Finset Party} {Z : Fine}
theorem Led.put (g : Led l L d) (sealed : L.sealed τ = some (H, Z)) {j} (e : L.fixed τ j = none) (n m) {i : Party} (i1 : i ∈ H)
    (i2 : i = j ∨ L.fixed τ i ≠ none → ∀ k ∈ H.erase j, L.fixed τ k ≠ none) :
    Led (l ++ [((τ, j), n)]) (L.put τ j n m) (update d τ i) := by
  refine ⟨fun ⟨υ, k⟩ n' => ?_, fun υ H' Z' s => ?_, fun υ s k => ?_⟩
  · rw [List.mem_append, g.lists, put_fixed]
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp [e, eq_comm]
    · rename_i h; simp only [List.mem_singleton, Prod.mk.injEq, or_iff_left_iff_imp]; exact fun q => (h q.1).elim
  · by_cases a : υ = τ
    · subst a
      obtain ⟨rfl, rfl⟩ : H = H' ∧ Z = Z' := by simpa using sealed.symm.trans s
      rw [update_self]
      refine ⟨i1, fun f k m => ?_⟩
      rw [put_fixed] at f ⊢
      split; · nofun
      rename_i h
      refine i2 ?_ k (mem_erase.2 ⟨fun q => h ⟨rfl, q⟩, m⟩)
      by_cases b : i = j
      exacts [.inl b, .inr (by rwa [if_neg fun q => b q.2] at f)]
    · simpa only [update_of_ne a, put_fixed, a, false_and, if_false] using g.lead υ H' Z' s
  · rw [put_fixed, if_neg fun q => by rw [q.1, sealed] at s; cases s]; exact g.empty υ s k
theorem grows_put {j} (e : L.fixed τ j = none) (n m) : Grows L (L.put τ j n m) τ (· = j) := ⟨rfl, fun υ k => by
  rw [put_fixed]; split
  · rename_i h; exact .inr ⟨h.1, h.2, h.1 ▸ h.2 ▸ e⟩
  · exact .inl rfl⟩
/-- Tables that agree on the other attempts, and at each point of the attempt τ, are equal. -/
theorem fitted_ext {L' d' U U'} (sealed : L'.sealed = L.sealed) (off : ∀ υ, υ ≠ τ → d' υ = d υ ∧ L'.fixed υ = L.fixed υ ∧
    ∀ k, U' (own υ k) = U (own υ k)) (near : ∀ k x, fitted zs L' d' U' ((τ, k), x) = fitted zs L d U ((τ, k), x)) :
    fitted zs L' d' U' = fitted zs L d U := funext fun ⟨⟨υ, k⟩, x⟩ => by
  by_cases a : υ = τ
  · exact a ▸ near k x
  · obtain ⟨a, b, c⟩ := off υ a
    simp only [fitted, free, sealed, a, b, c]
theorem fitted_at (sealed : L.sealed τ = some (H, Z)) (U k x) : fitted zs L d U ((τ, k), x) =
    if k = d τ ∧ L.fixed τ k = none then Z - zs τ - ∑ i ∈ H.erase k, free L U τ i else free L U τ k := by
  simp only [fitted, sealed]
theorem fix_step (g : Led l L d) (sealed : L.sealed τ = some (H, Z)) {j} (m : j ∈ H)
    (solve : (∀ k ∈ H.erase j, L.fixed τ k ≠ none) → L.z τ = zs τ) (F : Masks → Key × List (Handle × Key) → ℝ≥0∞) (F' : Late → ℝ≥0∞)
    (h : ∀ L' l' d' n, Led l' L' d' → Grows L L' τ (· = j) → (L'.fixed τ j).map (·.1) = some n →
      avg (unif Masks) (fun U => F (fitted zs L' d' U) (n, l')) ≤ F' L') :
    avg (unif Masks) (fun U => avg (shows (τ, j) l) (F (fitted zs L d U))) ≤ avg (L.fix τ H Z j) F' := by
  rcases e : L.fixed τ j with _ | p
  swap
  · have here : ((τ, j), p.1) ∈ l := (g.lists ..).2 (congrArg (Option.map _) e)
    obtain ⟨q, f⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun q : Handle × Key => decide (q.1 = (τ, j)))).2 ⟨_, here, by simp⟩)
    have q1 : q.1 = (τ, j) := of_decide_eq_true (List.find?_some (p := fun q : Handle × Key => decide (q.1 = (τ, j))) f)
    simp only [shows, f, avg_pure, Late.fix, e, Option.isSome_some, if_true]
    exact (h L l d _ g ⟨rfl, fun _ _ => .inl rfl⟩ ((g.lists (τ, j) _).1 (q1 ▸ List.mem_of_find?_eq_some f))).trans_eq
      (avg_pure ..).symm
  have gone : l.find? (·.1 = (τ, j)) = none := List.find?_eq_none.2 fun q hq i => by
    have := (g.lists q.1 q.2).1 hq
    rw [of_decide_eq_true i, e] at this; cases this
  obtain ⟨d1, d2⟩ := g.lead τ H Z sealed
  have put (n m) : ((L.put τ j n m).fixed τ j).map (·.1) = some n := by rw [put_fixed, if_pos ⟨rfl, rfl⟩]; rfl
  have off (n m i U U') (u : ∀ υ, υ ≠ τ → ∀ k, U' (own υ k) = U (own υ k)) (υ) (a : υ ≠ τ) :
      update d τ i υ = d υ ∧ (L.put τ j n m).fixed υ = L.fixed υ ∧ ∀ k, (U' : Masks) (own υ k) = (U : Masks) (own υ k) :=
    ⟨update_of_ne a .., update_of_ne a .., u υ a⟩
  have far (U : Masks) (i y υ) (a : υ ≠ τ) (k) : U (own υ k) = update U (own τ i) y (own υ k) :=
    (update_of_ne (fun q => a (by cases q; rfl)) ..).symm
  simp only [shows, gone, avg_push, Late.fix, e, Option.isSome_none, Bool.false_eq_true, if_false, avg_bind']
  rw [mean_swap]
  refine avg_mono _ fun n => ?_
  by_cases all : ∀ k ∈ H.erase j, L.fixed τ k ≠ none
  · rw [if_pos fun k m => Option.isSome_iff_ne_none.2 (all k m)]
    have dj : d τ = j := by_contra fun q => d2 (all _ (mem_erase.2 ⟨q, d1⟩)) j m e
    have eq (U) : fitted zs (L.put τ j n (Z - L.z τ - ∑ k ∈ H.erase j, ((L.fixed τ k).getD 0).2)) (update d τ j) U =
        fitted zs L d U := fitted_ext rfl (off _ _ j U U fun _ _ _ => rfl) fun k x => by
      rw [fitted_at (L := L.put ..) sealed, fitted_at sealed, update_self, put_fixed, free_put, dj]
      by_cases q : k = j
      · subst q
        rw [if_neg (by simp), if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, e⟩, solve all,
          sum_congr rfl (g := fun i => free L U τ i) fun i hi => ?_]
        obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (all i hi)
        simp only [free, hp]; rfl
      · simp only [q, false_and, and_false, if_false]
    have := h _ _ _ n (g.put sealed e n (Z - L.z τ - ∑ k ∈ H.erase j, ((L.fixed τ k).getD 0).2) m fun _ => all)
      (grows_put e ..) (put ..)
    simp only [eq] at this
    exact this.trans_eq (avg_pure _ fun y => F' (L.put τ j n y)).symm
  rw [if_neg fun a => all fun k m => Option.isSome_iff_ne_none.1 (a k m)]
  by_cases dj : d τ = j
  · obtain ⟨i, hi, ei⟩ : ∃ i ∈ H.erase j, L.fixed τ i = none := by simpa only [not_forall, not_not, exists_prop] using all
    obtain ⟨ij, iH⟩ := mem_erase.1 hi
    have eq (y U) : fitted zs (L.put τ j n y) (update d τ i) U =
        fitted zs L d (update U (own τ i) (Z - zs τ - ∑ k ∈ (H.erase j).erase i, free L U τ k - y)) :=
      fitted_ext rfl (off n y i _ U (far U i _)) fun k x => by
      rw [fitted_at (L := L.put ..) sealed, fitted_at sealed, update_self, put_fixed, dj]
      simp only [free_put, free_update U ei, true_and]
      by_cases q : k = j
      · subst q
        simp only [if_true, e, and_true, ij.symm, false_and, if_false]
        rw [← add_sum_erase _ _ hi, if_pos rfl, sum_congr rfl fun k m => if_neg (ne_of_mem_erase m)]
        abel
      · by_cases q' : k = i
        · subst q'
          simp only [q, if_false, ei, and_true, if_true]
          rw [← add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm q, m⟩), if_pos rfl, sum_congr rfl fun k m => if_neg (ne_of_mem_erase m),
            erase_right_comm]
          abel
        · simp only [q, q', false_and, if_false]
    rw [avg_again (own τ i) fun U => Equiv.subLeft (Z - zs τ - ∑ k ∈ (H.erase j).erase i, free L U τ k)]
    refine avg_mono _ fun y => ?_
    have := h _ _ _ n (g.put sealed e n y iH fun q => (q.elim ij fun q => q ei).elim) (grows_put e ..) (put ..)
    simpa only [eq, Equiv.subLeft_apply] using this
  · have eq (y U) : fitted zs (L.put τ j n y) (update d τ (d τ)) U = fitted zs L d (update U (own τ j) y) :=
      fitted_ext rfl (off n y (d τ) _ U (far U j _)) fun k x => by
      rw [fitted_at (L := L.put ..) sealed, fitted_at sealed, update_self, put_fixed]
      simp only [free_put, free_update U e, true_and]
      by_cases q : k = j
      · subst q; simp only [Ne.symm dj, false_and, if_false]
      · simp only [q, if_false]
    rw [avg_again (own τ j) fun _ => Equiv.refl _]
    refine avg_mono _ fun y => ?_
    have := h _ _ _ n (g.put sealed e n y d1 fun q k m => d2 (q.resolve_left dj) k (mem_of_mem_erase m)) (grows_put e ..) (put ..)
    simpa only [eq, Equiv.refl_apply] using this
/-- The law of the names of the parties in a list. -/
def showsAll (τ : Name) : List Party → (Party → Key) → List (Handle × Key) → PMF ((Party → Key) × List (Handle × Key))
  | [], sd, l => .pure (sd, l)
  | j :: js, sd, l => (shows (τ, j) l).bind fun r => showsAll τ js (update sd j r.1) r.2
theorem fix_all (js : List Party) (m : ∀ j ∈ js, j ∈ H) : ∀ {l L d} (sd : Party → Key), Led l L d → L.sealed τ = some (H, Z) →
    L.z τ = zs τ → ∀ (F : Masks → (Party → Key) × List (Handle × Key) → ℝ≥0∞) (F' : Late → ℝ≥0∞),
    (∀ L' l' d' sd', Led l' L' d' → Grows L L' τ (fun _ => True) →
      (∀ j, if j ∈ js then (L'.fixed τ j).map (·.1) = some (sd' j) else sd' j = sd j) →
      avg (unif Masks) (fun U => F (fitted zs L' d' U) (sd', l')) ≤ F' L') →
    avg (unif Masks) (fun U => avg (showsAll τ js sd l) (F (fitted zs L d U))) ≤
      avg (js.foldlM (fun s j => Late.fix s τ H Z j) L) F' := by
  induction js with
  | nil =>
    intro l L d sd g _ _ F F' h
    simp only [showsAll, avg_pure]
    exact (h L l d sd g ⟨rfl, fun _ _ => .inl rfl⟩ fun _ => by simp).trans_eq (avg_pure ..).symm
  | cons j js ih =>
    intro l L d sd g sealed z F F' h
    simp only [showsAll, avg_bind']
    refine (fix_step g sealed (m j List.mem_cons_self) (fun _ => z) (fun U r => avg (showsAll τ js (update sd j r.1) r.2) (F U))
      (fun L₁ => avg (js.foldlM (fun s j => Late.fix s τ H Z j) L₁) F') fun L₁ l₁ d₁ n g₁ a e => ?_).trans_eq
      (avg_bind' ..).symm
    refine ih (fun k hk => m k (List.mem_cons_of_mem _ hk)) _ g₁ (a.1 ▸ sealed) (a.1 ▸ z) F F' fun L' l' d' sd' g' b f =>
      h L' l' d' sd' g' ⟨by rw [b.1, a.1], fun υ k => ?_⟩ fun k => ?_
    · rcases b.2 υ k with u | u <;> rcases a.2 υ k with v | v
      exacts [.inl (u.trans v), .inr ⟨v.1, trivial, v.2.2⟩, .inr ⟨u.1, trivial, v ▸ u.2.2⟩, .inr ⟨v.1, trivial, v.2.2⟩]
    · have := f k
      by_cases q : k ∈ js
      · rwa [if_pos (List.mem_cons_of_mem _ q), ← if_pos (t := _ = _) q]
      rw [if_neg q] at this
      by_cases q' : k = j
      · subst q'
        rw [if_pos List.mem_cons_self, this, update_self, ← e]
        exact (b.2 τ k).elim (congrArg _) fun u => by rw [u.2.2] at e; cases e
      · rw [if_neg (by simp [q, q']), this, update_of_ne q']
end Graupel.Falls.Signer
