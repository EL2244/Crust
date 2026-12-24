import Glaze.Game.Proof.Keys.HidesTwin
/-! # Keys that honest code uses only to name calls stay hidden -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Classical Function
open Finset hiding image
open scoped ENNReal
variable {Q O ι α β σ τ : Type} {R : Q → Type} {RO : O → Type} {ν : (z : O) → PMF (RO z)}

theorem coupled_draw {γ : Type} {Rel : α → β → Prop} (l : PMF γ) {p : γ → PMF α} {p' : γ → PMF β} (h : ∀ c, Coupled Rel 1 0 (p c) (p' c)) :
    Coupled Rel 1 0 (l.bind p) (l.bind p') :=
  ((Coupled.refl l).bind (k₂ := 1) (ε₂ := 0) fun a _ e => e ▸ h a).mono (fun _ _ => id) (by simp) (by simp)
/-- Two hosts that are coupled until the second is in a bad state. -/
theorem coupled_until {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Bad : τ → Prop} {Good : σ → τ → Prop}
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (step : ∀ x s t, Good s t → Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Good r.2 r'.2) 1 0 (h x s) (h' x t))
    (p : Prog Q R α) {s t} (g : Good s t) : Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Good r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure (.inr ⟨rfl, g⟩)
  | draw l k ih => exact coupled_draw l fun a => ih a g
  | ask x k ih =>
    refine ((step x s t g).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ => id) (by simp) (by simp)
    rintro ⟨a, s⟩ ⟨b, t⟩ (bad | ⟨rfl, g⟩)
    exacts [.of_forall _ fun r hr _ => .inl (lawWith_inv stays _ bad r hr), ih a g]

/-- Calls that name a key, and the same calls under other keys. -/
structure Keying (ν : (z : O) → PMF (RO z)) where
  (key : O → Option B32) (mv : (B32 → B32) → O → O)
  same : ∀ f z, RO (mv f z) = RO z
  law : ∀ f z, Coupled (fun a b => HEq a b) 1 0 (ν (mv f z)) (ν z)
  key_mv : ∀ f z, key (mv f z) = (key z).map f
  inj : ∀ f z z', mv f z = mv f z' → key z = key z' → z = z'
  mv_id : ∀ z, mv id z = z
  ext : ∀ f g z, (key z).map f = (key z).map g → mv f z = mv g z
/-- The public table, the private table of honest pairs, and the keys that the adversary named. -/
abbrev Late (RO : O → Type) := Tab RO × Tab RO × List B32
variable (κ : Keying ν) (Sym : B32 → Prop) (g : B32 → B32)
def loud (z : O) (t : Late RO) : PMF (RO z × Late RO) := (ro ν z t.1).map fun r => (r.1, r.2, t.2.1, (κ.key z).toList ++ t.2.2)
def quiet (z : O) (t : Late RO) : PMF (RO z × Late RO) :=
  if ∃ k ∈ κ.key z, Sym k then (ro ν z t.2.1).map fun r => (r.1, t.1, r.2, t.2.2)
  else (ro ν (κ.mv g z) t.1).map fun r => (cast (κ.same g z) r.1, r.2, t.2.1, t.2.2)
def late (H : (x : Q) → σ → Prog O RO (R x × σ)) (o : Q → Bool) (x : Q) (u : σ × Late RO) : PMF (R x × σ × Late RO) :=
  under (if o x then loud κ else quiet κ Sym g) H x u
/-- Both cells are empty, or they hold one value. -/
def Alike {A B : Type} (a : Option A) (b : Option B) : Prop := a = none ∧ b = none ∨ ∃ x y, a = some x ∧ b = some y ∧ HEq x y
variable (f : B32 → B32)
/-- One table as the public table off the hidden keys, and as the private table on them. -/
def Laid (T : Tab RO) (t : Late RO) : Prop := (∀ z, (¬ ∃ k, Sym k ∧ κ.key z = some (f k)) → T z = t.1 z) ∧
  ∀ z, (∃ k ∈ κ.key z, Sym k) → Alike (T (κ.mv f z)) (t.2.1 z)
def Named (t : Late RO) : Prop := ∃ k, Sym k ∧ f k ∈ t.2.2
variable {κ Sym g f}
theorem Laid.update {T : Tab RO} {t : Late RO} (h : Laid κ Sym f T t) {z} (n : ¬ ∃ k, Sym k ∧ κ.key z = some (f k)) (v l) :
    Laid κ Sym f (update T z v) (update t.1 z v, t.2.1, l) := by
  refine ⟨fun y hy => ?_, fun y ⟨k, hk, s⟩ => ?_⟩
  · by_cases e : y = z
    · subst e; simp
    · simp [update_of_ne e, h.1 y hy]
  · rw [update_of_ne fun e => n ⟨k, s, by rw [← e, κ.key_mv, hk]; rfl⟩]
    exact h.2 y ⟨k, hk, s⟩
theorem public_step {T : Tab RO} {t : Late RO} (h : Laid κ Sym f T t) {z} (n : ¬ ∃ k, Sym k ∧ κ.key z = some (f k)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ ∀ l, Laid κ Sym f r.2 (r'.2, t.2.1, l)) 1 0 (ro ν z T) (ro ν z t.1) := by
  have e := h.1 z n
  rcases c : t.1 z with _ | v
  · rw [ro_none ν c, ro_none ν (e.trans c)]
    exact .map ((Coupled.refl _).mono (fun a _ e => e ▸ ⟨rfl, h.update n _⟩) le_rfl le_rfl)
  · rw [ro_some ν c, ro_some ν (e.trans c)]; exact .pure ⟨rfl, fun _ => h⟩
theorem loud_step (z : O) {T : Tab RO} {t : Late RO} (h : Laid κ Sym f T t) :
    Coupled (fun r r' => Named Sym f r'.2 ∨ r.1 = r'.1 ∧ Laid κ Sym f r.2 r'.2) 1 0 (ro ν z T) (loud κ z t) := by
  by_cases c : ∃ k, Sym k ∧ κ.key z = some (f k)
  · obtain ⟨k, s, e⟩ := c
    refine .of_forall _ fun r hr _ => .inl ?_
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨k, s, by simp [e]⟩
  · rw [← PMF.map_id (ro ν z T)]
    exact .map ((public_step h c).mono (fun _ _ e => .inr ⟨e.1, e.2 _⟩) le_rfl le_rfl)
variable (apart : ∀ k k', Sym k → f k = f k' → k = k' ) (off : ∀ k, ¬ Sym k → g k = f k)
include apart off
theorem quiet_step (z : O) {T : Tab RO} {t : Late RO} (h : Laid κ Sym f T t) :
    Coupled (fun r r' => HEq r'.1 r.1 ∧ Laid κ Sym f r.2 r'.2) 1 0 (ro ν (κ.mv f z) T) (quiet κ Sym g z t) := by
  unfold quiet
  split
  · next c =>
    obtain ⟨k, hk, s⟩ := c
    rcases h.2 z ⟨k, hk, s⟩ with ⟨a, b⟩ | ⟨x, y, a, b, e⟩
    · rw [ro_none ν a, ro_none ν b, PMF.map_comp]
      refine .map ((κ.law f z).mono (fun v w e => ⟨e.symm, fun y hy => ?_, fun y ⟨k', hk', s'⟩ => ?_⟩) le_rfl le_rfl)
      · exact (update_of_ne (fun c => hy ⟨k, s, by rw [c, κ.key_mv, hk]; rfl⟩) ..).trans (h.1 y hy)
      · by_cases c : y = z
        · subst c; exact .inr ⟨v, w, by simp, by simp, e⟩
        · have : κ.mv f y ≠ κ.mv f z := fun e => c (κ.inj f y z e (by
            have := congrArg κ.key e
            rw [κ.key_mv, κ.key_mv, hk, hk'] at this
            rw [hk, hk', apart k' k s' (Option.some.inj this)]))
          dsimp only [comp]
          rw [update_of_ne this, update_of_ne c]; exact h.2 y ⟨k', hk', s'⟩
    · rw [ro_some ν a, ro_some ν b, PMF.pure_map]; exact .pure ⟨e.symm, h⟩
  · next c =>
    have e : κ.mv g z = κ.mv f z := κ.ext g f z (by
      rcases hk : κ.key z with _ | k
      exacts [rfl, congrArg some (off k fun s => c ⟨k, hk, s⟩)])
    have n : ¬ ∃ k, Sym k ∧ κ.key (κ.mv f z) = some (f k) := by
      rintro ⟨k, s, e⟩
      rw [κ.key_mv] at e
      obtain ⟨k', hk', e⟩ := Option.map_eq_some_iff.1 e
      exact c ⟨k', hk', apart k k' s e.symm ▸ s⟩
    generalize κ.same g z = same
    revert same
    rw [e]
    intro same
    rw [← PMF.map_id (ro ν _ T)]
    exact .map ((public_step h n).mono (fun _ _ e => ⟨(cast_heq ..).trans (heq_of_eq e.1.symm), e.2 _⟩) le_rfl le_rfl)
theorem quiet_run {Rel : α → β → Prop} {p : Prog O RO α} {p' : Prog O RO β} (c : Tw (.of RO (κ.mv f)) Rel p p') {T : Tab RO} {t : Late RO}
    (h : Laid κ Sym f T t) : Coupled (fun r r' => Rel r'.1 r.1 ∧ Laid κ Sym f r.2 r'.2) 1 0 (lawWith (ro ν) p' T) (lawWith (quiet κ Sym g) p t) := by
  induction c generalizing T t with
  | ret c => exact .pure ⟨c, h⟩
  | draw l _ ih => exact coupled_draw l fun a => ih a h
  | ask x _ ih => simpa only [lawWith, one_mul, add_zero] using (quiet_step apart off x h).bind fun r r' e => ih _ _ e.1 e.2
omit apart off
theorem quiet_keeps (z : O) (t : Late RO) : ∀ r ∈ (quiet κ Sym g z t).support, r.2.2.2 = t.2.2 := fun r hr => by
  unfold quiet at hr
  split at hr <;> obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> rfl
theorem loud_adds (z : O) (t : Late RO) : ∀ r ∈ (loud κ z t).support, r.2.2.2 = (κ.key z).toList ++ t.2.2 := fun r hr => by
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl

variable {H : (x : Q) → σ → Prog O RO (R x × σ)} {o : Q → Bool}
theorem late_length (one : ∀ x s, o x → Law.Calls (fun _ => true) (H x s) 1) {p : Prog Q R α} {k : ℕ} (hp : Law.Calls o p k) (s : σ) :
    ∀ r ∈ (lawWith (late κ Sym g H o) p (s, fun _ => none, fun _ => none, [])).support, r.2.2.2.2.length ≤ k := fun r hr => by
  suffices h : ∃ m, r.2.2.2.2.length + m ≤ k by obtain ⟨m, hm⟩ := h; omega
  refine lawWith_inv_calls (Inv := fun m (u : σ × Late RO) => u.2.2.2.length + m ≤ k) (fun x u m le inv r hr₀ => ?_) hp (by simp) r hr
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr₀
  cases c : o x
  · rw [c, if_neg Bool.false_ne_true] at hr
    have := lawWith_inv (Inv := fun t : Late RO => t.2.2 = u.2.2.2) (fun z t i r hr => (quiet_keeps z t r hr).trans i) _ rfl r hr
    simpa [this] using inv
  · rw [c, if_pos rfl] at hr
    have := lawWith_grows (o := fun _ => true) (μ := fun t : Late RO => (t.2.2.length : ℕ∞)) (k := 1) (fun z t r hr => by
      rw [loud_adds z t r hr, List.length_append, add_comm]
      cases κ.key z <;> simp) (one x _ c) _ r hr
    have : r.2.2.2.length ≤ u.2.2.2.length + 1 := by exact_mod_cast this
    rw [c] at le
    simp only [Bool.toNat_true] at le ⊢
    omega
theorem late_stays (x) (u : σ × Late RO) (b : Named Sym f u.2) : ∀ r ∈ (late κ Sym g H o x u).support, Named Sym f r.2.2 := fun r hr₀ => by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr₀
  refine lawWith_inv (Inv := Named Sym f) ?_ _ b r hr
  rintro z t ⟨k, s, m⟩ r hr
  refine ⟨k, s, ?_⟩
  split at hr
  · rw [loud_adds z t r hr]; exact List.mem_append_right _ m
  · rwa [quiet_keeps z t r hr]
include apart off in
theorem real_le {rk : σ → σ} (hl : ∀ x s, o x → H x (rk s) = (fun r => (r.1, rk r.2)) <$> H x s)
    (hq : ∀ x s, ¬ o x → Tw (.of RO (κ.mv f)) (fun r r' => r'.1 = r.1 ∧ r'.2 = rk r.2) (H x s) (H x (rk s))) (p : Prog Q R α) (s : σ) (E : α → Prop) :
    mean (lawWith (ro ν) (p.serve H (rk s)) fun _ => none) (fun r => ind (E r.1.1)) ≤
      mean (lawWith (late κ Sym g H o) p (s, fun _ => none, fun _ => none, [])) fun r => ind (E r.1 ∨ Named Sym f r.2.2) := by
  rw [mean_lawWith_serve]
  have := coupled_until (h := under (ro ν) H) (h' := late κ Sym g H o) (Bad := fun u => Named Sym f u.2)
    (Good := fun u v => u.1 = rk v.1 ∧ Laid κ Sym f u.2 v.2) late_stays ?_ p (s := (rk s, fun _ => none))
    (t := (s, fun _ => none, fun _ => none, [])) ⟨rfl, fun _ _ => rfl, fun _ _ => .inl ⟨rfl, rfl⟩⟩
  · refine (this _ _ (fun _ => ind_le_one _) ?_).trans_eq (by rw [one_mul, add_zero])
    rintro r r' (b | ⟨e, -⟩)
    exacts [ind_mono fun _ => .inr b, ind_mono fun h => .inl (e ▸ h)]
  rintro x ⟨_, T⟩ ⟨s, t⟩ ⟨rfl, h⟩
  unfold late under
  split
  · next c =>
    rw [hl x s c, lawWith_map, PMF.map_comp]
    refine .map ((coupled_until (Bad := Named Sym f) ?_ (fun z _ _ => loud_step z) _ h).mono ?_ le_rfl le_rfl)
    · rintro z t ⟨k, s, m⟩ r hr
      exact ⟨k, s, loud_adds z t r hr ▸ List.mem_append_right _ m⟩
    · rintro ⟨a, T⟩ ⟨b, t⟩ (n | ⟨rfl, h⟩)
      exacts [.inl n, .inr ⟨rfl, rfl, h⟩]
  · next c => exact .map ((quiet_run apart off (hq x s c) h).mono (fun _ _ e => .inr ⟨e.1.1, e.1.2, e.2⟩) le_rfl le_rfl)

/-! ## Uniform keys -/
variable [Fintype ι] [DecidableEq ι]
/-- The table with the value `v` at the entry `e`. -/
def put (K : ι → ι → B32) (e : ι × ι) (v : B32) : ι → ι → B32 := fun i j => if (i, j) = e then v else K i j
theorem mean_put (e : ι × ι) (F : (ι → ι → B32) → ℝ≥0∞) :
    mean (Common.unif _) F = mean (Common.unif _) fun K => mean (Common.unif B32) fun v => F (put K e v) := by
  have inv : Involutive fun x : (ι → ι → B32) × B32 => (put x.1 e x.2, x.1 e.1 e.2) := fun x => Prod.ext (funext fun i => funext fun j => by
    simp only [put]; split
    · next c => rw [← c]
    · rfl) (by simp [put])
  rw [← mean_unif_prod fun x : (ι → ι → B32) × B32 => F (put x.1 e x.2)]
  refine ((mean_unif_equiv inv.toPerm fun x => F x.1).trans ?_).symm
  rw [mean_unif_prod]; simp only [mean_const]
theorem card_B32 : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]; norm_cast
/-- An entry seldom lies in a small set that is drawn without it. -/
theorem entry_le (e : ι × ι) (μ : (ι → ι → B32) → PMF α) (S : (ι → ι → B32) → α → Set B32) (n : ℕ) (hμ : ∀ K v, μ (put K e v) = μ K)
    (hS : ∀ K v, S (put K e v) = S K) (few : ∀ K, ∀ a ∈ (μ K).support, (S K a).encard ≤ n) :
    mean (Common.unif _) (fun K => mean (μ K) fun a => ind (K e.1 e.2 ∈ S K a)) ≤ n / 2 ^ 256 := by
  rw [mean_put e]
  refine mean_le _ fun K _ => ?_
  simp only [hμ, hS, put, if_true]
  rw [mean_comm]
  exact mean_le _ fun a ha => (mean_unif_set _ n (few K a ha)).trans_eq (by rw [card_B32])
/-- **Hidden keys.** -/
theorem hidden (κ : Keying ν) (Hon : ι → ι → Prop) {rk : (B32 → B32) → σ → σ} (enc : ι × ι ↪ B32) (e₀ : ι × ι) (h₀ : ¬ Hon e₀.1 e₀.2)
    (one : ∀ x s, o x → Law.Calls (fun _ => true) (H x s) 1) (hl : ∀ f x s, o x → H x (rk f s) = (fun r => (r.1, rk f r.2)) <$> H x s)
    (hq : ∀ f x s, ¬ o x → Tw (.of RO (κ.mv f)) (fun r r' => r'.1 = r.1 ∧ r'.2 = rk f r.2) (H x s) (H x (rk f s)))
    (start : (ι → ι → B32) → σ) (hs : ∀ f K, start (fun i j => f (K i j)) = rk f (start K))
    (B : (ι → ι → B32) → Prog Q R (Set B32)) (hB : ∀ K K', (∀ i j, ¬ Hon i j → K i j = K' i j) → B K = B K') {k : ℕ} (calls : ∀ K, Law.Calls o (B K) k)
    (h : ℕ) : mean (Common.unif _) (fun K => mean (lawWith (ro ν) ((B K).serve H (start K)) fun _ => none) fun r =>
      ind (∃ i j, Hon i j ∧ (r.1.1.encard ≤ h ∧ K i j ∈ r.1.1 ∨ ∃ i' j', (i, j) ≠ (i', j') ∧ K i j = K i' j'))) ≤
      (Fintype.card ι ^ 2 * (k + h + Fintype.card ι ^ 2) : ℕ) / 2 ^ 256 := by
  let dec (v : B32) : ι × ι := if c : ∃ e, enc e = v then c.choose else e₀
  have back (e) : dec (enc e) = e := by
    simp only [dec, dif_pos (⟨e, rfl⟩ : ∃ e', enc e' = enc e)]
    generalize_proofs c
    exact enc.injective c.choose_spec
  let Sym (v : B32) := Hon (dec v).1 (dec v).2
  have forth {v} (s : Sym v) : enc (dec v) = v := by
    by_cases c : ∃ e, enc e = v
    · obtain ⟨e, rfl⟩ := c; rw [back]
    · exact absurd (by simpa only [Sym, dec, dif_neg c] using s) h₀
  let g (K : ι → ι → B32) (v : B32) := if Sym v then 0 else K (dec v).1 (dec v).2
  let μ (K) := lawWith (late κ Sym (g K) H o) (B K) (start fun i j => enc (i, j), fun _ => none, fun _ => none, [])
  let S (e : ι × ι) (K : ι → ι → B32) (r : Set B32 × σ × Late RO) : Set B32 :=
    ({v | v ∈ r.2.2.2.2} ∪ {v | r.1.encard ≤ h ∧ v ∈ r.1}) ∪ (fun e' : ι × ι => K e'.1 e'.2) '' {e' | e' ≠ e}
  have step (K : ι → ι → B32) : mean (lawWith (ro ν) ((B K).serve H (start K)) fun _ => none) (fun r =>
      ind (∃ i j, Hon i j ∧ (r.1.1.encard ≤ h ∧ K i j ∈ r.1.1 ∨ ∃ i' j', (i, j) ≠ (i', j') ∧ K i j = K i' j'))) ≤
      mean (μ K) fun r => ind (∃ e ∈ (univ.filter fun e : ι × ι => Hon e.1 e.2), K e.1 e.2 ∈ S e K r) := by
    by_cases c : ∃ i j, Hon i j ∧ ∃ i' j', (i, j) ≠ (i', j') ∧ K i j = K i' j'
    · obtain ⟨i, j, a, i', j', ne, e⟩ := c
      exact (mean_ind_le_one ..).trans (le_mean _ fun r _ => (ind_pos ⟨(i, j), by simpa, .inr ⟨(i', j'), ne.symm, e.symm⟩⟩).ge)
    have e : start K = rk (fun v => K (dec v).1 (dec v).2) (start fun i j => enc (i, j)) := by rw [← hs]; simp only [back]
    rw [e]
    refine (real_le (κ := κ) (Sym := Sym) (g := g K) (fun v v' s e => ?_) (fun v s => if_neg s) (hl _) (hq _) (B K) _
      fun a => ∃ i j, Hon i j ∧ (a.encard ≤ h ∧ K i j ∈ a ∨ ∃ i' j', (i, j) ≠ (i', j') ∧ K i j = K i' j')).trans (mean_mono _ fun r _ => ind_mono ?_)
    · have : dec v = dec v' := by_contra fun ne => c ⟨_, _, s, _, _, ne, e⟩
      rw [← forth s, ← forth (v := v') (by simpa only [Sym, ← this] using s), this]
    · rintro (⟨i, j, a, b | b⟩ | ⟨v, s, m⟩)
      exacts [⟨(i, j), by simpa, .inl (.inr b)⟩, absurd ⟨i, j, a, b⟩ c, ⟨dec v, by simpa, .inl (.inl m)⟩]
  refine (mean_mono _ fun K _ => (step K).trans (mean_ind_exists_le ..)).trans ?_
  rw [mean_sum]
  refine (sum_le_card_nsmul _ _ (((k + h + Fintype.card ι ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256) fun e he => ?_).trans ?_
  · have hon := (mem_filter.1 he).2
    have off (K v i j) (n : ¬ Hon i j) : put K e v i j = K i j := if_neg fun c => n (by subst c; exact hon)
    refine entry_le e μ (S e) _ (fun K v => ?_) (fun K v => funext fun r => ?_) fun K r hr => ?_
    · have : g (put K e v) = g K := funext fun w => by
        simp only [g]; split
        exacts [rfl, off _ _ _ _ ‹_›]
      simp only [μ, this, hB _ _ (off K v)]
    · simp only [S]
      exact congrArg _ (Set.image_congr fun e' ne => if_neg ne)
    · refine (Set.encard_union_le ..).trans (Nat.cast_add (R := ℕ∞) .. ▸ add_le_add ((Set.encard_union_le ..).trans
        (Nat.cast_add (R := ℕ∞) .. ▸ add_le_add ?_ ?_)) ((Set.encard_image_le ..).trans ?_))
      · rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (List.toFinset_card_le _).trans (late_length one (calls K) _ r hr)
      · by_cases c : r.1.encard ≤ h
        exacts [(Set.encard_le_encard fun _ m => m.2).trans c, by simp [c]]
      · refine (Set.encard_le_encard (Set.subset_univ _)).trans_eq ?_
        rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, sq]
  · rw [nsmul_eq_mul, Nat.cast_mul, mul_div_assoc]
    gcongr
    exact (card_le_univ _).trans_eq (by rw [Fintype.card_prod, sq])

end Glaze.Game.OnKeys
