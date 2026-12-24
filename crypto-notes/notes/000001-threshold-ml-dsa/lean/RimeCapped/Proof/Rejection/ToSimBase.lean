import RimeCapped.Proof.Rejection.Local
import RimeCapped.Proof.Copy.Worth
import Common.Tools.Encoding
/-! # The simulator's run, step by step, and the states that match -/
noncomputable section
namespace RimeCapped.Reject.Follow
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {σ β : Type} {h : (c : Box.Call ρ) → σ → PMF (c.Reply × σ)} {T : Bytes → Option Out} {b : σ}

theorem worth_sample (l : PMF β) (k : β → Box.Player ρ Prop) : worth h (sample l >>= k) T b = mean l fun v => worth h (k v) T b :=
  worth_draw ..
theorem worth_box (c : Box.Call ρ) (k : c.Reply → Box.Player ρ Prop) :
    worth h (Sim.box c >>= k) T b = mean (h c b) fun r => worth h (k r.1) T r.2 := worth_call ..
theorem worth_hashed (y : Bytes) (k : Out → Box.Player ρ Prop) : worth h (Sim.hash y >>= k) T b =
    mean ((T y).elim (unif Out) pure) fun o => worth h (k o) (update T y (some o)) b := worth_hash ..
theorem update_inst (T : Bytes → Option Out) (y : Bytes) (v : Option Out) :
    @update Bytes (fun _ => Option Out) (fun a b => propDecidable (a = b)) T y v = update T y v := by
  congr; exact Subsingleton.elim _ _
theorem mean_ro (y : Bytes) (T : Bytes → Option Out) (φ : Out × (Bytes → Option Out) → ℝ≥0∞) :
    mean (ro (fun _ => unif Out) y T) φ = mean ((T y).elim (unif Out) pure) fun o => φ (o, update T y (some o)) := by
  rcases hT : T y with _ | o
  · rw [ro_none _ hT, mean_map]; simp only [update_inst]; rfl
  · rw [ro_some _ hT, Option.elim_some, mean_pure, mean_pure', update_eq_self_iff.2 hT.symm]
/-- The value of H at a new input may be drawn at any time. -/
theorem worth_early (p : Box.Player ρ Prop) {y : Bytes} (hy : T y = none) :
    worth h p T b = mean (unif Out) fun o => worth h p (update T y (some o)) b := by
  have e (T) : worth h p T b = mean (lawWith (ro fun _ => unif Out) (beside h p b) T) fun r => ind r.1 := by
    rw [worth, law_eq_lazy, lazy_eq_lawWith, ← mean_ind_true, mean_map]; rfl
  simp only [e, ← update_inst]
  exact ro_early (fun _ => unif Out) y (beside h p b) T hy (φ := fun r => ind r.1) fun _ _ _ => rfl
theorem worth_coin (p : Box.Player ρ Prop) {y : Bytes} (hy : T y = none) (o : Option Out) : worth h p T b =
    mean (o.elim (unif Out) .pure) fun v => worth h p (o.elim (update T y (some v)) fun _ => T) b := by
  cases o
  · exact worth_early p hy
  · simp only [Option.elim_some, mean_pure]
/-- The table that the caller of the simulator sees. -/
def merged (W T : Bytes → Option Out) (y : Bytes) : Option Out := (W y).or (T y)
theorem merged_write (W T : Bytes → Option Out) (y : Bytes) (o : Out) :
    merged (update W y (some o)) T = update (merged W T) y (some o) := funext fun z => by
  by_cases e : z = y
  · subst e; simp [merged]
  · simp [merged, e]
theorem merged_read {W : Bytes → Option Out} {y : Bytes} (hy : W y = none) (T : Bytes → Option Out) (o : Out) :
    merged W (update T y (some o)) = update (merged W T) y (some o) := funext fun z => by
  by_cases e : z = y
  · subst e; simp [merged, hy]
  · simp [merged, e]
/-- The table of H after the simulator has answered o at the input y. -/
def afterRead (W T : Bytes → Option Out) (y : Bytes) (o : Out) : Bytes → Option Out := (W y).elim (update T y (some o)) fun _ => T
/-- One read through the simulator is one read of the merged table. -/
theorem worth_read (s : Sim.State ρ) (y : Bytes) (k : Out → Box.Player ρ Prop) : worth h (Sim.read s y >>= k) T b =
    mean ((merged s.written T y).elim (unif Out) pure) fun o => worth h (k o) (afterRead s.written T y o) b := by
  unfold Sim.read merged afterRead
  rcases s.written y with _ | o
  · exact worth_hashed y k
  · exact (mean_pure' o fun o => worth h (k o) T b).symm
theorem merged_after {W T : Bytes → Option Out} {y : Bytes} {o : Out} (ho : o ∈ ((merged W T y).elim (unif Out) pure).support) :
    merged W (afterRead W T y o) = update (merged W T) y (some o) := by
  unfold afterRead
  rcases hw : W y with _ | o'
  · exact merged_read hw ..
  · have e : merged W T y = some o' := by simp [merged, hw]
    rw [e] at ho
    obtain rfl : o = o' := (PMF.mem_support_pure_iff ..).1 ho
    exact (update_eq_self_iff.2 e.symm).symm
theorem law_ask (y : Bytes) (k : Out → P Prop) (T : Bytes → Option Out) :
    law (.ask y k) T True = mean ((T y).elim (unif Out) pure) fun o => law (k o) (update T y (some o)) True := by
  rw [law]
  cases hT : T y with
  | some o => rw [Option.elim_some, mean_pure', update_eq_self_iff.2 hT.symm]
  | none => exact PMF.bind_apply ..
theorem worth_via (s : Sim.State ρ) (q : P Prop) : ∀ T, worth h (q.via (Sim.read s)) T b = law q (merged s.written T) True := by
  induction q with
  | ret a => exact fun T => rfl
  | draw l k ih => exact fun T => (worth_draw ..).trans (by simp only [ih]; exact (PMF.bind_apply ..).symm)
  | ask y k ih =>
    intro T
    rw [law_ask]
    exact (worth_read s y _).trans (mean_congr _ fun o ho => by rw [ih, merged_after ho])

/-! ## States that match -/
variable (A : Mat) (g : Seed → Out) (x : Pair)
abbrev Hid (ρ : Row) := (ρ.Index × Vec 6 ℤ) × Option Out
/-- The simulator's coin, and what it arms an attempt with. -/
def coined (o : Option Out) : Option (Out × Challenge) := o.map fun o => (o, chal g o)
def armed (ρ : Row) (coin : Option (Out × Challenge)) : Option (Challenge × Vec 6 Fq) :=
  (coin.filter (ρ.passes ·.2)).map fun v => (v.2, scale v.2 (image A (whole x)))
/-- A record of the engine, the simulator's attempt and the entry of the box. -/
inductive Match : Option (Rec ρ × Hid ρ) → Option (Sim.Attempt ρ) → Option (Box.Entry ρ) → Prop
  | none (e) : Match none none e
  | done (base keys k coin e) : Match none (some ⟨base, keys, k, coin, .done⟩) e
  | blind (ℓ keys k o r e) : Match (some (⟨ℓ, none, keys, low k, .drawn⟩, (k, r), o)) (some ⟨none, keys, k, none, .drawn⟩) e
  | drawn (ℓ base keys k o r z) : Match (some (⟨ℓ, some base, keys, low k, .drawn⟩, (k, r), o)) (some ⟨some base, keys, k, coined g o, .drawn⟩)
      (some ⟨ℓ, armed A x ρ (coined g o), k, z, none⟩)
  | dropped (ℓ base keys l I k r o coin e) : Match (some (⟨ℓ, base, keys, l, .dropped I⟩, (k, r), o)) (some ⟨base, keys, k, coin, .dropped⟩) e
  | kept (ℓ base keys l e I k r o z) : Match (some (⟨ℓ, base, keys, l, .kept e I⟩, (k, r), o)) (some ⟨base, keys, k, coined g o, .kept e I r⟩)
      (some ⟨ℓ, armed A x ρ (coined g o), k, z, some (some (I, r))⟩)
  | aimed (ℓ base keys l I k r y c v o coin z) (ho : o.isSome = coin.isSome) (hc : ∀ u ∈ coin, u.2 = c) :
      Match (some (⟨ℓ, base, keys, l, .aimed I (point k + modq r) y c⟩, v, o)) (some ⟨base, keys, k, coin, .aimed I y⟩)
        (some ⟨ℓ, armed A x ρ coin, k, z, some (some (I, r))⟩)
  | flagged (ℓ base keys l I k r c v coin z) : Match (some (⟨ℓ, base, keys, l, .flagged I (point k + modq r) c⟩, v))
      (some ⟨base, keys, k, coin, .flagged⟩) (some ⟨ℓ, some (c, scale c (image A (whole x))), k, z, some (some (I, r))⟩)
/-- The state of the engine's host, the simulator's state, the state of the late box and the table of H. -/
structure Link (u : Shared ρ × (ℕ → Option (Rec ρ × Hid ρ))) (s : Sim.State ρ) (b : Box.State (knows ρ x)) (T : Bytes → Option Out) : Prop where
  key : s.key = u.1.key.map (image A (whole x), ·)
  books : b.books = u.1.books
  aimed : s.aimed = u.1.aimed
  flagged : s.flagged = u.1.flagged
  met : s.met = u.1.met
  lost : s.lost = false
  table : u.1.table = merged s.written T
  seeds : ∀ y, y.length = 48 → T y = preload g y
  fresh : ∀ y, y ∉ s.met → y.length ≠ 48 → T y = none ∧ s.written y = none
  each : ∀ j, Match A g x (u.2 j) (s.attempts j) (b.entries j)
variable {A g x}
theorem each_update {R : ℕ → Option (Rec ρ × Hid ρ)} {a a' : ℕ → Option (Sim.Attempt ρ)} {e e' : ℕ → Option (Box.Entry ρ)}
    (h : ∀ i, Match A g x (R i) (a i) (e i)) {j : ℕ} {u} (ha : ∀ i, i ≠ j → a' i = a i) (he : ∀ i, i ≠ j → e' i = e i)
    (m : Match A g x u (a' j) (e' j)) (i : ℕ) : Match A g x (update R j u i) (a' i) (e' i) := by
  by_cases c : i = j
  · subst c; rwa [update_self]
  · rw [update_of_ne c, ha i c, he i c]; exact h i
end RimeCapped.Reject.Follow
