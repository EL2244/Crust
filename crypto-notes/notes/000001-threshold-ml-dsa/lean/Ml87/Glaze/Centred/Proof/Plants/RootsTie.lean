import Ml87.Glaze.Centred.Proof.Plants.Fine
import Ml87.Glaze.Centred.Proof.Plants.LocksTools
-- A copy of `Glaze.Centred.Proof.Plants.RootsTie` at the constants of ML-DSA-87.
/-! # Hidden roots: how the tables of the levels 4 and 5 are tied -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Rooting
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named Locking
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β γ δ : Type} {C : Finset (Party Γ.ρ)}

/-! ## Points and names -/
abbrev Secs (π : Primitives) (Γ : Setting) := Party Γ.ρ × Dig → Sec π Γ.ρ
abbrev Values (Γ : Setting) := Name Γ.ρ → Dig
/-- The group and the root that a point holds. -/
def key : Ora₅ π Γ.ρ → Option (Finset (Party Γ.ρ) × Dig)
  | .piece _ U x => some (U.1ᶜ, x) | .noise _ G x | .mask _ G x | .pair _ G x => some (G, x) | .agree _ i j x _ | .same _ i j _ x => some ({i, j}, x) | _ => none
def spot (y : Use Γ.ρ) (x : Dig) : Ora₅ π Γ.ρ := y.read (β := fun _ => Ora₅ π Γ.ρ) id x
def entry (T : Table π Γ R₀) (x : Dig) (y : Use Γ.ρ) : Option y.Ans := y.read (β := Option) (fun p => T (.pub p)) x
/-- Roots under names, and cells. -/
def odd : Low π Γ R₀ → Bool | .root _ | .cell .. => true | _ => false
theorem key_spot (y : Use Γ.ρ) (x : Dig) : key (spot (π := π) y x) = some (y.group, x) := by cases y <;> rfl
theorem spot_inj {y y' : Use Γ.ρ} {x x' : Dig} (h : spot (π := π) y x = spot y' x') : y = y' ∧ x = x' := by
  cases y <;> cases y' <;> cases h <;> exact ⟨rfl, rfl⟩
theorem spot_ne {y : Use Γ.ρ} {x sid i j e x'} : spot (π := π) y x ≠ .same sid i j e x' := by cases y <;> nofun
theorem entry_congr {T T' : Table π Γ R₀} {x y} (h : T' (.pub (spot y x)) = T (.pub (spot y x))) : entry T' x y = entry T x y := by cases y <;> exact h
theorem entry_none {T : Table π Γ R₀} {x y} : entry T x y = none ↔ T (.pub (spot y x)) = none := by cases y <;> rfl
variable (ω : Values Γ) (S : Secs π Γ)
/-- The point holds the root of a hidden name. -/
def Shut (y : Ora₅ π Γ.ρ) : Prop := ∃ p sid G, (S p).sid = some sid ∧ ((S p).name sid G).Hidden ∧ key y = some (G, ω ((S p).name sid G))
/-- A run that passed its test reads the name `a` at the group. -/
def Holds (sid : Dig) (G : Finset (Party Γ.ρ)) (a : Name Γ.ρ) : Prop := ∃ i cm, (S (i, cm)).stage = 4 ∧ (S (i, cm)).sid = some sid ∧ i ∈ G ∧ a = (S (i, cm)).name sid G
/-- A public point holds a hidden root, or two cells meet. -/
def Bad (T : Table π Γ R₀) : Prop := (∃ y, T (.pub y) ≠ none ∧ Shut ω S y) ∨ ∃ sid sid' y a a', sid ≠ sid' ∧ T (.cell sid y) ≠ none ∧ T (.cell sid' y) ≠ none ∧
  Holds S sid y.group a ∧ Holds S sid' y.group a' ∧ ω a = ω a'
/-- The table `T` of level 4 beside `T'` of level 5. `X` holds the values under same that level 4 may have read alone. -/
structure Tie (X : Dig → Party Γ.ρ → Party Γ.ρ → Prop) (T T' : Table π Γ R₀) : Prop where
  root : ∀ a, T (.root a) = some (ω a)
  lock : ∀ c, T (.lock c) = T' (.lock c)
  pub : ∀ y, ¬ Shut ω S y → T (.pub y) = T' (.pub y)
  full : ∀ sid y v, T' (.cell sid y) = some v → ∃ a, Holds S sid y.group a ∧ a.Hidden ∧ entry T (ω a) y = some v
  only : ∀ y, T (.pub y) ≠ none → T' (.pub y) ≠ none ∨ (∃ sid y' a, T' (.cell sid y') ≠ none ∧ Holds S sid y'.group a ∧ y = spot y' (ω a)) ∨
    ∃ sid i j e x, y = .same sid i j e x ∧ X sid i j
variable {ω S} {S' : Secs π Γ} {X X' : Dig → Party Γ.ρ → Party Γ.ρ → Prop} {T T' : Table π Γ R₀}
/-- Runs on a name keep their names. -/
def Ext (S S' : Secs π Γ) : Prop := ∀ p sid, (S p).sid = some sid → (S' p).sid = some sid ∧ (S' p).name = (S p).name ∧ ((S p).stage = 4 → (S' p).stage = 4)
theorem Ext.refl : Ext S S := fun _ _ h => ⟨h, rfl, id⟩
theorem Ext.update {p s} (h : ∀ sid, (S p).sid = some sid → s.sid = some sid ∧ s.name = (S p).name ∧ ((S p).stage = 4 → s.stage = 4)) : Ext S (update S p s) :=
  fun q sid e => by
    by_cases c : q = p
    · subst c; rw [update_self]; exact h sid e
    · rw [update_of_ne c]; exact ⟨e, rfl, id⟩
theorem Shut.mono (e : Ext S S') {y} : Shut ω S y → Shut ω S' y := fun ⟨p, sid, G, a, b, c⟩ => ⟨p, sid, G, (e p sid a).1, (e p sid a).2.1 ▸ b, (e p sid a).2.1 ▸ c⟩
theorem Holds.mono (e : Ext S S') {sid G a} : Holds S sid G a → Holds S' sid G a := fun ⟨i, cm, s, d, m, n⟩ =>
  ⟨i, cm, (e _ _ d).2.2 s, (e _ _ d).1, m, (e _ _ d).2.1 ▸ n⟩
theorem Holds.shut {sid a} {y : Use Γ.ρ} (h : Holds S sid y.group a) (hid : a.Hidden) : Shut ω S (spot y (ω a)) :=
  let ⟨_, _, _, d, _, n⟩ := h; ⟨_, sid, _, d, n ▸ hid, n ▸ key_spot ..⟩
theorem Holds.unique {b : Notes π Γ.ρ} (f : b.Fine C 5) {sid G a a'} (h : Holds b.sec sid G a) (h' : Holds b.sec sid G a') : a = a' :=
  let ⟨_, _, s, d, m, n⟩ := h; let ⟨_, _, _, d', m', n'⟩ := h'; n ▸ n' ▸ f.name (by norm_num) s d d' m m'
theorem Bad.mono (e : Ext S S') (g : ∀ y, T y ≠ none → T' y ≠ none) : Bad ω S T → Bad ω S' T' :=
  .imp (fun ⟨y, a, b⟩ => ⟨y, g _ a, b.mono e⟩) fun ⟨sid, sid', y, a, a', n, c, c', h, h', q⟩ => ⟨sid, sid', y, a, a', n, g _ c, g _ c', h.mono e, h'.mono e, q⟩
theorem Tie.mono (h : Tie ω S X T T') (e : Ext S S') (x : ∀ sid i j, X sid i j → X' sid i j) : Tie ω S' X' T T' :=
  ⟨h.root, h.lock, fun y c => h.pub y (mt (Shut.mono e) c), fun sid y v c => let ⟨a, p, q⟩ := h.full sid y v c; ⟨a, p.mono e, q⟩,
    fun y c => (h.only y c).imp_right (.imp (fun ⟨sid, y', a, p, q, r⟩ => ⟨sid, y', a, p, q.mono e, r⟩) fun ⟨sid, i, j, e, v, p, q⟩ => ⟨sid, i, j, e, v, p, x _ _ _ q⟩)⟩
theorem grows {y : Low π Γ R₀} {v} (y') (h : T y' ≠ none) : update T y (some v) y' ≠ none := by
  by_cases c : y' = y
  · subst c; simp
  · rwa [update_of_ne c]
theorem ro_grows (y : Low π Γ R₀) : ∀ r ∈ (ro Low.law y T).support, ∀ y', T y' ≠ none → r.2 y' ≠ none := fun r hr y' h => by
  rcases e : T y with _ | v
  · rw [ro_none _ e] at hr; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact grows y' h
  · rw [ro_some _ e] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h

/-! ## Single changes -/
/-- Both tables get a value at a point that holds no hidden root. -/
theorem Tie.both (h : Tie ω S X T T') {y : Low π Γ R₀} (hy : ∀ p, y = .pub p → ¬ Shut ω S p) (hy' : ¬ odd y) (v) :
    Tie ω S X (update T y (some v)) (update T' y (some v)) := by
  have same {y'} (e : T y' = T' y') : update T y (some v) y' = update T' y (some v) y' := by
    by_cases c : y' = y
    · subst c; simp
    · rwa [update_of_ne c, update_of_ne c]
  refine ⟨fun a => (update_of_ne (by rintro rfl; exact hy' rfl) ..).trans (h.root a), fun c => same (h.lock c), fun p c => same (h.pub p c), fun sid y' w c => ?_, fun p c => ?_⟩
  · obtain ⟨a, p, q, r⟩ := h.full sid y' w (by rwa [update_of_ne (by rintro rfl; exact hy' rfl)] at c)
    exact ⟨a, p, q, (entry_congr (update_of_ne (fun e => hy _ e.symm (p.shut q)) ..)).trans r⟩
  · by_cases d : .pub p = y
    · subst d; simp
    · rw [update_of_ne d] at c
      exact (h.only p c).imp (grows _) (.imp_left fun ⟨sid, y', a, p, q⟩ => ⟨sid, y', a, grows _ p, q⟩)
/-- Level 4 alone gets a value under same. -/
theorem Tie.alone (h : Tie ω S X T T') {sid i j e x} (shut : Shut ω S (.same sid i j e x)) (x' : X sid i j) (v) :
    Tie ω S X (update T (.pub (.same sid i j e x)) (some v)) T' := by
  refine ⟨fun a => (update_of_ne (by simp) ..).trans (h.root a), fun c => (update_of_ne (by simp) ..).trans (h.lock c),
    fun p c => (update_of_ne (by rintro ⟨⟩; exact c shut) ..).trans (h.pub p c), fun sid y' w c => ?_, fun p c => ?_⟩
  · obtain ⟨a, p, q, r⟩ := h.full sid y' w c
    exact ⟨a, p, q, (entry_congr (update_of_ne (fun e => spot_ne (Low.pub.inj e)) ..)).trans r⟩
  · by_cases d : p = .same sid i j e x
    · exact .inr (.inr ⟨_, _, _, _, _, d, x'⟩)
    · exact h.only p (by rwa [update_of_ne (by simpa using d)] at c)
/-- A cell gets the value that level 4 gets at its point. -/
theorem Tie.cell (h : Tie ω S X T T') {sid a} {y : Use Γ.ρ} (holds : Holds S sid y.group a) (hid : a.Hidden) (free : T (.pub (spot y (ω a))) = none) (v) {w}
    (e : entry (update T (.pub (spot y (ω a))) (some w)) (ω a) y = some v) : Tie ω S X (update T (.pub (spot y (ω a))) (some w)) (update T' (.cell sid y) (some v)) := by
  refine ⟨fun a => (update_of_ne (by simp) ..).trans (h.root a), fun c => (update_of_ne (by simp) ..).trans ((h.lock c).trans (update_of_ne (by simp) ..).symm),
    fun p c => (update_of_ne (by rintro ⟨⟩; exact c (holds.shut hid)) ..).trans ((h.pub p c).trans (update_of_ne (by simp) ..).symm), fun sid' y' v' c => ?_, fun p c => ?_⟩
  · by_cases d : Low.cell sid' y' = .cell (π := π) (R₀ := R₀) sid y
    · cases d; rw [update_self] at c; exact ⟨a, holds, hid, c ▸ e⟩
    · obtain ⟨a', p, q, r⟩ := h.full sid' y' v' (by rwa [update_of_ne d] at c)
      refine ⟨a', p, q, (entry_congr (update_of_ne (fun d => ?_) ..)).trans r⟩
      rw [entry_none.2 (d ▸ free)] at r; cases r
  · by_cases d : p = spot y (ω a)
    · exact .inr (.inl ⟨sid, y, a, by simp, holds, d⟩)
    · rw [update_of_ne (by simpa using d)] at c
      exact (h.only p c).imp (grows _) (.imp_left fun ⟨sid, y', a, p, q⟩ => ⟨sid, y', a, grows _ p, q⟩)

/-! ## Two programs side by side -/
/-- The program `c'` on tables of level 5 is followed by `c` on tables of level 4, short of `Bad`. -/
def Pair (ω : Values Γ) (S : Secs π Γ) (X X' : Dig → Party Γ.ρ → Party Γ.ρ → Prop) (L : α → β → Prop) (c' : OnLow π Γ R₀ α) (c : OnLow π Γ R₀ β) : Prop :=
  ∀ T T', Tie ω S X T T' → ∀ (g : α × Table π Γ R₀ → ℝ≥0∞) (f : β × Table π Γ R₀ → ℝ≥0∞), (∀ r, Bad ω S r.2 → g r = 0) →
    (∀ a b T T', L a b → Tie ω S X' T T' → g (a, T') ≤ f (b, T)) → mean (lawWith (ro Low.law) c' T') g ≤ mean (lawWith (ro Low.law) c T) f
theorem bad_zero (c : OnLow π Γ R₀ α) {g : α × Table π Γ R₀ → ℝ≥0∞} (hg : ∀ r, Bad ω S r.2 → g r = 0) (bad : Bad ω S T) : mean (lawWith (ro Low.law) c T) g = 0 :=
  le_zero_iff.1 (mean_le _ fun r hr => (hg r (lawWith_inv (fun y _ b r hr => b.mono .refl (ro_grows y r hr)) c bad r hr)).le)
namespace Pair
variable {X'' : Dig → Party Γ.ρ → Party Γ.ρ → Prop} {L : α → β → Prop} {L' : γ → δ → Prop} {c' : OnLow π Γ R₀ α} {c : OnLow π Γ R₀ β}
theorem pure {a b} (l : L a b) (x : ∀ sid i j, X sid i j → X' sid i j) : Pair ω S X X' L (pure a : OnLow π Γ R₀ α) (pure b) := fun _ _ h _ _ _ e => by
  simpa only [mean_lawWith_pure] using e _ _ _ _ l (h.mono .refl x)
theorem bind (h : Pair ω S X X' L c' c) {f' : α → OnLow π Γ R₀ γ} {f : β → OnLow π Γ R₀ δ} (h' : ∀ a b, L a b → Pair ω S X' X'' L' (f' a) (f b)) :
    Pair ω S X X'' L' (c' >>= f') (c >>= f) := fun T T' t g f₁ z e => by
  simp only [mean_lawWith_seq]
  exact h T T' t _ _ (fun r b => bad_zero _ z b) fun a b T T' l t => h' a b l T T' t g f₁ z e
theorem sample (l : PMF α) (x : ∀ sid i j, X sid i j → X' sid i j) : Pair ω S X X' Eq (sample l : OnLow π Γ R₀ α) (sample l) := fun _ _ h _ _ _ e => by
  simp only [mean_lawWith_sample]; exact mean_mono _ fun a _ => e _ _ _ _ rfl (h.mono .refl x)
theorem widen (h : Pair ω S X X' L c' c) (x : ∀ sid i j, X' sid i j → X'' sid i j) : Pair ω S X X'' L c' c :=
  fun T T' t g f z e => h T T' t g f z fun a b T T' l t => e a b T T' l (t.mono .refl x)
theorem read {y : Low π Γ R₀} (hy : ¬ odd y) : Pair ω S X X Eq (low y) (low y) := fun T T' t g f z e => by
  simp only [low, lawWith_call]
  by_cases s : ∃ p, y = .pub p ∧ Shut ω S p
  · obtain ⟨p, rfl, s⟩ := s
    refine (mean_le _ fun r hr => (z r (.inl ⟨p, ?_, s⟩)).le).trans zero_le
    rcases a : T' (.pub p) with _ | v
    · rw [ro_none _ a] at hr; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; simp
    · exact ro_grows _ r hr _ (by simp [a])
  have eq : T y = T' y := by
    cases y with
    | pub p => exact t.pub p fun c => s ⟨p, rfl, c⟩
    | lock c => exact t.lock c
    | _ => exact (hy rfl).elim
  rcases a : T' y with _ | v
  · rw [ro_none _ a, ro_none _ (eq.trans a), mean_map, mean_map]
    exact mean_mono _ fun v _ => e _ _ _ _ rfl (t.both (fun p d c => s ⟨p, d, c⟩) hy v)
  · rw [ro_some _ a, ro_some _ (eq.trans a), mean_pure, mean_pure]; exact e _ _ _ _ rfl t
/-- A program that reads no root under a name and no cell. -/
theorem plain (hc : c'.Calls odd 0) : Pair ω S X X Eq c' c' := by
  induction c' with
  | ret a => exact pure rfl fun _ _ _ => id
  | draw l k ih => exact (sample l fun _ _ _ => id).bind fun a _ e => e ▸ ih a (hc a)
  | ask y k ih => exact (read (by simpa using hc.1)).bind fun a _ e => e ▸ ih a (by simpa using hc.2 a)
theorem each {m : ℕ} (Y : ℕ → Dig → Party Γ.ρ → Party Γ.ρ → Prop) {L : Fin m → α → β → Prop} {f' : Fin m → OnLow π Γ R₀ α} {f : Fin m → OnLow π Γ R₀ β}
    (h : ∀ k : Fin m, Pair ω S (Y k) (Y (k + 1)) (L k) (f' k) (f k)) : Pair ω S (Y 0) (Y m) (fun v w => ∀ k, L k (v k) (w k)) (each m f') (each m f) := by
  induction m generalizing Y with
  | zero => exact pure (fun k => k.elim0) fun _ _ _ => id
  | succ m ih =>
    exact (h 0).bind fun _ _ l => (ih (fun k => Y (k + 1)) fun k => h k.succ).bind fun _ _ l' => pure (fun k => Fin.cases l l' k) fun _ _ _ => id
end Pair

end Glaze.Game.Generated.Plants.Rooting
