import Glaze.Game.Quantum.Proof.Pool.PartedDefs
/-! # Points under seeds: the tables of the late box and of the world -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Common.Hop (Keyed.Call Keyed.Cell Keyed.Call.Reply Keyed.Cell.Ans Keyed.Cell.law)
open Finset hiding image
open Hybrid (PadOp Rest)
open Sides (Hosts boxed)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr m : ℕ}

/-! ## Tests that do not see a cell drawn ahead -/
section
variable {X : Type} {Y : X → Type} {μ : (x : X) → PMF (Y x)}
/-- The table with the value v at z. -/
def filed (T : Tab Y) (z : X) (v : Y z) : Tab Y := update T z (some v)
theorem filed_self (T : Tab Y) (z v) : filed T z v z = some v := update_self ..
theorem filed_ne {T : Tab Y} {z z' v} (h : z' ≠ z) : filed T z v z' = T z' := update_of_ne h ..
theorem ro_new {T : Tab Y} {z} (h : T z = none) : ro μ z T = (μ z).map fun v => (v, filed T z v) := ro_none μ h
def Blind (μ : (x : X) → PMF (Y x)) (G : Tab Y → ℝ≥0∞) : Prop := ∀ T c, T c = none → G T ≤ Common.mean (μ c) fun v => G (filed T c v)
theorem blind_mix {β : Type} (l : PMF β) {G : β → Tab Y → ℝ≥0∞} (h : ∀ b, Blind μ (G b)) : Blind μ fun T => Common.mean l (G · T) := fun T c e =>
  (Common.mean_mono _ fun b _ => h b T c e).trans (mean_comm ..).le
theorem blind_ro (z : X) {F : Y z × Tab Y → ℝ≥0∞} (h : ∀ r, Blind μ fun T => F (r, T)) : Blind μ fun T => Common.mean (ro μ z T) F := fun T c e => by
  unfold filed
  by_cases u : z = c
  · subst u
    simp only [ro_none μ e, ro_some μ (update_self ..), Common.mean_map, Common.mean_pure, le_refl]
  rcases v : T z with _ | y
  · simp only [ro_none μ v, fun y => ro_none μ ((update_of_ne u (some y) T).trans v), Common.mean_map]
    rw [mean_comm]
    refine Common.mean_mono _ fun y _ => (h y _ c ((update_of_ne (Ne.symm u) ..).trans e)).trans_eq ?_
    simp only [filed, update_comm u]
  · simp only [ro_some μ v, fun w => ro_some μ ((update_of_ne u (some w) T).trans v), Common.mean_pure]
    exact h y T c e
theorem blind_law (p : Prog X Y α) {G : α × Tab Y → ℝ≥0∞} (h : ∀ a, Blind μ fun T => G (a, T)) :
    Blind μ fun T => Common.mean (lawWith (σ := Tab Y) (ro μ) p T) G := by
  induction p with
  | ret a => simpa only [lawWith, Common.mean_pure] using h a
  | draw l k ih => simpa only [lawWith, Common.mean_bind] using blind_mix l ih
  | ask x k ih => simpa only [lawWith, Common.mean_bind] using blind_ro x (F := fun r => Common.mean (lawWith (σ := Tab Y) (ro μ) (k r.1) r.2) G) ih
end
abbrev Box (V : Z → Type) (Γ : Setting) (m : ℕ) := Tab (Ground (Γ := Γ) V) × List (Fin m × Dig) × Tab (Cells Γ m)
/-- The late box on the left, and the oracles of the world on the right. -/
def hosts (ν : (z : Z) → PMF (V z)) (m : ℕ) : Hosts (Both V Γ m) (Ground (Γ := Γ) V) where
  σ := Box V Γ m
  σ' := Tab (Ground V)
  host := boxed (laws ν) (cells Γ m) late
  host' := ro (laws ν)
  Good G := ∀ T s, Blind (cells Γ m) fun U => G (T, s, U)
  const _ _ _ _ _ _ := (Common.mean_const ..).ge
  mix _ l _ h T s := blind_mix l fun b => h b T s
  step x G h T s := by
    rcases x with x | x <;> simp only [boxed, Common.mean_map]
    exacts [blind_law _ fun r => h r.1 T r.2, blind_mix _ fun r => h r.1 r.2 s]
variable {ν : (z : Z) → PMF (V z)} {a : Box V Γ m} {t : Tab (Ground (Γ := Γ) V)} {e : ℝ≥0∞} {k : ℕ}
theorem host_own {j n} (h : (j, n) ∈ a.2.1) (apart : ∀ p ∈ a.2.1, p.2 = n → p.1 = j) (x) : (hosts ν m).host (.inl (.ask n x)) a =
    (ro (cells Γ m) (.own j x) a.2.2).map fun r => (r.1, a.1, a.2.1, r.2) := by
  simp only [hosts, boxed, late]
  split
  next p u =>
    obtain rfl := apart p (List.mem_of_find?_eq_some u) (by simpa using List.find?_some u)
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun r => PMF.pure_map ..))
  next u => simpa using List.find?_eq_none.1 u _ h
theorem host_base {n} (h : ∀ j, (j, n) ∉ a.2.1) (x) : (hosts ν m).host (.inl (.ask n x)) a =
    (ro (cells Γ m) (.base n x) a.2.2).map fun r => (r.1, a.1, a.2.1, r.2) := by
  simp only [hosts, boxed, late]
  split
  next p u => exact (h p.1 ((show p.2 = n by simpa using List.find?_some u) ▸ List.mem_of_find?_eq_some u)).elim
  next => exact (PMF.map_bind ..).trans (congrArg _ (funext fun r => PMF.pure_map ..))
theorem host_show {j} (h : ∀ n, (j, n) ∉ a.2.1) : (hosts ν m).host (.inl (.show j)) a =
    (Common.unif Dig).map fun n => (n, a.1, a.2.1 ++ [(j, n)], a.2.2) := by
  simp only [hosts, boxed, late]
  split
  next p u => exact (h p.2 ((show p.1 = j by simpa using List.find?_some u) ▸ List.mem_of_find?_eq_some u)).elim
  next => exact (PMF.map_bind ..).trans (congrArg _ (funext fun r => PMF.pure_map ..))

theorem right_some {β : Type} {Rel} {p : On Γ (Both V Γ m) α} {g y} (v : t g = some y) {f : Ground V g → Work V Γ β} (u : (hosts ν m).Sim Rel e p a (f y) t) :
    (hosts ν m).Sim Rel e p a (.ask (.other g) f) t := Hosts.Sim.sure_right (H := hosts ν m) (ro_some (laws ν) v) u
theorem right_none {γ : Type} {g} (v : t g = none) {μ : PMF γ} {r : γ → Ground V g} (u : μ.map r = laws ν g) (f : Ground V g → Work V Γ α) :
    (hosts ν m).Right (.ask (.other g) f) t μ (fun b => f (r b)) fun b => filed t g (r b) :=
  Hosts.Right.call (H := hosts ν m) ((ro_new v).trans (by rw [← u, PMF.map_comp]; rfl)) f

theorem left_some {β : Type} {Rel} {p : Work V Γ β} {x y s} (v : (hosts ν m).host x a = .pure (y, s)) {f : Both V Γ m x → On Γ (Both V Γ m) α}
    (u : (hosts ν m).Sim Rel e (f y) s p t) : (hosts ν m).Sim Rel e (.ask (.other x) f) a p t := Hosts.Sim.sure_left (H := hosts ν m) v u
theorem left_call {γ : Type} {x} {μ : PMF γ} {r : γ → Both V Γ m x} {s : γ → Box V Γ m} (v : (hosts ν m).host x a = μ.map fun b => (r b, s b))
    (f : Both V Γ m x → On Γ (Both V Γ m) α) : (hosts ν m).Left (.ask (.other x) f) a μ (fun b => f (r b)) s := Hosts.Left.call (H := hosts ν m) v f

/-! ## The tables -/
/-- Points under a listed seed read the cells of its handle, which hold the written values and the second copy. -/
structure Tabs (k : ℕ) (W : Tab (Ora₂.Ans (Γ := Γ))) (S : Set Dig) (a : Box V Γ m) (t : Tab (Ground (Γ := Γ) V)) : Prop where
  past : ∀ g, Past g → (∀ z, g ≠ two z) → a.1 g = t g
  free : ∀ (x : Leg Γ) n, n ∉ S → (a.2.2 (.base n x)).map (x.val n) = t (one (x.point n)) ∧ t (two (x.point n)) = none ∧ W (x.point n) = none
  own : ∀ j n (x : Leg Γ), (j, n) ∈ a.2.1 → (a.2.2 (.own j x)).map (x.val n) = (W (x.point n)).or (t (two (x.point n)))
  later : ∀ j : Fin m, k ≤ j → (∀ x, a.2.2 (.own j x) = none) ∧ ∀ n, (j, n) ∉ a.2.1
  seeds : ∀ n, n ∈ S ↔ ∃ j, (j, n) ∈ a.2.1
  apart : ∀ p ∈ a.2.1, ∀ p' ∈ a.2.1, p.1 = p'.1 ↔ p.2 = p'.2
  few : S.encard ≤ k
variable {W W' : Tab (Ora₂.Ans (Γ := Γ))} {S : Set Dig}
theorem Tabs.congr (h : Tabs k W S a t) (u : ∀ (x : Leg Γ) n, W' (x.point n) = W (x.point n)) : Tabs k W' S a t :=
  ⟨h.past, fun x n c => u x n ▸ h.free x n c, fun j n x c => u x n ▸ h.own j n x c, h.later, h.seeds, h.apart, h.few⟩
theorem tabs_start : Tabs (V := V) (m := m) 0 (fun _ => none) ∅ (fun _ => none, [], fun _ => none) (fun _ : Floor Γ Z => none) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => nofun, fun _ _ => ⟨fun _ => rfl, fun _ => nofun⟩, by simp, nofun, by simp⟩
/-- A call that passes the box. -/
theorem Tabs.ground (h : Tabs k W S a t) {g} (p : Past g) (n : ∀ z, g ≠ two z) :
    (hosts ν m).Twins (fun _ a t => Tabs k W S a t) e ((ground g).via route : On Γ _ _) a (ground g) t := by
  refine .inr ⟨below g, call g, via_call .., rfl, ?_⟩
  rw [Pool.ground, via_call, route, below_past p]
  have u := h.past g p n
  rcases v : t g with _ | y
  · refine .both (μ := laws ν g) (left_call (x := .inr g) (r := id) (s := fun y => (filed a.1 g y, a.2)) ?_ _)
      (right_none v (PMF.map_id _) _) fun y _ => .pure ⟨rfl, ?_⟩
    · simp only [hosts, boxed, ro_new (u.trans v), PMF.map_comp]; rfl
    have o (x : Leg Γ) (s) : one (x.point s) ≠ g := by rintro rfl; exact nomatch (x.seed s).symm.trans p
    refine ⟨fun g' p' n' => ?_, fun x s c => ?_, fun j s x c => ?_, h.later, h.seeds, h.apart, h.few⟩
    · by_cases d : g' = g
      · subst d; simp only [filed_self, id]
      · simp only [filed_ne d, h.past g' p' n']
    · simpa only [filed_ne (o x s), filed_ne (n _).symm] using h.free x s c
    · simpa only [filed_ne (n _).symm] using h.own j s x c
  · refine left_some (x := .inr g) (y := y) (s := a) ?_ (right_some v (.pure ⟨rfl, h⟩))
    simp only [hosts, boxed, ro_some _ (u.trans v), PMF.pure_map]
/-- A point under a seed. -/
theorem Tabs.point (h : Tabs k W S a t) (x : Leg Γ) (n : Dig) : (hosts ν m).Sim (fun _ r r' => r.1 = r'.1 ∧ Tabs k W S r.2 r'.2) e
    (Extract.lift (asked x n) : On Γ _ _) a ((W (x.point n)).elim (if n ∈ S then Pool.ground (two (x.point n)) else Pool.ground (one (x.point n))) pure) t := by
  by_cases c : n ∈ S
  · obtain ⟨j, s⟩ := (h.seeds n).1 c
    have host := host_own (ν := ν) s (fun p hp u => (h.apart p hp _ s).2 u) x
    have u := h.own j n x s
    rcases v : a.2.2 (.own j x) with _ | y <;> rw [v] at u
    · obtain ⟨w, w'⟩ := Option.or_eq_none_iff.1 u.symm
      rw [w, Option.elim_none, if_pos c]
      refine .both (μ := x.law) (left_call (x := .inl (.ask n x)) (r := id) (s := fun y => (a.1, a.2.1, filed a.2.2 (.own j x) y)) ?_ _)
        (right_none (g := two (x.point n)) w' (x.law_val n) _)
        fun y _ => .pure ⟨rfl, ?_⟩
      · rw [host, ro_new v, PMF.map_comp]; rfl
      refine ⟨fun g p d => ?_, fun x' n' c' => ?_, fun j' n' x' s' => ?_, fun j' l => ⟨fun x' => ?_, (h.later j' l).2⟩, h.seeds, h.apart, h.few⟩
      · exact (h.past g p d).trans (filed_ne (d _)).symm
      · have : two (Z := Z) (x'.point n') ≠ two (x.point n) := fun u => c' ((Leg.inj (by simpa using u)).2 ▸ c)
        simpa only [filed_ne this, filed_ne (show one (Z := Z) (x'.point n') ≠ two (x.point n) from nofun),
          filed_ne (show Keyed.Cell.base n' x' ≠ .own j x from nofun)] using h.free x' n' c'
      · by_cases d : j' = j ∧ x' = x
        · obtain ⟨rfl, rfl⟩ := d
          obtain rfl : n' = n := (h.apart _ s' _ s).1 rfl
          simp only [filed_self, w, Option.map_some, Option.none_or]
        · have d₁ : Keyed.Cell.own (N := Dig) j' x' ≠ .own j x := fun u => d (by simpa using u)
          have d₂ : two (Z := Z) (x'.point n') ≠ two (x.point n) := fun u =>
            let ⟨b, b'⟩ := Leg.inj (by simpa using u : x'.point n' = x.point n); d ⟨(h.apart _ s' _ s).2 b', b⟩
          simpa only [filed_ne d₁, filed_ne d₂] using h.own j' n' x' s'
      · have : Keyed.Cell.own (N := Dig) j' x' ≠ .own j x := fun u => (h.later j' l).2 n ((by simpa using u : j' = j ∧ _).1 ▸ s)
        exact (filed_ne this).trans ((h.later j' l).1 x')
    · refine left_some (x := .inl (.ask n x)) (y := y) (s := a) (by rw [host, ro_some _ v, PMF.pure_map]; rfl) ?_
      rcases w : W (x.point n) with _ | z <;> rw [w] at u
      · rw [Option.elim_none, if_pos c]
        exact right_some (g := two (x.point n)) u.symm (.pure ⟨rfl, h⟩)
      · exact .pure ⟨Option.some_injective _ u, h⟩
  · have host := host_base (ν := ν) (fun j s => c ((h.seeds n).2 ⟨j, s⟩)) x
    obtain ⟨u, -, w⟩ := h.free x n c
    rw [w, Option.elim_none, if_neg c]
    rcases v : a.2.2 (.base n x) with _ | y <;> rw [v] at u
    · refine .both (μ := x.law) (left_call (x := .inl (.ask n x)) (r := id) (s := fun y => (a.1, a.2.1, filed a.2.2 (.base n x) y)) ?_ _)
        (right_none (g := one (x.point n)) u.symm (x.law_val n) _)
        fun y _ => .pure ⟨rfl, ?_⟩
      · rw [host, ro_new v, PMF.map_comp]; rfl
      refine ⟨fun g p d => ?_, fun x' n' c' => ?_, fun j' n' x' s' => ?_, fun j' l => ⟨fun x' => ?_, (h.later j' l).2⟩, h.seeds, h.apart, h.few⟩
      · exact (h.past g p d).trans (filed_ne (by rintro rfl; exact nomatch (x.seed n).symm.trans p) ..).symm
      · have d₀ : two (Z := Z) (x'.point n') ≠ one (x.point n) := nofun
        by_cases d : n' = n ∧ x' = x
        · obtain ⟨rfl, rfl⟩ := d
          simpa only [filed_self, Option.map_some, filed_ne d₀, true_and] using (h.free x' n' c').2
        · have d₁ : Keyed.Cell.base (H := Fin m) n' x' ≠ .base n x := fun u => d (by simpa using u)
          have d₂ : one (Z := Z) (x'.point n') ≠ one (x.point n) := fun u => d (Leg.inj (by simpa using u : x'.point n' = x.point n)).symm
          simpa only [filed_ne d₀, filed_ne d₁, filed_ne d₂] using h.free x' n' c'
      · simpa only [filed_ne (show two (Z := Z) (x'.point n') ≠ one (x.point n) from nofun),
          filed_ne (show Keyed.Cell.own j' x' ≠ .base n x from nofun)] using h.own j' n' x' s'
      · exact (filed_ne (show Keyed.Cell.own j' x' ≠ .base n x from nofun)).trans ((h.later j' l).1 x')
    · exact left_some (x := .inl (.ask n x)) (y := y) (s := a) (by rw [host, ro_some _ v, PMF.pure_map]; rfl) (right_some (g := one (x.point n)) u.symm (.pure ⟨rfl, h⟩))
/-- A new seed takes the next handle. -/
theorem Tabs.named (h : Tabs k W S a t) (l : k < m) {n} (c : n ∉ S) : Tabs (k + 1) W (insert n S) (a.1, a.2.1 ++ [(⟨k, l⟩, n)], a.2.2) t := by
  have old := h.later ⟨k, l⟩ le_rfl
  have new {j} (s : (j, n) ∈ a.2.1) : False := c ((h.seeds n).2 ⟨j, s⟩)
  refine ⟨h.past, fun x n' c' => h.free x n' fun u => c' (.inr u), fun j n' x s => ?_, fun j u => ⟨(h.later j (by omega)).1, fun n' s => ?_⟩,
    fun n' => ?_, fun p s p' s' => ?_, (Set.encard_insert_le ..).trans (by push_cast; exact add_le_add h.few le_rfl)⟩
  · rcases List.mem_append.1 s with s | s
    · exact h.own j n' x s
    · cases List.mem_singleton.1 s
      simp only [old.1, (h.free x _ c).2, Option.map_none, Option.or_none]
  · rcases List.mem_append.1 s with s | s
    · exact (h.later j (by omega)).2 n' s
    · cases List.mem_singleton.1 s; simp at u
  · simp only [Set.mem_insert_iff, h.seeds, List.mem_append, List.mem_singleton, Prod.mk.injEq]
    exact ⟨fun u => u.elim (fun u => ⟨_, .inr ⟨rfl, u⟩⟩) fun ⟨j, u⟩ => ⟨j, .inl u⟩, fun ⟨j, u⟩ => u.elim (fun u => .inr ⟨j, u⟩) fun u => .inl u.2⟩
  · rcases List.mem_append.1 s with s | s <;> rcases List.mem_append.1 s' with s' | s'
    · exact h.apart p s p' s'
    · obtain rfl := List.mem_singleton.1 s'
      exact iff_of_false (fun u => old.2 p.2 ((show p.1 = ⟨k, l⟩ from u) ▸ s)) fun u => new (j := p.1) ((show p.2 = n from u) ▸ s)
    · obtain rfl := List.mem_singleton.1 s
      exact iff_of_false (fun u => old.2 p'.2 ((show p'.1 = ⟨k, l⟩ from u.symm) ▸ s')) fun u => new (j := p'.1) ((show p'.2 = n from u.symm) ▸ s')
    · rw [List.mem_singleton.1 s, List.mem_singleton.1 s']; simp
/-- A value that is written under a seed is drawn ahead in the cell of its handle. -/
theorem Tabs.filled (h : Tabs k W S a t) {x : Leg Γ} {n j} (s : (j, n) ∈ a.2.1) (y : x.Ans) :
    Tabs k (update W (x.point n) (some (x.val n y))) S (a.1, a.2.1, filed a.2.2 (.own j x) y) t := by
  have c := (h.seeds n).2 ⟨j, s⟩
  refine ⟨h.past, fun x' n' c' => ?_, fun j' n' x' s' => ?_, fun j' l => ⟨fun x' => ?_, (h.later j' l).2⟩, h.seeds, h.apart, h.few⟩
  · have : x'.point n' ≠ x.point n := fun u => c' ((Leg.inj u).2 ▸ c)
    simpa only [update_of_ne this, filed_ne (show Keyed.Cell.base n' x' ≠ .own j x from nofun)] using h.free x' n' c'
  · by_cases d : j' = j ∧ x' = x
    · obtain ⟨rfl, rfl⟩ := d
      obtain rfl : n' = n := (h.apart _ s' _ s).1 rfl
      simp only [update_self, filed_self, Option.map_some, Option.some_or]
    · have d₁ : Keyed.Cell.own (N := Dig) j' x' ≠ .own j x := fun u => d (by simpa using u)
      have d₂ : x'.point n' ≠ x.point n := fun u => let ⟨b, b'⟩ := Leg.inj u; d ⟨(h.apart _ s' _ s).2 b', b⟩
      simpa only [filed_ne d₁, update_of_ne d₂] using h.own j' n' x' s'
  · have : Keyed.Cell.own (N := Dig) j' x' ≠ .own j x := fun u => (h.later j' l).2 n ((by simpa using u : j' = j ∧ _).1 ▸ s)
    exact (filed_ne this).trans ((h.later j' l).1 x')

end Glaze.Game.Quantum.Pool.Seeds.Apart
