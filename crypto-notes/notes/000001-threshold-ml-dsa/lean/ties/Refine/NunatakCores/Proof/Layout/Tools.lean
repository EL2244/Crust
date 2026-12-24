import Refine.NunatakCores.Proof.Layout.Calls
import Refine.NunatakCores.Proof.Profile
/-! # Steps of scripts, and sizes under a row -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
set_option linter.unusedSectionVars false
variable [Fl] {α β : Type} {M n : ℕ} {c : circuit.Builder}

theorem then_spec {C : Type} {x : Script C α} {f : α → Script C β} {c : C} {P : α → C → Prop} {Q : β × C → Prop}
    (h : x c ⦃ a d => P a d ⦄) (k : ∀ a d, P a d → f a d ⦃ r => Q r ⦄) : (x >>= f) c ⦃ r => Q r ⦄ := by
  rw [run_bind]; exact spec_bind h fun ⟨a, d⟩ p => k a d p
theorem map_spec {C : Type} {x : Script C α} {f : α → β} {c : C} {P : α → C → Prop} {Q : β × C → Prop}
    (h : x c ⦃ a d => P a d ⦄) (k : ∀ a d, P a d → Q (f a, d)) : (f <$> x) c ⦃ r => Q r ⦄ := by
  rw [run_map]; exact spec_bind h fun ⟨a, d⟩ p => .ret (k a d p)
theorem item_here {C : Type} {l : List α} {i : ℕ} (c : C) (h : i < l.length) : item l i c ⦃ a d => a = l[i] ∧ d = c ⦄ :=
  spec_of_eq (item_eq c h) ⟨rfl, rfl⟩
/-- A map over 0, …, k - 1. -/
theorem range_ok (k K : ℕ) (f : ℕ → Build β) (R : ℕ → β → circuit.Builder → Prop) (h : St M c n) (hn : n + k * K < 2 ^ 31)
    (lasts : ∀ a b c c', Ext c c' → R a b c → R a b c')
    (hs : ∀ i < k, ∀ d m, Ext c d → St M d m → m + K < 2 ^ 31 → f i d ⦃ b c' => St M c' (m + K) ∧ Ext d c' ∧ R i b c' ⦄) :
    (List.range k).mapM f c ⦃ out c' => St M c' (n + k * K) ∧ Ext c c' ∧ out.length = k ∧ ∀ i (h : i < out.length), R i out[i] c' ⦄ := by
  refine spec_mono ((countedSt M).mapM (List.range k) f R K h (by simpa) lasts fun a ha => hs a (List.mem_range.1 ha)) ?_
  rintro ⟨out, c'⟩ ⟨a, b, d⟩
  obtain ⟨e, g⟩ := List.forall₂_iff_get.1 d
  exact ⟨by simpa using a, b, by simpa using e.symm, fun i hi => by simpa using g i (e ▸ hi) hi⟩
/-- A map over a list, by place. -/
theorem list_ok (l : List α) (K : ℕ) (f : α → Build β) (R : α → β → circuit.Builder → Prop) (h : St M c n) (hn : n + l.length * K < 2 ^ 31)
    (lasts : ∀ a b c c', Ext c c' → R a b c → R a b c')
    (hs : ∀ a ∈ l, ∀ d m, Ext c d → St M d m → m + K < 2 ^ 31 → f a d ⦃ b c' => St M c' (m + K) ∧ Ext d c' ∧ R a b c' ⦄) :
    l.mapM f c ⦃ out c' => St M c' (n + l.length * K) ∧ Ext c c' ∧ out.length = l.length ∧
      ∀ i (h : i < l.length) (h' : i < out.length), R l[i] out[i] c' ⦄ := by
  refine spec_mono ((countedSt M).mapM l f R K h hn lasts hs) ?_
  rintro ⟨out, c'⟩ ⟨a, b, d⟩
  obtain ⟨e, g⟩ := List.forall₂_iff_get.1 d
  exact ⟨a, b, e.symm, fun i hi hi' => by simpa using g i hi hi'⟩
theorem times_each (k K : ℕ) (x : Build β) (R : β → circuit.Builder → Prop) (h : St M c n) (hn : n + k * K < 2 ^ 31)
    (lasts : ∀ b c c', Ext c c' → R b c → R b c')
    (hs : ∀ d m, Ext c d → St M d m → m + K < 2 ^ 31 → x d ⦃ b c' => St M c' (m + K) ∧ Ext d c' ∧ R b c' ⦄) :
    times k x c ⦃ out c' => St M c' (n + k * K) ∧ Ext c c' ∧ out.length = k ∧ ∀ b ∈ out, R b c' ⦄ := by
  refine spec_mono (range_ok k K (fun _ => x) (fun _ => R) h hn (fun _ => lasts) fun _ _ => hs) ?_
  rintro ⟨out, c'⟩ ⟨a, b, d, e⟩
  exact ⟨a, b, d, fun y hy => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy; exact e i hi⟩
theorem St.mono (h : St M c n) {m} (hm : n ≤ m) : St M c m := (countedSt M).mono h hm
theorem Ext.trans {a b c} (x : Ext a b) (y : Ext b c) : Ext a c := (countedSt 0).trans x y
theorem ExtJ.trans {J a b c} (x : ExtJ J a b) (y : ExtJ J b c) : ExtJ J a c := (countedJ 0 J).trans x y
theorem Ext.refl (c) : Ext c c := (countedSt 0).refl c
theorem St.latest_le (h : St M c n) (hM : 10000 ≤ M) (hn : n < 2 ^ 31) : latest c.P ≤ 22 * M := by
  have := h.2
  by_contra! x
  have : (22 * M + 1) * M ≤ latest c.program.plan * M := Nat.mul_le_mul_right _ x
  nlinarith

/-! ## Sizes -/
variable {p : Profile} {r : Roles}
theorem listed_small {U j : ℕ} (h : j ∈ listed U) : j < 32 := by simp [listed] at h; exact h.1
theorem _root_.Refine.NunatakCores.IsRoles.signers (hr : IsRoles p r) : (listed r.signers.val).length = T p := by rw [listed_length]; exact hr.1.1
theorem signer_eq {j : ℕ} (h : j < (listed r.signers.val).length) : (listed r.signers.val)[j] = signer r j := by simp [signer, h]
theorem _root_.Refine.NunatakCores.IsRoles.signer_lt (hr : IsRoles p r) {j : ℕ} (h : j < T p) : signer r j < 32 := by
  rw [← signer_eq (hr.signers ▸ h)]; exact listed_small (List.getElem_mem _)
theorem _root_.Refine.NunatakCores.Row.T_le (hp : Row p) : 2 ≤ T p ∧ T p ≤ 9 := by have := hp.f_le; unfold T; omega
theorem plain_own {j : ℕ} (h : j < 32) : Plain c (own j) := by show (word j).val < 32; rwa [word_val (by omega)]
theorem sized (p : Profile) (side : ℕ) : Sized p (size p side) := by unfold size Sized; split <;> simp
/-- The bound on the lanes of one slot. -/
def room (p : Profile) : ℕ := 112128 / p.slots.val
theorem room_all : ∀ x ∈ shapes, ∀ t ∈ [1, 3, 6], ∀ s < x.2, 10000 ≤ 112128 / x.2 ∧
    64 * ((runs' x.1 x.2 1280 s).map (·.2)).sum ≤ 112128 / x.2 ∧ 64 * t * ((runs' x.1 x.2 (1536 / t) s).map (·.2)).sum ≤ 112128 / x.2 := by
  decide +kernel
theorem placesIn_eq (hp : Row p) (side : ℕ) {s : ℕ} (hs : s < p.slots.val) : placesIn p side s = ((runs p (size p side) s).map (·.2)).sum := by
  rw [placesIn, ← hp.spread_runs (sized p side) hs, spread_length]
theorem _root_.Refine.NunatakCores.Row.room (hp : Row p) {s : ℕ} (hs : s < p.slots.val) : 10000 ≤ room p ∧ p.slots.val * room p ≤ 112128 ∧
    64 * placesIn p 0 s ≤ room p ∧ 64 * p.stages.val * placesIn p 1 s ≤ room p := by
  have := room_all _ hp.shape p.stages.val (by rcases hp.stages with e | e | e <;> simp [e]) s hs
  rw [placesIn_eq hp 0 hs, placesIn_eq hp 1 hs]
  exact ⟨this.1, Nat.mul_div_le .., this.2.1, this.2.2⟩
theorem _root_.Refine.NunatakCores.Row.groups_le (hp : Row p) (side : ℕ) {s : ℕ} (hs : s < p.slots.val) :
    0 < groupsIn p side s ∧ groupsIn p side s ≤ placesIn p side s := by
  have l : 0 < (runs p (size p side) s).length := by rw [runs_length]; exact hp.lines_le.1
  have m : (runs p (size p side) s)[0]! ∈ runs p (size p side) s := by simp [l]
  exact ⟨hp.run_pos (sized p side) hs _ m, placesIn_eq hp side hs ▸ List.single_le_sum (by simp) _ (List.mem_map_of_mem m)⟩
theorem lanes_le (hp : Row p) {o : items.Order} (ho : attempts o ≤ 64) {s : ℕ} (hs : s < p.slots.val) :
    lanes p o 0 s ≤ room p ∧ lanes p o 1 s ≤ room p := by
  obtain ⟨-, -, a, b⟩ := hp.room hs
  refine ⟨le_trans ?_ a, le_trans ?_ b⟩ <;> simp only [lanes] <;> simp <;> gcongr
theorem entries_count (l : List (List Bool)) (t : ℕ) (h : ∀ a ∈ l, a.length = 1 + t) (b : Bool) :
    (entries l).count (0, b) ≤ l.length ∧ (entries l).count (1, b) ≤ l.length * t := by
  induction l with
  | nil => simp [entries]
  | cons a l ih =>
    obtain ⟨x, y⟩ := ih fun a ha => h a (by simp [ha])
    have e := h a (by simp)
    obtain ⟨u, a, rfl⟩ : ∃ u a', a = u :: a' := by
      cases a with
      | nil => simp only [List.length_nil] at e; omega
      | cons u a => exact ⟨_, _, rfl⟩
    have z : (a.mapIdx fun i b => (min (i + 1) 1, b)).count (0, b) = 0 := List.count_eq_zero.2 (by simp [List.mem_mapIdx])
    have w : (a.mapIdx fun i b => (min (i + 1) 1, b)).count (1, b) ≤ t := List.count_le_length.trans (by simp at e ⊢; omega)
    simp only [entries, List.flatMap_cons, List.count_append, List.mapIdx_cons, List.count_cons, List.length_cons] at *
    refine ⟨by split <;> omega, ?_⟩
    rw [Nat.add_mul, if_neg (by simp)]; omega
theorem tally_most {terms preparers o} (h : Accepts p terms preparers o) (b : Bool) :
    tally o 0 b ≤ attempts o ∧ tally o 1 b ≤ attempts o * p.stages.val := by
  have := entries_count (carries o) p.stages.val (by simpa [carries] using h.2.2.2.2) b
  simpa [carries, tally, attempts] using this
theorem flat_get (l : List (List α)) (k : ℕ) (h : ∀ x ∈ l, x.length = k) (i : ℕ) (hi : i < l.flatten.length) :
    ∃ h' : i / k < l.length, l.flatten[i] ∈ l[i / k] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have e := h a (by simp)
    by_cases c : i < k
    · exact ⟨by simp [Nat.div_eq_of_lt c], by simp [Nat.div_eq_of_lt c, List.getElem_append_left (e ▸ c : i < a.length)]⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      obtain ⟨u, v⟩ := ih (fun x hx => h x (by simp [hx])) j (by simp at hi ⊢; omega)
      have k0 : 0 < k := by
        rcases k with _ | k
        · have : (a :: l).flatten = [] := List.flatten_eq_nil_iff.2 fun x hx => List.length_eq_zero_iff.1 (h x hx)
          simp [this] at hi
        · omega
      have d : (k + j) / k = j / k + 1 := Nat.add_div_left _ k0
      refine ⟨by simp [d, u], ?_⟩
      simp only [d, List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]; simpa [e] using v
theorem runs_pairs (hp : Row p) {s : ℕ} (hs : s < p.slots.val) (side : ℕ) :
    pairs (vec ((runs p (size p side) s).map fun x => (word x.1, word x.2))) = runs p (size p side) s := by
  have := hp.lines_le
  have b : size p side ≤ 1536 := by have := hp.block_eq; unfold size; split <;> omega
  rw [pairs, vec_val (by simp [runs_length]; omega), List.map_map]
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
  have := hp.within (sized p side) hs x hx
  simp only [Function.comp, id]; rw [word_val (by omega), word_val (by omega)]

end Refine.NunatakCores.Proof
