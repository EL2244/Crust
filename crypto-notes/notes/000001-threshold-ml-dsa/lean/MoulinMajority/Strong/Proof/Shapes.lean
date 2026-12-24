import Common.Hops.Proof.ToolsHold
import MoulinMajority.Strong.Proof.Wrap
import MoulinMajority.Strong.Ideal.Statement
import MoulinMajority.Proof.KeyOnly.RowTop
import Common.Hops.Growing
/-! # The shape of the two solvers -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Output Finds Stage verdict)
open Moulin.Proof.Chain (Cover one)
open Moulin.Proof.Chain.Dither (rd pickOf pickAt)
open Shared.Gauss (Key)
open Shared.Gauss.Core (muOf highOf)
open Common.Hop (val val_ask val_draw val_ret val_le_rel avg_le_avg chance_on comp_on fixed_bind fixed_map fixed_pure)
open scoped ENNReal
open IdealSigner (Call)
open Common.Hop (ShapedAbove calls_add calls_one spends_of leaves_true leaves_map leaves_bind lasts)
open Common.Hop (tools)
open Shared.Gauss.Core (calls_through leaves_any leaves_ite)
open MoulinMajority.Strong.Ideal
attribute [local irreducible] pickOffset least Moulin.Proof.moved first
variable (C : Caps)

theorem calls_seek (set n) : Law.Calls (fun _ => true) (seek set n) n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    unfold seek
    refine Law.calls_mono (calls_add (n := 0) (m := 1 + n) (fun _ _ => trivial) fun o =>
      calls_add (n := 1) (m := n) (Law.calls_map.2 (calls_read _ set _)) fun c => ?_) (by omega)
    split_ifs; exacts [trivial, ih]
theorem calls_sparse (r pk T u x) : Law.Calls (fun _ => true) (sparse C r pk T u x) 4130 := by
  obtain ⟨t, set⟩ := x
  cases u with
  | block no a => exact Law.calls_mono (calls_simulate C r pk T (.block no a) (t, set)) (by omega)
  | commit no i m W =>
    simp only [sparse]; split
    swap; · trivial
    split_ifs
    swap; · trivial
    refine calls_add (n := 2) (m := 4128) (Chain.calls_digest (calls_read _ _) ..) fun _ => calls_add (n := 0) (m := 4128) (fun _ _ => trivial)
      fun _ => calls_add (n := 0) (m := 4128) (fun _ _ => trivial) fun b => ?_
    dsimp only
    split_ifs
    all_goals
      refine calls_add (n := 4096) (m := 32) (by first | exact calls_seek .. | trivial) fun o => calls_add (n := 0) (m := 32) (fun _ _ => trivial)
        fun _ => calls_add (n := 0) (m := 32) ?_ fun _ => calls_add (m := 0) (Chain.calls_steer (calls_read _ _) ..) fun _ => trivial
      cases o; exacts [fun _ _ => trivial, trivial]
  | test no i c => trivial
  | release no i => trivial
theorem grows (set : Cover) (x v) : {y | update set x v y ≠ none}.encard ≤ {y | set y ≠ none}.encard + 1 := by
  refine (Set.encard_le_encard (t := insert x {y | set y ≠ none}) fun y hy => ?_).trans (Set.encard_insert_le ..)
  by_contra c
  rw [Set.mem_insert_iff, not_or] at c
  exact c.2 (by rwa [Set.mem_ofPred_eq, update_of_ne c.1] at hy)
def Few (s : Chain.State) : Prop := {y | s.set y ≠ none}.encard ≤ s.tries.mus.length ∧ s.tries.mus.length ≤ C.opens
theorem sparse_few (r pk T u) (s : Chain.State) (h : Few C s) :
    Leaves (fun v => ∀ y ∈ v, Few C { s with tries := y.2.1, set := y.2.2 }) (sparse C r pk T u (s.tries, s.set)) := by
  cases u with
  | block no a => simp only [sparse, simulate]; exact leaves_ite (fun _ _ => by rintro _ ⟨⟩; exact h) fun _ => nofun
  | commit no i m W =>
    simp only [sparse]; split
    swap; · exact nofun
    refine leaves_ite (fun l => leaves_any _ fun mu => leaves_any _ fun _ => leaves_any _ fun _ => ?_) fun _ => nofun
    have fin {β : Type} (p : P (Option (Out × Shared.Gauss.Chal))) (f : _ → P β) (E) (h : ∀ o, Leaves E (f o)) : Leaves E (p >>= f) :=
      leaves_any _ h
    split_ifs
    all_goals
      refine fin _ _ _ fun o => leaves_any _ fun _ => leaves_any _ fun w => leaves_any _ fun p => ?_
      rintro _ ⟨⟩
      refine ⟨?_, l⟩
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      split
      · exact (grows ..).trans (add_le_add h.1 le_rfl)
      · exact h.1.trans le_self_add
  | test no i c => simp only [sparse]; split; exacts [by rintro _ ⟨⟩; exact h, nofun]
  | release no i =>
    simp only [sparse]; split
    · split_ifs <;> first | (rintro _ ⟨⟩; exact h) | exact nofun
    · exact nofun
theorem steps_reply (code : Code) {n : ℕ} (Inv : Chain.State → Prop) (calls : ∀ r pk T u x, Law.Calls (fun _ => true) (code r pk T u x) n)
    (named : ∀ s k, Inv s → Inv { s with named := k })
    (keep : ∀ r pk T u s, Inv s → Leaves (fun v => ∀ y ∈ v, Inv { s with tries := y.2.1, set := y.2.2 }) (code r pk T u (s.tries, s.set)))
    (x s) (hx : ¬ Reduction.Ask.isOra x) (h : Inv s) :
    Law.Calls (fun _ => true) (reply code x s) n ∧ Leaves (fun v => Inv v.2) (reply code x s) := by
  cases x with
  | hashCall y => exact (hx rfl).elim
  | publish cls rho => exact ⟨trivial, by simp only [reply]; split_ifs; exacts [named _ _ h, h]⟩
  | use u =>
    simp only [reply]; split
    · exact ⟨Law.calls_map.2 (calls ..), leaves_bind (keep _ _ _ u s h) fun | none, _ => h | some y, e => e y rfl⟩
    · exact ⟨trivial, h⟩
theorem calls_named (s : Chain.State) (o) :
    Law.Calls (fun _ => true) (s.named.elim (pure []) fun n => marked C s.set (s.pk n.2) o : P _) (4130 + 3 * (C.opens + 1)) := by
  cases s.named; exacts [trivial, Law.calls_mono (calls_marked ..) (by omega)]
theorem all_true : (Sum.elim (fun _ => true) fun _ => true : Bytes ⊕ Empty → Bool) = fun _ => true := funext fun y => by cases y <;> rfl
theorem made_sparse : Hop.Shaped (solverFor C) Reduction.Ask.isOra (fun _ => true) (·.set) (fun d => {y | d y ≠ none}.encard ≤ C.opens) id
    (4130 + 3 * (C.opens + 1)) 1 False := by
  obtain ⟨-, -, -, -, -, -, a, -⟩ := Reduction.profiles C
  refine ⟨fun t x => Chain.upper (reading t x), Few C, ⟨fun s x h => ?_, a.weigh⟩, all_true ▸ ⟨fun i => ⟨by simp [Chain.State.start], Nat.zero_le _⟩,
    fun x s hx hs => ?_, fun o s _ => calls_through _ (fun _ => calls_one _) (Law.calls_map.2 (calls_named ..))⟩,
    fun s h => h.1.trans (by exact_mod_cast h.2), False.elim⟩
  · cases x <;> first | exact Hop.via_map .. | cases h
  · obtain ⟨u, v⟩ := steps_reply (sparse C) (Few C) (calls_sparse C) (fun _ _ => id) (sparse_few C) x s hx hs
    exact spends_of (calls_through _ (fun _ => calls_one _) (Law.calls_mono u (by omega))) (Shared.Gauss.Core.leaves_via _ v)
theorem made_twin : Hop.Shaped (twinSolver C) Reduction.Ask.isOra (fun _ => true) (·.2.set) (fun d => d = fun _ => none) id
    (4130 + 3 * (C.opens + 1)) 1 False := by
  obtain ⟨-, -, -, -, -, -, a, -⟩ := Reduction.profiles C
  refine ⟨fun t x => Chain.upper (reading t x), fun σ => σ.2.set = fun _ => none, ⟨fun s x h => ?_, a.weigh⟩, all_true ▸ ⟨fun i _ _ => rfl,
    fun x σ hx hs => ?_, fun o s _ => calls_through _ (fun _ => calls_one _) (Law.calls_map.2 (calls_named ..))⟩, fun s h => h, False.elim⟩
  · cases x with
    | hashCall y => exact (congrArg Chain.upper (Functor.map_map ..)).trans (Hop.via_map ..)
    | _ => cases h
  · obtain ⟨u, v⟩ := steps_reply (code C .real σ.1) (·.set = fun _ => none) (fun r pk T u x => Law.calls_map.2 (calls_use (calls_read _ _) ..))
      (fun _ _ => id) (fun r pk T u s h => leaves_map _ fun | none => nofun | some _ => by rintro _ ⟨⟩; exact h) x σ.2 hx hs
    exact spends_of (calls_through _ (fun _ => calls_one _) (Law.calls_mono (Law.calls_map.2 u) (by omega))) (Shared.Gauss.Core.leaves_via _ (leaves_bind v fun _ h => h))
theorem leads_one (κ) : ShapedAbove (oneKey C κ) Call.isOra Call.isOra (fun _ => ()) (fun _ => True) id 34 1 1 False :=
  let ⟨ans, Inv, r, a, b, c, _⟩ := Reduction.leads_one (j := 1) False C κ
  ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨a.first, a.host, fun _ _ _ => trivial⟩, ⟨b.first, b.host, fun _ _ _ => trivial⟩, c, False.elim⟩
theorem leads_free : ShapedAbove (keyFree C) Call.isOra Reduction.Ask.isOra (fun s => (s.1, s.2.1)) (fun _ => True) (max · 1) 0 1 1 False :=
  let ⟨ans, Inv, r, a, b, c, _⟩ := KeyOnly.leads_low C
  ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨a.first, a.host, fun _ _ _ => trivial⟩, ⟨b.first, b.host, fun _ _ _ => trivial⟩, c, False.elim⟩
theorem leads_for : ShapedAbove (keyFreeFor C) Call.isOra Reduction.Ask.isOra (fun s => (s.1, s.2.1)) (fun _ => True) (max · 1) 0 1 1 False :=
  let ⟨ans, Inv, r, a, b, c, _⟩ := KeyOnly.leads_for C
  ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨a.first, a.host, fun _ _ _ => trivial⟩, ⟨b.first, b.host, fun _ _ _ => trivial⟩, c, False.elim⟩
section
open Common.Hop
variable {α β Q I' Q' T : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each step makes at most w calls, and the last step e more. -/
def Pace {I : Type} (L : Layer I R α I' R' β) (o : Q → Bool) (data : L.σ → T) (fits : T → Prop) (c : ℕ → ℕ) (w e : ℕ) : Prop :=
  ∃ ans Inv, L.Reads o (fun _ => true) data ans c ∧ Paced L o (Sum.elim (fun _ => true) fun _ => true) Inv w w (fun _ => w + e) ∧
    ∀ j s, Inv j s → fits (data s)
theorem Pace.under {I I₁ Q₁ α₁ T₁ : Type} {R₁ : Q₁ → Type} {U : Layer I R α I₁ R₁ α₁} {L : Layer I₁ R₁ α₁ I' R' β} {o o₁} {d : U.σ → T₁}
    {data : L.σ → T} {fits c c' v m w e} (u : ShapedAbove U o o₁ d (fun _ => True) c v m 1 False) (h : Pace L o₁ data fits c' w e)
    (one : c' 1 = 1) : Pace (U.comp L) o (fun s => (d s.1, data s.2)) (fits ·.2) (fun n => c (c' n)) (v + (m + 1) * w) e := by
  obtain ⟨a, J, r, s₁, s₂, -⟩ := u
  obtain ⟨a', J', r', g, f⟩ := h
  have x := Paced.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r').1 ⟨s₁.first, fun x s _ => s₁.host x s, fun a s _ => s₁.last a s, fun _ _ h => h⟩
    ⟨s₂.first, fun x s _ => s₂.host x s, fun a s _ => s₂.last a s, fun _ _ h => h⟩ g
  simp only [one, max_self, Nat.mul_one] at x
  exact ⟨_, _, Made.reads_comp r r', ⟨fun i => spends_mono (x.first i) (by rw [Nat.add_mul]; omega),
    fun y s j hy i => spends_mono (x.host y s j hy i) (by rw [Nat.add_mul]; omega),
    fun a s j i => Law.calls_mono (x.last a s j i) (by rw [Nat.add_mul]; omega), x.up⟩, fun _ _ i => f _ _ i.2⟩
theorem Pace.growing [Nonempty β] {I : Type} {L : Layer I R α I' R' β} {o F} {data : L.σ → T} {fits c w e kinds} {own : ℕ → ℕ}
    (m : Pace L o data fits c w e) (run : ∀ A, F A = L.run A) (one : c 1 = 1) (le : ∀ N, w * (N + 2) + e ≤ own N) (u : Uniform L.ν kinds)
    (sm : Small o R) (sm' : Small (fun _ => true) R') (fw : Forwards L o fun _ => true) :
    ∃ ans, Growing L o (fun _ => true) F data (fun _ => fits) ans kinds 1 own 1 := by
  obtain ⟨ans, J, r, g, f⟩ := m
  obtain rfl : F = L.run := funext run
  have x := Hop.grows _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => fits) ans kinds _ own 1 r
    ((Hop.pacedCounts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun N => (by rw [Nat.mul_add]; omega : _ ≤ _).trans (le N)).1 _ _ _ g f) u sm sm'
    (.inr (.inr ⟨fw, le_rfl⟩))
  rw [one] at x
  exact ⟨ans, x⟩
open Shared.Gauss.Core Moulin.Proof.Chain
theorem pace_sparse : Pace (solverFor C) MoulinMajority.Reduction.Ask.isOra (·.set) (fun d => {y | d y ≠ none}.encard ≤ C.opens) id 4130 (3 * (C.opens + 1)) := by
  obtain ⟨ans, -, r, -⟩ := made_sparse C
  refine ⟨ans, fun _ => MoulinMajority.Strong.Few C, r, MoulinMajority.Strong.all_true ▸ ⟨fun i => ⟨by simp [Chain.State.start], Nat.zero_le _⟩, fun x s _ hx hs => ?_,
    fun o s _ _ => calls_through _ (fun _ => Hop.calls_one _) (Law.calls_map.2 (calls_named ..)), fun _ _ h => h⟩,
    fun _ s h => h.1.trans (by exact_mod_cast h.2)⟩
  obtain ⟨u, v⟩ := steps_reply (sparse C) (MoulinMajority.Strong.Few C) (calls_sparse C) (fun _ _ => id) (sparse_few C) x s hx hs
  exact spends_of (calls_through _ (fun _ => Hop.calls_one _) u) (Shared.Gauss.Core.leaves_via _ v)
theorem pace_twin : Pace (twinSolver C) MoulinMajority.Reduction.Ask.isOra (·.2.set) (fun d => d = fun _ => none) id 4130 (3 * (C.opens + 1)) := by
  obtain ⟨ans, -, r, -⟩ := made_twin C
  refine ⟨ans, fun _ σ => σ.2.set = fun _ => none, r, MoulinMajority.Strong.all_true ▸ ⟨fun i _ _ => rfl, fun x σ _ hx hs => ?_,
    fun o s _ _ => calls_through _ (fun _ => Hop.calls_one _) (Law.calls_map.2 (calls_named ..)), fun _ _ h => h⟩, fun _ s h => h⟩
  obtain ⟨u, v⟩ := steps_reply (MoulinMajority.Reduction.code C .real σ.1) (·.set = fun _ => none)
    (fun r pk T u x => Law.calls_map.2 (MoulinMajority.Reduction.calls_use (calls_read _ _) ..)) (fun _ _ => id)
    (fun r pk T u s h => Hop.leaves_map _ fun | none => nofun | some _ => by rintro _ ⟨⟩; exact h) x σ.2 hx hs
  exact spends_of (calls_through _ (fun _ => Hop.calls_one _) (Law.calls_mono (Law.calls_map.2 u) (by omega)))
    (Shared.Gauss.Core.leaves_via _ (Hop.leaves_bind v fun _ h => h))
end
theorem pace_forging (κ) : Pace (forging C κ) Call.isOra (fun s => ((), (s.2.1.1, s.2.1.2.1), s.2.2.set))
    (fun d => {y | d.2.2 y ≠ none}.encard ≤ C.opens) (max · 1) 16554 (3 * (C.opens + 1)) :=
  ((pace_sparse C).under (leads_for C) rfl).under (leads_one C κ) rfl
theorem pace_twinning (κ) : Pace (twinning C κ) Call.isOra (fun s => ((), (s.2.1.1, s.2.1.2.1), s.2.2.2.set))
    (fun d => d.2.2 = fun _ => none) (max · 1) 16554 (3 * (C.opens + 1)) :=
  ((pace_twin C).under (leads_free C) rfl).under (leads_one C κ) rfl
theorem own_le {w w' : ℕ} (h : w ≤ w') (N) : w * (N + 2) + 3 * (C.opens + 1) ≤ own C w' N :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
theorem forwards_forging (κ) : KeyOnly.Forwards (forging C κ) Call.isOra fun _ => true :=
  .comp (L := oneKey C κ) (KeyOnly.passes_one C κ) (.comp (L := keyFreeFor C) (L' := solverFor C) (KeyOnly.passes_core C) fun x s h => by
    cases x with
    | hashCall y => exact KeyOnly.passes_sis C (.hashCall y) s h
    | _ => cases h)
theorem forwards_twinning (κ) : KeyOnly.Forwards (twinning C κ) Call.isOra fun _ => true :=
  .comp (L := oneKey C κ) (KeyOnly.passes_one C κ) (.comp (L := keyFree C) (L' := twinSolver C) (KeyOnly.passes_core C) fun x s h => by
    cases x with
    | hashCall y =>
      simp only [twinSolver, reply, Chain.read]
      cases s.2.set y; exacts [.inr ⟨.inl y, rfl, rfl, rfl⟩, .inl ⟨_, rfl⟩]
    | _ => cases h)
theorem run_forging (κ B) : forger C ((oneKey C κ).run B) = (forging C κ).run B := by
  simp only [forging, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]; rfl
theorem run_twinning (κ B) : twin C ((oneKey C κ).run B) = (twinning C κ).run B := by
  simp only [twinning, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]; rfl
theorem finite_kinds : ∀ β ∈ KeyOnly.kinds, Finite β := fun β h => by
  simp only [KeyOnly.kinds, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> infer_instance
theorem algorithms : Algorithms := fun C κ => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  have sm : Hop.Small Call.isOra Call.Reply := Hop.small_of_kinds _ finite_kinds fun x h => by
    cases x <;> first | exact KeyOnly.ans_kind _ | cases h
  have u := KeyOnly.kinds_comp (L := oneKey C κ) (L' := (keyFreeFor C).comp (solverFor C)) KeyOnly.none_kind
    (KeyOnly.kinds_comp KeyOnly.flat_ora KeyOnly.none_kind)
  have u' := KeyOnly.kinds_comp (L := oneKey C κ) (L' := (keyFree C).comp (twinSolver C)) KeyOnly.none_kind
    (KeyOnly.kinds_comp KeyOnly.flat_ora KeyOnly.none_kind)
  exact ⟨(pace_forging C κ).growing (run_forging C κ) rfl (own_le C (by norm_num)) u sm (Hop.small_const Out) (forwards_forging C κ),
    (pace_twinning C κ).growing (run_twinning C κ) rfl (own_le C (by norm_num)) u' sm (Hop.small_const Out) (forwards_twinning C κ),
    fun h N l => by unfold own; omega⟩
end MoulinMajority.Strong
