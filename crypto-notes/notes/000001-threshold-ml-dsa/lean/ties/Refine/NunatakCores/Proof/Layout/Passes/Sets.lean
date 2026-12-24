import Refine.NunatakCores.Proof.Layout.Passes.Calls
import Refine.NunatakCores.Proof.Layout.Passes.Seats
/-! # Dealers, panels and loops -/
noncomputable section
namespace Refine.NunatakCores.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
open Batch.Build (Admits card)
variable [Sl] {g : Ghost} {M n : ℕ} {c : circuit.Builder} {α β : Type}

omit [Sl] in
theorem crew_of {p r} (hp : Row p) (hr : IsRoles p r) : Crew p r := by
  obtain ⟨a, b, d, e⟩ := hr.1
  have g := preparing_ge hp
  refine ⟨by have := g 0; omega, ⟨ne_zero_of (by have : card r.signers = _ := a; unfold T at this; omega), d⟩,
    ⟨hr.2 ▸ order_nodup .., fun j h => order_mem hr (hr.2 ▸ h)⟩, fun s => ?_, fun j hj => by_contra fun x => ?_⟩
  · have := g s; have := dealers_le hp; have := hr.length; omega
  · have := (SeedEngine.Proof.mem_members.1 (order_mem hr (j := j.val) (hr.2 ▸ show j.val ∈ nats r.order.val from List.mem_map_of_mem hj))).2
    rw [Nat.testBit_lt_two_pow (e.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 x)))] at this; cases this
theorem Fine.deals (f : Fine g c) : Deals g.p g.r := f.row.2.1.deals
theorem Fine.dealer_eq (f : Fine g c) (s : ℕ) {i} (h : i < dealers g.p) :
    dealer g.p g.r s i = (nats g.r.order.val)[firstDealer g.p s + i]'(by have := f.deals.1 s; rw [nats_length]; omega) := by
  rw [dealer, getElem!_pos]
theorem Fine.dealer_prep (f : Fine g c) (s : ℕ) {i} (h : i < dealers g.p) : Prep g (dealer g.p g.r s i) :=
  f.dealer_eq s h ▸ f.row.2.1.order.2 _ (List.getElem_mem _)
theorem Fine.dealer_inj (f : Fine g c) (s : ℕ) {i j} (hi : i < dealers g.p) (hj : j < dealers g.p)
    (e : dealer g.p g.r s i = dealer g.p g.r s j) : i = j := by
  rw [f.dealer_eq s hi, f.dealer_eq s hj] at e
  exact Nat.add_left_cancel ((List.Nodup.getElem_inj_iff f.row.2.1.order.1).1 e)
theorem Fine.within_val (f : Fine g c) (s i : ℕ) : (word32 (within g.p g.r s i)).val = within g.p g.r s i := set_val <| by
  unfold within
  split
  · induction i with
    | zero => simp
    | succ i ih =>
      rw [List.range_succ, List.foldl_append]
      exact Nat.or_lt_two_pow ih (Nat.pow_lt_pow_right (by norm_num) (by have := Deals.dealer_lt f.deals f.row.1 s i; have := f.row.1.n_le; omega))
  · simp
theorem Fine.members_within (f : Fine g c) (s : ℕ) (h1 : lines g.p = 1) {i} (h : i ≤ dealers g.p) :
    members (within g.p g.r s i) = (Finset.range i).image (dealer g.p g.r s) := by
  rw [within, if_pos h1]
  induction i with
  | zero => simp [members_zero]
  | succ i ih =>
    have := (SeedEngine.Proof.mem_members.1 (f.dealer_prep s (i := i) h)).1
    ext j
    have ih := Finset.ext_iff.1 (ih (by omega)) j
    rw [List.range_succ, List.foldl_append, Finset.range_add_one, Finset.image_insert, Finset.mem_insert, ← ih]
    simp only [List.foldl_cons, List.foldl_nil, SeedEngine.Proof.mem_members, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨a, b | b⟩; exacts [.inr ⟨a, b⟩, .inl b.symm]
    · rintro (rfl | ⟨a, b⟩); exacts [⟨this, .inr rfl⟩, ⟨a, .inl b⟩]
theorem St.within (h : St g M c n) (s i : ℕ) : Inside (word32 (within g.p g.r s i)) (Batch.Build.holders c.program) := by
  have f := h.2
  have e : c.program.plan.terms.n = g.p.n := f.terms.2.1
  have := f.row.1.n_le
  have lt : 2 ^ g.p.n.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold Inside Batch.Build.Within Batch.Build.holders
  rw [e, set_val (n := _ - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Deals.within_lt f.deals f.row.1 ..)]
theorem Fine.card_within (f : Fine g c) (s : ℕ) (h1 : lines g.p = 1) {i} (h : i ≤ dealers g.p) : card (word32 (within g.p g.r s i)) = i := by
  rw [card, f.within_val, f.members_within s h1 h, Finset.card_image_of_injOn, Finset.card_range]
  exact fun a ha b hb e => f.dealer_inj s (by simp at ha; omega) (by simp at hb; omega) e
theorem St.one (h : St g M c n) (s : ℕ) (h1 : lines g.p = 1) : Admits c.program (.One (word32 (NunatakCores.within g.p g.r s (dealers g.p)))) :=
  ⟨h.within .., by rw [h.2.card_within s h1 le_rfl, show c.program.plan.terms.f = _ from h.2.terms.2.2, dealers, if_pos h1]⟩
theorem St.family (h : St g M c n) (s : ℕ) {i} (hi : i < (chain g.p).D) : Admits c.program (family g.p g.r s i) := by
  have f := h.2
  have cf := (wide_chain f.row.1).2.2.2
  unfold NunatakCores.family
  split
  · have a := f.dealer_prep s (i := i) (by omega)
    have lt := (SeedEngine.Proof.mem_members.1 a).1
    have v : (word (dealer g.p g.r s i)).val = _ := word_val (by omega)
    refine ⟨by rwa [v], by rw [v]; exact f.prep a, h.within .., ?_, ?_⟩ <;> by_cases h1 : lines g.p = 1
    · rw [f.card_within s h1 (by omega), show c.program.plan.terms.f = _ from f.terms.2.2]; simp only [dealers, if_pos h1] at *; omega
    · simp [NunatakCores.within, h1, card, set_val (n := 0) (by norm_num), members_zero]
    · rw [v, f.within_val]
      intro x
      have := (f.members_within s h1 (i := i) (by omega)) ▸ SeedEngine.Proof.mem_members.2 ⟨lt, x⟩
      obtain ⟨k, hk, e⟩ := Finset.mem_image.1 this
      have := f.dealer_inj s (by simp at hk; omega) (by omega) e
      simp at hk; omega
    · simp [NunatakCores.within, h1, set_val (n := 0) (by norm_num)]
  · have h1 : lines g.p = 1 := by by_contra x; simp [x] at cf; omega
    rw [show i = dealers g.p by simp [h1] at cf; omega]; exact h.one s h1
omit [Sl] in
theorem seated_narrow' (hr : IsRoles g.p g.r) (one : g.p.slots.val = 1) (e : ℕ) :
    Seated g (setOf' (narrow g.r.signers.val g.r.preparers.val e)) g.p.f.val := by
  obtain ⟨a, b, d, -⟩ := hr.1
  have m : (listed g.r.signers.val)[e % (members g.r.signers.val).card]! ∈ members g.r.signers.val :=
    mem_listed.1 (get_mem (by rw [listed_length]; exact Nat.mod_lt _ (by rw [a]; unfold T; omega)))
  have sub : NunatakCores.narrow g.r.signers.val g.r.preparers.val e ⊆ members g.r.preparers.val :=
    Finset.insert_subset (d m) Finset.sdiff_subset
  have lt : ∀ j ∈ NunatakCores.narrow g.r.signers.val g.r.preparers.val e, j < 32 := fun j hj => (SeedEngine.Proof.mem_members.1 (sub hj)).1
  refine ⟨setOf'_lt lt, by rwa [members_setOf lt], ?_⟩
  rw [members_setOf lt, NunatakCores.narrow, Finset.card_insert_of_notMem (fun x => (Finset.mem_sdiff.1 x).2 m), Finset.card_sdiff_of_subset d, a, b]
  simp only [preparing, one, T]; simp; omega
omit [Sl] in
theorem seated_narrow {p r} (_hp : Row p) (hr : IsRoles p r) (one : p.slots.val = 1) (e : ℕ) :
    Seated ⟨p, r, 0, fun _ => 0⟩ (setOf' (narrow r.signers.val r.preparers.val e)) p.f.val := seated_narrow' (g := ⟨p, r, 0, fun _ => 0⟩) hr one e
omit [Sl] in
theorem seated_of (hr : IsRoles g.p g.r) {size m : ℕ} (hs : size ≤ preparing g.p) (hm : m < size) (v : ℕ) :
    Seated g (setOf' (panel g.r.signers.val g.r.preparers.val size v)) m := by
  obtain ⟨sub, card⟩ := panel_facts hr hs v
  have lt : ∀ j ∈ panel g.r.signers.val g.r.preparers.val size v, j < 32 := fun j hj => (SeedEngine.Proof.mem_members.1 (sub hj)).1
  exact ⟨setOf'_lt lt, by rwa [members_setOf lt], by rwa [members_setOf lt, card]⟩
omit [Sl] in
theorem seated_panel {p r} (hp : Row p) (hr : IsRoles p r) :
    Seated ⟨p, r, 0, fun _ => 0⟩ (setOf' (panel r.signers.val r.preparers.val (p.f.val + 1) 0)) p.f.val :=
  seated_of (g := ⟨p, r, 0, fun _ => 0⟩) hr (by have := preparing_ge hp 0; show _ ≤ preparing p; omega) (Nat.lt_succ_self _) 0
theorem Fine.tagPanel (f : Fine g c) (hr : IsRoles g.p g.r) (v : ℕ) : Seated g (tagPanel g.p g.r v) (2 * g.p.f.val) :=
  seated_of hr f.row.1.preparing_le.1 (Nat.lt_succ_self _) v
/-- All preparers form a panel. -/
theorem Fine.all (f : Fine g c) : Seated g g.r.preparers.val (2 * g.p.f.val) :=
  ⟨g.r.preparers.hBounds, subset_rfl, f.many⟩
omit [Sl] in
theorem Seated.less {U m k} (h : Seated g U m) (e : k ≤ m) : Seated g U k := ⟨h.1, h.2.1, e.trans_lt h.2.2⟩
theorem Fine.opens (f : Fine g c) (hr : IsRoles g.p g.r) (e : ℕ) :
    let U := if g.p.slots.val = 1 then setOf' (NunatakCores.narrow g.r.signers.val g.r.preparers.val e) else g.r.preparers.val
    Seated g U g.p.f.val ∧ (Sl.s = 0 ∨ U = g.r.preparers.val) := by
  have := f.row.2.2
  dsimp only
  split
  · exact ⟨seated_narrow' hr ‹_› e, .inl (by omega)⟩
  · exact ⟨f.all.less (by omega), .inr rfl⟩
theorem first_run (f : Fine g c) (side : ℕ) {s : ℕ} (hs : s < g.p.slots.val) : ∀ y ∈ runs g.p (size g.p side) s, y.2 ≤ groupsIn g.p side s :=
  run_le f.row.1 side hs

/-! ## Loops -/
theorem range_ok (k K : ℕ) (f : ℕ → Build β) (R : ℕ → β → circuit.Builder → Prop) (h : St g M c n) (hn : n + k * K < 2 ^ 31)
    (lasts : ∀ a b c c', Ext c c' → R a b c → R a b c')
    (hs : ∀ i < k, ∀ d m, Ext c d → St g M d m → m + K < 2 ^ 31 → f i d ⦃ b c' => St g M c' (m + K) ∧ Ext d c' ∧ R i b c' ⦄) :
    (List.range k).mapM f c ⦃ out c' => St g M c' (n + k * K) ∧ Ext c c' ∧ out.length = k ∧ ∀ i (h : i < out.length), R i out[i] c' ⦄ := by
  refine spec_mono ((countedSt g M).mapM (List.range k) f R K h (by simpa) lasts fun a ha => hs a (List.mem_range.1 ha)) ?_
  rintro ⟨out, c'⟩ ⟨a, b, d⟩
  obtain ⟨e, g⟩ := List.forall₂_iff_get.1 d
  exact ⟨by simpa using a, b, by simpa using e.symm, fun i hi => by simpa using g i (e ▸ hi) hi⟩
theorem list_ok (l : List α) (K : ℕ) (f : α → Build β) (R : α → β → circuit.Builder → Prop) (h : St g M c n) (hn : n + l.length * K < 2 ^ 31)
    (lasts : ∀ a b c c', Ext c c' → R a b c → R a b c')
    (hs : ∀ a ∈ l, ∀ d m, Ext c d → St g M d m → m + K < 2 ^ 31 → f a d ⦃ b c' => St g M c' (m + K) ∧ Ext d c' ∧ R a b c' ⦄) :
    l.mapM f c ⦃ out c' => St g M c' (n + l.length * K) ∧ Ext c c' ∧ out.length = l.length ∧
      ∀ i (h : i < l.length) (h' : i < out.length), R l[i] out[i] c' ⦄ := by
  refine spec_mono ((countedSt g M).mapM l f R K h hn lasts hs) ?_
  rintro ⟨out, c'⟩ ⟨a, b, d⟩
  obtain ⟨e, g⟩ := List.forall₂_iff_get.1 d
  exact ⟨a, b, e.symm, fun i hi hi' => by simpa using g i hi hi'⟩
theorem times_each (k K : ℕ) (x : Build β) (R : β → circuit.Builder → Prop) (h : St g M c n) (hn : n + k * K < 2 ^ 31)
    (lasts : ∀ b c c', Ext c c' → R b c → R b c')
    (hs : ∀ d m, Ext c d → St g M d m → m + K < 2 ^ 31 → x d ⦃ b c' => St g M c' (m + K) ∧ Ext d c' ∧ R b c' ⦄) :
    times k x c ⦃ out c' => St g M c' (n + k * K) ∧ Ext c c' ∧ out.length = k ∧ ∀ b ∈ out, R b c' ⦄ := by
  refine spec_mono (range_ok k K (fun _ => x) (fun _ => R) h hn (fun _ => lasts) fun _ _ => hs) ?_
  rintro ⟨out, c'⟩ ⟨a, b, d, e⟩
  exact ⟨a, b, d, fun y hy => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy; exact e i hi⟩
theorem times_ok (m : ℕ) (x : Build α) (R : α → circuit.Builder → Prop) (K m' T : ℕ) {c₀ n₀} (h0 : St g M c₀ n₀) (hm : m ≤ m')
    (hT : m' * K ≤ T) (hn : n₀ + T < 2 ^ 31) (lasts : ∀ b c c', Ext c c' → R b c → R b c')
    (hs : ∀ c n, Ext c₀ c → St g M c n → n + K < 2 ^ 31 → x c ⦃ b c' => St g M c' (n + K) ∧ Ext c c' ∧ R b c' ⦄) :
    times m x c₀ ⦃ out c' => St g M c' (n₀ + T) ∧ Ext c₀ c' ∧ out.length = m ∧ ∀ b ∈ out, R b c' ⦄ :=
  have := (Nat.mul_le_mul_right K hm).trans hT
  weaken (times_each m K x R h0 (by omega) lasts hs) fun _ _ u => ⟨u.1.mono (by omega), u.2⟩
/-- A loop in which each turn gives numbers to its own dealer. -/
theorem owners_ok (l : List α) (who : α → ℕ) (K t k : ℕ) (f : α → Build β) (R : α → β → circuit.Builder → Prop) (h : St g M c n)
    (hn : n + l.length * K < 2 ^ 31) (nd : (l.map who).Nodup) (h0 : l = [] → g.k ≤ k) (lasts : ∀ a b c c', Ext c c' → R a b c → R a b c')
    (hs : ∀ a ∈ l, ∀ d m j B, (j = g.k ∨ j = k) → Ext c d → St ⟨g.p, g.r, j, B⟩ M d m → m + K < 2 ^ 31 →
      f a d ⦃ b c' => St ⟨g.p, g.r, k, Function.update B (who a) (B (who a) + t)⟩ M c' (m + K) ∧ Ext d c' ∧ R a b c' ⦄) :
    l.mapM f c ⦃ out c' => St ⟨g.p, g.r, k, fun j => g.B j + t⟩ M c' (n + l.length * K) ∧ Ext c c' ∧ List.Forall₂ (R · · c') l out ⦄ := by
  refine spec_mono (mapM_spec l f (fun pre out d => St ⟨g.p, g.r, if pre = [] then g.k else k, fun j => g.B j + if j ∈ pre.map who then t else 0⟩ M d
    (n + pre.length * K) ∧ Ext c d ∧ List.Forall₂ (R · · d) pre out) c ⟨by simpa using h, .refl _, .nil⟩ ?_) ?_
  · rintro pre a post out d e ⟨h1, h2, h3⟩
    have : (pre.length + 1) * K ≤ l.length * K := Nat.mul_le_mul_right _ (by simp [e])
    have new : who a ∉ pre.map who := by
      rw [e, List.map_append, List.nodup_append] at nd; exact fun x => nd.2.2 _ x _ (by simp) rfl
    refine spec_mono (hs a (by simp [e]) d _ _ _ (by split <;> simp) h2 h1 (by rw [Nat.add_mul] at this; omega)) ?_
    rintro ⟨b, c'⟩ ⟨u, v, w⟩
    refine ⟨(St.more u (by simp) fun j => ?_).mono (by simp [Nat.add_mul, Nat.add_assoc]), h2.trans v,
      List.rel_append (h3.imp fun _ _ => lasts _ _ _ _ v) (.cons w .nil)⟩
    by_cases x : j = who a
    · subst x; simp [new]
    · simp [x]
  · rintro ⟨out, c'⟩ ⟨a, b⟩
    exact ⟨St.more a (by dsimp only; split; exacts [h0 ‹_›, le_rfl]) fun j => by dsimp only; split <;> omega, b⟩

end Refine.NunatakCores.Proof.Pass
