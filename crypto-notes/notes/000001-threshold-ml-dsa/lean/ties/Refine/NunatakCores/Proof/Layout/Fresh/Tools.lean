import Refine.NunatakCores.Proof.Layout.Calls
import Refine.NunatakCores.Proof.Circuit.Total
import Refine.NunatakCores.Proof.Profile
/-! # Steps of scripts, and facts on rows -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
section
variable {C α β σ : Type}
theorem bind_then {x : Script C α} {f : α → Script C β} {c : C} {P : α → C → Prop} {Q : β × C → Prop}
    (h : x c ⦃ a c' => P a c' ⦄) (k : ∀ a c', P a c' → spec (f a c') Q) : spec ((x >>= f) c) Q := by
  rw [run_bind]; exact spec_bind h fun ⟨a, c'⟩ h' => k a c' h'
theorem weaken {x : Result (α × C)} {P Q : α → C → Prop} (h : x ⦃ a c' => P a c' ⦄) (k : ∀ a c', P a c' → Q a c') : x ⦃ a c' => Q a c' ⦄ :=
  spec_mono h fun ⟨a, c'⟩ h' => k a c' h'
theorem pure_spec {a : α} {c : C} {Q : α → C → Prop} (h : Q a c) : (pure a : Script C α) c ⦃ a c' => Q a c' ⦄ := .ret h
theorem item_mem {l : List α} {i : ℕ} (c : C) (h : i < l.length) : item l i c ⦃ x c' => x ∈ l ∧ c' = c ⦄ :=
  spec_of_eq (item_eq c h) ⟨List.getElem_mem h, rfl⟩
theorem bind_same {x : Script C α} {f : α → Script C β} {c : C} {P : α → Prop} {Q : β × C → Prop}
    (h : x c ⦃ a c' => P a ∧ c' = c ⦄) (k : ∀ a, P a → spec (f a c) Q) : spec ((x >>= f) c) Q :=
  bind_then h fun a _ ⟨u, v⟩ => v ▸ k a u
theorem bind_item {l : List α} {i : ℕ} {f : α → Script C β} {c : C} {Q : β × C → Prop} (h : i < l.length)
    (k : ∀ x ∈ l, spec (f x c) Q) : spec ((item l i >>= f) c) Q := bind_same (item_mem c h) k
theorem items_mem {l : List (List α)} {i : ℕ} (c : C) (h : ∀ x ∈ l, i < x.length) :
    l.mapM (item · i) c ⦃ out c' => c' = c ∧ out.length = l.length ∧ ∀ w ∈ out, ∃ x ∈ l, w ∈ x ⦄ := by
  refine weaken (mapM_spec l _ (fun pre out d => d = c ∧ out.length = pre.length ∧ ∀ w ∈ out, ∃ x ∈ l, w ∈ x) c (by simp) ?_)
    fun _ _ h => h
  rintro pre a post out d e ⟨rfl, h1, h2⟩
  have ha : a ∈ l := by simp [e]
  refine weaken (item_mem d (h a ha)) ?_
  rintro b _ ⟨hb, rfl⟩
  refine ⟨rfl, by simp [h1], fun w hw => ?_⟩
  rcases List.mem_append.1 hw with hw | hw
  · exact h2 w hw
  · exact ⟨a, ha, List.mem_singleton.1 hw ▸ hb⟩
variable {St : C → ℕ → Prop} {Ext : C → C → Prop} (S : Counted St Ext)
include S
theorem Counted.foldlM (l : List α) (f : σ → α → Script C σ) (J : σ → C → Prop) (K : ℕ) {c₀ n₀ s₀} (h0 : St c₀ n₀) (hJ : J s₀ c₀)
    (hn : n₀ + l.length * K < 2 ^ 31) (hs : ∀ a ∈ l, ∀ s c n, Ext c₀ c → St c n → n + K < 2 ^ 31 → J s c →
      f s a c ⦃ s' c' => St c' (n + K) ∧ Ext c c' ∧ J s' c' ⦄) :
    l.foldlM f s₀ c₀ ⦃ s' c' => St c' (n₀ + l.length * K) ∧ Ext c₀ c' ∧ J s' c' ⦄ := by
  refine foldlM_spec l f (fun pre s c => St c (n₀ + pre.length * K) ∧ Ext c₀ c ∧ J s c) s₀ c₀ ⟨by simpa using h0, S.refl _, hJ⟩ ?_
  rintro pre a post s c e ⟨h1, h2, h3⟩
  have : (pre.length + 1) * K ≤ l.length * K := Nat.mul_le_mul_right _ (by simp [e])
  refine weaken (hs a (by simp [e]) s c _ h2 h1 (by rw [Nat.add_mul] at this; omega) h3) ?_
  rintro b c' ⟨u, v, w⟩
  exact ⟨by simpa [Nat.add_mul, Nat.add_assoc] using u, S.trans h2 v, w⟩
/-- A map on at most m items, with the whole cost under T. -/
theorem Counted.mapM' (l : List α) (f : α → Script C β) (R : α → β → C → Prop) (K m T : ℕ) {c₀ n₀} (h0 : St c₀ n₀) (hm : l.length ≤ m)
    (hT : m * K ≤ T) (hn : n₀ + T < 2 ^ 31) (lasts : ∀ a b c c', Ext c c' → R a b c → R a b c')
    (hs : ∀ a ∈ l, ∀ c n, Ext c₀ c → St c n → n + K < 2 ^ 31 → f a c ⦃ b c' => St c' (n + K) ∧ Ext c c' ∧ R a b c' ⦄) :
    l.mapM f c₀ ⦃ out c' => St c' (n₀ + T) ∧ Ext c₀ c' ∧ out.length = l.length ∧
      (∀ i (h : i < l.length) (h' : i < out.length), R l[i] out[i] c') ∧ ∀ b ∈ out, ∃ a ∈ l, R a b c' ⦄ := by
  have := (Nat.mul_le_mul_right K hm).trans hT
  refine weaken (S.mapM l f R K h0 (by omega) lasts hs) ?_
  rintro out c' ⟨u, v, w⟩
  refine ⟨S.mono u (by omega), v, w.length_eq.symm, fun i h h' => w.get h h', fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hi' : i < l.length := w.length_eq ▸ hi
  exact ⟨_, List.getElem_mem hi', w.get hi' hi⟩
theorem Counted.forM (l : List α) (f : α → Script C Unit) (A R : α → C → Prop) {c₀ n₀} (h0 : St c₀ n₀) (hn : n₀ + l.length < 2 ^ 31)
    (stays : ∀ a c c', Ext c c' → A a c → A a c') (lasts : ∀ a c c', Ext c c' → R a c → R a c') (hA : ∀ a ∈ l, A a c₀)
    (hs : ∀ a c n, A a c → St c n → n + 1 < 2 ^ 31 → f a c ⦃ _b c' => St c' (n + 1) ∧ Ext c c' ∧ R a c' ⦄) :
    l.forM f c₀ ⦃ _u c' => St c' (n₀ + l.length) ∧ Ext c₀ c' ∧ ∀ a ∈ l, R a c' ⦄ := by
  induction l generalizing c₀ n₀ with
  | nil => exact pure_spec ⟨h0, S.refl _, by simp⟩
  | cons a l ih =>
    simp only [List.length_cons] at hn ⊢
    refine bind_then (hs a c₀ n₀ (hA a (by simp)) h0 (by omega)) ?_
    rintro _ c ⟨h1, h2, h3⟩
    refine weaken (ih h1 (by omega) fun b hb => stays _ _ _ h2 (hA b (by simp [hb]))) ?_
    rintro _ d ⟨h4, h5, h6⟩
    refine ⟨S.mono h4 (by omega), S.trans h2 h5, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [lasts _ _ _ h5 h3, h6 b hb]
end
theorem times_ok {α : Type} {M : ℕ} (m : ℕ) (x : Build α) (R : α → circuit.Builder → Prop) (K m' T : ℕ) {c₀ n₀} (h0 : St M c₀ n₀) (hm : m ≤ m')
    (hT : m' * K ≤ T) (hn : n₀ + T < 2 ^ 31) (lasts : ∀ b c c', Ext c c' → R b c → R b c')
    (hs : ∀ c n, Ext c₀ c → St M c n → n + K < 2 ^ 31 → x c ⦃ b c' => St M c' (n + K) ∧ Ext c c' ∧ R b c' ⦄) :
    times m x c₀ ⦃ out c' => St M c' (n₀ + T) ∧ Ext c₀ c' ∧ out.length = m ∧ ∀ b ∈ out, R b c' ⦄ := by
  refine weaken ((countedSt M).mapM' (List.range m) (fun _ => x) (fun _ => R) K m' T h0 (by simpa) hT hn (fun _ => lasts) fun _ _ => hs) ?_
  rintro out c' ⟨a, b, d, -, e⟩
  exact ⟨a, b, by simpa using d, fun w hw => (e w hw).choose_spec.2⟩

/-! ## Rows -/
variable {p : Profile} {r : Roles}
theorem chain_facts (h : Row p) : NamesEarlier (chain p) (chain p).D ∧ weight (chain p).inner + weight (chain p).lines ≤ 32 ∧
    (chain p).D = dealers p + if lines p = 1 then 1 else 0 :=
  h.onChain (P := fun _ f c => NamesEarlier c c.D ∧ weight c.inner + weight c.lines ≤ 32 ∧
    c.D = (if c.lines.length = 1 then f else c.D) + if c.lines.length = 1 then 1 else 0) (by unfold NamesEarlier; decide)
theorem dealer_lt (h : Row p) (hr : IsRoles p r) (s i : ℕ) : dealer p r s i < p.n.val := by
  have := h.n_le
  unfold dealer
  by_cases e : firstDealer p s + i < (nats r.order.val).length
  · rw [getElem!_pos (nats r.order.val) _ e]
    obtain ⟨x, hx, e'⟩ := List.mem_map.1 (List.getElem_mem e)
    exact e' ▸ hr.lt x hx
  · rw [getElem!_neg (nats r.order.val) _ e]; show 0 < _; omega
theorem within_lt (h : Row p) (hr : IsRoles p r) (s i : ℕ) : within p r s i < 2 ^ p.n.val := by
  unfold within
  split
  · induction i with
    | zero => simp
    | succ i ih =>
      rw [List.range_succ, List.foldl_append]
      exact Nat.or_lt_two_pow ih (Nat.pow_lt_pow_right (by norm_num) (dealer_lt h hr s i))
  · simp
theorem within_val (h : Row p) (hr : IsRoles p r) (s i : ℕ) : (word32 (within p r s i)).val = within p r s i :=
  set_val ((within_lt h hr s i).trans_le (Nat.pow_le_pow_right (by norm_num) (h.n_le.2.trans (by norm_num))))
theorem listed_lt {U j : ℕ} (h : j ∈ listed U) : j < 32 := List.mem_range.1 (List.mem_filter.1 h).1
theorem signers_length (hr : IsRoles p r) : (listed r.signers.val).length = T p := (listed_length _).trans hr.1.1
theorem runs_sum (h : Row p) {side s : ℕ} (hs : s < p.slots.val) : ((runs p (size p side) s).map (·.2)).sum = placesIn p side s := by
  rw [placesIn, ← h.spread_runs (by unfold size Sized; split <;> simp) hs, spread_length]

end Refine.NunatakCores.Proof
