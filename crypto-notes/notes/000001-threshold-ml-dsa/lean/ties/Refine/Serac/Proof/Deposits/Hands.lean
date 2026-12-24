import Refine.Serac.Proof.Deposits.Both
/-! # Hand pads -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

/-- v is old with the places from a up to k written, where P holds. -/
def Filled {T : Type} [Inhabited T] (old : List T) (P : ℕ → T → Prop) (a k : ℕ) (v : List T) : Prop :=
  v.length = old.length ∧ (∀ j, a ≤ j → j < k → P j v[j]!) ∧ ∀ j, j < a ∨ k ≤ j → v[j]! = old[j]!
theorem Filled.start {T : Type} [Inhabited T] (old : List T) (P : ℕ → T → Prop) (a : ℕ) : Filled old P a a old :=
  ⟨rfl, fun _ _ _ => by omega, fun _ _ => rfl⟩
theorem Filled.set {T : Type} [Inhabited T] {old v : List T} {P a k x} (h : Filled old P a k v) (ha : a ≤ k) (hk : k < old.length)
    (hx : P k x) : Filled old P a (k + 1) (v.set k x) := by
  obtain ⟨h0, h1, h2⟩ := h
  have same : (v.set k x)[k]! = x := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (show k < v.length by omega)]
  have other : ∀ j, j ≠ k → (v.set k x)[j]! = v[j]! := fun j c => by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
  refine ⟨by simpa using h0, fun j c d => ?_, fun j c => by rw [other j (by omega), h2 j (by omega)]⟩
  by_cases e : j = k
  · rw [e, same]; exact hx
  · rw [other j e]; exact h1 j c (by omega)
theorem layer_at (layer : Slice (Array U8 32#usize)) (l : Usize) (h : l.val < layer.val.length) :
    Slice.index_usize layer l ⦃ a => bytes a.val = (keyBytes layer.val)[l.val]! ⦄ := by
  step as ⟨a, ha⟩
  simp [keyBytes, ha, h]

/-- A loop that takes one step of a fold for each listed holder. -/
theorem holders_loop {n z} (body : Span × deposits.Both → Result (ControlFlow (Span × deposits.Both) deposits.Both))
    (who : alloc.vec.Vec Usize) (g : Both → ℕ → Option Both) (x : deposits.Both) (hx : Sized x n)
    (e : (nats who.val).foldlM g (both x) = some z)
    (hs : ∀ (i : Usize) it it' x y, i.val < who.val.length → nextOf it = ok (some i, it') → Sized x n →
      g (both x) (who.val[i.val]!).val = some y → body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ Sized x' n ∧ both x' = y ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, who.len⟩, x) ⦃ r => Sized r n ∧ both r = z ⦄ := by
  refine index_loop _ (fun k x => Sized x n ∧ ((nats who.val).drop k).foldlM g (both x) = some z) _ _ _ _ (by simp) ⟨hx, by simpa using e⟩ ?_ ?_
  · rintro i it it' x hi en ⟨h1, ez⟩
    have hi : i.val < who.val.length := by simpa using hi
    rw [List.drop_eq_getElem_cons (by simpa using hi), List.foldlM_cons] at ez
    obtain ⟨y, ey, ez⟩ := Option.bind_eq_some_iff.1 ez
    refine spec_mono (hs i it it' x y hi en h1 (by simpa [nats, hi] using ey)) ?_
    rintro _ ⟨x', rfl, h2, rfl⟩
    exact ⟨_, rfl, h2, ez⟩
  · rintro it it' x en ⟨h1, ez⟩
    rw [List.drop_eq_nil_of_le (by simp)] at ez
    refine spec_mono (hd it it' x en) ?_
    rintro _ rfl
    exact ⟨_, rfl, h1, Option.some.inj ez⟩
theorem hands_rule (L : view.Limits) {β : Type} (k : Bool → Result β) (post : β → Prop) (h : k true ⦃ post ⦄) :
    (do let i ← rule.HANDS; let b ← view.Limits.holds L i; k b) ⦃ post ⦄ := by
  unfold rule.HANDS
  refine spec_bind (NunatakCores.Proof.Sign.shl_rule _ (by decide) (by decide)) fun i _ => spec_bind (holds_spec L i) ?_
  rintro _ rfl
  exact h

theorem hands_spec (W : Words64) {z} (sh : key.Share) (L : view.Limits) (layer : Slice (Array U8 32#usize)) (pool : Array U8 64#usize)
    (y : deposits.Places) (S P : U32) (hp : Row sh.group.profile) (hn : NamesKey L sh.group) (hl : layer.val.length = N sh.group.profile)
    (hS : Chosen sh.group.profile S.val) (hP : P.val = everyone sh.group.profile)
    (e : hands sh (keyBytes layer.val) S.val (bytes pool.val) (lotOf y) = some z) :
    deposits.hands L sh.me layer pool y (S, P) ⦃ r => Sized r ((lotOf y).sizes (T sh.group.profile)) ∧ both r = z ⦄ := by
  have := hp.sizes
  unfold deposits.hands
  step as ⟨i, hi⟩
  step as ⟨t, ht⟩
  have et : t.val = T sh.group.profile := by rw [ht, ← hS.1, ← hi]; simp
  refine spec_bind (sizes_spec y t (by omega)) ?_
  rintro ⟨a, b⟩ hs
  rw [et] at hs
  refine spec_bind (zeros_spec a b) fun x ⟨hx, ex⟩ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (Batch.Proof.members_spec _) fun who hw => ?_
  have hw : nats who.val = helpers sh.group.profile S.val := by rw [hw, NunatakCores.Proof.listed_diff, hP, helpers_eq hp]
  refine hands_rule L _ _ ?_
  simp only [if_true, bind_tc_ok]
  unfold deposits.hands_loop
  dsimp only at hs
  rw [hs] at hx ex
  refine holders_loop _ who _ x hx (by rw [hw, ex]; exact e) ?_ ?_
  · intro i it it' x z hi en hx ez
    have lt : (who.val[i.val]!).val < layer.val.length := by
      have : (who.val[i.val]!).val ∈ helpers sh.group.profile S.val := by rw [← hw, getElem!_pos who.val i.val hi]; exact List.mem_map_of_mem (List.getElem_mem _)
      rw [hl]; exact List.mem_range.1 (List.mem_of_mem_filter this)
    simp only [deposits.hands_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    rw [← hn] at ez
    cases ek : L.kid <;> rw [ek] at ez
    all_goals
      refine spec_bind (vec_at who i hi) ?_
      rintro _ rfl
      refine spec_bind (layer_at layer _ lt) fun a ha => spec_bind (vec_at who i hi) ?_
      rintro _ rfl
    · exact spec_bind (handed_spec x y a pool _ _ hx (by rw [ha]; exact ez)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    · exact spec_bind (under_spec x y a _ pool _ _ hx (by rw [ha]; exact ez)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' x en
    simp [deposits.hands_loop.body, en]

end Refine.Serac.Proof
