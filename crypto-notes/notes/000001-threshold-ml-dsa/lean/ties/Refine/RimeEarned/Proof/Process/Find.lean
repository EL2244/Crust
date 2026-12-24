import Refine.RimeEarned.Proof.Session.Base
/-! # Places of keys and accounts in a process -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {y : process.Process} {p : Process}
namespace Proc
open Basics ControlFlow
/-- A loop that keeps the last place at which P holds, or n. -/
theorem find_loop (body : Span × Usize → Result (ControlFlow (Span × Usize) Usize)) (P : ℕ → Prop) (n : Usize)
    (hs : ∀ (i : Usize) it it' f, i.val < n.val → nextOf it = ok (some i, it') →
      body (it, f) ⦃ r => (P i.val ∧ r = cont (it', i)) ∨ (¬ P i.val ∧ r = cont (it', f)) ⦄)
    (hd : ∀ it it' f, nextOf it = ok (none, it') → body (it, f) ⦃ r => r = done f ⦄) :
    loop body (⟨0#usize, n⟩, n) ⦃ r => (r.val < n.val ∧ P r.val) ∨ (r.val = n.val ∧ ∀ j < n.val, ¬ P j) ⦄ := by
  refine index_loop body (fun k f => (f.val < k ∧ P f.val) ∨ (f.val = n.val ∧ ∀ j < k, ¬ P j)) _ _ _ _ (by simp) (.inr ⟨rfl, by simp⟩) ?_ ?_
  · intro i it it' f hi e h
    refine spec_mono (hs i it it' f hi e) ?_
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨_, rfl, .inl ⟨by omega, c⟩⟩
    · refine ⟨_, rfl, h.imp (fun h => ⟨by omega, h.2⟩) fun h => ⟨h.1, ?_⟩⟩
      rw [Nat.forall_lt_succ_right]; exact ⟨h.2, c⟩
  · intro it it' f e h
    exact spec_mono (hd it it' f e) fun _ k => ⟨f, k, h⟩
theorem place_of_spec (sets : Slice U64) (set : U64) : process.place_of sets set ⦃ r =>
    (∃ h : r.val < sets.val.length, sets.val[r.val] = set) ∨ r.val = sets.val.length ⦄ := by
  unfold process.place_of process.place_of_loop
  refine spec_mono (find_loop _ (fun j => sets.val[j]! = set) sets.len ?_ ?_) ?_
  · intro i it it' f hi e
    simp only [process.place_of_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index sets i (by simpa using hi)) fun a ha => ?_
    split
    · next c => exact (spec_ok _).2 (.inl ⟨ha ▸ c, rfl⟩)
    · next c => exact (spec_ok _).2 (.inr ⟨ha ▸ c, rfl⟩)
  · intro it it' f e
    simp [process.place_of_loop.body, e]
  · rintro r (⟨h, e⟩ | ⟨h, -⟩)
    · have h : r.val < sets.val.length := by simpa using h
      exact .inl ⟨h, by rwa [getElem!_pos sets.val _ h] at e⟩
    · exact .inr (by simpa using h)
theorem accounts_length (h : IsProcess y p) : y.accounts.val.length = p.accounts.length := by rw [← h.accounts.1, List.length_map]
theorem keys_length (h : IsProcess y p) : y.keys.val.length = p.keys.length := h.keys.1.length_eq
theorem account_spec (h : IsProcess y p) (c) : process.Process.account y c ⦃ r =>
    (∃ k : r.val < p.accounts.length, p.accounts[r.val] = bytes c.val) ∨ (r.val = p.accounts.length ∧ bytes c.val ∉ p.accounts) ⦄ := by
  have l := accounts_length h
  have g (j) (k : j < p.accounts.length) : p.accounts[j] = bytes (y.accounts.val[j]!).val := by
    rw [getElem!_pos _ j (by omega)]; simp only [← h.accounts.1, List.getElem_map]
  unfold process.Process.account process.Process.account_loop
  refine spec_mono (find_loop _ (fun j => y.accounts.val[j]! = c) y.accounts.len ?_ ?_) ?_
  · intro i it it' f hi e
    simp only [process.Process.account_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_index y.accounts i (by simpa using hi)) fun a ha => ?_
    rw [array_eq, bind_tc_ok]
    split
    · next c => exact (spec_ok _).2 (.inl ⟨ha ▸ of_decide_eq_true c, rfl⟩)
    · next c => exact (spec_ok _).2 (.inr ⟨ha ▸ fun k => c (decide_eq_true k), rfl⟩)
  · intro it it' f e
    simp [process.Process.account_loop.body, e]
  · rintro r (⟨k, e⟩ | ⟨k, e⟩)
    · have k : r.val < p.accounts.length := by simpa [l] using k
      exact .inl ⟨k, by rw [g, e]⟩
    · refine .inr ⟨by simpa [l] using k, fun m => ?_⟩
      obtain ⟨j, hj, z⟩ := List.getElem_of_mem m
      exact e j (by simpa [l] using hj) (array_val_inj.1 (bytes_injective (by rw [← g j hj, z])))
theorem held (h : IsProcess y p) {j} (k : j < p.keys.length) (k' : j < y.keys.val.length) :
    IsHeld p.accounts (p.credit p.keys[j].a.g.gid) y.keys.val[j] p.keys[j] := (List.forall₂_iff_get.1 h.keys.1).2 j k' k
theorem key_of_nodup {l : List Held} (h : (l.map (·.a.g.gid)).Nodup) {j} (k : j < l.length) :
    l.find? (·.a.g.gid = l[j].a.g.gid) = some l[j] := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, j, k, rfl, fun i hi => ?_⟩
  have := (List.Nodup.getElem_inj_iff h (i := i) (j := j) (hi := by simp; omega) (hj := by simpa)).1
  simp only [List.getElem_map] at this
  simpa using fun e => absurd (this e) (by omega)
theorem key_at (h : IsProcess y p) {j} (k : j < p.keys.length) : p.key p.keys[j].a.g.gid = some p.keys[j] := key_of_nodup h.keys.2.1 k
theorem of_key {gid k} (e : p.key gid = some k) : ∃ j, ∃ h : j < p.keys.length, p.keys[j] = k ∧ k.a.g.gid = gid := by
  obtain ⟨j, hj, z⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some e)
  exact ⟨j, hj, z, by simpa using List.find?_some e⟩
/-- Place j holds the key k of the name. -/
structure At (y : process.Process) (p : Process) (gid : Bytes) (j : ℕ) (k : Held) : Prop where
  (lt : j < p.keys.length) (lt' : j < y.keys.val.length) (is : p.keys[j] = k) (key : p.key gid = some k) (named : k.a.g.gid = gid)
  (held : IsHeld p.accounts (p.credit gid) y.keys.val[j] k)
theorem key_spec (h : IsProcess y p) (gid) : process.Process.key y gid ⦃ r =>
    (∃ k, At y p (bytes gid.val) r.val k) ∨ (r.val = y.keys.val.length ∧ p.key (bytes gid.val) = none) ⦄ := by
  have l := keys_length h
  have g (j) (k : j < p.keys.length) : bytes (y.keys.val[j]'(l ▸ k)).s.g.gid.val = p.keys[j].a.g.gid :=
    (held h k (l ▸ k)).signer.group.names.2.1
  unfold process.Process.key process.Process.key_loop
  refine spec_mono (find_loop _ (fun j => ∀ k : j < y.keys.val.length, y.keys.val[j].s.g.gid = gid) y.keys.len ?_ ?_) ?_
  · intro i it it' f hi e
    have hi : i.val < y.keys.val.length := by simpa using hi
    simp only [process.Process.key_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [array_eq, bind_tc_ok]
    split
    · next c => exact (spec_ok _).2 (.inl ⟨fun _ => ha ▸ of_decide_eq_true c, rfl⟩)
    · next c => exact (spec_ok _).2 (.inr ⟨fun k => c (decide_eq_true (ha ▸ k hi)), rfl⟩)
  · intro it it' f e
    simp [process.Process.key_loop.body, e]
  · rintro r (⟨k, e⟩ | ⟨k, e⟩)
    · have k' : r.val < y.keys.val.length := by simpa using k
      have k : r.val < p.keys.length := l ▸ k'
      have n : p.keys[r.val].a.g.gid = bytes gid.val := by rw [← g _ k, e k']
      exact .inl ⟨_, k, k', rfl, n ▸ key_at h k, n, n ▸ held h k k'⟩
    · refine .inr ⟨by simpa using k, ?_⟩
      cases z : p.key (bytes gid.val) with
      | none => rfl
      | some w =>
        obtain ⟨j, hj, rfl, n⟩ := of_key z
        exact (e j (by simpa [l] using hj) fun _ => array_val_inj.1 (bytes_injective (by rw [g j hj, n]))).elim
theorem key_some (h : IsProcess y p) (gid) {k} (hk : p.key (bytes gid.val) = some k) :
    process.Process.key y gid ⦃ r => At y p (bytes gid.val) r.val k ⦄ := by
  refine spec_mono (key_spec h gid) ?_
  rintro r (⟨w, e⟩ | ⟨-, e⟩)
  · obtain rfl : w = k := Option.some.inj (e.key.symm.trans hk)
    exact e
  · rw [e] at hk; cases hk
theorem account_mem (h : IsProcess y p) (c) (hc : bytes c.val ∈ p.accounts) : process.Process.account y c ⦃ r =>
    ∃ k : r.val < p.accounts.length, p.accounts[r.val] = bytes c.val ⦄ :=
  spec_mono (account_spec h c) fun _ e => e.resolve_right fun k => k.2 hc
theorem nats_getD (l : List U64) (b : ℕ) (h : b < l.length) : (nats l).getD b 0 = l[b].val := by simp [nats, h]
theorem nats_past (l : List U64) (b : ℕ) (h : l.length ≤ b) : (nats l).getD b 0 = 0 := by simp [nats, h]
theorem credit_spec (h : IsProcess y p) (gid c) :
    process.Process.credit y gid c ⦃ (·.val = p.credit (bytes gid.val) (bytes c.val)) ⦄ := by
  unfold process.Process.credit
  refine spec_bind (key_spec h gid) fun a ha => spec_bind (account_spec h c) fun b hb => ?_
  rcases ha with ⟨k, ha⟩ | ⟨l, e⟩
  swap
  · rw [if_neg (by scalar_tac), spec_ok, h.none _ e]; rfl
  have := ha.lt'
  obtain ⟨c1, c2, c3⟩ := ha.held.credits
  rw [if_pos (by scalar_tac)]
  step as ⟨u, hu⟩
  rw [← hu] at c1 c3
  split
  · next w =>
    have w : b.val < u.credits.val.length := by scalar_tac
    obtain ⟨k, e⟩ := hb.resolve_right fun k => by have := k.1; simp only [alloc.vec.Vec.length] at c1; omega
    step as ⟨u', hu'⟩
    rw [← hu] at hu'; subst hu'
    step as ⟨v, hv⟩
    rw [← e, (c3 _ k).1, nats_getD _ _ w, hv]
  · next w =>
    have w : u.credits.val.length ≤ b.val := by scalar_tac
    rcases hb with ⟨k, e⟩ | ⟨-, e⟩
    · rw [spec_ok, ← e, (c3 _ k).1, nats_past _ _ w]; rfl
    · rw [spec_ok, c2 _ e]; rfl
theorem credit_le (h : IsProcess y p) {gid j k} (ha : At y p gid j k) (c) : p.credit gid c ≤ k.a.g.ρ.C := by
  obtain ⟨-, c2, c3⟩ := ha.held.credits
  by_cases m : c ∈ p.accounts
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    exact (c3 j hj).2
  · rw [c2 c m]; omega
/-- One held key is replaced, and the credits change under its name alone. -/
theorem replace (h : IsProcess y p) {gid j k} (ha : At y p gid j k) {u : process.Held} (v : alloc.vec.Vec process.Held)
    (hv : v.val = y.keys.val.set j u) (cr : Bytes → Bytes → ℕ) (same : ∀ g ≠ gid, cr g = p.credit g) (hu : IsHeld p.accounts (cr gid) u k) :
    IsProcess { y with keys := v } { p with credit := cr } := by
  have l := keys_length h
  refine ⟨h.names, h.made, h.accounts, ⟨List.forall₂_iff_get.2 ⟨by simp [hv, l], fun i h1 h2 => ?_⟩, h.keys.2⟩, fun g e c => ?_⟩
  · simp only [List.get_eq_getElem, hv, List.getElem_set]
    split
    · next c => subst c; rw [ha.is, ha.named]; exact hu
    · next c =>
      rw [same]
      · exact held h h2 _
      · intro e
        have := (List.Nodup.getElem_inj_iff h.keys.2.1 (i := i) (j := j) (hi := by simpa) (hj := by simpa using ha.lt)).1
        simp only [List.getElem_map] at this
        exact c (this (by rw [e, ha.is, ha.named])).symm
  · have e : p.key g = none := e
    show cr g c = 0
    rw [same g fun z => by rw [z, ha.key] at e; cases e]
    exact h.none g e c
end Proc
end Refine.RimeEarned
