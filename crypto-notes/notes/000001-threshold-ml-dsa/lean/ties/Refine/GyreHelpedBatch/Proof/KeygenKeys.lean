import Refine.GyreHelpedBatch.Proof.KeygenParts
/-! # The keys that key generation makes -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

variable [Wide] [X : Streams] {O : Oracles} {w : Member} {y : Party w.c} {x : keygen.Party}
omit [Wide] X in
theorem Unmoved.same (hs : Unmoved O w x) : Committee.of ⟨x.committee.holders, x.committee.threshold, x.committee.helpers,
    x.committee.corrupt, x.committee.lanes, x.committee.level, x.committee.shared⟩ = w.c := hs.shape
omit [Wide] X in
theorem holder_count (w : Member) {i : ℕ} : w.c.IsHolder (w.c.holder i) ∧ 3124 ≤ w.c.count (w.c.holder i) ∧ w.c.count (w.c.holder i) < 2 ^ 32 := by
  have h : w.c.IsHolder (w.c.holder i) := by
    unfold Committee.IsHolder Committee.holder
    cases w.c.shared <;> simp
  refine ⟨h, ?_⟩
  unfold Committee.count
  rw [if_pos h]
  split_ifs <;> omega
omit X in
/-- One half of the points of a holder's key. -/
theorem holder_half (j : Fin w.c.M) (c : keygen.Committee) (hc : Committee.of c = w.c) (hd : Dealt O w y x j) (i : Usize) (hi : i.val < w.c.N)
    (odd : Bool) {β : Type} (k : Usize → alloc.vec.Vec U32 → Result β) (P : β → Prop)
    (h : ∀ p v, p.val = w.c.holder i.val → Holds v.val ((List.range 3124).map fun c => Deal.formTaken [w.c.l] (w.c.seeds (w.c.holder i.val))
      (w.c.helper (w.c.holder i.val)) (w.values O) (fun a => y.stream O w (w.c.holder i.val) a) j (y.got (w.c.holder i.val)) c
      (if odd then .level w.c.l else .share)) → k p v ⦃ P ⦄) :
    (do let p ← c.holder_party i
        let v ← x.dealt.index_usize p
        let n ← keygen.K_VALUES
        let u ← keygen.half v.deref odd n
        k p u) ⦃ P ⦄ := by
  have b := w.bounds.2.2.2.2.2.2.2.2.2.2.2.1 i.val hi
  have dl : x.dealt.val.length = w.c.parties := by simpa using hd.length
  obtain ⟨-, c1, c2⟩ := holder_count w (i := i.val)
  step with holder_party_spec hc i hi as ⟨p, hp⟩
  step with vec_get x.dealt p (by omega) as ⟨v, hv⟩
  step with k_values as ⟨n, hn⟩
  have g := hd.get (i := p.val) (by simpa [hp] using b)
  rw [List.getElem_map, List.getElem_range, ← hv, hp, takenOf] at g
  step with half_spec v.deref odd n (by rwa [deref_val]) (by omega) c2 as ⟨u, hu⟩
  exact h p u hp (hn ▸ hu)
omit X in
theorem slots_spec (j : Fin w.c.M) (hs : Unmoved O w x) (hd : Dealt O w y x j) :
    x.slots ⦃ k => BySlot k.val fun i p => (y.forms O w j).key i (slotOf p) ⦄ := by
  have := Wide.max
  have b := w.bounds
  have sz := hs.sizes.1
  unfold keygen.Party.slots keygen.Party.slots_loop
  refine spec_mono (push_loop _ (fun i (v : alloc.vec.Vec _) => ∀ h : i < w.c.N,
    HoldsF v.val (ofFn fun p => elem ((y.forms O w j).key ⟨i, h⟩ (slotOf p)))) _ _ (with_capacity_val _) ?_ ?_)
    fun r h => forall₂_finRange.2 ⟨h.1.trans sz, fun i => h.2 i (i.2.trans_eq sz.symm) i.2⟩
  · intro i it it' o hi e ho
    simp only [keygen.Party.slots_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, Std.uncurry_apply_pair]
    refine holder_half j _ hs.same hd i (by omega) false _ _ fun p v _ hv => ?_
    step with slots_of_spec v.deref (by rwa [deref_val]) as ⟨u, hu⟩
    step as ⟨o', ho'⟩
    simp only [wipe32, bind_tc_ok, spec_ok]
    exact ⟨u, o', fun _ => hu, ho', rfl⟩
  · intro it it' o e
    simp [keygen.Party.slots_loop.body, e]
omit [Wide] X in
theorem strings_of {N : Usize} {n : ℕ} {l : List (Array U8 N)} {f : Fin n → Bytes} (hl : l.length = n) (h : ∀ i : Fin n, bytes l[i.val]!.val = f i) :
    Strings l (ofFn f) := by
  refine List.ext_getElem (by simp [hl]) fun i a b => ?_
  have hi : i < n := by simpa using b
  have := h ⟨i, hi⟩
  rw [getElem!_pos l i (by omega)] at this
  simpa using this
omit X in
/-- The pair keys with the helpers. -/
theorem peers_loop {f : ℕ → Bytes} (body : Span × alloc.vec.Vec (Array U8 32#usize) →
    Result (ControlFlow (Span × alloc.vec.Vec (Array U8 32#usize)) (alloc.vec.Vec (Array U8 32#usize)))) (l : alloc.vec.Vec (Array U8 32#usize)) (m : Usize) (hm : m.val = w.c.M)
    (hl : Strings l.val ((List.range w.c.parties).map f)) (s : alloc.vec.Vec (Array U8 32#usize)) (hs : s.val = [])
    (hb : ∀ it (o : alloc.vec.Vec (Array U8 32#usize)), body (it, o) = do
      let (z, it') ← nextOf it
      match z with
      | none => ok (.done o)
      | some a => do let k ← l.index_usize a; let o' ← o.push k; ok (.cont (it', o'))) :
    loop body (⟨0#usize, m⟩, s) ⦃ r => Strings r.val (ofFn fun a : Fin w.c.M => f a) ⦄ := by
  have := Wide.max
  have b := w.bounds
  have ll := cells_len hl
  refine spec_mono (push_loop body (fun i (v : Array U8 32#usize) => bytes v.val = f i) m s hs ?_ ?_)
    fun r h => strings_of (h.1.trans hm) fun i => h.2 i (i.2.trans_eq hm.symm)
  · intro i it it' o hi e ho
    simp only [hb, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_get l i (by omega) as ⟨k, hk⟩
    step as ⟨o', ho'⟩
    exact ⟨k, o', hk ▸ cells_get (g := fun a : Array U8 32#usize => bytes a.val) hl (by omega), ho', rfl⟩
  · intro it it' o e
    simp [hb, e]
theorem make_helper_key_spec (j : Fin w.c.M) (p) (hs : Unmoved O w x) (hj : j.val = w.me) (hl : Lasts w y x) (hd : Dealt O w y x j)
    (hp : IsPublic p (y.setting w)) : x.make_helper_key p ⦃ r => ∃ k, r = .Ok k ∧ IsHelperKey k (y.helperKey O w j) ⦄ := by
  have := Wide.max
  have b := w.bounds
  have sz := hs.sizes
  obtain ⟨l, el, hl⟩ := hl
  have ll := cells_len hl
  have vl : key.V_LEN.val = 284 := by simp [key.V_LEN]
  have l0 (k keys) (h1 : k.val = []) (h2 : keys.val = []) : keygen.Party.make_helper_key_loop0 ⟨0#usize, x.committee.holders⟩
      x.committee.holders x.committee.threshold x.committee.helpers x.committee.corrupt x.committee.lanes x.committee.level
      x.committee.shared x.dealt l k keys ⦃ l' k' keys' => l' = l ∧
        List.Forall₂ (fun v i => HoldsF v.val (ofFn ((y.helperKey O w j).K i))) k'.val (List.finRange w.c.N) ∧
        Strings keys'.val (ofFn (y.helperKey O w j).holder) ⦄ := by
    unfold keygen.Party.make_helper_key_loop0
    refine index_loop _ (fun n (s : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)) × alloc.vec.Vec (Array U8 32#usize)) =>
      s.1.val.length = n ∧ s.2.val.length = n ∧ ∀ i : Fin w.c.N, i.val < n → HoldsF s.1.val[i.val]!.val (ofFn ((y.helperKey O w j).K i)) ∧
        bytes s.2.val[i.val]!.val = (y.helperKey O w j).holder i) _ _ _ _ (by simp) ⟨by simp [h1], by simp [h2], fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
    · rintro i it it' ⟨a, c⟩ hi e ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      simp only [keygen.Party.make_helper_key_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, Std.uncurry_apply_pair]
      refine holder_half j _ hs.same hd i (by omega) true _ _ fun q v hq hv => ?_
      have qb := b.2.2.2.2.2.2.2.2.2.2.2.1 i.val (by omega)
      step with elements_spec v.deref key.V_LEN (by rwa [deref_val]) (by omega) (by omega) as ⟨u, hu⟩
      step as ⟨a', ha⟩
      simp only [wipe32, bind_tc_ok]
      step with vec_get l.lasting q (by omega) as ⟨t, ht⟩
      step as ⟨c', hc⟩
      refine ⟨_, rfl, by simp [ha, g1], by simp [hc, g2], fun n hn => ?_⟩
      dsimp only
      rw [ha, hc]
      by_cases d : n.val < i.val
      · rw [get_left _ _ (by omega), get_left _ _ (by omega)]; exact g3 n d
      · obtain rfl : n = ⟨i.val, hi.trans_eq sz.1⟩ := Fin.ext (by dsimp only; omega)
        rw [get_right _ _ (by omega), get_right _ _ (by omega), g1, g2, Nat.sub_self]
        refine ⟨?_, ?_⟩
        · have e' : key.V_LEN = 284#usize := UScalar.eq_of_val_eq vl
          rw [e'] at hu
          exact hu
        · show bytes t.val = y.lasting _
          rw [ht, ← hq]; exact cells_get (g := fun a : Array U8 32#usize => bytes a.val) hl (by omega)
    · rintro it it' ⟨a, c⟩ e ⟨g1, g2, g3⟩
      simp only [keygen.Party.make_helper_key_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, forall₂_finRange.2 ⟨g1.trans sz.1, fun i => (g3 i (i.2.trans_eq sz.1.symm)).1⟩,
        strings_of (g2.trans sz.1) fun i => (g3 i (i.2.trans_eq sz.1.symm)).2⟩
  unfold keygen.Party.make_helper_key
  simp only [links_eq el, branch_Ok, bind_tc_ok]
  step with l0 _ _ (with_capacity_val _) (with_capacity_val _) as ⟨l', k, keys, e1, e2, e3⟩
  subst e1
  have l1 (a) (ha : a.val = []) : keygen.Party.make_helper_key_loop1 ⟨0#usize, x.committee.helpers⟩ l' a ⦃ r =>
      Strings r.val (ofFn fun a : Fin w.c.M => y.lasting a) ⦄ :=
    peers_loop (w := w) _ l'.lasting _ sz.2.2.1 hl a ha fun _ _ => by
      simp only [keygen.Party.make_helper_key_loop1.body, alloc.vec.Vec.index_slice_index]; rfl
  step with l1 _ (with_capacity_val _) as ⟨peers, e4⟩
  have good : IsHelperKey ⟨x.me, p.kid, k, keys, peers, pinOf p⟩ (y.helperKey O w j) :=
    ⟨hs.me.trans hj.symm, e2, e3, e4, hp.kid, hp.pin⟩
  step with (makesKeys _ p hp).2 x.me k keys peers as ⟨o, ho⟩
  rw [ho, if_pos ⟨_, good⟩]
  exact (spec_ok _).2 ⟨_, rfl, good⟩
theorem make_holder_key_spec (p) (s1 : alloc.vec.Vec U32) (sigma : alloc.vec.Vec _) (hs : Unmoved O w x) (hh : w.c.IsHolder w.me)
    (hl : Lasts w y x) (hv : Drawn O w x) (hp : IsPublic p (y.setting w)) (h1 : Holds s1.val (ofFn fun v : Fin (5 * 256) => y.kept v))
    (h2 : BySlot sigma.val fun (a : Fin w.c.N) p c => y.kept (5 * 256 + (a.val * 256 + p.val) * 11 + c.val)) :
    x.make_holder_key p s1 sigma ⦃ r => ∃ k, r = .Ok k ∧ ∃ i : Fin w.c.N, w.c.holder i = w.me ∧ IsHolderKey k (y.holderKey O w i) ⦄ := by
  have := Wide.max
  have b := w.bounds
  have sz := hs.sizes
  obtain ⟨l, el, hl⟩ := hl
  have ll := cells_len hl
  have vl : key.V_LEN.val = 284 := by simp [key.V_LEN]
  have l0 (keys) (h2 : keys.val = []) : keygen.Party.make_holder_key_loop0 ⟨0#usize, x.committee.holders⟩
      x.committee.holders x.committee.threshold x.committee.helpers x.committee.corrupt x.committee.lanes x.committee.level
      x.committee.shared l keys ⦃ l' keys' => l' = l ∧ Strings keys'.val (ofFn fun a : Fin w.c.N => y.lasting (w.c.holder a.val)) ⦄ := by
    unfold keygen.Party.make_holder_key_loop0
    refine spec_mono (append_loop' _ id (fun o => (l, o)) (fun i (v : Array U8 32#usize) => bytes v.val = y.lasting (w.c.holder i)) _ keys ?_ ?_) ?_
    · intro i it it' o hi e ho
      have qb := b.2.2.2.2.2.2.2.2.2.2.2.1 i.val (by omega)
      rw [h2, List.length_nil] at ho
      simp only [keygen.Party.make_holder_key_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, Std.uncurry_apply_pair, id]
      step with holder_party_spec hs.same i (by omega) as ⟨q, hq⟩
      step with vec_get l.lasting q (by omega) as ⟨t, ht⟩
      step as ⟨o', ho'⟩
      exact ⟨t, o', by rw [ht, ← hq]; exact cells_get (g := fun a : Array U8 32#usize => bytes a.val) hl (by omega), ho', rfl⟩
    · intro it it' o e
      simp [keygen.Party.make_holder_key_loop0.body, e]
    · rintro _ ⟨o, m, rfl, g1, g2, g3⟩
      rw [h2, List.nil_append] at g1
      exact ⟨rfl, g1 ▸ strings_of (g2.trans sz.1) fun i => g3 i (i.2.trans_eq sz.1.symm)⟩
  have ct : 3124 ≤ w.c.count w.me := by unfold Committee.count; rw [if_pos hh]; omega
  have dl : x.values.val.length = w.c.count w.me := by simpa using hv.length
  unfold keygen.Party.make_holder_key
  simp only [links_eq el, branch_Ok, bind_tc_ok]
  step with l0 _ (with_capacity_val _) as ⟨l', keys, e1, e2⟩
  subst e1
  have l1 (a) (ha : a.val = []) : keygen.Party.make_holder_key_loop1 ⟨0#usize, x.committee.helpers⟩ l' a ⦃ r =>
      Strings r.val (ofFn fun a : Fin w.c.M => y.lasting a) ⦄ :=
    peers_loop (w := w) _ l'.lasting _ sz.2.2.1 hl a ha fun _ _ => by
      simp only [keygen.Party.make_holder_key_loop1.body, alloc.vec.Vec.index_slice_index]; rfl
  step with l1 _ (with_capacity_val _) as ⟨peers, e4⟩
  step with k_values as ⟨n, hn⟩
  step as ⟨s, g1, g2⟩
  have hs' : Holds s.val ((List.range 3124).map (w.values O)) := by
    have := Holds.slice hv 0 3124
    rw [List.drop_zero, List.drop_zero, ← List.map_take, List.take_range, Nat.min_eq_left ct] at this
    rwa [show s.val = x.values.val.take 3124 by rw [g1, ← hn]; simp [List.slice]]
  step with elements_spec s key.V_LEN hs' (by omega) (by omega) as ⟨k, hk⟩
  step with holder_of_spec hs.shape x.me (hs.me ▸ hh) (by rw [hs.me]; omega) as ⟨i, i1, i2⟩
  have e' : key.V_LEN = 284#usize := UScalar.eq_of_val_eq vl
  rw [e'] at hk
  have good : IsHolderKey ⟨i, p.kid, s1, sigma, k, keys, peers, pinOf p⟩ (y.holderKey O w ⟨i.val, i1⟩) :=
    ⟨rfl, h1, h2, hk, e2, e4, hp.kid, hp.pin⟩
  step with (makesKeys _ p hp).1 i s1 sigma k keys peers as ⟨o, ho⟩
  rw [ho, if_pos ⟨_, good⟩]
  exact (spec_ok _).2 ⟨_, rfl, ⟨i.val, i1⟩, i2.trans hs.me, good⟩
end Refine.GyreHelpedBatch
