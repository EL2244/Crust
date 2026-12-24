import Refine.Ogive.Proof.Recover.Boxes
import Refine.Ogive.Proof.Recover.Pieces
/-! # The keys of F in Load, and their identifiers -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly IsMatrix AllRed)
variable [X : ogive.Ext] {φ : Fns}
open Keygen
variable {x : group.Group} {g : Group}

theorem seeded_key_spec (hX : Computes φ) (h : IsGroup x g) (i l : U16) (hi : 1 ≤ i.val ∧ i.val ≤ 16) (hl : 1 ≤ l.val ∧ l.val ≤ 16)
    (held : Slice U16) (seeds : Slice U8) {H : List ℕ} (hH : nats held.val = H) (hn : H.Nodup) (hs : 32 * H.length ≤ seeds.val.length) :
    load.seeded_key x i l held seeds ⦃ r => bytes r.val = φ.H g.τ.form "pair" ([g.sid, le 2 (single i.val ||| single l.val)] ++
      (H.filter (¬ has · l.val)).map fun U => part (bytes seeds.val) (32 * H.idxOf U) 32) 32 ⦄ := by
  have := seeds.property
  have lh : held.val.length = H.length := by rw [← hH, nats_length]
  unfold load.seeded_key load.seeded_key_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_of hX h.terms.form "pair") fun f h0 => spec_bind (put hX h0 (arr_bytes h.names.2.2.1)) fun f h1 =>
    spec_bind (only_spec i hi) fun a ha => spec_bind (only_spec l hl) fun b hb =>
    spec_bind (put_word hX h1 _ (j := single i.val ||| single l.val) (by rw [or_val, ha, hb])) fun f h2 => ?_
  refine spec_bind (index_loop _ (fun k (f : frame.Framed) => IsFrame f (g.τ.form.head ++ "pair") ([g.sid, le 2 (single i.val ||| single l.val)] ++
    ((H.take k).filter (¬ has · l.val)).map fun U => part (bytes seeds.val) (32 * H.idxOf U) 32)) _ _ _ _ (by simp) (by simpa using h2) ?_ ?_)
    fun f hf => spec_mono (secret_spec hX hf _) fun r e => e
  · intro m it it' f hm e hf
    have hm : m.val < H.length := by rw [← lh]; simpa using hm
    simp only [load.seeded_key_loop.body, e, bind_tc_ok]
    refine spec_bind (nats_spec hH m hm) fun U hU => spec_bind (has_spec U l) fun c hc => ?_
    rw [hU] at hc
    rw [take_next hm, List.filter_append]
    split
    · next k => exact (spec_ok _).2 ⟨_, rfl, by simpa [hc.1 k] using hf⟩
    next k =>
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc'⟩
    refine spec_bind (slice_range rfl a c (n := 32) (by omega) (by rw [bytes_length]; omega)) fun s hs' =>
      spec_bind (put hX hf hs') fun f' hf' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.filter_singleton, decide_eq_true (show ¬ has H[m.val] l.val from fun q => k (hc.2 q)), cond_true, List.map_append, List.map_singleton, hn.idxOf_getElem,
      ← List.append_assoc, ← ha]
    exact hf'
  · intro it it' f e hf
    simp only [load.seeded_key_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [lh])] at hf
    exact (spec_ok _).2 ⟨_, rfl, hf⟩
theorem boxed_key_spec (hX : Computes φ) (h : IsGroup x g) (i l : U16) (hi : i.val ∈ g.τ.parties) (hl : l.val ∈ g.τ.parties)
    (secret : Slice U8) (hs : 32 * g.τ.N ≤ secret.val.length) : load.boxed_key x i l secret ⦃ r => bytes r.val =
      if l.val = i.val then rootKey φ g.τ.form ((bytes secret.val).take 32)
      else part (bytes secret.val) (32 * if l.val < i.val then l.val else l.val - 1) 32 ⦄ := by
  have := usize_big; have := h.terms.fit.N
  have hi := Terms.mem_parties.1 hi
  have hl := Terms.mem_parties.1 hl
  unfold load.boxed_key
  split
  · next c =>
    rw [if_pos (by rw [c])]
    refine spec_bind (slice_to rfl _ (by rw [bytes_length]; scalar_tac)) fun s e => spec_mono (root_key_spec hX h.terms s) fun r hr => ?_
    rw [hr, e]; rfl
  next c =>
  have c : l.val ≠ i.val := fun q => c (UScalar.eq_of_val_eq q)
  rw [if_neg c]
  have b : (core.convert.num.FromU16Bool.from (decide (l > i))).val = if l.val < i.val then 0 else 1 := by
    by_cases k : l > i
    · rw [decide_eq_true k, if_neg (by scalar_tac)]; rfl
    · rw [decide_eq_false k, if_pos (by scalar_tac)]; rfl
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  · rw [b]; split <;> omega
  have ha : a.val = if l.val < i.val then l.val else l.val - 1 := by rw [ha, b]; split <;> omega
  have la : a.val < g.τ.N := by rw [ha]; split <;> omega
  step as ⟨m, hm⟩
  have hm : m.val = 32 * a.val := by simpa using hm
  refine spec_mono (cut_spec _ _ _ (by simp only [Slice.length]; scalar_tac)) fun r hr => ?_
  rw [hr, hm, ha]; rfl
theorem IsGroup.ids_at (h : IsGroup x g) {j : ℕ} (hj : j ∈ g.τ.parties) : j - 1 < g.ids.length ∧ (g.ids[j - 1]!).length = g.τ.idsLen j := by
  have hj := Terms.mem_parties.1 hj
  have := length_at h.ids.2 (a := j - 1) (by simp [Terms.parties]; omega)
  refine ⟨this.1, this.2.trans ?_⟩
  simp only [Terms.parties, List.getElem_map, List.getElem_range']
  congr 1; omega
theorem key_listed_spec (hX : Computes φ) (h : IsGroup x g) (hf : g.τ.form ≠ .three) (key) (i l : U16) (hi : i.val ∈ g.τ.parties)
    (hl : l.val ∈ g.τ.parties) : load.key_listed x key i l ⦃ r =>
      (r = true ↔ keyId φ g.τ.form (bytes key.val) g.sid i.val l.val = g.keyId i.val l.val) ⦄ := by
  have := usize_big; have := h.terms.fit.N
  have hi := Terms.mem_parties.1 hi
  have hl := Terms.mem_parties.1 hl
  have e1 : (core.cmp.impls.OrdU16.min i l).val = min i.val l.val := by simp only [core.cmp.impls.OrdU16.min]; split <;> scalar_tac
  have e2 : (core.cmp.impls.OrdU16.max i l).val = max i.val l.val := by simp only [core.cmp.impls.OrdU16.max]; split <;> scalar_tac
  obtain ⟨k1, k2⟩ := h.ids_at (j := min i.val l.val) (Terms.mem_parties.2 (by omega))
  rw [Terms.idsLen, if_neg hf] at k2
  unfold load.key_listed
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [← ha] at e2
  rw [← hb] at e1
  refine spec_bind (Pₘ := fun c : U16 => c.val = a.val - b.val ∧ c.val ≤ 16) (by step as ⟨c, hc⟩ <;> omega) fun c ⟨hc, _⟩ => ?_
  step as ⟨p, hp⟩
  have hp : p.val = 64 * (max i.val l.val - min i.val l.val) := by rw [hp, ← e1, ← e2, ← hc]; simp
  refine spec_bind (key_id_spec hX h.terms key x.sid i l (by omega) (by omega)) fun d hd => ?_
  step as ⟨b', hb'⟩
  rw [← hb] at hb'
  step as ⟨n, hn⟩
  have hn : n.val = min i.val l.val - 1 := by rw [hn, hb', ← e1]; simp
  refine spec_bind (owned_vec h.ids.1 n (by omega)) fun v hv => ?_
  step as ⟨z, hz⟩
  rw [hn] at hv
  refine spec_bind (vec_part hv p z (n := 64) hz (by omega)) fun s hs => spec_mono (same_bytes (arr_bytes hd) hs) fun r hr => ?_
  rw [hr, h.names.2.2.1, hp]; rfl
theorem seed_listed_spec (hX : Computes φ) (h : IsGroup x g) (hf : g.τ.form = .three) (seed : Slice U8) (c : U16) (hc : c.val ∈ g.τ.blocks) :
    load.seed_listed x seed c ⦃ r => (r = true ↔ seedId φ .three (bytes seed.val) g.sid c.val = g.seedId c.val) ⦄ := by
  have := usize_big
  have dp := h.terms.fit.dealer _ hc
  obtain ⟨k1, k2⟩ := h.ids_at dp
  rw [Terms.idsLen, if_pos hf] at k2
  have dp := Terms.mem_parties.1 dp
  have m : c.val ∈ g.τ.dealt (dealer c.val) := List.mem_filter.2 ⟨hc, by simp⟩
  have ix := List.idxOf_lt_length_iff.2 m
  have := h.terms.fit.dealt_le (dealer c.val)
  unfold load.seed_listed
  simp only [lift, bind_tc_ok]
  refine spec_bind (dealer_spec c) fun j hj => spec_bind (dealt_spec' h.terms j) fun v hv => spec_bind (index_spec _ c) fun a ha => ?_
  rw [deref_val, hv, hj] at ha
  step as ⟨p, hp⟩
  refine spec_bind (seed_id_spec hX h.terms seed x.sid c) fun d hd => ?_
  step as ⟨n, hn⟩
  have hn : n.val = dealer c.val - 1 := by rw [hn, ← hj]; simp
  refine spec_bind (owned_vec h.ids.1 n (by omega)) fun w hw => ?_
  step as ⟨z, hz⟩
  rw [hn] at hw
  refine spec_bind (vec_part hw p z (n := 64) hz (by omega)) fun s hs => spec_mono (same_bytes (arr_bytes hd) hs) fun r hr => ?_
  rw [hr, h.names.2.2.1, hp, ha, hf]; rfl
omit X in
theorem Terms.Fit.held_nodup {τ : Terms} (h : τ.Fit) (i : ℕ) : (τ.held i).Nodup := h.blocks_nodup.filter _
theorem keys_spec (hX : Computes φ) (h : IsGroup x g) (i : U16) (hi : i.val ∈ g.τ.parties) (held : Slice U16) (secret : Slice U8)
    (hH : nats held.val = g.τ.held i.val) (hs : secret.val.length = g.τ.secretLen i.val) : load.keys x i held secret ⦃ v fine =>
      v.val.map (bytes ·.val) = g.τ.parties.map (g.keyIn φ i.val (bytes secret.val)) ∧ (fine = true ↔
        if g.τ.form = .three then ∀ U ∈ g.τ.held i.val, seedId φ .three (g.seedIn i.val (bytes secret.val) U) g.sid U = g.seedId U
        else ∀ l ∈ g.τ.parties, keyId φ g.τ.form (g.keyIn φ i.val (bytes secret.val) l) g.sid i.val l = g.keyId i.val l) ⦄ := by
  have t := h.terms
  have := usize_big; have := t.fit.N; have := secret.property
  have hi' := Terms.mem_parties.1 hi
  have lh : held.val.length = (g.τ.held i.val).length := by rw [← hH, nats_length]
  unfold Terms.secretLen Terms.boxedKeys at hs
  unfold load.keys load.keys_loop0 load.keys_loop1
  refine spec_bind (last_spec t) fun n hn => spec_bind (span_loop steps16 _
    (fun k (z : alloc.vec.Vec (Array U8 32#usize) × Bool) =>
      z.1.val.map (bytes ·.val) = (List.range' 1 (k - 1)).map (g.keyIn φ i.val (bytes secret.val)) ∧ (z.2 = true ↔ g.τ.form ≠ .three →
        ∀ l ∈ List.range' 1 (k - 1), keyId φ g.τ.form (g.keyIn φ i.val (bytes secret.val) l) g.sid i.val l = g.keyId i.val l))
    (fun z => z.1.val.map (bytes ·.val) = g.τ.parties.map (g.keyIn φ i.val (bytes secret.val)) ∧ (z.2 = true ↔ g.τ.form ≠ .three →
        ∀ l ∈ g.τ.parties, keyId φ g.τ.form (g.keyIn φ i.val (bytes secret.val) l) g.sid i.val l = g.keyId i.val l))
    _ _ _ ⟨rfl, by simp⟩ ?_ ?_) fun ⟨v, fine⟩ ⟨hv, hf⟩ => ?_
  · rintro l it it' ⟨v, fine⟩ h1 h2 e ⟨hv, hf⟩
    dsimp only at hv hf
    have h1 : 1 ≤ l.val := h1
    have hl : l.val ∈ g.τ.parties := Terms.mem_parties.2 ⟨h1, by omega⟩
    have lv : v.val.length = l.val - 1 := by simpa using congrArg List.length hv
    simp only [load.keys_loop0.body, e, bind_tc_ok]
    refine spec_bind (seeded_spec t) fun y hy => ?_
    by_cases c : g.τ.form = .three
    · rw [if_pos (hy.2 c)]
      rw [if_pos c] at hs
      refine spec_bind (seeded_key_spec hX h i l (by omega) (by omega) held secret hH (t.fit.held_nodup _) (by omega)) fun w hw => ?_
      step as ⟨v', hv'⟩
      refine .inl ⟨_, rfl, ?_, by simpa [c] using hf⟩
      rw [hv', List.map_append, hv, map_succ _ h1, List.map_singleton, hw, Group.keyIn, if_pos c, c,
        show g.seedIn i.val (bytes secret.val) = _ from funext fun U => by rw [Group.seedIn, Terms.boxedKeys, if_pos c, Nat.zero_add]]
    · rw [if_neg (mt hy.1 c)]
      rw [if_neg c] at hs
      refine spec_bind (boxed_key_spec hX h i l hi hl secret (by omega)) fun w hw => spec_bind (key_listed_spec hX h c w i l hi hl) fun b hb => ?_
      have hw : bytes w.val = g.keyIn φ i.val (bytes secret.val) l.val := by rw [hw, Group.keyIn, if_neg c]
      step as ⟨v', hv'⟩
      refine .inl ⟨_, rfl, by rw [hv', List.map_append, hv, map_succ _ h1, List.map_singleton, hw], ?_⟩
      rw [Bool.and_eq_true, hf, hb, hw, show l.val + 1 - 1 = l.val - 1 + 1 by omega, List.range'_concat, List.forall_mem_append,
        show 1 + 1 * (l.val - 1) = l.val by omega, List.forall_mem_singleton]
      exact ⟨fun q _ => ⟨q.1 c, q.2⟩, fun q => ⟨fun _ => (q c).1, (q c).2⟩⟩
  · rintro it it' ⟨v, fine⟩ e hv
    simp only [load.keys_loop0.body, e, bind_tc_ok]
    rw [hn, max_eq_right (by simp)] at hv
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
  dsimp only at hv hf ⊢
  refine spec_bind (all_loop _ (fun m => g.τ.form = .three → seedId φ .three (g.seedIn i.val (bytes secret.val) (g.τ.held i.val)[m]!) g.sid
    (g.τ.held i.val)[m]! = g.seedId (g.τ.held i.val)[m]!) _ _ _ (by simp) ?_ ?_) fun r hr => (spec_ok _).2 ⟨hv, ?_⟩
  · intro m it it' b _ hm e
    have hm : m.val < (g.τ.held i.val).length := by rw [← lh]; simpa using hm
    simp only [load.keys_loop1.body, e, bind_tc_ok]
    refine spec_bind (seeded_spec t) fun y hy => ?_
    by_cases c : g.τ.form = .three
    swap
    · rw [if_neg (mt hy.1 c), bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
    rw [if_pos (hy.2 c)]
    rw [if_pos c] at hs
    refine spec_bind (Pₘ := fun y : Bool => y = true ↔ seedId φ .three (g.seedIn i.val (bytes secret.val) (g.τ.held i.val)[m.val]!) g.sid
      (g.τ.held i.val)[m.val]! = g.seedId (g.τ.held i.val)[m.val]!) ?_ fun y hy => (spec_ok _).2 ⟨_, rfl, by
        rw [Bool.and_eq_true, hy]; exact and_congr_right fun _ => ⟨fun q _ => q, fun q => q c⟩⟩
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨z, hz⟩
    refine spec_bind (slice_range rfl a z (n := 32) (by omega) (by rw [bytes_length]; omega)) fun s hs' =>
      spec_bind (nats_spec hH m hm) fun U hU => spec_mono (seed_listed_spec hX h c s U (hU ▸ List.mem_of_mem_filter (List.getElem_mem hm))) fun r hr => ?_
    rw [hr, hs', hU, getElem!_pos (g.τ.held i.val) _ hm, Group.seedIn, (t.fit.held_nodup _).idxOf_getElem, Terms.boxedKeys, if_pos c, ha,
      Nat.zero_add]
  · intro it it' b e
    simp only [load.keys_loop1.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · rw [hr, hf]
    split
    · next c =>
      refine ⟨fun q U hU => ?_, fun q => ⟨fun k => absurd c k, fun m _ hm _ => ?_⟩⟩
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hU
        rw [← getElem!_pos (g.τ.held i.val) _ hm]
        exact q.2 m (by simp) (by simpa [lh] using hm) c
      · have hm : m < (g.τ.held i.val).length := by rw [← lh]; simpa using hm
        rw [getElem!_pos (g.τ.held i.val) _ hm]
        exact q _ (List.getElem_mem _)
    · next c => exact ⟨fun q => q.1 c, fun q => ⟨fun _ => q, fun _ _ _ k => absurd k c⟩⟩
end Refine.Ogive
