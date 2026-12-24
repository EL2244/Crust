import Refine.GyreHelpedBatch.Proof.LinkParts
/-! # The steps of the links -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

variable [Wide] [X : Streams] {O : Oracles} {K : Kem} {raw : Bytes → List Bytes → ℕ → Fin 256} (hX : Outside X O K raw)
omit [Wide] in
theorem map_none {α β : Type} {f : α → β} {r : Option β} (h : Option.map f none = r) : ¬ r.isSome := by rw [← h]; simp
omit [Wide] in
theorem vec_ne (v w : alloc.vec.Vec U8) : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v w ⦃ b => b = true ↔ v.val ≠ w.val ⦄ := by
  have any : ∀ l l' : List U8, l.length = l'.length →
      List.anyM (fun x : U8 × U8 => match x with | (a, b) => core.cmp.PartialEqU8.ne a b) (l.zip l') = ok (decide (l ≠ l')) := by
    intro l
    induction l with
    | nil => rintro (_ | _) h <;> simp_all <;> rfl
    | cons a l ih =>
      rintro (_ | ⟨b, l'⟩) h
      · simp at h
      have ih := ih l' (by simpa using h)
      by_cases c : a = b <;> simp_all [List.anyM] <;> rfl
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · rename_i c
    rw [any _ _ c]
    simp
  · rename_i c
    exact (spec_ok _).2 ⟨fun _ e => c (congrArg List.length e), fun _ => rfl⟩
include hX

theorem link_new (me : Usize) (run) (keys : alloc.vec.Vec _) (key own seed priv) (hk : owned keys.val = (List.range keys.val.length).map key) :
    links.Linking.new me run keys own seed priv ⦃ r => Gives IsLinking r
      (if 2 ≤ keys.val.length ∧ keys.val.length ≤ 2048 ∧ me.val < keys.val.length ∧ (∀ p < keys.val.length, (key p).length = 1568) ∧
          K.key (bytes own.val) = key me then
        .ok (.new raw keys.val.length me (bytes run.val) key (bytes own.val) (bytes seed.val) (bytes priv.val)) else .error .Rule) ⦄ := by
  have m : links.MOST_PARTIES.val = 2048 := by simp [links.MOST_PARTIES]
  have := c_key
  have len : keys.len.val = keys.val.length := by simp
  unfold links.Linking.new
  dsimp only
  split
  · exact (spec_ok _).2 (by rw [if_neg fun h => by scalar_tac]; rfl)
  split
  · exact (spec_ok _).2 (by rw [if_neg fun h => by scalar_tac]; rfl)
  split
  · exact (spec_ok _).2 (by rw [if_neg fun h => by scalar_tac]; rfl)
  have hm : me.val < keys.val.length := by scalar_tac
  have l0 : links.Linking.new_loop ⟨0#usize, keys.len⟩ keys true ⦃ b => b = true ↔ ∀ p < keys.val.length, (key p).length = 1568 ⦄ := by
    unfold links.Linking.new_loop
    refine spec_mono (all_loop _ (fun p => (key p).length = 1568) _ _ true (by simp) ?_ ?_) fun b h => by simpa using h
    · intro i it it' x _ hi e
      have hi : i.val < keys.val.length := by scalar_tac
      simp only [links.Linking.new_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with vec_get keys i hi as ⟨v, hv⟩
      have : (key i.val).length = v.val.length := by rw [← cells_get hk hi, bytes_length, hv]
      split
      · exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff, not_and]; scalar_tac⟩
      · exact (spec_ok _).2 ⟨_, rfl, (and_iff_left (by scalar_tac)).symm⟩
    · intro it it' x e
      simp [links.Linking.new_loop.body, e]
  step with l0 as ⟨b, hb⟩
  split
  swap
  · rename_i c
    exact (spec_ok _).2 (by rw [if_neg fun h => c (hb.2 h.2.2.2.1)]; rfl)
  rename_i c
  have lens := hb.1 c
  unfold ext.kem_key hash.stream hash.Stream.squeeze
  step with hX.key own as ⟨v, hv⟩
  step with vec_get keys me hm as ⟨w, hw⟩
  have kw : bytes w.val = key me.val := hw ▸ cells_get hk hm
  step with vec_ne v w as ⟨d, hd⟩
  split
  · rename_i c
    refine (spec_ok _).2 ?_
    rw [if_neg fun h => ?_]
    · rfl
    · exact hd.1 c (bytes_inj.1 (hv.trans (h.2.2.2.2.trans kw.symm)))
  rename_i c'
  have same : K.key (bytes own.val) = key me.val := by
    rw [← hv, ← kw]
    by_contra h
    exact c' (hd.2 fun e => h (by rw [e]))
  rw [if_pos ⟨by scalar_tac, by scalar_tac, hm, lens, same⟩]
  simp only [Std.lift, bind_tc_ok, wipe_bytes, alloc.vec.Vec.index_mut_slice_index]
  refine WP.spec_bind (hX.raw _ _ ⟨(named "link-seeds" rfl (by simp)).1, by simp [GyreHelped.Small, Array.make]⟩) ?_
  rintro s ⟨R, r0, hR⟩
  rw [(named "link-seeds" rfl (by simp)).2, to_slice_val, made] at hR
  simp only [parts, List.map_cons, List.map_nil, to_slice_val] at hR
  simp only [Array.to_slice_mut]
  step with hR 0 s _ r0 as ⟨s1, o1, r1, e1⟩
  step with hR _ s1 _ r1 as ⟨s2, o2, r2, e2⟩
  simp only [to_slice_val, List.Vector.length_val] at e1 e2
  have l1 : o1.val.length = 64 := by simpa using congrArg List.length e1
  have l2 : o2.val.length = 32 := by simpa using congrArg List.length e2
  step with zeros keys.len as ⟨z1, h1⟩
  have zl := cells_len h1
  step as ⟨_, back, _, hback⟩
  step with zeros keys.len as ⟨z2, h2⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) keys.len (vec_clone _) as ⟨z3, h3, _⟩
  step with zeros keys.len as ⟨z4, h4⟩
  rw [len] at h1 h2 h4
  refine ⟨⟨hm, show keys.val.length ≤ 2048 by scalar_tac, rfl⟩, rfl, ⟨hk, lens⟩, ⟨rfl, ?_, ?_⟩, h2, ⟨?_, fun _ _ => by simp [Linking.new]⟩, h4, ?_⟩
  · show bytes (Array.from_slice _ o1).val = _
    rw [Array.from_slice_val _ _ (by simpa using l1), e1]
    rfl
  · show bytes (Array.from_slice _ o2).val = _
    rw [Array.from_slice_val _ _ (by simpa using l2), e2]
    rfl
  · show owned z3.val = _
    rw [h3, owned, List.map_replicate, len]
    show _ = List.map (fun _ => []) _
    rw [List.map_const', List.length_range]
    rfl
  · show Strings (back priv).val _
    rw [hback, alloc.vec.Vec.set_val_eq]
    exact cells_set h1 _ _ (by simp [Linking.new]) fun j _ hj => by simp [Linking.new, Function.update_of_ne hj]

theorem link_first {x y} (h : IsLinking x y) : x.first ⦃ r x' => Gives (fun v z => Sent v z.1 ∧ IsLinking x' z.2) r (y.first O K) ⦄ := by
  have := Wide.max
  obtain ⟨r1, r2, r3⟩ := h.range
  have kl := cells_len h.keys.1
  have fl := cells_len h.freshKey.1
  have len : x.keys.len.val = y.n := by simpa using kl
  unfold links.Linking.first ext.kem_key
  step with hX.key x.fresh as ⟨out, ho⟩
  rw [h.seeds.2.1] at ho
  have ol : out.val.length = 1568 := by rw [← bytes_length, ho, K.key_length]
  simp only [vec_clone, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
  step as ⟨_, back, _, hback⟩
  let c (p : ℕ) := y.enclose O K 0 (y.keys p) p
  have l0 (fk) : links.Linking.first_loop ⟨0#usize, x.keys.len⟩ x.me x.name x.keys x.own x.fresh x.coins x.sent fk x.fresh_sent
      x.lasting out true ⦃ v o b => (b = true ↔ ∀ p ∈ y.peers, (c p).isSome) ∧ (b = true →
        bytes o.val = K.key y.fresh ++ (y.peers.flatMap fun p => ((c p).getD ([], [])).1) ∧
        Strings v.val ((List.range y.n).map (y.put y.sent fun p => ((c p).getD ([], [])).2))) ⦄ := by
    unfold links.Linking.first_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec _ × alloc.vec.Vec U8 × Bool) => (s.2.2 = true ↔ ∀ p ∈ before y.me k, (c p).isSome) ∧
      (s.2.2 = true → s.2.1.val.length ≤ 1568 * (k + 1) ∧
        bytes s.2.1.val = K.key y.fresh ++ ((before y.me k).flatMap fun p => ((c p).getD ([], [])).1) ∧
        Strings s.1.val ((List.range y.n).map (upTo y.me k y.sent fun p => ((c p).getD ([], [])).2)))) _ _ _ _ (by simp)
      ⟨by simp [before], fun _ => ⟨by simp [ol], by simp [before, ho], cells_congr h.sent fun j _ => if_neg (by simp)⟩⟩ ?_ ?_
    · rintro i it it' ⟨v, o, b⟩ hi e ⟨h1, h2⟩
      dsimp only at h1 h2
      simp only [links.Linking.first_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      change (if (i != x.me) = true then _ else _) ⦃ _ ⦄
      by_cases ne : i.val = y.me
      · have e := ne
        rw [if_neg (show ¬ (i != x.me) = true by scalar_tac)]
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [before_succ, if_pos e, e, upTo_me, ← e]
        exact ⟨e ▸ h1, fun g => ⟨by have := (h2 g).1; dsimp only; omega, e ▸ (h2 g).2⟩⟩
      rw [if_pos (show (i != x.me) = true by scalar_tac)]
      have more (g : ¬ ∀ p ∈ before y.me (i.val + 1), (c p).isSome) : (false = true ↔ ∀ p ∈ before y.me (i.val + 1), (c p).isSome) :=
        ⟨fun g => absurd g (by simp), fun g' => absurd g' g⟩
      by_cases g : b = true
      swap
      · rw [if_neg g]
        exact (spec_ok _).2 ⟨_, rfl, more fun g' => g (h1.2 fun p hp => g' p (mem_before.2 ⟨by have := (mem_before.1 hp).1; omega,
          (mem_before.1 hp).2⟩)), fun g => absurd g (by simp)⟩
      rw [if_pos g]
      obtain ⟨g1, g2, g3⟩ := h2 g
      have hi : i.val < y.n := by omega
      step with vec_get x.keys i (by omega) as ⟨k, hk⟩
      have kk : bytes k.val = y.keys i.val := hk ▸ cells_get h.keys.1 hi
      step with coin_spec hX.toPlays y { x with sent := v, fresh_keys := fk } 0#u8 i (y.keys i.val) h.seeds.2.2 h.seeds.1 (by omega) (by simpa [kl] using hi)
        (cells_get h.keys.1 hi) (h.keys.2 _ hi).le as ⟨a, ha⟩
      unfold ext.encapsulate
      step with hX.enc k.deref a as ⟨r, hr⟩
      rw [deref_val, kk, ha] at hr
      have hr : _ = c i.val := hr
      rcases r with _ | ⟨ct, s⟩
      · exact (spec_ok _).2 ⟨_, rfl, more fun g' => map_none hr (g' _ (mem_before.2 ⟨by omega, ne⟩)), fun g => absurd g (by simp)⟩
      have cl : ct.val.length = 1568 := by rw [← bytes_length]; exact K.enc_length _ _ _ hr.symm
      have vl := cells_len g3
      dsimp only
      step with extend_spec o ct.deref (by rw [deref_val]; omega) as ⟨o', ho'⟩
      step as ⟨_, back', _, hb'⟩
      rw [deref_val] at ho'
      refine ⟨_, rfl, ?_, fun _ => ⟨by rw [ho', List.length_append]; omega, ?_, ?_⟩⟩
      · rw [before_succ, if_neg ne]
        simp only [true_iff, List.mem_append, List.mem_singleton]
        rintro p (hp | rfl)
        · exact h1.1 g p hp
        · rw [← hr]; rfl
      · rw [ho', bytes_append, g2, before_succ, if_neg ne, List.flatMap_append, List.append_assoc, List.flatMap_singleton, ← hr]
        rfl
      · rw [hb', alloc.vec.Vec.set_val_eq]
        exact upTo_set g3 ne (by rw [← hr]; rfl)
    · rintro it it' ⟨v, o, b⟩ e ⟨h1, h2⟩
      simp only [links.Linking.first_loop.body, e, bind_tc_ok]
      rw [len, upTo_all] at h2
      rw [len] at h1
      exact (spec_ok _).2 ⟨_, rfl, h1, fun g => (h2 g).2⟩
  step with l0 as ⟨v, o, b, h1, h2⟩
  unfold Linking.first
  split
  · rename_i g
    rw [if_pos (h1.1 g)]
    refine (spec_ok _).2 ⟨(h2 g).1, h.range, h.run, h.keys, h.seeds, (h2 g).2, ⟨?_, fun p hp => ?_⟩, h.freshSent, h.lasting⟩
    · show owned (back out).val = _
      rw [hback, alloc.vec.Vec.set_val_eq, r3]
      exact cells_set h.freshKey.1 _ _ (by simp [ho]) fun j _ hj => Function.update_of_ne hj _ _
    · dsimp only
      by_cases e : p = y.me
      · rw [e, Function.update_self, K.key_length]
      · rw [Function.update_of_ne e]; exact h.freshKey.2 p hp
  · rename_i g
    rw [if_neg fun g' => g (h1.2 g')]
    exact (spec_ok _).2 rfl
end Refine.GyreHelpedBatch
