import Refine.Frazil.Proof.Keygen.Pure
import Refine.SeedEngine.Proof.Name
/-! # Seeds, digests and groups in key generation -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open frazil.profile (Profile)
open seed_engine.program (Wire Public)
open seed_engine.store (Data)
open Refine.SeedEngine (Words64 Fit Valid digest stored joined q)
open Refine.Frazil.Proof

theorem seed_of_spec (s : Slice U64) (h : 4 ≤ s.val.length) :
    keygen.seed_of s ⦃ r => bytes r.val = (s.val.take 4).flatMap fun x => le 8 x.val ⦄ := by
  unfold keygen.seed_of keygen.seed_of_loop
  refine index_loop _ (fun k (o : Std.Array U8 32#usize) => bytes (o.val.take (8 * k)) = (s.val.take k).flatMap fun x => le 8 x.val) _ _ _ _
    (by decide) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < 4 := hi
    have lo : o.val.length = 32 := o.property
    unfold keygen.seed_of_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨part, back, h1, h2, h3⟩
    step as ⟨x, hx⟩
    simp only [lift, bind_tc_ok]
    have lx : (core.num.U64.to_le_bytes x).val.length = 8 := (core.num.U64.to_le_bytes x).property
    step with core.slice.Slice.copy_from_slice.step_spec _ part (core.num.U64.to_le_bytes x).to_slice
      (by simp only [Slice.length, to_slice_val, lx] at *; omega) as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [h3, hy, to_slice_val, List.take_succ_eq_append_getElem (show i.val < s.val.length by omega), List.flatMap_append, ← ho,
      List.flatMap_singleton, ← hx, ← u64_to_le, ← bytes_append, ha, List.setSlice!, lx, List.take_of_length_le (l := (core.num.U64.to_le_bytes x).val) (by omega),
      List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]
  · intro it it' o e ho
    unfold keygen.seed_of_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at ho
theorem stored_on (W : Words64) {on} (k : seed_engine.keys.Keys) (h : EitherBy on k) : keygen.stored k ⦃ r =>
    bytes r.val.val = if k.«seal».isSome then Refine.SeedEngine.Seal.delta k else digest "frazil/stored" (stored k) ⦄ := by
  unfold keygen.stored
  rw [Keys.keys_sealed, bind_tc_ok]
  split
  · step with Keys.kept_spec W h ‹_› as ⟨z, hz⟩
    simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new]
    step as ⟨v, hv⟩
    rw [hv, to_slice_val, hz]
  step with Refine.SeedEngine.Proof.Store.encode_spec' W k (h.plain (Option.not_isSome_iff_eq_none.1 ‹_›)) as ⟨z, hz⟩
  step as ⟨v, hv⟩
  simp only [lift, bind_tc_ok]
  step with Refine.SeedEngine.Proof.digest_spec "frazil/stored" _ (by constructor <;> decide +kernel) as ⟨d, hd⟩
  step as ⟨u, hu⟩
  step as ⟨y, hy⟩
  rw [hy, hu, to_slice_val, hd, ← hz, hv]
  simp [joined, Rust.parts]
theorem stored_spec (W : Words64) (k : seed_engine.keys.Keys) (h : Fit k) :
    keygen.stored k ⦃ r => bytes r.val.val = digest "frazil/stored" (stored k) ⦄ :=
  spec_mono (stored_on W k h.eitherBy) fun _ e => by simpa [h.plain] using e
/-- The test on the stored form. -/
theorem same_keys (W : Words64) (K : keygen.Keygen) (k : seed_engine.keys.Keys) {on} (h : EitherBy on k) {β : Type} (f : Bool → Result β) (Q : β → Prop)
    (hf : ∀ b, (b = true ↔ Same K k) → f b ⦃ Q ⦄) : (do
      let z ← keygen.stored k
      let v ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s := alloc.vec.Vec.deref v
      let v1 ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) K.keys
      let s1 := alloc.vec.Vec.deref v1
      let b ← seed_engine.hash.same s s1
      f b) ⦃ Q ⦄ := by
  step with stored_on W k h as ⟨z, hz⟩
  step as ⟨v, hv⟩
  step as ⟨u, hu⟩
  step with Refine.SeedEngine.Proof.same_spec v.deref u.deref as ⟨b, hb⟩
  refine hf b (hb.trans ?_)
  rw [deref_val, deref_val, hv, hu, Same, ← hz, bytes_inj, eq_comm]

theorem valid_of {p : Profile} {t} (h : Listed p) (s : Frazil.Serves t p) : Valid t := by
  have := h.sizes
  have := h.shape
  have := h.sets_le
  obtain ⟨e1, e2, e3⟩ := s
  unfold Valid
  rw [e1, e2, e3]
  omega
theorem valid_on {p : Profile} {t} (h : Tabled p) (s : Frazil.Serves t p) : Valid t := by
  have := h.sizes
  have : (p.n.val - 1).choose p.f.val ≤ 2 ^ 22 :=
    (by decide +kernel : ∀ x ∈ everyRow, (x.2.2.1 - 1).choose x.2.2.2.1 ≤ 2 ^ 22) _ h.mem
  obtain ⟨e1, e2, e3⟩ := s
  unfold Valid
  rw [e1, e2, e3]
  omega
theorem stand_in_spec (p : Profile) (t) (hp : Tabled p) (h : Valid t) : keygen.stand_in p t ⦃ r => bytes r.val = standIn p t ⦄ := by
  unfold keygen.stand_in
  step with encode_spec p hp as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with Refine.SeedEngine.Proof.encodeTerms_spec t h as ⟨v, hv⟩
  refine spec_mono (Refine.SeedEngine.Proof.digest_spec "frazil/profile" _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, standIn, ← ha, ← hv]
  simp [joined, Rust.parts]

theorem group_spec {R : Profile → Prop} (p : Profile) (h : R p) (a b last : Std.Array U8 64#usize) (ρ : Slice U64) (t : Slice U32) (v : List Data) (l : keygen.Layout)
    (hρ : ρ.val = wordsIn v[l.rho.val]?) (h1 : HasRho v l) (ht : nats t.val = tIn v l) (h2 : HasT v l) :
    keygen.group p (Array.make 2#usize [a, b]) last ρ t ⦃ IsGroupOn R p a b (bytes last.val) v l ⦄ := by
  unfold keygen.group
  have := usize_big
  have lt : t.val.length = 1536 := by rw [← nats_length, ht, h2.2.1]
  step with Refine.SeedEngine.Proof.key_name_spec last as ⟨kid, hkid⟩
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step with Keys.flattened_mut (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).to_slice (by simp; omega) as ⟨s, back, ls, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s t (by simp [Slice.length, ls, lt]) as ⟨y, hy⟩
  step as ⟨a', ha'⟩
  step as ⟨b', hb'⟩
  step with seed_of_spec ρ (hρ ▸ h1) as ⟨c, hc⟩
  obtain ⟨l6, fl⟩ := hback y (by simp [hy, lt])
  have l6 : (back y).val.length = 6 := by simpa using l6
  have et : ((Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).from_slice (back y)).val = (back y).val := by simp [Array.from_slice, l6]
  have en : ((Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).from_slice (back y)).val.flatMap (nats ·.val) = tIn v l := by
    rw [et, ← ht, ← hy, ← fl]; simp [nats, List.map_flatMap]
  have er : bytes c.val = rhoIn v l := by rw [hc, hρ, rhoIn]
  refine spec_mono (group_new_on p _ c _ h (Keys.reds.2 (en ▸ h2.2.2))) fun r hr => ?_
  cases r with
  | none => rw [er] at hr; exact hr
  | some g =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := hr
    have g3 : g.holders = a ∧ g.setup = b ∧ g.kid = kid := by simpa [Array.make, ha', hb'] using g3
    exact ⟨g1, g2, g3.1, g3.2.1, by rw [g3.2.2, hkid], er ▸ g4, g5 ▸ en⟩

/-- The pieces of t, end to end. -/
theorem pieces_loop (v : List Data) (l : keygen.Layout) (h : HasT v l) (n : Usize) (hn : n.val = l.t.val.length) (out : alloc.vec.Vec U32) (ho : out.val = [])
    (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) (alloc.vec.Vec U32)))
    (hs : ∀ (i : Usize) it it' (o : alloc.vec.Vec U32) (hi : i.val < l.t.val.length), nextOf it = ok (some i, it') →
      o.val.length + (residuesIn v[l.t.val[i.val].2.val]?).length ≤ 1536 →
      body (it, o) ⦃ r => ∃ o' : alloc.vec.Vec U32, r = .cont (it', o') ∧ o'.val = o.val ++ residuesIn v[l.t.val[i.val].2.val]? ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = .done o ⦄) :
    loop body (⟨0#usize, n⟩, out) ⦃ r => nats r.val = tIn v l ⦄ := by
  refine index_loop body (fun k (o : alloc.vec.Vec U32) => nats o.val = (l.t.val.take k).flatMap fun x => nats (residuesIn v[x.2.val]?))
    _ _ _ _ (by simp) (by simp [ho, nats]) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < l.t.val.length := hn ▸ hi
    have step : (l.t.val.take (i.val + 1)).flatMap (fun x => nats (residuesIn v[x.2.val]?)) = nats o.val ++ nats (residuesIn v[l.t.val[i.val].2.val]?) := by
      rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton, ho]
    have le : ((l.t.val.take (i.val + 1)).flatMap fun x => nats (residuesIn v[x.2.val]?)).length ≤ 1536 := by
      rw [← h.2.1, tIn]
      conv_rhs => rw [← List.take_append_drop (i.val + 1) l.t.val, List.flatMap_append, List.length_append]
      omega
    refine spec_mono (hs i it it' o hi e (by simpa [step] using le)) ?_
    rintro _ ⟨o', rfl, ho'⟩
    exact ⟨_, rfl, by rw [step, ho', nats_append]⟩
  · intro it it' o e ho
    refine spec_mono (hd it it' o e) ?_
    rintro _ rfl
    exact ⟨_, rfl, by rwa [hn, List.take_length] at ho⟩
theorem opened_t_spec (r : seed_engine.run.Run) (l : keygen.Layout) (h : HasT r.store.publics.val l) :
    keygen.opened_t l.t.deref r ⦃ o => nats o.val = tIn r.store.publics.val l ⦄ := by
  unfold keygen.opened_t keygen.opened_t_loop
  have := usize_big
  step with places_spec 1#usize (by decide) as ⟨n, hn⟩
  refine pieces_loop _ l h _ (by simp) _ rfl _ ?_ ?_
  · intro i it it' o hi e hl
    unfold keygen.opened_t_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < l.t.deref.val.length := by simpa using hi
    step as ⟨w, u, hu⟩
    have eu : u = l.t.val[i.val].2 := by simpa using congrArg Prod.snd hu
    step with public_residues_spec r u (eu ▸ h.1 _ (List.getElem_mem _)) as ⟨s, hs⟩
    rw [eu] at hs
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) o s (by rw [hs]; omega) as ⟨o', ho'⟩
    exact ⟨_, rfl, hs ▸ ho'⟩
  · intro it it' o e
    unfold keygen.opened_t_loop.body
    simp [e]
theorem relayed_t_spec (r : seed_engine.relay.Relay) (l : keygen.Layout) (h : HasT r.publics.val l) :
    keygen.relayed_t l.t.deref r ⦃ o => nats o.val = tIn r.publics.val l ⦄ := by
  unfold keygen.relayed_t keygen.relayed_t_loop
  have := usize_big
  step with places_spec 1#usize (by decide) as ⟨n, hn⟩
  refine pieces_loop _ l h _ (by simp) _ rfl _ ?_ ?_
  · intro i it it' o hi e hl
    unfold keygen.relayed_t_loop.body seed_engine.relay.Relay.public_residues
    simp only [e, bind_tc_ok]
    have hi' : i.val < l.t.deref.val.length := by simpa using hi
    step as ⟨w, u, hu⟩
    have eu : u = l.t.val[i.val].2 := by simpa using congrArg Prod.snd hu
    have lu : u.val < r.publics.val.length := eu ▸ h.1 _ (List.getElem_mem _)
    step as ⟨d, hd⟩
    step with residues_of d as ⟨s, hs⟩
    rw [hd, ← List.getElem?_eq_getElem, eu] at hs
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) o s (by rw [hs]; omega) as ⟨o', ho'⟩
    exact ⟨_, rfl, hs ▸ ho'⟩
  · intro it it' o e
    unfold keygen.relayed_t_loop.body
    simp [e]
theorem relay_bits_spec (r : seed_engine.relay.Relay) (l : keygen.Layout) (h : HasRho r.publics.val l) :
    seed_engine.relay.Relay.public_bits r l.rho ⦃ s => s.val = wordsIn r.publics.val[l.rho.val]? ⦄ := by
  unfold seed_engine.relay.Relay.public_bits
  have := lt_of_words (lt_of_lt_of_le (by decide) h)
  step as ⟨d, hd⟩
  refine spec_mono (words_of d) fun s hs => ?_
  rwa [hd, ← List.getElem?_eq_getElem] at hs

/-- A salt names the set-up of its keys just when its bytes are not all zero. -/
theorem setup_iff {a c : Prop} {fresh : Std.Array U8 64#usize} [Decidable (∃ x ∈ fresh.val, x.val ≠ 0)]
    (h : if ∃ x ∈ fresh.val, x.val ≠ 0 then a else ¬ a ∧ c) : a ↔ bytes fresh.val ≠ List.replicate 64 0 := by
  rw [ne_eq, Refine.SeedEngine.Proof.zeros_iff, not_not]
  exact ⟨fun e => by_contra fun n => ((if_neg n).mp h).1 e, fun n => (if_pos n).mp h⟩
theorem ones_ne : bytes (Array.repeat 64#usize 1#u8).val ≠ List.replicate 64 0 := fun e =>
  (Refine.SeedEngine.Proof.zeros_iff _).1 e ⟨1#u8, by simp, by decide⟩

theorem salts_spec (m : Slice (alloc.vec.Vec U8)) : keygen.salts m ⦃ r => if ∀ x ∈ m.val, x.val.length = 64 then
    ∃ v, r = .Ok v ∧ v.val.map (·.val) = m.val.map (·.val) else r = .Err .Malformed ⦄ := by
  unfold keygen.salts
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) (Array.repeat 64#usize 0#u8) m.len (array_clone _) as ⟨z, hz⟩
  have : keygen.salts_loop ⟨0#usize, m.len⟩ m z true ⦃ v b => v.val.length = m.val.length ∧ (b = true ↔ ∀ x ∈ m.val, x.val.length = 64) ∧
      ∀ j < m.val.length, m.val[j]!.val.length = 64 → v.val[j]!.val = m.val[j]!.val ⦄ := by
    unfold keygen.salts_loop
    refine index_loop _ (fun k (y : alloc.vec.Vec (Std.Array U8 64#usize) × Bool) => y.1.val.length = m.val.length ∧
      (y.2 = true ↔ ∀ x ∈ m.val.take k, x.val.length = 64) ∧ ∀ j < k, m.val[j]!.val.length = 64 → y.1.val[j]!.val = m.val[j]!.val) _ _ _ _
      (by simp) ⟨by simp [hz], by simp, by simp⟩ ?_ ?_
    · rintro i it it' ⟨v, b⟩ hi e ⟨h1, h2, h3⟩
      have hi : i.val < m.val.length := by simpa using hi
      dsimp only at h1 h2 h3
      unfold keygen.salts_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨x, hx⟩
      have ex : m.val[i.val]! = x := by rw [hx, getElem!_pos]
      have all : (∀ y ∈ m.val.take (i.val + 1), y.val.length = 64) ↔ (∀ y ∈ m.val.take i.val, y.val.length = 64) ∧ x.val.length = 64 := by
        rw [List.take_succ_eq_append_getElem hi, List.forall_mem_append, List.forall_mem_singleton, hx]
      split
      · rename_i c
        have c : x.val.length = 64 := by simpa using congrArg UScalar.val c
        step as ⟨a, back, ha, hback⟩
        simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
        step as ⟨x', hx'⟩
        have : x' = x := by rw [hx', hx]
        subst this
        step with core.slice.Slice.copy_from_slice.step_spec _ a.to_slice x'.deref (by simp [Slice.length, c]) as ⟨y, hy⟩
        refine ⟨_, rfl, by simp [hback, h1], by rw [all, h2]; simp [c], ?_⟩
        rw [hback, alloc.vec.Vec.set_val_eq]
        refine set_upto (R := fun j (a : Std.Array U8 64#usize) => m.val[j]!.val.length = 64 → a.val = m.val[j]!.val) (show i.val < v.val.length by omega) h3 fun _ => ?_
        rw [ex, hy]
        simp [Array.from_slice, c]
      · rename_i c
        have c : x.val.length ≠ 64 := fun e => c (UScalar.eq_of_val_eq (by simpa using e))
        refine (spec_ok _).2 ⟨_, rfl, h1, by rw [all]; simp [c], fun j hj h => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h3 j hj h
        · exact absurd (ex ▸ h) c
    · rintro it it' ⟨v, b⟩ e ⟨h1, h2, h3⟩
      unfold keygen.salts_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, by simpa using h2, by simpa using h3⟩
  step with this as ⟨v, b, h1, h2, h3⟩
  split
  · rename_i c
    refine (spec_ok _).2 ?_
    rw [if_pos (h2.1 c)]
    refine ⟨v, rfl, List.ext_getElem (by simpa using h1) fun j a b => ?_⟩
    have hj : j < m.val.length := by simpa using b
    have := h3 j hj (by rw [getElem!_pos m.val j hj]; exact h2.1 c _ (List.getElem_mem _))
    rw [getElem!_pos m.val j hj, getElem!_pos v.val j (by omega)] at this
    simpa using this
  · rename_i c
    refine (spec_ok _).2 ?_
    rw [if_neg fun h => c (h2.2 h)]

end Refine.Frazil.Keygen.Proof
