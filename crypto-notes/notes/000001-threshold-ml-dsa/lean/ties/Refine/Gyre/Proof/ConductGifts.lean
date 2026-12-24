import Refine.Gyre.Proof.ConductBase
import Refine.Gyre.Proof.LeadGather
import Refine.Gyre.Proof.Newcomer
/-! # conduct.rs: certificates of a new key, and gifts for newcomers -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre _root_.Gyre.Engine
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [gyre.Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead} {a : Slice (U32 × Str)}

theorem read_pair (a : Slice (U32 × Str)) (k : Usize) (hk : k.val < a.val.length) : Slice.index_usize a k = ok a.val[k.val] := by
  obtain ⟨y, e1, e2⟩ := spec_imp_exists (Slice.index_usize_spec a k hk); rw [e1, e2]
theorem Ans.few (ha : Ans d (said a.val)) (hf : Firm O d) : a.val.length ≤ 128 := by
  have := ha.1.length_le; have := hf.small; simp [said] at *; omega
theorem Firm.newcomers (hf : Firm O d) : d.newcomers ≤ 128 := by
  unfold Party.Lead.newcomers
  cases e : d.task.target with
  | none => exact Nat.zero_le _
  | some t => exact (hf.valid.2.2.1 t e).1.2.2.2.1
theorem CInv.over (m : Mirrors c d) (f : Firm O d) : CInv O { c with stage := .Over } { d with mode := .over } :=
  ⟨{ m with mode := rfl }, f.over, trivial⟩
abbrev Certifies (O : Party.Oracles) (d : Party.Lead) (w : Bytes) (x : ℕ × Bytes) : Prop :=
  x.2.head? = some 7 ∧ d.task.who.signed O x.1 "gyre/certificate" w x.2.tail
theorem lead_certified_spec (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) (p : U32) (hp : p.val ∈ d.batch.listed)
    (w : Array U8 64#usize) (b : Slice U8) (hb : 0 < b.val.length) :
    conduct.Coordinator.certified c p w b ⦃ r => r = true ↔ Certifies O d (bytes w.val) (p.val, bytes b.val) ⦄ := by
  unfold conduct.Coordinator.certified
  refine spec_bind (slice_get b 0#usize hb) fun x ex => ?_
  have hd : (bytes b.val).head? = some 7 ↔ x = message.DONE := by
    rw [ex]; exact head_byte hb 7 (by omega) _ (by unfold message.DONE; rfl)
  split
  swap
  · rename_i q; exact (spec_ok _).2 ⟨nofun, fun z => absurd (hd.1 z.1) q⟩
  rename_i q
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨1#usize⟩ b hb) fun s ⟨es, _⟩ => ?_
  refine spec_mono (committee_signed_spec _ p _ w s (hi.entry hf hp) hA) fun g hg => ?_
  have tl : bytes (b.val.drop 1) = (bytes b.val).tail := by rw [bytes_drop, List.drop_one]
  rw [hg, es, certificate_bytes, Certifies, hi.task.who, ← tl]
  exact ⟨fun z => ⟨hd.2 q, z⟩, fun z => z.2⟩
theorem stored_loop_spec (hW : Words64) (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) (ha : Ans d (said a.val)) (w : Array U8 64#usize) :
    conduct.Coordinator.stored_loop ⟨0#usize, Slice.len a⟩ c a w (alloc.vec.Vec.new U32) (alloc.vec.Vec.new Str) ⦃ c' ps rs =>
      Mirrors c' (d.name (((said a.val).filter fun x => ¬ Certifies O d (bytes w.val) x ∧ x.2 ≠ [7]).map (·.1))) ∧
      nats ps.val = ((said a.val).filter (Certifies O d (bytes w.val) ·)).map (·.1) ∧
      strings rs = ((said a.val).filter (Certifies O d (bytes w.val) ·)).map (·.2.tail) ⦄ := by
  unfold conduct.Coordinator.stored_loop
  have hmax := links_max hW
  have few := ha.few hf
  refine index_loop _ (fun k (x : Coordinator × alloc.vec.Vec U32 × alloc.vec.Vec Str) =>
    Mirrors x.1 (d.name ((((said a.val).take k).filter fun x => ¬ Certifies O d (bytes w.val) x ∧ x.2 ≠ [7]).map (·.1))) ∧
      nats x.2.1.val = (((said a.val).take k).filter (Certifies O d (bytes w.val) ·)).map (·.1) ∧
      strings x.2.2 = (((said a.val).take k).filter (Certifies O d (bytes w.val) ·)).map (·.2.tail) ∧
      x.2.1.val.length ≤ k ∧ x.2.2.val.length ≤ k) _ _ _ _ (by simp) ⟨hi, rfl, rfl, le_rfl, le_rfl⟩ ?_ ?_
  · rintro k it it' ⟨x, ps, rs⟩ hk e ⟨h1, h2, h3, h4, h5⟩
    have hk : k.val < a.val.length := by simpa using hk
    dsimp only at h1 h2 h3 h4 h5
    simp only [conduct.Coordinator.stored_loop.body, e, bind_tc_ok]
    have mem : (a.val[k.val].1.val, bytes a.val[k.val].2.val) ∈ said a.val := List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩
    have m1 := hf.members.2 _ (ha.1.2 _ (List.mem_map_of_mem mem))
    have m2 := (ha.2 _ mem).1
    rw [said_grow hk, List.filter_append, List.filter_append]
    show (Slice.index_usize a k >>= _) ⦃ _ ⦄
    simp only [read_pair a k hk, bind_tc_ok]
    generalize a.val[k.val] = y at *
    obtain ⟨i, v⟩ := y
    dsimp only at m1 m2
    have pos : 0 < v.val.length := List.length_pos_iff.2 fun q => m2 (by rw [q]; rfl)
    refine spec_bind (lead_certified_spec hA h1 (hf.name _) i m1 w v.deref (by rwa [deref_val])) fun t ht => ?_
    rw [deref_val] at ht
    have ht : t = true ↔ Certifies O d (bytes w.val) (i.val, bytes v.val) := ht
    split
    · rename_i q
      have q := ht.1 q
      refine spec_bind (vec_push ps i (by omega)) fun ps' e1 => spec_bind (tb_vec_from_read v 1#usize pos) fun s es =>
        spec_bind (to_vec_spec s) fun z ez => spec_bind (vec_push rs z (by omega)) fun rs' e2 =>
        (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, by simp [e1]; omega, by simp [e2]; omega⟩
      · rw [List.filter_cons_of_neg (by simp [q.1, q.2]), List.filter_nil, List.append_nil]; exact h1
      · dsimp only; rw [e1, nats_append, h2, List.filter_cons_of_pos (by exact decide_eq_true q), List.map_append]; rfl
      · dsimp only
        rw [List.filter_cons_of_pos (by exact decide_eq_true q), List.map_append, ← h3, strings, strings, e2, List.map_append, List.map_singleton, ez, es,
          bytes_drop]
        simp
    rename_i q
    have q : ¬ Certifies O d (bytes w.val) (i.val, bytes v.val) := fun h => q (ht.2 h)
    rw [List.filter_cons_of_neg (p := (Certifies O d (bytes w.val) ·)) (by simpa using q), List.filter_nil, List.append_nil]
    have named (hn : bytes v.val ≠ [7]) := spec_bind (name_spec h1 (hf.name _) i m1) (k := fun x' => (ok (cont (it', x', ps, rs)) : Result
        (ControlFlow (Span × Coordinator × alloc.vec.Vec U32 × alloc.vec.Vec Str) (Coordinator × alloc.vec.Vec U32 × alloc.vec.Vec Str))))
        (Pₖ := fun r => ∃ s', r = cont (it', s') ∧ Mirrors s'.1 (d.name (((((said a.val).take k.val).filter fun x =>
          ¬ Certifies O d (bytes w.val) x ∧ x.2 ≠ [7]) ++ [(i.val, bytes v.val)].filter fun x => ¬ Certifies O d (bytes w.val) x ∧ x.2 ≠ [7]).map (·.1))) ∧
          nats s'.2.1.val = (((said a.val).take k.val).filter (Certifies O d (bytes w.val) ·)).map (·.1) ∧
          strings s'.2.2 = (((said a.val).take k.val).filter (Certifies O d (bytes w.val) ·)).map (·.2.tail) ∧
          s'.2.1.val.length ≤ k.val + 1 ∧ s'.2.2.val.length ≤ k.val + 1) fun x' ⟨n1, _⟩ =>
      (spec_ok _).2 ⟨_, rfl, by
        rw [List.filter_cons_of_pos (by exact decide_eq_true ⟨q, hn⟩), List.map_append, ← name_append]; exact n1,
        h2, h3, h4.trans (Nat.le_succ _), h5.trans (Nat.le_succ _)⟩
    dsimp only
    split
    · rename_i r; exact named fun z => by have := congrArg List.length z; simp at this r; exact r this
    rename_i r
    have r : v.val.length = 1 := by simpa using r
    refine spec_bind (vec_get v 0#usize pos) fun y ey => ?_
    have hd : (bytes v.val).head? = some 7 ↔ y = message.DONE := by
      rw [ey]; exact head_byte pos 7 (by omega) _ (by unfold message.DONE; rfl)
    split
    · rename_i r2; exact named fun z => by rw [hd.1 (by rw [z]; rfl)] at r2; simp at r2
    · rename_i r2
      have := hd.2 (UScalar.eq_of_val_eq (by simpa using r2))
      have z : bytes v.val = [7] := by
        obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 (show (bytes v.val).length = 1 by rw [bytes_length, r])
        rw [hu] at this ⊢; cases this; rfl
      exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by simp [z]), List.filter_nil, List.append_nil]; exact h1,
        h2, h3, h4.trans (Nat.le_succ _), h5.trans (Nat.le_succ _)⟩
  · rintro it it' ⟨x, ps, rs⟩ e ⟨h1, h2, h3, -⟩
    simp only [conduct.Coordinator.stored_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [said])] at h1 h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3⟩
theorem stored_done (hW : Words64) (hA : Answers O) (h : Takes O c d a) (hs : c.stage = .Storing) {rho t s1} (e : d.plan = .store rho t s1) :
    conduct.Coordinator.stored c a ⦃ e c' => Done O (d.stored O E Ends rho t (said a.val)) e c' ⦄ := by
  unfold conduct.Coordinator.stored
  have hf := h.starts.toFirm
  obtain ⟨-, -, r', t', s', e', h1, h2⟩ : (core c).Storing (node d) := by have := h.prog; unfold Prog at this; rw [hs] at this; exact this
  obtain ⟨rfl, rfl, -⟩ : r' = rho ∧ t' = t ∧ s' = s1 := by have := e'.symm.trans e; simpa using this
  have m0 : Mirrors { c with made := none } d := { h.is with }
  change (c.made.isSome ↔ _) at h1
  change ∀ key ∈ c.made, _ at h2
  simp only [core.option.Option.take]
  cases hm : c.made with
  | none =>
    rw [show d.stored O E Ends r' t' (said a.val) = d.fail from if_pos fun z => by simpa [hm] using h1.2 z]
    exact fail_done m0 hf
  | some key =>
    have hK := h2 key hm
    have el : key.encoded.val.length = Fips204.ml65.pkLen := by have := hK.stock.1; rw [hK.set, bytes_length] at this; exact this
    obtain ⟨k1, k2, -⟩ := h.is.task.keyed hf.valid
    refine spec_bind (sharing_made_spec _ _ key _ _ hK hA) fun sh ⟨e1, hsh⟩ => spec_bind (task_name_spec _ _ h.is.task k1 k2 hA) fun nm en =>
      spec_bind (sharing_certificate_spec sh _ (by rw [e1, el]; decide) hA) fun w ew => ?_
    rw [h.is.batch.sid, h.is.view] at hsh
    rw [en, e1, hK.encoded, hsh.2] at ew
    refine spec_bind (stored_loop_spec hW hA m0 hf h.starts.ans w) fun ⟨c1, ps, rs⟩ ⟨g1, g2, g3⟩ => ?_
    rw [ew] at g1 g2 g3
    unfold Party.Lead.stored
    rw [if_neg (not_not.2 (h1.1 (by rw [hm]; rfl)))]
    have lp := congrArg List.length g2
    rw [nats_length, List.length_map] at lp
    have eT : c1.task.committee.t.val = d.task.who.T := g1.T
    have ci := CInv.over g1 (hf.name _)
    show (if _ then _ else _) ⦃ _ ⦄
    split
    · rename_i q
      exact (spec_ok _).2 ⟨by dsimp only; rw [if_pos (by rw [← lp, ← eT]; simpa using q)]; trivial, ci⟩
    · rename_i q
      exact (spec_ok _).2 ⟨by dsimp only; rw [if_neg (by rw [← lp, ← eT]; simpa using q)]; exact ⟨hsh, g2, g3⟩, ci⟩

abbrev Gifted (O : Party.Oracles) (d : Party.Lead) (x : ℕ × Bytes) : Prop :=
  x.2.head? = some 8 ∧ x.2.length = 1 + 64 * d.newcomers + Party.sigBytes + d.newcomers * (Party.kemBytes + Party.packedLen 1280) ∧
    d.task.who.signed O x.1 "gyre/given" (O.digest 22 (d.task.name O ++ d.batch.sid ++ d.view ++ Party.cut x.2 1 (64 * d.newcomers)))
      (Party.cut x.2 (1 + 64 * d.newcomers) Party.sigBytes) ∧ ∀ k < d.newcomers,
      O.digest 23 (Party.cut x.2 (1 + 64 * d.newcomers + Party.sigBytes + k * (Party.kemBytes + Party.packedLen 1280))
        (Party.kemBytes + Party.packedLen 1280)) = Party.cut x.2 (1 + 64 * k) 64
theorem digests_fit_spec (hW : Words64) (hA : Answers O) (b : Slice U8) (n fr size : Usize) (hn : n.val ≤ 128) (hs : size.val = 5248)
    (hf : fr.val = 1 + 64 * n.val + 4627) (hl : b.val.length = fr.val + n.val * 5248) :
    conduct.digests_fit b n fr size ⦃ r => r = true ↔ ∀ k < n.val,
      O.digest 23 (Party.cut (bytes b.val) (fr.val + k * 5248) 5248) = Party.cut (bytes b.val) (1 + 64 * k) 64 ⦄ := by
  unfold conduct.digests_fit conduct.digests_fit_loop
  have hmax := links_max hW
  refine spec_mono (all_loop _ (fun k => O.digest 23 (Party.cut (bytes b.val) (fr.val + k * 5248) 5248) =
    Party.cut (bytes b.val) (1 + 64 * k) 64) _ _ _ (by simp) ?_ ?_) fun r hr => by simpa using hr
  · intro k it it' x _ hk e
    simp only [conduct.digests_fit_loop.body, e, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by rw [hs]; omega)) fun i e0 => ?_
    rw [hs] at e0
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (Usize.mul_spec (by rw [hs]; omega)) fun i3 e3 => ?_
    rw [hs] at e3
    step as ⟨i4, e4⟩
    step as ⟨s, es, _⟩
    refine spec_bind (digest_spec hA _ s) fun u eu => ?_
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    refine spec_bind (digest_at_spec b i6 (by omega)) fun u1 eu1 => ?_
    rw [array_ne, bind_tc_ok]
    rw [es, slice_cut _ _ _ 5248 (by omega), of_gift_val, e1, e0] at eu
    rw [e6, e5] at eu1
    rw [← eu, ← eu1, ← bytes_arr_inj]
    split <;> rename_i q <;> exact (spec_ok _).2 ⟨_, rfl, by simp_all⟩
  · intro it it' x e
    simp only [conduct.digests_fit_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
theorem gift_holds_spec (hW : Words64) (hA : Answers O) (ht : TaskIs c.task d.task) (hb : BatchIs c.shape d.batch) (hv : bytes c.view.val = d.view)
    (hn : c.newcomers.val = d.newcomers) (hf : Firm O d) (p : U32) (hp : Entry c.task.committee p.val) (b : Slice U8) (pos : 0 < b.val.length) :
    conduct.Coordinator.gift_holds c p b ⦃ r => r = true ↔ Gifted O d (p.val, bytes b.val) ⦄ := by
  unfold conduct.Coordinator.gift_holds
  have hmax := links_max hW
  have few := hf.newcomers
  have sb := sig_val
  have sz : Party.kemBytes + Party.packedLen 1280 = 5248 := rfl
  unfold Gifted
  rw [sz, show Party.sigBytes = 4627 from rfl, ← hn]
  refine spec_bind (newcomer_parcel_len_spec hA) fun size es => ?_
  step as ⟨i, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨fr, ef⟩
  refine spec_bind (slice_get b 0#usize pos) fun x ex => ?_
  have hd : (bytes b.val).head? = some 8 ↔ x = message.GIVE := by
    rw [ex]; exact head_byte pos 8 (by omega) _ (by unfold message.GIVE; rfl)
  split
  · rename_i q; exact (spec_ok _).2 ⟨nofun, fun z => by rw [hd.1 z.1] at q; simp at q⟩
  rename_i q
  have q : x = message.GIVE := UScalar.eq_of_val_eq (by simpa using q)
  refine spec_bind (Usize.mul_spec (by rw [es]; omega)) fun i4 e4 => ?_
  rw [es] at e4
  step as ⟨i5, e5⟩
  split
  · rename_i q2
    have q2 : ¬ b.val.length = i5.val := by simpa using q2
    exact (spec_ok _).2 ⟨nofun, fun z => absurd (by have := z.2.1; rw [bytes_length] at this; omega) q2⟩
  rename_i q2
  have q2 : b.val.length = i5.val := by simpa using q2
  obtain ⟨k1, k2, -⟩ := ht.keyed hf.valid
  refine spec_bind (task_name_spec _ _ ht k1 k2 hA) fun nm en => ?_
  step as ⟨i6, e6⟩
  step as ⟨nd, e7⟩
  step as ⟨s, es1, _⟩
  have ls : s.val.length ≤ 2 ^ 20 := by rw [es1]; simp [List.slice]; omega
  refine spec_bind (give_statement_spec hA _ _ _ s (by omega)) fun w ew => ?_
  step as ⟨s1, es2, _⟩
  refine spec_bind (committee_signed_spec _ p _ w s1 hp hA) fun g hg => ?_
  have hg : g = true ↔ d.task.who.signed O p.val "gyre/given" (O.digest 22 (d.task.name O ++ d.batch.sid ++ d.view ++
      Party.cut (bytes b.val) 1 (64 * c.newcomers.val))) (Party.cut (bytes b.val) (1 + 64 * c.newcomers.val) 4627) := by
    rw [hg, ew, en, hb.sid, hv, es1, es2, slice_cut _ _ _ (64 * c.newcomers.val) (by omega), slice_cut _ _ _ 4627 (by omega),
      given_bytes, ht.who, e7, e6]; rfl
  split
  · rename_i q3
    refine spec_mono (digests_fit_spec hW hA b _ fr size (by omega) es (by omega) (by omega)) fun r hr => ?_
    rw [hr, show fr.val = 1 + 64 * c.newcomers.val + 4627 by omega]
    exact ⟨fun z => ⟨hd.2 q, by rw [bytes_length]; omega, hg.1 q3, z⟩, fun z => z.2.2.2⟩
  · rename_i q3; exact (spec_ok _).2 ⟨nofun, fun z => absurd (hg.2 z.2.2.1) q3⟩
theorem given_done (hW : Words64) (hA : Answers O) (h : Takes O c d a) (_hs : c.stage = .Giving) :
    conduct.Coordinator.given c a ⦃ e c' => Done O (d.given O (said a.val)) e c' ⦄ := by
  unfold conduct.Coordinator.given conduct.Coordinator.given_loop
  have hmax := links_max hW
  have hf := h.starts.toFirm
  have ha := h.starts.ans
  have few := ha.few hf
  have firm (l : Party.Answers) (hl : l.Sublist (said a.val)) : Firm O { d.name ((l.filter (¬ Gifted O d ·)).map (·.1)) with
      gifts := l.filter (Gifted O d ·) } :=
    { hf.name _ with gifts := ⟨ha.1.sub ((List.filter_sublist.trans hl).map _), fun x hx => (of_decide_eq_true (List.mem_filter.1 hx).2).2.1⟩ }
  refine spec_bind (index_loop _ (fun k x => Mirrors x { d.name ((((said a.val).take k).filter (¬ Gifted O d ·)).map (·.1)) with
      gifts := ((said a.val).take k).filter (Gifted O d ·) }) (fun x => Mirrors x { d.name (((said a.val).filter (¬ Gifted O d ·)).map (·.1)) with
      gifts := (said a.val).filter (Gifted O d ·) }) _ _ _ (by simp) { h.is with gifts := by have := h.is.gifts; rw [h.starts.noGifts] at this; exact this } ?_ ?_) fun x m => ?_
  · intro k it it' x hk e m
    have hk : k.val < a.val.length := by simpa using hk
    have f1 := firm _ (List.take_sublist k.val _)
    simp only [conduct.Coordinator.given_loop.body, e, bind_tc_ok]
    have mem : (a.val[k.val].1.val, bytes a.val[k.val].2.val) ∈ said a.val := List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩
    have m1 := hf.members.2 _ (ha.1.2 _ (List.mem_map_of_mem mem))
    have m2 := (ha.2 _ mem).1
    rw [said_grow hk, List.filter_append, List.filter_append]
    show (Slice.index_usize a k >>= _) ⦃ _ ⦄
    simp only [read_pair a k hk, bind_tc_ok]
    generalize a.val[k.val] = y at *
    obtain ⟨i, v⟩ := y
    dsimp only at m1 m2
    have pos : 0 < v.val.length := List.length_pos_iff.2 fun q => m2 (by rw [q]; rfl)
    refine spec_bind (gift_holds_spec (d := d) hW hA m.task m.batch m.view m.newcomers hf i (m.entry f1 m1) v.deref (by rwa [deref_val]))
      fun t ht => ?_
    rw [deref_val] at ht
    obtain ⟨g1, g2⟩ := m.gifts
    have := f1.gifts.1.length_le.trans f1.small
    have l1 : x.givers.val.length ≤ 128 := by rw [← nats_length, g1]; exact this
    have l2 : x.gifts.val.length ≤ 128 := by have := congrArg List.length g2; simp [strings] at *; omega
    split
    · rename_i q
      have q := ht.1 q
      refine spec_bind (vec_push _ i (by omega)) fun v1 e1 => ?_
      show (alloc.vec.CloneVec.clone _ v >>= _) ⦃ _ ⦄
      rw [vec_clone, bind_tc_ok]
      refine spec_bind (vec_push _ v (by omega)) fun v4 e4 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.filter_cons_of_neg (by exact fun z => of_decide_eq_true z q), List.filter_cons_of_pos (by exact decide_eq_true q), List.filter_nil, List.filter_nil, List.append_nil]
      exact { m with gifts := ⟨by dsimp only; rw [e1, nats_append, g1, List.map_append]; rfl,
        by dsimp only; rw [List.map_append, ← g2, strings, strings, e4, List.map_append]; rfl⟩ }
    · rename_i q
      have q : ¬ Gifted O d (i.val, bytes v.val) := fun z => q (ht.2 z)
      refine spec_bind (name_spec m f1 i m1) fun x' ⟨n1, _⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.filter_cons_of_pos (by exact decide_eq_true q), List.filter_cons_of_neg (by exact fun z => q (of_decide_eq_true z)), List.filter_nil, List.filter_nil, List.append_nil,
        List.map_append, ← name_append]
      exact n1
  · intro it it' x e m
    simp only [conduct.Coordinator.given_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [said])] at m
    exact (spec_ok _).2 ⟨_, rfl, m⟩
  have f1 := firm _ (List.Sublist.refl _)
  have lg := congrArg List.length m.gifts.1
  rw [nats_length, List.length_map] at lg
  have ef : x.shape.f.val = d.batch.f := m.batch.f
  have := hf.big
  have ci := CInv.over m f1
  step as ⟨i2, e2⟩
  unfold Party.Lead.given
  split
  · rename_i q
    exact (spec_ok _).2 ⟨by dsimp only; rw [if_pos (by rw [← ef, ← e2]; exact lg ▸ (by simpa using q))]; trivial, ci⟩
  · rename_i q
    exact (spec_ok _).2 ⟨by dsimp only; rw [if_neg (by rw [← ef, ← e2]; exact lg ▸ (by simpa using q))]; trivial, ci⟩

/-- A loop that appends `g i` at turn `i`. -/
theorem bytes_loop (body : Span × Str → Result (ControlFlow (Span × Str) Str)) (g : ℕ → Bytes) (n : Usize) (s : Str)
    (hz : s.val.length + ((List.range n.val).flatMap g).length ≤ Usize.max)
    (hs : ∀ (i : Usize) it it' (x : Str), i.val < n.val → nextOf it = .ok (some i, it') → x.val.length + (g i.val).length ≤ Usize.max →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ bytes x'.val = bytes x.val ++ g i.val ⦄)
    (hd : ∀ it it' x, nextOf it = .ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => bytes r.val = bytes s.val ++ (List.range n.val).flatMap g ⦄ := by
  refine index_loop body (fun k x => bytes x.val = bytes s.val ++ (List.range k).flatMap g) _ _ _ s (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have l := congrArg List.length h
    have := ((List.range_sublist.2 (show i.val + 1 ≤ n.val from hi)).flatMap g).length_le
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append] at this
    simp only [bytes_length, List.length_append] at l
    refine spec_mono (hs i it it' x hi e (by omega)) ?_
    rintro _ ⟨x', rfl, h'⟩
    exact ⟨_, rfl, by rw [h', h, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]⟩
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ e => ⟨x, e, h⟩
theorem flat_range {α : Type} (l : List α) (z : α) (F : α → Bytes) {n : ℕ} (hn : n ≤ l.length) :
    (List.range n).flatMap (fun k => F (l.getD k z)) = (l.take n).flatMap F := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih (by omega), List.take_add_one, List.flatMap_append, List.flatMap_singleton,
      List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]; simp
theorem flat_le {α : Type} (l : List α) (F : α → Bytes) {B : ℕ} (h : ∀ x, (F x).length ≤ B) : (l.flatMap F).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih => have := h x; rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
theorem gift_head_spec (hb : BatchIs c.shape d.batch) (hv : bytes c.view.val = d.view) (hg : nats c.givers.val = d.gifts.map (·.1))
    (n : Usize) (hn : n.val ≤ d.gifts.length) (few : n.val ≤ 128) :
    conduct.Coordinator.gift_head c n ⦃ r => bytes r.val = d.giftHead n.val ∧ r.val.length ≤ 257 ⦄ := by
  unfold conduct.Coordinator.gift_head
  have := Rust.usize_big
  have lg : c.givers.val.length = d.gifts.length := by simpa using congrArg List.length hg
  simp only [lift, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun o eo => spec_bind (Rust.extend_spec o _ (by rw [eo]; simp; omega)) fun o1 e1 => ?_
  refine spec_bind (Pₘ := fun s : Slice U32 => s.val = c.givers.val.take n.val) (spec_mono
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ c.givers.slice (show n.val ≤ c.givers.val.length by omega)) fun _ h => h.1)
    fun s es => ?_
  have l1 : o1.val.length = 128 := by rw [e1, eo]; simp
  have ls : s.val.length ≤ 128 := by rw [es]; simp; omega
  refine spec_mono (put_parties_spec o1 s (by omega)) fun r er => ⟨?_, ?_⟩
  · rw [er, e1, eo, es, bytes_append, to_slice_val, to_slice_val, hb.sid, hv, nats, List.map_take, ← nats, hg, ← List.map_take]; rfl
  · have := congrArg List.length er; simp [Party.putParties] at this; omega
theorem lead_gift_at (hi : Mirrors c d) (hf : Firm O d) {k : ℕ} (hk : k < d.gifts.length) : ∃ h : k < c.gifts.val.length,
    bytes c.gifts.val[k].val = (d.gifts.getD k (0, [])).2 ∧ c.gifts.val[k].val.length = 1 + 64 * d.newcomers + 4627 + d.newcomers * 5248 := by
  have l : c.gifts.val.length = d.gifts.length := by simpa [strings] using congrArg List.length hi.gifts.2
  have e : bytes c.gifts.val[k].val = d.gifts[k].2 := by have := congrArg (·[k]?) hi.gifts.2; simpa [strings, hk, l] using this
  exact ⟨l ▸ hk, by rw [e, List.getD_eq_getElem _ _ hk], by rw [← bytes_length, e]; exact hf.gifts.2 _ (List.getElem_mem hk)⟩
theorem lead_gifts_spec (hW : Words64) (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) :
    conduct.Coordinator.gifts c ⦃ r => deliveries r = d.parcels ⦄ := by
  unfold conduct.Coordinator.gifts conduct.Coordinator.gifts_loop0
  have hmax := links_max hW
  have few := hf.newcomers
  have hn := hi.newcomers
  have sb := sig_val
  have lg : c.givers.val.length = d.gifts.length := by simpa using congrArg List.length hi.gifts.1
  have fg : d.gifts.length ≤ 128 := by simpa using hf.gifts.1.length_le.trans hf.small
  step as ⟨i, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨fr, ef⟩
  refine spec_bind (newcomer_parcel_len_spec hA) fun size es => ?_
  refine index_loop _ (fun k (x : alloc.vec.Vec (U32 × Str)) => deliveries x = d.parcels.take k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' x hk e h
    have lp : d.parcels.length = d.newcomers := by simp [Party.Lead.parcels, Party.upTo]
    have lx : x.val.length = k.val := by have := congrArg List.length h; simp [deliveries, lp] at this; omega
    simp only [conduct.Coordinator.gifts_loop0.body, e, bind_tc_ok]
    refine spec_bind (gift_head_spec (d := d) (by exact hi.batch) (by exact hi.view) (by exact hi.gifts.1) _ (by simp [lg]) (by simp [lg, fg]))
      fun m ⟨eh, lm⟩ => ?_
    unfold conduct.Coordinator.gifts_loop0_loop0
    have bd (y : ℕ × Bytes) : (Party.cut y.2 1 (64 * d.newcomers + 4627) ++
        Party.cut y.2 (1 + (64 * d.newcomers + 4627) + k.val * 5248) 5248).length ≤ 2 ^ 15 := by
      simp only [Party.cut, List.length_append, List.length_take]; omega
    refine spec_bind (bytes_loop _ (fun j => Party.cut (d.gifts.getD j (0, [])).2 1 (64 * d.newcomers + 4627) ++
      Party.cut (d.gifts.getD j (0, [])).2 (1 + (64 * d.newcomers + 4627) + k.val * 5248) 5248) _ m ?_ ?_ ?_) fun m2 em2 => ?_
    · have := flat_le (List.range (alloc.vec.Vec.len c.givers).val) _ fun j => bd (d.gifts.getD j (0, []))
      simp [lg] at this ⊢; omega
    · intro j it it' y hj e hy
      obtain ⟨h1, h2, h3⟩ := lead_gift_at hi hf (k := j.val) (by simpa [lg] using hj)
      have kn := Nat.mul_le_mul_right 5248 (show k.val + 1 ≤ d.newcomers by omega)
      simp only [conduct.Coordinator.gifts_loop0_loop0.body, e, bind_tc_ok]
      beta_reduce at hy
      rw [← h2] at hy ⊢
      rw [List.length_append] at hy
      refine spec_bind (vec_get _ j h1) fun v ev => ?_
      subst ev
      refine spec_bind (vec_cut _ 1#usize fr (a := 1) (n := 64 * d.newcomers + 4627) rfl (by omega) (by omega)) fun s e1 => ?_
      refine spec_bind (Rust.extend_spec y s (by rw [← bytes_length s.val, e1]; omega)) fun y1 ey1 => spec_bind (vec_get _ j h1) fun v ev => ?_
      subst ev
      refine spec_bind (Usize.mul_spec (by rw [es, hmax]; exact (Nat.mul_le_mul_right _ (show k.val ≤ 128 by omega)).trans (by norm_num))) fun j0 f0 => ?_
      rw [es] at f0
      step as ⟨j1, f1⟩
      step as ⟨j2, f2⟩
      refine spec_bind (Usize.mul_spec (by rw [es, hmax]; exact (Nat.mul_le_mul_right _ (show j2.val ≤ 129 by omega)).trans (by norm_num))) fun j3 f3 => ?_
      rw [es] at f3
      step as ⟨j4, f4⟩
      refine spec_bind (vec_cut _ j1 j4 (a := 1 + (64 * d.newcomers + 4627) + k.val * 5248) (n := 5248) (by omega) (by omega) (by omega))
        fun s1 e2 => ?_
      refine spec_bind (Rust.extend_spec y1 s1 (by rw [ey1, List.length_append, ← bytes_length s.val, e1, ← bytes_length s1.val, e2]; omega))
        fun y2 ey2 => (spec_ok _).2 ⟨_, rfl, by rw [ey2, ey1, bytes_append, bytes_append, e1, e2, List.append_assoc]⟩
    · intro it it' y e
      simp only [conduct.Coordinator.gifts_loop0_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
    rw [flat_range d.gifts (0, []) (fun y => Party.cut y.2 1 (64 * d.newcomers + 4627) ++
      Party.cut y.2 (1 + (64 * d.newcomers + 4627) + k.val * 5248) 5248) (by simp [lg]), eh] at em2
    step as ⟨j, ej⟩
    have ej : j.val = k.val := by rw [ej]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)
    step as ⟨j1, ej1⟩
    refine spec_bind (vec_push x _ (by omega)) fun x' ex => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), ← h, deliveries, deliveries, ex, List.map_append]
    simp [Party.Lead.parcels, Party.upTo, em2, ej1, ej, lg, add_comm 1 k.val, packed_1280]
  · intro it it' x e h
    simp only [conduct.Coordinator.gifts_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [Party.Lead.parcels, Party.upTo, hn])] at h⟩
theorem lead_erasure_spec (hW : Words64) (hi : Mirrors c d) (hf : Firm O d) (receipts : Slice Str)
    (hr : (receipts.val.map (·.val.length)).sum < 2 ^ 40) :
    conduct.Coordinator.erasure_proof c receipts ⦃ r => r.map (bytes ·.val) =
      if 2 * d.batch.f < d.gifts.length then some (d.erasure (receipts.val.map (bytes ·.val))) else none ⦄ := by
  unfold conduct.Coordinator.erasure_proof conduct.Coordinator.erasure_proof_loop0 conduct.Coordinator.erasure_proof_loop1
  have hmax := links_max hW
  have few := hf.newcomers
  have hn := hi.newcomers
  have sb := sig_val
  have big := hf.big
  have ef := hi.batch.f
  have lg : c.givers.val.length = d.gifts.length := by simpa [nats] using congrArg List.length hi.gifts.1
  step as ⟨twice, e2⟩
  split <;> rename_i hg
  · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; rfl)
  replace hg : 2 * d.batch.f < d.gifts.length := by scalar_tac
  rw [if_pos hg]
  step as ⟨i, e0⟩
  refine spec_bind (gift_head_spec hi.batch hi.view hi.gifts.1 i (by omega) (by omega)) fun m ⟨eh, lm⟩ => ?_
  step as ⟨i1, e1⟩
  have bd (y : ℕ × Bytes) : (Party.cut y.2 1 (64 * d.newcomers + 4627)).length ≤ 2 ^ 15 := by
    simp only [Party.cut, List.length_take]; omega
  have fl := flat_le (List.range i1.val) _ fun j => bd (d.gifts.getD j (0, []))
  rw [List.length_range] at fl
  refine spec_bind (bytes_loop _ (fun j => Party.cut (d.gifts.getD j (0, [])).2 1 (64 * d.newcomers + 4627))
    i1 m (by omega) ?_ ?_) fun m2 em2 => ?_
  · intro j it it' y hj e hy
    obtain ⟨h1, h2, h3⟩ := lead_gift_at hi hf (k := j.val) (by omega)
    simp only [conduct.Coordinator.erasure_proof_loop0.body, e, bind_tc_ok]
    beta_reduce at hy
    rw [← h2] at hy ⊢
    refine spec_bind (vec_get _ j h1) fun v ev => ?_
    subst ev
    step as ⟨j1, f1⟩
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    refine spec_bind (vec_cut _ 1#usize j3 (a := 1) (n := 64 * d.newcomers + 4627) rfl (by omega) (by omega)) fun s e1 => ?_
    exact spec_bind (Rust.extend_spec y s (by rw [← bytes_length s.val, e1]; omega)) fun y1 ey1 =>
      (spec_ok _).2 ⟨_, rfl, by rw [ey1, bytes_append, e1]⟩
  · intro it it' y e
    simp only [conduct.Coordinator.erasure_proof_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  have l2 := congrArg List.length em2
  simp only [bytes_length, List.length_append] at l2
  rw [flat_range d.gifts (0, []) (fun y => Party.cut y.2 1 (64 * d.newcomers + 4627)) (by omega), eh] at em2
  have rr : (List.range (Slice.len receipts).val).flatMap (fun j => id ((receipts.val.map (bytes ·.val)).getD j [])) =
      (receipts.val.map (bytes ·.val)).flatten := by
    rw [flat_range _ _ _ (by simp), List.take_of_length_le (by simp), List.flatMap_id]
  refine spec_bind (bytes_loop _ (fun j => id ((receipts.val.map (bytes ·.val)).getD j [])) _ m2 ?_ ?_ ?_) fun r er => (spec_ok _).2 (congrArg some ?_)
  · rw [rr, List.length_flatten, List.map_map]
    simp only [Function.comp_def, bytes_length]; omega
  · intro j it it' y hj e hy
    have hj : j.val < receipts.val.length := by simpa using hj
    simp only [conduct.Coordinator.erasure_proof_loop1.body, e, bind_tc_ok]
    have g : id ((receipts.val.map (bytes ·.val)).getD j.val []) = bytes receipts.val[j.val].val := by simp [List.getD_eq_getElem?_getD, hj]
    beta_reduce at hy
    rw [g] at hy ⊢
    refine spec_bind (slice_get _ j hj) fun v ev => ?_
    subst ev
    exact spec_bind (Rust.extend_spec y _ (by rw [deref_val, ← bytes_length receipts.val[j.val].val]; exact hy)) fun y1 ey1 =>
      (spec_ok _).2 ⟨_, rfl, by rw [ey1, bytes_append, deref_val]⟩
  · intro it it' y e
    simp only [conduct.Coordinator.erasure_proof_loop1.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  · beta_reduce; rw [er, rr, em2, e0, e1, ef]; rfl
end Refine.Gyre
