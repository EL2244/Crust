import Refine.GlazeSamples.Proof.Load.Write
/-! # Marks, partners and the claims on a store -/
noncomputable section
namespace Refine.GlazeSamples.Load
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting_samples Classical
open Common (Bytes)
open GlazeLasting (check_eq need_ok AreZ IsMember Streams.Laws need need_then outcome packZ packZ_length)
open GlazeLasting.Store (branch_err tag tag_length zero_deref test_then bit_spec any_bit fold_bit piece flat_len after unpack_pack mapM_some)
open GlazeJoined (cut)
open MoulinUnaided.Wire (same_spec)
open Store (signed small side partner record owner size raised)

variable {L : store.Loaded} {l : Loaded}
theorem provers_length (h : IsLoaded L l) : L.store.provers.val.length = l.store.n - 1 ∧ L.store.verifiers.val.length = l.store.n - 1 :=
  ⟨h.store.provers.length_eq.trans h.store.fine.partners, h.store.verifiers.length_eq.trans h.store.fine.partners⟩
theorem marked_spec (h : IsLoaded L l) : L.marked ⦃ r => outcome (nats ·.val) r = l.marked ⦄ := by
  have := usize_big; have := (provers_length h).1; have := h.store.fine.counts
  unfold store.Loaded.marked Loaded.marked
  rw [need_then]
  refine test_then _ _ (¬ l.owed) (by simp [h.marks.2]) _ _ (fun y => ?_) fun n => by rw [if_neg n]; simp [GlazeLasting.Store.residual, outcome]
  rw [if_pos y]
  step as ⟨n, hn⟩
  have hn : n.val = l.store.n := by simp at hn; omega
  unfold store.Loaded.marked_loop
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec Usize) => nats o.val = (List.range k).filter l.marks.testBit)
    (fun o => nats o.val = (List.range l.store.n).filter l.marks.testBit) _ _ _ (by simp) (by simp [nats]) ?_ ?_) fun o ho => (spec_ok _).2 (congrArg Except.ok ho)
  · intro j it it' o hj e I
    have lo : o.val.length ≤ j.val := by rw [← nats_length, I]; simpa using List.length_filter_le _ (List.range j.val)
    simp only [store.Loaded.marked_loop.body, e, bind_tc_ok, lift]
    step with bit_spec _ j (by omega) as ⟨y, hy⟩
    rw [h.marks.1] at hy
    rw [List.range_succ, List.filter_append]
    split
    · next c =>
      step as ⟨o', ho⟩
      have : l.marks.testBit j.val := by rw [c] at hy; revert hy; cases l.marks.testBit j.val <;> simp
      exact ⟨_, rfl, by rw [ho, nats_append, I]; simp [this, nats]⟩
    · next c =>
      have : ¬ l.marks.testBit j.val := fun t => c (UScalar.eq_of_val_eq (by rw [hy, t]; rfl))
      exact (spec_ok _).2 ⟨_, rfl, by simp [I, this]⟩
  · intro it it' o e I
    simp only [store.Loaded.marked_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hn ▸ I⟩
theorem mark_spec (parties : Slice Usize) (failed : Slice U64) (h : IsLoaded L l) (hp : ∀ j ∈ parties.val, j.val < 32) (hf : failed.length = parties.length) :
    L.mark parties failed ⦃ r => let y := l.mark (nats parties.val) (failed.val.map (·.val ≠ 0)); IsWrite r.1 y.1 ∧ IsLoaded r.2 y.2 ⦄ := by
  have hf : failed.val.length = parties.val.length := hf
  set Z := (nats parties.val).zip (failed.val.map fun x => decide (x.val ≠ 0)) with hZ
  have lz : Z.length = parties.val.length := by simp [hZ, hf]
  unfold store.Loaded.mark store.Loaded.mark_loop
  refine spec_bind (index_loop _ (fun k (s : store.Loaded) => s = { L with marks := s.marks } ∧ s.marks.val = (Z.take k).foldl (fun m (j, x) => if x then m ||| 2 ^ j else m) l.marks)
    (fun s => s = { L with marks := s.marks } ∧ s.marks.val = Z.foldl (fun m (j, x) => if x then m ||| 2 ^ j else m) l.marks) _ _ _ (by simp) ⟨rfl, h.marks.1⟩ ?_ ?_) ?_
  · intro i it it' s hi e ⟨I, J⟩
    have hi : i.val < parties.val.length := by simpa using hi
    simp only [store.Loaded.mark_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step as ⟨x', hx'⟩
    step as ⟨n, hn⟩
    step as ⟨t, ht⟩
    step as ⟨t', ht'⟩
    step as ⟨j, hj⟩
    have j32 : j.val < 32 := hj ▸ hp _ (List.getElem_mem _)
    step as ⟨u, hu⟩
    rw [any_bit x n (by rw [hn, hx', hx])] at ht
    have c : (UScalar.cast .U32 t').val = if x.val ≠ 0 then 1 else 0 := by rw [UScalar.cast_val_eq, ht', ht]; split <;> rfl
    refine ⟨_, rfl, by rw [I], ?_⟩
    have p : 2 ^ j.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) j32
    rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, ← J, UScalar.val_or, hu, c]
    simp only [hZ, nats, List.getElem_zip, List.getElem_map, List.foldl_cons, List.foldl_nil, ← hx, ← hj, decide_eq_true_eq]
    split
    · rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using p)]
    · simp
  · intro it it' s e I
    simp only [store.Loaded.mark_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [← lz] using I⟩
  rintro s ⟨I, J⟩
  rw [I]
  simp only [zero_deref, bind_tc_ok, store.Loaded.load_name, glaze_lasting.ext.Load.copy]
  step with record_spec h.store s.marks as ⟨v, hv⟩
  exact ⟨⟨by rw [hv, J]; rfl, h.load⟩, h.store, h.hat, ⟨J, rfl⟩, h.keys, h.load⟩
theorem admits_spec (load) (set : Slice Usize) (h : IsLoaded L l) : L.admits load set ⦃ r => outcome id r = l.admits load.id (nats set.val) ⦄ := by
  have := (provers_length h).1; have := h.store.fine.counts
  unfold store.Loaded.admits Loaded.admits
  simp only [need_then, glaze_lasting.ext.Load.same, bind_tc_ok]
  refine test_then _ _ (load.id = l.load) (by simp [h.load]) _ _ (fun y => ?_) fun n => by rw [if_neg n]; simp [GlazeLasting.Store.residual, outcome]
  rw [if_pos y]
  refine test_then _ _ (¬ l.owed) (by simp [h.marks.2]) _ _ (fun y => ?_) fun n => by rw [if_neg n]; simp [GlazeLasting.Store.residual, outcome]
  rw [if_pos y]
  unfold store.Loaded.admits_loop
  refine spec_bind (index_loop _ (fun k (s : Bool × U32) => (s.1 = true ↔ ∀ j ∈ set.val.take k, j.val < l.store.n) ∧ (s.2.val = 0 ↔ ∀ j ∈ set.val.take k, ¬ l.marks.testBit (j.val % 32)))
    (fun s => (s.1 = true ↔ ∀ j ∈ set.val, j.val < l.store.n) ∧ (s.2.val = 0 ↔ ∀ j ∈ set.val, ¬ l.marks.testBit (j.val % 32))) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' ⟨a, b⟩ hi e ⟨I, J⟩
    have hi : i.val < set.val.length := by simpa using hi
    simp only [store.Loaded.admits_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step as ⟨x', hx'⟩
    step as ⟨m, hm⟩
    step with bit_spec _ m (by omega) as ⟨y, hy⟩
    rw [h.marks.1, hm, hx'] at hy
    refine ⟨_, rfl, ?_⟩
    simp only [List.take_succ_eq_append_getElem hi, List.forall_mem_append, List.forall_mem_singleton, Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv,
      vec_len_val, UScalar.val_or, Nat.or_eq_zero_iff, hx]
    refine ⟨and_congr I (by omega), and_congr J ?_⟩
    rw [hy]; cases l.marks.testBit _ <;> simp
  · intro it it' ⟨a, b⟩ e I
    simp only [store.Loaded.admits_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using I⟩
  rintro ⟨a, b⟩ ⟨I, J⟩
  refine test_then _ _ (∀ j ∈ nats set.val, j < l.store.n) (by simpa [nats] using I) _ _ (fun y => ?_) fun n => by rw [if_neg n]; simp [GlazeLasting.Store.residual, outcome]
  rw [if_pos y, check_eq, spec_ok, need]
  have : (∀ j ∈ nats set.val, ¬ l.marks.testBit j) ↔ b = 0#u32 := by
    rw [show b = 0#u32 ↔ b.val = 0 from ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩, J]
    simp only [nats, List.forall_mem_map] at y ⊢
    exact forall₂_congr fun j m => by rw [Nat.mod_eq_of_lt (by have := y j m; omega)]
  by_cases c : b = 0#u32
  · rw [if_pos (this.2 c), if_pos (by simpa using c)]; rfl
  · rw [if_neg (mt this.1 c), if_neg (by simpa using c)]; rfl
theorem written_spec [Ext] {W w} (h : IsLoaded L l) (hw : IsWrite W w) : L.written W ⦃ r => outcome id r.1 = (l.written w).1 ∧ IsLoaded r.2 (l.written w).2 ⦄ := by
  obtain ⟨v, n⟩ := W
  obtain ⟨w1, w2⟩ := hw
  have o := h.marks.2
  have same (b) (e : L.owed = b) : IsLoaded { L with owed := b } l := by subst e; exact h
  unfold store.Loaded.written Loaded.written
  cases e : L.owed
  · rw [if_neg (c := l.owed ∧ _) (by simp [← o, e])]
    simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    show (do let r ← glaze_lasting.error.check .State false; _) ⦃ _ ⦄
    simp only [check_eq, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, GlazeLasting.Store.residual, spec_ok]
    exact ⟨rfl, same _ e⟩
  simp only [if_true, glaze_lasting.ext.Load.same, bind_tc_ok]
  refine spec_bind (show _ ⦃ x => x = (true, (v, n), decide (n.id = L.load.id)) ⦄ from (spec_ok _).2 rfl) ?_
  rintro _ rfl
  show (do let r ← glaze_lasting.error.check .State (decide (n.id = L.load.id)); _) ⦃ _ ⦄
  refine test_then _ _ (w.load = l.load) (by simp [← w2, h.load]) _ _ (fun y => ?_) fun n => by
    rw [if_neg fun c => n c.2.1]; simp only [GlazeLasting.Store.residual, bind_tc_ok, spec_ok]; exact ⟨rfl, same _ e⟩
  simp only [zero_deref, bind_tc_ok]
  step with record_spec h.store L.marks as ⟨r, hr⟩
  refine spec_bind (same_spec r.deref v.deref) fun b hb => ?_
  refine test_then _ _ (w.bytes = l.store.record l.marks) (by rw [hb, ← w1, ← h.marks.1, ← hr, bytes_inj]; simp [eq_comm]) _ _ (fun z => ?_) fun n => by
    rw [if_neg fun c => n c.2.2]; simp only [GlazeLasting.Store.residual, bind_tc_ok, spec_ok]; exact ⟨rfl, same _ e⟩
  rw [if_pos ⟨o ▸ e, y, z⟩]
  step as ⟨i, hi⟩
  exact ⟨rfl, h.store, h.hat, ⟨hi ▸ h.marks.1, rfl⟩, h.keys, h.load⟩
theorem toward_spec (j : Usize) (h : IsLoaded L l) (hj : j.val < l.store.n) (ne : j.val ≠ l.store.party) : L.toward j ⦃ r =>
    ∃ p ∈ l.store.partners[l.place j.val]?, IsToward r.1 p ∧ IsOn r.2 p ⦄ := by
  have := provers_length h; have := h.store.fine.partners
  have lt : l.place j.val < l.store.n - 1 := by have := h.store.fine.counts; unfold Loaded.place; split <;> omega
  have c : (UScalar.cast_fromBool .Usize (decide (j > L.store.party))).val = if l.store.party < j.val then 1 else 0 := by
    rw [← h.store.numbers.1]; by_cases c : j > L.store.party
    · rw [decide_eq_true c, if_pos (show L.store.party.val < j.val from c)]; simp
    · rw [decide_eq_false c, if_neg (show ¬ L.store.party.val < j.val from c)]; simp
  unfold store.Loaded.toward
  simp only [lift, bind_tc_ok]
  step as ⟨k, hk⟩
  · rw [c]; split <;> omega
  have hk : k.val = l.place j.val := by rw [hk, c, Loaded.place]; split <;> rfl
  step as ⟨p, hp⟩
  step as ⟨v, hv⟩
  rw [← hk] at lt ⊢
  exact ⟨_, List.getElem?_eq_getElem (by omega), by rw [hp]; exact h.store.provers.get (i := k.val) (by omega) (by omega),
    by rw [hv]; exact h.store.verifiers.get (i := k.val) (by omega) (by omega)⟩
theorem serves_spec [Ext] [Streams.Laws] {m μ} (h : IsLoaded L l) (hm : IsMember m μ) : L.serves m ⦃ b => b = true ↔ l.keys = μ.digest ⦄ := by
  unfold store.Loaded.serves
  have all (a : Std.Array U8 32#usize) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
  simp only [zero_deref, all, bind_tc_ok]
  step with GlazeLasting.Streams.digest_spec hm as ⟨z, hz⟩
  refine spec_mono (same_spec _ _) fun b hb => ?_
  rw [hb, ← h.keys, ← hz, bytes_inj]; simp
theorem claim : Claim := fun {_} {_} =>
  { «name» := fun h => (spec_ok _).2 h.store.strings.2.1, form := fun h => (spec_ok _).2 h.store.form, marked := marked_spec
    loadName := fun h => (spec_ok _).2 h.load, serves := serves_spec, admits := admits_spec, mark := mark_spec, written := written_spec
    toward := toward_spec, bytes := fun {W _} h => by obtain ⟨v, n⟩ := W; exact (spec_ok _).2 (by simpa using h.1) }
theorem loads : Loads := fun {_} _ {_} {_} {_} => ⟨size_spec, fun h => (spec_ok _).2 h.strings.2.1, write_spec, load_spec⟩
theorem admits_ok {l : Loaded} {load set} : l.admits load set = .ok () ↔ load = l.load ∧ ¬ l.owed ∧ ∀ j ∈ set, j < l.store.n ∧ ¬ l.marks.testBit j := by
  simp only [Loaded.admits, need_then]
  split_ifs with a b c
  · simp [b]
  · exact need_ok.trans ⟨fun h => ⟨a, b, fun j m => ⟨c j m, h j m⟩⟩, fun h j m => (h.2.2 j m).2⟩
  · exact iff_of_false nofun fun h => c fun j m => (h.2.2 j m).1
  · simp [a]

theorem cut_flat {α} {w} (f : α → Bytes) (v : List α) (h : ∀ x ∈ v, (f x).length = w) (rest : Bytes) : cut w v.length (v.flatMap f ++ rest) = v.map f :=
  List.ext_getElem (by simp [cut_length]) fun i h1 h2 => by rw [cut_at, piece f v h i (by simpa using h2), List.getElem_map]
theorem small_raised {half n : ℕ} {v : List ℤ} (hl : v.length = n) (h : ∀ x ∈ v, -(half : ℤ) ≤ x ∧ x < half) (hh : half ≤ 2 ^ 15) (rest) : small half n (raised half v ++ rest) = some v := by
  have e : (cut 2 n (raised half v ++ rest)).map number = v.map fun x : ℤ => (x + half).toNat := by
    rw [← hl, raised, cut_flat _ _ (by simp), List.map_map]
    exact List.map_congr_left fun x m => by have := h x m; rw [Function.comp, number_le, Nat.mod_eq_of_lt (by omega)]
  simp only [small, e]
  rw [if_pos (by simp only [List.forall_mem_map]; intro x m; have := h x m; omega), List.map_map]
  exact congrArg some ((List.map_congr_left fun x m => by have := h x m; simp only [Function.comp, id]; omega).trans (List.map_id _))
theorem side_bytes {s : Side} (h : s.Ok) : side (Store.Side.bytes s) = some s := by
  rw [side, Store.Side.bytes, List.drop_left' (long_length h), unpack_pack h.2.2, Option.map_some, ← h.1, cut_flat _ _ (by simp), List.map_map]
  have : s.long.map (signed ∘ fun x : ℤ => le 3 (x % 2 ^ 24).toNat) = s.long :=
    (List.map_congr_left fun x m => by
      have := h.2.1 x m
      simp only [Function.comp, id, signed, number_le]
      rw [Nat.mod_eq_of_lt (by omega)]; split <;> omega).trans (List.map_id _)
  rw [this]
theorem meaning : Meaning := by
  refine ⟨?_, fun l => ⟨fun _ _ j => fold_bit j _ _, fun _ _ _ _ h => (admits_ok.1 h).2.1 rfl, fun w => by unfold Loaded.written; split <;> rfl, fun _ _ => admits_ok⟩⟩
  rintro O σ μ fresh ⟨fine, ⟨s1, s2, s3⟩, ⟨m1, m2, m3, m4, m5⟩⟩ m hm
  have lz := fine.partners; have := fine.counts
  have lb : ∀ x ∈ σ.partners, (both x).length = 1468456 := fun x m => by
    obtain ⟨a, b, c⟩ := fine.parts x m
    simp only [both, List.length_append, side_length a, side_length c, raised_length, b.1]
  have back : ∀ x ∈ σ.partners, partner (both x) = some x := fun x m => by
    obtain ⟨a, b, c⟩ := fine.parts x m
    refine partner_some.2 ⟨?_, ?_, ?_⟩ <;> rw [both, List.append_assoc, Option.mem_def]
    · rw [List.take_left' (side_length a), side_bytes a]
    · rw [List.drop_left' (side_length a)]; exact small_raised b.1 (by simpa using b.2) (by norm_num) _
    · rw [show 734248 = 734208 + 40 from rfl, after _ _ (side_length a), List.drop_left' (by rw [raised_length, b.1]), side_bytes c]
  have lo : (owner σ.key σ.party σ.T σ.n).length = 72 := by simp [owner, s1]
  have ls : (packZ σ.share).length = 2365440 := by rw [packZ_length, fine.share]
  have lr : (raised 256 σ.own).length = 19968 := by rw [raised_length, fine.own.1]
  set body := owner σ.key σ.party σ.T σ.n ++ σ.name ++ σ.sid ++ packZ σ.share ++ raised 256 σ.own ++ σ.partners.flatMap both with hb
  have lbody : body.length = size σ.n - 32 := by simp only [hb, List.length_append, lo, s2, s3, ls, lr, flat_len both _ lb, lz, size]; omega
  have lw : (body ++ tag σ.ownKey "glaze-samples/store" body).length = size σ.n := by rw [List.length_append, lbody, tag_length, size]; omega
  have rd : Store.read μ σ.listed = .ok σ := by
    rw [show σ.listed = body ++ tag σ.ownKey "glaze-samples/store" body from rfl]
    simp only [Store.read, need_then, ← m1, ← m3, ← m4, ← m5]
    simp only [← m2]
    rw [if_pos (by rw [lw, size]; omega), if_pos (by rw [hb]; simp only [List.append_assoc]; exact List.take_left' lo), if_pos lw,
      if_pos (by rw [List.take_left' lbody, List.drop_left' lbody])]
    generalize tag σ.ownKey "glaze-samples/store" body = t
    simp only [hb, List.append_assoc]
    rw [show 200 = 72 + (64 + 64) from rfl, after _ _ lo, after _ _ s2, List.drop_left' s3, List.take_left' ls, unpack_pack fine.share,
      show 2365640 = 72 + (64 + (64 + 2365440)) from rfl, after _ _ lo, after _ _ s2, after _ _ s3, List.drop_left' ls,
      small_raised fine.own.1 (by simpa using fine.own.2) (by norm_num), show 136 = 72 + 64 from rfl, after _ _ lo, List.drop_left' s2, List.take_left' s3,
      List.drop_left' lo, List.take_left' s2, ← lz, mapM_some _ σ.partners fun k h => by
        rw [show 2385608 + 1468456 * k = 72 + (64 + (64 + (2365440 + (19968 + 1468456 * k)))) by omega, after _ _ lo, after _ _ s2, after _ _ s3, after _ _ ls,
          after _ _ lr, piece both _ lb k h]
        exact back _ (List.getElem_mem h)]
    rfl
  have z : number ((σ.record m).take 4) = m := by rw [record, List.take_left' (le_length 4 m), number_le, Nat.mod_eq_of_lt (by omega)]
  rw [Loaded.of, rd]
  show need _ _ >>= _ = _
  rw [need_then, z, if_pos rfl]; rfl
end Refine.GlazeSamples.Load
