import Refine.GlazeLasting.Proof.Use.Store
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.GlazeLasting.Proof.Use.Streams
import Refine.MoulinUnaided.Proof.ChannelTask
import Refine.Mldsa.Proof.Keccak
/-! # Tags, marks and partners -/
noncomputable section
namespace Refine.GlazeLasting.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting Classical
open Glaze (label)
open MoulinUnaided.Wire (same_spec)

theorem branch_ok {α E : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result α E) = ok (.Continue a) := rfl
theorem branch_err {α E : Type} (e : E) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α E) = ok (.Break (.Err e)) := rfl
theorem residual (T : Type) (e : error.Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame error.Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
/-- A test, and what follows in each case. -/
theorem test_then {β} (e : error.Abort) (b : Bool) (p : Prop) (hb : b = true ↔ p) (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible error.Abort) Unit → Result β)
    (P : β → Prop) (yes : p → f (.Continue ()) ⦃ P ⦄) (no : ¬ p → f (.Break (.Err e)) ⦃ P ⦄) :
    (do let r ← error.check e b; let cf ← core.result.Result.Insts.CoreOpsTry.branch r; f cf) ⦃ P ⦄ := by
  rw [check_eq]
  cases b
  · simpa [branch_err] using no fun h => by simpa using hb.2 h
  · simpa [branch_ok] using yes (hb.1 rfl)
theorem zero_deref {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val := rfl
theorem zero_deref_mut {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩) := rfl
theorem zero_new {Z : Type} (i : zeroize.Zeroize Z) (x : Z) : zeroize.Zeroizing.new i x = ok ⟨x⟩ := rfl
theorem cast_one (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq]; simp [le, UScalarTy.numBits, Fin.ofNat]

theorem tag_spec (own : Std.Array U8 32#usize) (l m : Slice U8) (s : String) (hl : bytes l.val = label s) (ll : l.val.length < 2 ^ 10) :
    store.tag own l m ⦃ r => bytes r.val = tag (bytes own.val) s (bytes m.val) ⦄ := by
  unfold store.tag
  simp only [lift, bind_tc_ok]
  step with Mldsa.kmac256_spec own.to_slice l (by simp) (by omega) as ⟨x, hx⟩
  step with Mldsa.with_spec x m hx as ⟨y, hy⟩
  step with Mldsa.finish_kmac_xof_spec y hy as ⟨z, hz⟩
  simp only [Array.to_slice_mut]
  step with Mldsa.squeeze_spec z _ hz as ⟨t, o, h1, h2, _⟩
  simp only [Array.val_to_slice, Array.repeat_val, List.length_replicate] at h1 h2
  rw [Mldsa.kmac_eq, hl] at h2
  rw [tag, Array.from_slice_val _ _ (by simpa using h1), h2]; simp
theorem tag_length (own s m) : (tag own s m).length = 32 := by simp [tag, Mldsa.read]
theorem record_length (σ : Store) (k) : (σ.record k).length = 36 := by simp [record, tag_length]
theorem record_spec {s σ} (h : IsStore s σ) (marks : U32) : store.record s.own.val s.name s.party marks ⦃ r => bytes r.val = σ.record marks.val ⦄ := by
  have := usize_big
  have t : store.TAG.val = 32 := by simp [store.TAG]
  unfold store.record store.MARKS_BYTES
  simp only [zero_new, zero_deref_mut, zero_deref, lift, bind_tc_ok]
  step as ⟨i, _⟩
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun a ha => ?_
  have la : a.val.length = 64 := by simp [ha]
  step as ⟨b, hb⟩
  have lb : b.val.length = 65 := by simp [hb, la]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun c hc => spec_bind (extend_spec _ _ (by simp; omega)) fun d hd => ?_
  have ld : d.val.length = 4 := by simp [hd]
  refine spec_bind (tag_spec _ _ _ "glaze-lasting/marks" (by simp only [Array.val_to_slice, Array.make_val]; decide) (by simp)) fun e he => ?_
  refine spec_mono (extend_spec _ _ (by simp; omega)) fun f hf => ?_
  obtain ⟨-, h1, -, h2⟩ := h.strings
  simp only [hf, hd, he, hc, hb, ha, deref_val, bytes_append, Array.val_to_slice, with_capacity_val, List.nil_append, u32_to_le, record, h1, h2, ← h.numbers.1, ← cast_one]
  rfl

theorem bit_spec (x : U32) (j : Usize) (h : j.val < 32) : (x >>> j : Result U32) ⦃ y => (y &&& 1#u32).val = (x.val.testBit j.val).toNat ⦄ := by
  step as ⟨y, hy⟩
  rw [and_low (k := 1) (by simp), hy, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow, pow_one]
variable {L : store.Loaded} {l : Loaded}
theorem provers_length (h : IsLoaded L l) : L.store.provers.val.length = l.store.n - 1 ∧ L.store.verifiers.val.length = l.store.n - 1 :=
  ⟨h.store.provers.length_eq.trans h.store.fine.partners.1, h.store.verifiers.length_eq.trans h.store.fine.partners.2⟩
theorem marked_spec (h : IsLoaded L l) : L.marked ⦃ r => outcome (nats ·.val) r = l.marked ⦄ := by
  have := usize_big; have := (provers_length h).1; have := h.store.fine.counts
  unfold store.Loaded.marked Loaded.marked
  rw [need_then]
  refine test_then _ _ (¬ l.owed) (by simp [h.marks.2]) _ _ (fun y => ?_) fun n => by rw [if_neg n]; simp [residual, outcome]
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
theorem admits_spec (load) (set : Slice Usize) (h : IsLoaded L l) : L.admits load set ⦃ r => outcome id r = l.admits load.id (nats set.val) ⦄ := by
  have := (provers_length h).1; have := h.store.fine.counts
  unfold store.Loaded.admits Loaded.admits
  simp only [need_then, ext.Load.same, bind_tc_ok]
  refine test_then _ _ (load.id = l.load) (by simp [h.load]) _ _ (fun y => ?_) fun n => by rw [if_neg n]; simp [residual, outcome]
  rw [if_pos y]
  refine test_then _ _ (¬ l.owed) (by simp [h.marks.2]) _ _ (fun y => ?_) fun n => by rw [if_neg n]; simp [residual, outcome]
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
  refine test_then _ _ (∀ j ∈ nats set.val, j < l.store.n) (by simpa [nats] using I) _ _ (fun y => ?_) fun n => by rw [if_neg n]; simp [residual, outcome]
  rw [if_pos y, check_eq, spec_ok, need]
  have : (∀ j ∈ nats set.val, ¬ l.marks.testBit j) ↔ b = 0#u32 := by
    rw [show b = 0#u32 ↔ b.val = 0 from ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩, J]
    simp only [nats, List.forall_mem_map] at y ⊢
    exact forall₂_congr fun j m => by rw [Nat.mod_eq_of_lt (by have := y j m; omega)]
  by_cases c : b = 0#u32
  · rw [if_pos (this.2 c), if_pos (by simpa using c)]; rfl
  · rw [if_neg (mt this.1 c), if_neg (by simpa using c)]; rfl
theorem any_bit (x y : U64) (hy : y.val = (2 ^ 64 - x.val) % 2 ^ 64) : (x ||| y).val >>> 63 = if x.val ≠ 0 then 1 else 0 := by
  have : x.val < 2 ^ 64 := by scalar_tac
  rw [UScalar.val_or, Nat.shiftRight_or_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  obtain a | a : x.val / 2 ^ 63 = 0 ∨ x.val / 2 ^ 63 = 1 := by omega
  all_goals obtain b | b : y.val / 2 ^ 63 = 0 ∨ y.val / 2 ^ 63 = 1 := by omega
  all_goals rw [a, b]; split <;> first | rfl | omega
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
  simp only [zero_deref, bind_tc_ok, store.Loaded.load_name, ext.Load.copy]
  step with record_spec h.store s.marks as ⟨v, hv⟩
  exact ⟨⟨by rw [hv, J]; rfl, h.load⟩, h.store, h.hat, h.rows, ⟨J, rfl⟩, h.keys, h.load⟩
theorem written_spec [Ext] {W w} (h : IsLoaded L l) (hw : IsWrite W w) : L.written W ⦃ r => outcome id r.1 = (l.written w).1 ∧ IsLoaded r.2 (l.written w).2 ⦄ := by
  obtain ⟨v, n⟩ := W
  obtain ⟨w1, w2⟩ := hw
  have o := h.marks.2
  have same (b) (e : L.owed = b) : IsLoaded { L with owed := b } l := by subst e; exact h
  unfold store.Loaded.written Loaded.written
  cases e : L.owed
  · rw [if_neg (c := l.owed ∧ _) (by simp [← o, e])]
    simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    show (do let r ← error.check .State false; _) ⦃ _ ⦄
    simp only [check_eq, Bool.false_eq_true, if_false, bind_tc_ok, branch_err, residual, spec_ok]
    exact ⟨rfl, same _ e⟩
  simp only [if_true, ext.Load.same, bind_tc_ok]
  refine spec_bind (show _ ⦃ x => x = (true, (v, n), decide (n.id = L.load.id)) ⦄ from (spec_ok _).2 rfl) ?_
  rintro _ rfl
  show (do let r ← error.check .State (decide (n.id = L.load.id)); _) ⦃ _ ⦄
  refine test_then _ _ (w.load = l.load) (by simp [← w2, h.load]) _ _ (fun y => ?_) fun n => by
    rw [if_neg fun c => n c.2.1]; simp only [residual, bind_tc_ok, spec_ok]; exact ⟨rfl, same _ e⟩
  simp only [zero_deref, bind_tc_ok]
  step with record_spec h.store L.marks as ⟨r, hr⟩
  refine spec_bind (same_spec r.deref v.deref) fun b hb => ?_
  refine test_then _ _ (w.bytes = l.store.record l.marks) (by rw [hb, ← w1, ← h.marks.1, ← hr, bytes_inj]; simp [eq_comm]) _ _ (fun z => ?_) fun n => by
    rw [if_neg fun c => n c.2.2]; simp only [residual, bind_tc_ok, spec_ok]; exact ⟨rfl, same _ e⟩
  rw [if_pos ⟨o ▸ e, y, z⟩]
  step as ⟨i, hi⟩
  exact ⟨rfl, h.store, h.hat, h.rows, ⟨hi ▸ h.marks.1, rfl⟩, h.keys, h.load⟩
theorem toward_spec (j : Usize) (h : IsLoaded L l) (hj : j.val < l.store.n) (ne : j.val ≠ l.store.party) : L.toward j ⦃ r =>
    ∃ p ∈ l.store.provers[l.place j.val]?, ∃ v ∈ l.store.verifiers[l.place j.val]?, Trees.IsProver r.1 p ∧ Trees.IsVerifier r.2 v ⦄ := by
  have := provers_length h; have lt := h.place_lt hj ne; have := h.store.fine.partners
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
  exact ⟨_, List.getElem?_eq_getElem (by omega), _, List.getElem?_eq_getElem (by omega), by rw [hp]; exact h.store.provers.get (i := k.val) (by omega) (by omega),
    by rw [hv]; exact h.store.verifiers.get (i := k.val) (by omega) (by omega)⟩
theorem serves_spec [Ext] [Streams.Laws] {m μ} (h : IsLoaded L l) (hm : IsMember m μ) : L.serves m ⦃ b => b = true ↔ l.keys = μ.digest ⦄ := by
  unfold store.Loaded.serves
  have all (a : Std.Array U8 32#usize) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
  simp only [zero_deref, all, bind_tc_ok]
  step with Streams.digest_spec hm as ⟨z, hz⟩
  refine spec_mono (same_spec _ _) fun b hb => ?_
  rw [hb, ← h.keys, ← hz, bytes_inj]; simp

theorem claim : Claim := fun {_} {_} =>
  { «name» := fun h => (spec_ok _).2 h.store.strings.2.1, form := fun h => (spec_ok _).2 h.store.form, marked := marked_spec
    loadName := fun h => (spec_ok _).2 h.load, serves := serves_spec, admits := admits_spec, mark := mark_spec, written := written_spec
    toward := toward_spec, bytes := fun {W _} h => by obtain ⟨v, n⟩ := W; exact (spec_ok _).2 (by simpa using h.1) }

theorem fold_bit (j) : ∀ (Z : List (ℕ × Bool)) (m : ℕ), (Z.foldl (fun m (j, x) => if x then m ||| 2 ^ j else m) m).testBit j ↔ m.testBit j ∨ (j, true) ∈ Z
  | [], m => by simp
  | (i, x) :: Z, m => by
    rw [List.foldl_cons, fold_bit j Z]
    cases x
    · simp
    · simp only [if_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, Prod.mk.injEq, and_true, or_assoc, eq_comm (a := j)]
theorem marks : Marks := fun l => ⟨fun _ _ j => fold_bit j _ _, fun _ _ _ _ h => (Loaded.admits_ok.1 h).2.1 rfl,
  fun w => by unfold Loaded.written; split <;> rfl, fun _ _ => Loaded.admits_ok⟩
end Refine.GlazeLasting.Store
