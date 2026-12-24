import Refine.GlazeKeygen.Proof.Lib.Pack
/-! # Hashes and memory -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)


open Refine.Pingo (run_bind run_take run_orElse run_need run_pure getBits putBits getBits_iff getBits_some branch_ok branch_err residual_err)
open Refine.Pingo.Sto (cell cell_set uget umut sget grid_spec Q_val)
open ControlFlow

theorem signed_flat {T : Type} (l : List T) (f : T → List ℤ) :
    Glaze.Listed.signed 4 (l.flatMap f) = l.flatMap fun a => Glaze.Listed.signed 4 (f a) := List.flatMap_assoc ..
theorem slice_flat {ι α : Type} (f : ι → List α) (n : ℕ) : ∀ (l : List ι) (i : ℕ) (h : i < l.length), (∀ a ∈ l, (f a).length = n) →
    ((l.flatMap f).drop (n * i)).take n = f l[i]
  | a :: l, 0, _, e => by simp [List.take_left' (e a (by simp))]
  | a :: l, i + 1, h, e => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (e a (by simp))]
    exact slice_flat f n l i (by simpa using h) fun b hb => e b (by simp [hb])
theorem flat_drop {ι α : Type} (f : ι → List α) (n : ℕ) (e : ∀ a, (f a).length = n) : ∀ (l : List ι) (i : ℕ),
    (l.drop i).flatMap f = (l.flatMap f).drop (n * i)
  | _, 0 => by simp
  | [], _ + 1 => by simp
  | a :: l, i + 1 => by
    rw [List.drop_succ_cons, List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (e a), flat_drop f n e l i]
theorem flat_take {ι α : Type} (f : ι → List α) (n : ℕ) (e : ∀ a, (f a).length = n) : ∀ (l : List ι) (i : ℕ),
    (l.take i).flatMap f = (l.flatMap f).take (n * i)
  | _, 0 => by simp
  | [], _ + 1 => by simp
  | a :: l, i + 1 => by
    rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← e a, List.take_length_add_append, e a,
      flat_take f n e l i]
theorem signed_bmod (l : List ℕ) (f : ℕ → ℤ) : Glaze.Listed.signed 4 (l.map fun e => (f e).bmod (2 ^ 32)) = Glaze.Listed.signed 4 (l.map f) := by
  simp only [Glaze.Listed.signed, List.flatMap_map]
  refine List.flatMap_congr fun e _ => ?_
  rw [show ((2 : ℤ) ^ (8 * 4)) = ((2 ^ 32 : ℕ) : ℤ) by norm_num, Int.bmod_emod]
theorem others_length {k : Held} (hi : k.i < k.c.N) : (k.others ++ [k.i]).length = k.c.N := by
  have : k.others = (range k.c.N).erase k.i := by
    rw [List.nodup_range.erase_eq_filter, Held.others]; exact List.filter_congr fun a _ => by by_cases e : a = k.i <;> simp [e]
  rw [List.length_append, this, List.length_erase_of_mem (List.mem_range.2 hi)]; simp; omega
variable [pingo.Keys]

theorem absorb_spec {l} (x : Slice (Slice U8)) (n : ℕ) : ∀ (y) (i : Usize) (M), i.val + n = x.val.length → Hx y l M →
    glaze_keygen.absorb y x i ⦃ z => Hx z l (M ++ ((x.val.map (bytes ·.val)).drop i.val).flatten) ⦄ := by
  induction n with
  | zero =>
    intro y i ps hi h
    rw [glaze_keygen.absorb, if_neg (by scalar_tac), List.drop_eq_nil_of_le (by simp; omega)]
    simpa using h
  | succ n ih =>
    intro y i ps hi h
    have hlt : i.val < x.val.length := by omega
    rw [glaze_keygen.absorb, if_pos (by scalar_tac)]
    step as ⟨s, hs⟩
    step
    step with Mldsa.absorb_spec y s h.2 as ⟨y1, h1⟩
    step as ⟨j, hj⟩
    refine spec_mono (ih y1 j _ (by omega) ⟨h.1, by rw [List.append_assoc] at h1; exact h1⟩) fun z hz => ?_
    rw [List.drop_eq_getElem_cons (by simpa using hlt)]
    simpa [hs, hj] using hz
theorem hash_spec (l : String) (s : Str) (hs : Pingo.Named s l) (x : Slice (Slice U8)) : glaze_keygen.hash s x ⦃ z => Hx z l (x.val.map (bytes ·.val)).flatten ⦄ := by
  obtain ⟨hs, h1, h2⟩ := hs
  have key (t : Slice U8) (hs : bytes t.val = label l) : (do let y ← mldsa.keccak.Xof.labelled t; glaze_keygen.absorb y x 0#usize) ⦃ z =>
      Hx z l (x.val.map (bytes ·.val)).flatten ⦄ := by
    have : t.val.length = (label l).length := by rw [← hs, bytes_length]
    refine spec_bind (Mldsa.labelled_spec t (fun e => h1 (by rw [← hs, e]; rfl)) (by omega)) fun y hy => ?_
    simpa using absorb_spec (l := l) x x.val.length y 0#usize [] (by simp) ⟨h1, by simpa [hs] using hy⟩
  exact spec_bind (Pₘ := fun t : Slice U8 => t = s) ((spec_ok _).2 rfl) fun t e => key t (e ▸ hs)
omit [pingo.Keys] in
theorem labels (l : String) (h : l ∈ ["class", "description", "run", "draw", "coin", "pad", "tag", "view", "root", "same", "toss", "piece", "noise",
    "centre", "mask", "commit", "agree", "list", "id", "pair", "drawn", "guard", "store", "own"].map ("glaze/key-" ++ ·) ++
    ["glaze/enrol-identity", "glaze/enrol-kem"]) : Pingo.Named (Rust.toStr l) l := by
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem secret_spec {x l M} (h : Hx x l M) (N : Usize) : glaze_keygen.secret N x ⦃ y => bytes y.val.val = hashed l M N.val ⦄ :=
  Pingo.Kg.secret_spec h N
theorem number_spec (i : Usize) : glaze_keygen.number i ⦃ r => bytes r.val = two i.val ⦄ := Pingo.number_spec i
theorem named_spec (w : U32) : glaze_keygen.named w ⦃ r => bytes r.val = le 8 w.val ⦄ := by
  simp only [glaze_keygen.named, lift, bind_tc_ok, spec_ok, u64_to_le]
  congr 1
theorem same_spec (a b : Slice U8) (h : a.length = b.length) : glaze_keygen.same a b ⦃ r => (r = true ↔ bytes a.val = bytes b.val) ⦄ := by
  unfold glaze_keygen.same same_loop
  have : loop (fun (x : Span × U8) => same_loop.body a b x.1 x.2) (⟨0#usize, a.len⟩, 0#u8) ⦃ d => (d = 0#u8 ↔ a.val = b.val) ⦄ := by
    refine index_loop _ (fun k d => (d = 0#u8 ↔ ∀ i < k, a.val[i]? = b.val[i]?)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' d hi e q
      simp only [same_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      have hi' : i.val < a.val.length := by simpa using hi
      have hb : i.val < b.val.length := by simp at h; omega
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [Nat.forall_lt_succ_right, ← q, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hb, ← hx, ← hy, Option.some_inj]
      have u (p q : U8) : p = q ↔ p.bv = q.bv := ⟨congrArg _, fun e => by cases p; cases q; cases e; rfl⟩
      rw [u, u d, u x]
      exact BitVec.or_eq_zero_iff.trans (and_congr_right' BitVec.xor_eq_zero_iff)
    · rintro it it' d e q
      simp only [same_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, q.trans ⟨fun c => List.ext_getElem? fun i => ?_, fun c i _ => by rw [c]⟩⟩
      by_cases g : i < a.val.length
      · exact c i (by simpa using g)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp at h; omega)]
  step with this as ⟨d, hd⟩
  simp [ct.open, core.hint.black_box, hd, bytes_inj]
theorem space_spec (T : Type) (n : Usize) : glaze_keygen.space T n ⦃ r => ∃ v, r = .Ok v ∧ v.val = [] ⦄ := by
  simp [glaze_keygen.space, alloc.vec.Vec.try_reserve_exact, core.result.Result.is_ok]
theorem space_eq (T : Type) (n : Usize) : glaze_keygen.space T n = ok (.Ok (alloc.vec.Vec.new T)) := by
  simp [glaze_keygen.space, alloc.vec.Vec.try_reserve_exact, core.result.Result.is_ok]
theorem room_spec {T : Type} (c : core.clone.Clone T) (z) (n : Usize) (x : T) (h : c.clone x = ok x) :
    glaze_keygen.room c z n x ⦃ r => ∃ v, r = .Ok v ∧ v.val.val = .replicate n.val x ⦄ := by
  unfold glaze_keygen.room
  refine spec_bind (space_spec T n) ?_
  rintro _ ⟨v, rfl, hv⟩
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.new]
  step with alloc.vec.Vec.resize_spec c _ n x h as ⟨w, hw⟩
  exact ⟨_, rfl, by simpa [List.resize, hv] using hw⟩
theorem word_bytes (x : I32) : bytes (core.num.U32.to_le_bytes (IScalar.hcast .U32 x)).val = Glaze.Listed.signed 4 [x.val] := by
  rw [u32_to_le, Glaze.Listed.signed, List.flatMap_singleton]
  congr 1
theorem row_bytes (s : Slice Short) (j : Usize) (hj : j.val < s.length) (b) : absorb_sums_loop0_loop0 ⟨0#usize, 256#usize⟩ s b j ⦃ y =>
    bytes y.val.val = Glaze.Listed.signed 4 (ints (s.val[j.val]!).val) ⦄ := by
  unfold absorb_sums_loop0_loop0
  have l : (ints (s.val[j.val]!).val).length = 256 := by simp
  refine index_loop _ (fun c (y : Z (Std.Array U8 1024#usize)) => (bytes y.val.val).take (4 * c) =
    Glaze.Listed.signed 4 ((ints (s.val[j.val]!).val).take c)) _ _ _ _ (by simp) (by simp [Glaze.Listed.signed]) ?_ ?_
  · rintro c it it' y hc e p
    have hc : c.val < 256 := hc
    simp only [absorb_sums_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    step as ⟨d, hd⟩
    step as ⟨t, back, h1, h2, h3⟩
    step with sget s j hj as ⟨r, hr⟩
    step with Pingo.Sto.aget r c hc as ⟨x, hx⟩
    step as ⟨t2, e2⟩
    refine ⟨_, rfl, ?_⟩
    have ln : y.val.val.length = 1024 := by simp
    have l2 : t2.val.length = 4 := by rw [e2]; simp
    rw [h3, List.setSlice!]; simp only [l2, ln]
    rw [min_eq_left (by omega), List.take_of_length_le l2.le, bytes_append, bytes_append, List.take_append_of_le_length (by simp; omega),
      List.take_of_length_le (by simp; omega), bytes_take, ha, p, e2, to_slice_val, word_bytes, List.take_add_one, hx, hr,
      List.getElem?_eq_getElem (by omega)]
    simp [Glaze.Listed.signed, ints, getElem!_pos, hc]
  · rintro it it' y e p
    simp only [absorb_sums_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at p
theorem absorb_sums_spec {x l M} (h : Hx x l M) (s : Slice Short) :
    glaze_keygen.absorb_sums x s ⦃ y => Hx y l (M ++ Glaze.Listed.signed 4 (s.val.flatMap (ints ·.val))) ⦄ := by
  unfold glaze_keygen.absorb_sums absorb_sums_loop0
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine index_loop _ (fun j (y : mldsa.keccak.Xof × Z (Std.Array U8 1024#usize)) =>
    Hx y.1 l (M ++ Glaze.Listed.signed 4 ((s.val.take j).flatMap (ints ·.val)))) _ _ _ _ (by simp) (by simpa [Glaze.Listed.signed] using h) ?_ ?_
  · rintro j it it' ⟨y, b⟩ hj e p
    have hj : j.val < s.val.length := by simpa using hj
    simp only [absorb_sums_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Pingo.Nm.full_index]
    step with row_bytes s j hj b as ⟨b', hb⟩
    step with Mldsa.absorb_spec y _ p.2 as ⟨y1, h1⟩
    refine ⟨_, rfl, p.1, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hj, ← getElem!_pos s.val]
    simpa [Glaze.Listed.signed, hb] using h1
  · rintro it it' ⟨y, b⟩ e p
    simp only [absorb_sums_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using p⟩
omit [pingo.Keys] in
theorem totals_words {t k} (h : IsTotals t k) (hi : k.i < k.c.N) : t.common.val.length = k.c.N * k.c.polys ∧ ∀ x < k.c.N,
    Glaze.Listed.signed 4 (((t.common.val.val.drop (x * k.c.polys)).take k.c.polys).flatMap (ints ·.val)) = k.c.words (k.common (k.others ++ [k.i])[x]!) := by
  have l := others_length hi
  have e (a : Short) : (ints a.val).length = 256 := by simp
  refine ⟨?_, fun x hx => ?_⟩
  · have := congrArg List.length h.2
    rw [Pingo.Sto.flat_len _ _ 256 e, Pingo.Sto.flat_len _ _ (256 * k.c.polys) (by simp), l] at this
    have : t.common.val.val.length * 256 = k.c.N * k.c.polys * 256 := by rw [this]; ring
    simpa using this
  · rw [flat_take _ 256 e, flat_drop _ 256 e, h.2, show 256 * (x * k.c.polys) = 256 * k.c.polys * x by ring,
      slice_flat _ _ _ x (by omega) (by simp), signed_bmod, Class.words, getElem!_pos _ x (by omega)]
theorem drawn_spec {t k} (h : IsTotals t k) (hi : k.i < k.c.N) (salt : Digest) (hs : bytes salt.val = k.salt) (i : Usize) (e : i.val = k.i)
    (s : Slice Short) (ht : s.val = t.common.val.val) : glaze_keygen.drawn salt i s ⦃ r => bytes r.val.val = k.drawn ⦄ := by
  unfold glaze_keygen.drawn
  simp only [lift, bind_tc_ok]
  step with number_spec i as ⟨a, ha⟩
  refine spec_bind (hash_spec "glaze/key-drawn" _ (labels _ (by decide)) _) fun x hx => ?_
  step with absorb_sums_spec hx s as ⟨y, hy⟩
  refine spec_mono (secret_spec hy _) fun r hr => ?_
  rw [hr, Held.drawn, ht, h.2, signed_flat]
  simp only [signed_bmod]
  simp [ha, hs, e, Class.words]
theorem kid_spec (b : Slice U8) : store.kid b ⦃ r => bytes r.val = kidOf (bytes b.val) ⦄ := by
  unfold store.kid
  simp only [lift, bind_tc_ok]
  refine spec_bind (hash_spec "glaze/key-id" _ (labels _ (by decide)) _) fun x hx => ?_
  simpa [kidOf] using Pingo.Kg.digest64_spec hx
theorem tag_spec (kid : Digest) (i : Usize) (b : Slice U8) : store.tag kid i b ⦃ r => bytes r.val.val = tagOf (bytes kid.val) i.val (bytes b.val) ⦄ := by
  unfold store.tag
  simp only [lift, bind_tc_ok]
  step with number_spec i as ⟨a, ha⟩
  refine spec_bind (hash_spec "glaze/key-store" _ (labels _ (by decide)) _) fun x hx => ?_
  refine spec_mono (secret_spec hx _) fun r hr => ?_
  simpa [tagOf, ha] using hr
theorem certifies_spec (kid : Digest) (j : Usize) : store.certifies kid j ⦃ r => text r = bytes kid.val ++ two j.val ⦄ := by
  unfold store.certifies
  simp only [lift, bind_tc_ok]
  step as ⟨v, hv⟩
  step with number_spec j as ⟨a, ha⟩
  step as ⟨w, hw⟩
  rw [text, hw, hv, bytes_append]; simp [ha]
theorem context_eq : bytes store.CONTEXT.val = context := by unfold store.CONTEXT; decide +kernel

end Refine.GlazeKeygen
