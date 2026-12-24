import Refine.Ogive.Proof.Bytes
import Refine.Ogive.Statement.Check
import Refine.Nunatak.Proof.Check.All
import Refine.Nunatak.Proof.CheckGf
/-! # Digests, coins and pairs of the check -/
noncomputable section
namespace Refine.Ogive.Pooling
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
open Refine.Nunatak (GF gfOf gf fieldBytes fieldAt)
open Refine.Nunatak.Check (gfReading Coins Agrees WrongCoin tab drawn place Plenty)
open _root_.Nunatak.Engine.Check (IsNode count)
variable [X : ogive.Ext] {φ : Fns}

abbrev gfi := nunatak.field.Gf256.Insts.NunatakFieldFieldU8
theorem gf_proves : Refine.Nunatak.Check.Proves gfReading (gfi) := Refine.Nunatak.Check.checks _ _ Refine.Nunatak.Check.gf_laws.1
omit X in
theorem full_index {N : Usize} (a : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
theorem levels_eq : nunatak.params.LEVELS.val = 5 := by unfold nunatak.params.LEVELS; rfl
@[step] theorem chain_spec : prove.CHAIN ⦃ n => n.val = 384 ⦄ := by
  have := levels_eq; have := usize_big
  unfold prove.CHAIN
  step*
theorem pair_eq : prove.PAIR.val = 96 := by unfold prove.PAIR; rfl
theorem mac_eq : making.MAC.val = 32 := by unfold making.MAC; rfl
/-- The tables and the draws of the check's tie are those of the statement. -/
theorem tab_eq (l : List U8) : tab gfReading l = table (bytes l) := by
  funext i
  simp only [tab, table, bytes, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl
theorem place_eq (x : Stream) (p : ℕ) : place gfReading x 0 p = 32 * p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [place, ih]; rfl
theorem drawn_eq (x : Stream) : drawn gfReading x 0 = draws x := by
  funext p
  rw [drawn, place_eq]; rfl
theorem plenty (x : Stream) (i n : ℕ) : Plenty gfReading x i n := fun _ => trivial
theorem draws_eq (x : Stream) (p : ℕ) : draws x p = gfOf (number (read x (32 * p) 32)) := by
  rw [draws, fieldAt, List.drop_zero, List.take_of_length_le (by simp)]
theorem draw_lt (x : Stream) (a : ℕ) : number (read x a 32) < 2 ^ 256 := by simpa using number_lt (read x a 32)
theorem first_point {x : Stream} (h : ∃ m, 2 ^ 16 ≤ number (read x (32 * m) 32)) :
    FirstPoint x (sInf {m | 2 ^ 16 ≤ number (read x (32 * m) 32)}) :=
  by
  generalize e : {m | 2 ^ 16 ≤ number (read x (32 * m) 32)} = S
  have k (m : ℕ) : m ∈ S ↔ 2 ^ 16 ≤ number (read x (32 * m) 32) := by rw [← e, Set.mem_setOf_eq]
  exact ⟨(k _).1 (Nat.sInf_mem (h.imp fun m => (k m).2)), fun j hj => not_le.1 fun g => Nat.notMem_of_lt_sInf hj ((k j).2 g)⟩
/-- Four words of a stream name its draw. -/
theorem gf_words {a : nunatak.field.Gf256} {x : Stream} {m : ℕ} (h : nats a.val = fourWords x m) : gf a = draws x m := by
  have n : (read x (32 * m) 32).length = 32 := read_length ..
  have p (i k : ℕ) (hi : i + k ≤ 32) : ((read x (32 * m) 32).drop i).take k = read x (32 * m + i) k := part_read x _ _ i k hi
  rw [draws_eq, gf, h, Refine.Nunatak.Gf.number_split (read x (32 * m) 32) 8 (by omega),
    Refine.Nunatak.Gf.number_split ((read x (32 * m) 32).drop 8) 8 (by simp), List.drop_drop,
    Refine.Nunatak.Gf.number_split ((read x (32 * m) 32).drop (8 + 8)) 8 (by simp), List.drop_drop,
    ← List.take_of_length_le (l := (read x (32 * m) 32).drop (8 + 8 + 8)) (i := 8) (by simp), p 8 8 (by omega), p _ 8 (by omega),
    p _ 8 (by omega), ← List.drop_zero (l := read x (32 * m) 32), p 0 8 (by omega)]
  simp [fourWords, upTo, List.range_succ, Nat.ofDigits]
theorem coinOn_free {x : Stream} (hE : Ends x) : ¬ IsNode gfOf (coinOn x) := by
  rintro ⟨k, hk, e⟩
  have := (first_point hE).1
  rw [coinOn, draws_eq] at e
  have := Refine.Nunatak.gfOf_inj (by omega) (draw_lt _ _) e
  omega
@[simp] theorem fieldBytes_length (y : GF) : (fieldBytes y).length = 32 := by simp [fieldBytes]
@[simp] theorem pairBytes_length (x last) : (pairBytes x last).length = 96 := by simp [pairBytes]
@[simp] theorem proofDigest_length (pid P G n b) : (proofDigest φ pid P G n b).length = 64 := by simp [proofDigest]
/-- The coins of a proof on the digests chain, with the draws u0 and v0. -/
def coinsOf (φ : Fns) (pid : Bytes) (P : ℕ) (chain : Bytes) (u0 v0 : GF) : Coins gfReading :=
  ⟨weightsOf φ pid P chain, pointsOf φ pid P chain, u0, v0⟩

@[step] theorem pair_bytes_spec (a b last : nunatak.field.Gf256) :
    prove.pair_bytes (a, b) last ⦃ r => bytes r.val = pairBytes (gf a, gf b) (gf last) ⦄ := by
  have := pair_eq
  have w (y : nunatak.field.Gf256) (o : Slice U8) (h : o.val.length = 32) : nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes y o ⦃ r =>
      bytes r.val = fieldBytes (gf y) ∧ r.val.length = 32 ⦄ := spec_mono (Refine.Nunatak.Gf.gf_to_bytes_spec y o h) fun r e => by
    rw [fieldBytes, Refine.Nunatak.Gf.gfCode_gf, ← bytes_length, e]; simp
  unfold prove.pair_bytes
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨_, lv⟩ => ?_
  replace lv : v.val.length = 96 := by have : v.val.length = prove.PAIR.val := lv; omega
  simp only [wiped_new, bind_tc_ok, uncurry_apply_pair]
  step as ⟨s1, k1, a1, b1, c1⟩
  refine spec_bind (w a s1 (by scalar_tac)) fun t1 e1 => ?_
  have l1 : (k1 t1).val.length = 96 := by rw [c1]; simp [lv]
  step as ⟨s2, k2, a2, b2, c2⟩
  refine spec_bind (w b s2 (by scalar_tac)) fun t2 e2 => ?_
  have l2 : (k2 t2).val.length = 96 := by rw [c2]; simp [l1]
  step as ⟨s3, k3, a3, b3, c3⟩
  refine spec_bind (w last s3 (by scalar_tac)) fun t3 e3 => (spec_ok _).2 ?_
  rw [pairBytes, ← e1.1, ← e2.1, ← e3.1, ← bytes_append, ← bytes_append, c3, c2, show ((k1 t1).setSlice! 32 t2.val).val = (k1 t1).val.setSlice! 32 t2.val by simp [alloc.vec.Vec.setSlice!]; rfl, c1]
  congr 1
  simp [List.setSlice!, e1.2, e2.2, e3.2, lv, List.take_append, List.take_of_length_le e1.2.le, List.take_of_length_le e2.2.le,
    List.take_of_length_le e3.2.le, List.drop_append, List.take_of_length_le (e1.2.le.trans (show 32 ≤ 64 by decide))]
theorem element_spec (b : Slice U8) (i : Usize) (h : i.val + 32 ≤ b.length) : prove.element b i ⦃ y => gf y = fieldAt (bytes b.val) i.val ⦄ := by
  unfold prove.element
  step as ⟨j, ej⟩
  step as ⟨s, es, ls⟩
  refine spec_bind (Refine.Nunatak.Gf.gf_from_bytes_spec s (by scalar_tac)) ?_
  rintro _ ⟨y, rfl, e⟩
  refine (spec_ok _).2 ?_
  rw [Refine.Nunatak.Check.gf_of, e, es, slice_part, bytes_part, ej, Nat.add_sub_cancel_left]; rfl
@[step] theorem accepts_spec (a b : Slice U8) (ha : a.length = 96) (hb : b.length = 96) :
    prove.accepts a b ⦃ r => r = decide (Accepts (bytes a.val) (bytes b.val)) ⦄ := by
  unfold prove.accepts
  refine spec_bind (element_spec a _ (by scalar_tac)) fun g0 e0 => spec_bind (element_spec b _ (by scalar_tac)) fun g1 e1 =>
    spec_bind (element_spec a _ (by scalar_tac)) fun g2 e2 => spec_bind (element_spec b _ (by scalar_tac)) fun g3 e3 =>
    spec_bind (gf_proves.accept g0 g1 g2 g3 trivial trivial trivial trivial) fun t ht => ?_
  step as ⟨u, eu, _⟩
  step as ⟨v, ev, _⟩
  refine spec_bind (same_spec _ _) fun c ec => ?_
  have k : t = .Ok () ↔ Nunatak.Engine.Check.test (fieldAt (bytes a.val) 0, fieldAt (bytes a.val) 32)
      (fieldAt (bytes b.val) 0, fieldAt (bytes b.val) 32) := by
    rw [ht.1]; show Nunatak.Engine.Check.test (gf g0, gf g2) (gf g1, gf g3) ↔ _
    rw [e0, e1, e2, e3]; rfl
  rw [ec, eu, ev, bytes_drop, bytes_drop, Accepts, ← k]
  cases t <;> simp [core.result.Result.is_ok]

variable (hX : Computes φ) (pid : Array U8 64#usize) (P : U16)
include hX
theorem digest_spec {x : link.Link} {G : Link} (h : IsLink x G) (b : Slice U8) (chain : alloc.vec.Vec U8) {n : ℕ}
    (hn : chain.val.length = 64 * n) (h6 : n ≤ 5) :
    prove.digest x pid P b chain ⦃ r => bytes r.val = bytes chain.val ++ proofDigest φ (bytes pid.val) P.val G n (bytes b.val) ⦄ := by
  have := usize_big
  unfold prove.digest
  simp only [lift, full_index, bind_tc_ok]
  refine spec_bind (stream_lit hX h "pool/salt") fun _ f => spec_bind (word_spec hX f _) fun _ f => spec_bind (secret_spec hX f _) fun salt es =>
    spec_bind (h_lit hX _ "proof") fun _ f => spec_bind (part_spec hX f _) fun _ f => spec_bind (word_spec hX f _) fun _ f => ?_
  step as ⟨i, ei⟩
  have ei : (UScalar.cast .U16 i).val = n := by
    rw [UScalar.cast_val_eq, show i.val = n by scalar_tac]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  refine spec_bind (word_spec hX f _) fun _ f => spec_bind (part_spec hX f _) fun _ f => spec_bind (part_spec hX f _) fun _ f =>
    spec_bind (secret_spec hX f _) fun w ew => spec_mono (extend_spec _ _ (by simp; omega)) fun r er => ?_
  rw [er, bytes_append, to_slice_val, ew, to_slice_val, to_slice_val, es, ei]; rfl
theorem with_first_spec {x : link.Link} {G : Link} (h : IsLink x G) :
    prove.with_first x P ⦃ s => Gives s (G.flow φ "pool/first" [le 2 P.val]) 0 ⦄ := by
  unfold prove.with_first
  simp only [lift, bind_tc_ok]
  exact spec_bind (stream_lit hX h "pool/first") fun _ f => spec_bind (word_spec hX f _) fun _ f => open_spec hX f
theorem with_second_spec {x : link.Link} {G : Link} (h : IsLink x G) :
    prove.with_second x P ⦃ s => Gives s (G.flow φ "pool/second" [le 2 P.val]) 0 ⦄ := by
  unfold prove.with_second
  simp only [lift, bind_tc_ok]
  exact spec_bind (stream_lit hX h "pool/second") fun _ f => spec_bind (word_spec hX f _) fun _ f => open_spec hX f
theorem coins_spec (chain : Slice U8) (n : Usize) (hn : 64 * (n.val + 1) ≤ chain.length) :
    prove.coins pid P chain n ⦃ s => Gives s (coinFlow φ (bytes pid.val) P.val (bytes chain.val) n.val) 0 ⦄ := by
  unfold prove.coins
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_lit hX _ "coin") fun _ f => spec_bind (part_spec hX f _) fun _ f => spec_bind (word_spec hX f _) fun _ f => ?_
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  step as ⟨c, ec, _⟩
  refine spec_bind (part_spec hX f _) fun _ f => spec_mono (open_spec hX f) fun s e => ?_
  have ec : bytes c.val = (bytes chain.val).take (64 * (n.val + 1)) := by rw [ec, ← bytes_take, ej, ei]; simp
  rwa [ec, to_slice_val] at e
theorem point_spec (chain : Slice U8) (n : Usize) (hE : Ends (coinFlow φ (bytes pid.val) P.val (bytes chain.val) n.val))
    (hn : 64 * (n.val + 1) ≤ chain.length) :
    prove.point pid P chain n ⦃ r => gf r = coinOn (coinFlow φ (bytes pid.val) P.val (bytes chain.val) n.val) ⦄ := by
  unfold prove.point
  refine spec_bind (coins_spec hX pid P chain n hn) fun s hs => ?_
  rw [show nunatak.field.Gf256.Insts.NunatakFieldFieldU8.coin s = nunatak.hash.coin_words s from Refine.Nunatak.Check.gf_laws.2.1 s]
  refine spec_bind (hX.point s _ _ hs (first_point hE)) ?_
  rintro ⟨a, s'⟩ e
  exact (spec_ok _).2 (gf_words e)
/-- Coin number n on the digests so far agrees with the coins of each longer list of digests, and the level takes it. -/
theorem coin_spec (chain : Slice U8) (n : Usize) (hn : 64 * (n.val + 1) ≤ chain.length) (h5 : n.val < 5)
    {full : Bytes} (hf : full.take (64 * (n.val + 1)) = (bytes chain.val).take (64 * (n.val + 1)))
    (hE : 1 ≤ n.val → Ends (coinFlow φ (bytes pid.val) P.val full n.val)) (u0 v0 : GF) {rels : ℕ}
    (hr : rels ≤ 2 ^ 24) : prove.coin pid P chain n ⦃ c =>
      Agrees gfReading gfi (coinsOf φ (bytes pid.val) P.val full u0 v0) rels n.val c ∧ ¬ WrongCoin gfReading n.val c ⦄ := by
  unfold prove.coin
  split
  · rename_i k
    have k : 0 < n.val := by scalar_tac
    replace hE : Ends (coinFlow φ (bytes pid.val) P.val (bytes chain.val) n.val) := by have := hE k; rwa [coinFlow, hf] at this
    refine spec_bind (point_spec hX pid P chain n hE hn) fun g e => (spec_ok _).2 ⟨fun _ _ => ⟨trivial, ?_⟩, ?_⟩
    · show gf g = coinOn (coinFlow φ _ _ full (n.val - 1 + 1))
      rw [e, Nat.sub_add_cancel k, coinFlow, coinFlow, hf]
    · rintro (z | z)
      · omega
      · exact coinOn_free hE (e ▸ (show IsNode gfOf (gf g) from z))
  · rename_i k
    have k : n.val = 0 := by scalar_tac
    rw [k] at hn hf ⊢
    refine spec_bind (coins_spec hX pid P chain 0#usize hn) fun s hs => ?_
    simp only [lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Refine.Mldsa.squeeze_spec s _ hs) ?_
    rintro ⟨s', y⟩ ⟨ly, ey, -⟩
    refine spec_bind (cut_spec _ _ _ hn) fun w ew => (spec_ok _).2 ⟨fun _ m hm => ?_, fun z => z rfl⟩
    obtain ⟨v, e, hv⟩ := spec_imp_exists (hX.weights ((Array.repeat 64#usize 0#u8).from_slice y) w m (hm ▸ hr))
    show gfi.oracle_weights _ w m ⦃ v => Refine.Nunatak.Check.Held gfReading v.val rels (weightsOf φ _ _ full) ⦄
    rw [Refine.Nunatak.Check.gf_laws.2.2.2.2 _ _ _ v e]
    have l : v.val.length = rels := by simpa [hm] using congrArg List.length hv
    refine (spec_ok _).2 ⟨l, fun _ _ => trivial, fun j hj => ?_⟩
    have g := congrArg (·[j]!) hv
    simp only [upTo_get _ (hm ▸ hj : j < m.val)] at g
    rw [Array.from_slice_val _ _ (by simpa using ly), ey, ew] at g
    have b : j < v.val.length := by omega
    rw [weightsOf, coinFlow, show full.take 64 = (bytes chain.val).take 64 from hf]
    refine Eq.trans ?_ (gf_words (a := v.val[j]) (by simpa [b, coinFlow, part] using g))
    simp [Refine.Nunatak.Check.rd, b]; rfl
end Refine.Ogive.Pooling
