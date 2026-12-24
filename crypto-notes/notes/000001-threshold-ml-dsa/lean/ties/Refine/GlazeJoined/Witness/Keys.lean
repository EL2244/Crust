import Refine.GlazeJoined.Statement.KeysMet
import Refine.GlazeJoined.Witness.Constant
import Refine.GlazeJoined.Witness.Met
import Refine.GlazeJoined.Proof.Keys.Pieces
/-! # An entry that loads at each row, and members that entries takes -/
instance (p s i) : Decidable (Refine.GlazeJoined.Apart p s i) := by unfold Refine.GlazeJoined.Apart; dsimp only; infer_instance
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze (ip_get ip_get! small_iff)
open Glaze.Nonce (Wide)
open Glaze.Play.Steps (fn fn_ext Bd of_near)
open glaze.dealer (Member)
open Zero (word)
variable {r : rows.Row} {f : rows.Follows}

/-- The variance of a rest, from the columns of a row. -/
def spread (x g : List ℤ) : ℤ := if 0 < g[0]! then g[1]! else match (x[4]!).toNat, (x[5]!).toNat, (x[6]!).toNat with
  | 7, 10, 7 => 1856 | 13, 19, 13 => 2246 | 13, 19, 19 => 389 | 17, 25, 17 => 2402 | 17, 25, 25 => 353 | _, _, _ => 1000
def Serving (x g : List ℤ) : Prop := let ρ := (shown x).1; let D : ℤ := ((Icc 1 ((x[5]!).toNat - (x[4]!).toNat + 1)).lcm id : ℕ)
  let size (w : ℤ) := ((128 * w ^ 2 * spread x g / 10 ^ 9).sqrt + 1) * D; let a := size x[2]!; let b := size x[3]!
  Passing ρ a b D ∧ (256 * ρ.l * (x[2]! * D) ^ 2 * spread x g / 10 ^ 9 / 2 ≤ ρ.l * a ^ 2 ∧ 256 * ρ.k * (x[3]! * D) ^ 2 * spread x g / 10 ^ 9 / 2 ≤ ρ.k * b ^ 2) ∧
    |a| ≤ 200 * D ∧ |b| ≤ 200 * D
instance (x g) : Decidable (Serving x g) := by unfold Serving; infer_instance
def lone (c : I64) : Ints := (Array.repeat 256#usize 0#i64).set 0#usize c
theorem ip_lone (c : I64) : ip (lone c) = const c.val := Vector.ext fun i hi => by
  rw [ip_get, lone, set_get _ 0#usize c i (by simp), ← getElem!_pos (const _) i hi, const_get, Mldsa.repeat_get 256#usize _ _ hi]
  exact apply_ite IScalar.val ..
/-- The vector with a on the first l polynomials, and b on the others. -/
def lones (l n : ℕ) (a b : I64) : Vec Ints := .from ((List.range (min n 16)).map fun j => lone (if j < l then a else b)) (by have := usize_big; simp; omega)
theorem lones_val {l n : ℕ} (a b : I64) (h : n ≤ 15) : (lones l n a b).val = (List.range n).map fun j => lone (if j < l then a else b) := by
  rw [lones, alloc.vec.Vec.from_val, min_eq_left (by omega)]
theorem lones_get {l n : ℕ} (a b : I64) (h : n ≤ 15) (j : ℕ) (hj : j < n) : ip (lones l n a b).val[j]! = const (if j < l then a.val else b.val) := by
  rw [lones_val a b h, getElem!_pos _ j (by simpa using hj), List.getElem_map, List.getElem_range, ip_lone, apply_ite IScalar.val]
theorem lones_le {l n : ℕ} {a b : I64} (h : n ≤ 15) {m : ℤ} (ha : |a.val| ≤ m) (hb : |b.val| ≤ m) : ∀ x ∈ (lones l n a b).val, ∀ v ∈ ip x, |v| ≤ m := by
  intro x hx v hv
  rw [lones_val a b h] at hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
  rw [ip_lone, ← getElem!_pos (const _) i hi, const_get, apply_ite IScalar.val]
  have := abs_nonneg a.val
  split_ifs <;> first | assumption | (rw [abs_zero]; omega)
theorem rest_met (hr : IsRow r) (hf : Follows r f) : ∃ a b c : I64, ∃ κ g, c.val = scaleOf r ∧ (|a.val| ≤ 200 * c.val ∧ |b.val| ≤ 200 * c.val) ∧ |κ| ≤ 29524 ∧
    let x := lones (par (setOf r.core.format)).l (polys r.core) a b
    verdict f.check ⟨x, c⟩ = .ok (const κ, g) ∧ ¬ Thin r (x.val.map ip) c.val := by
  have all : ∀ x ∈ allRows, Serving x.1 x.2 := by decide +kernel
  have h := all _ hr.1
  have pl := polys_le r.core
  have sc := (row_sizes hr).scale
  obtain ⟨u, v, w⟩ : ∃ u v, ints r.core.widths.val = [u, v] := List.length_eq_two.1 (by simp)
  have e1 : spread (columns r) (ints r.groups.val) = restVariance r := by
    simp only [spread, restVariance, groupSize, columns, w, List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero, Int.toNat_natCast]
    rfl
  rw [Serving, shown_eq hf, e1] at h
  simp only [columns, w, List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero, Int.toNat_natCast] at h
  rw [show (Icc 1 (r.core.n.val - r.core.t.val + 1)).lcm id = scaleOf r from rfl] at h
  generalize ((128 * u ^ 2 * restVariance r / 10 ^ 9).sqrt + 1) * (scaleOf r : ℤ) = a, ((128 * v ^ 2 * restVariance r / 10 ^ 9).sqrt + 1) * (scaleOf r : ℤ) = b at h
  obtain ⟨pass, ⟨t1, t2⟩, ha, hb⟩ := h
  obtain ⟨a, rfl⟩ := word a (by omega)
  obtain ⟨b, rfl⟩ := word b (by omega)
  obtain ⟨c, ec⟩ := word (scaleOf r) (by rw [abs_lt]; omega)
  have lk : (Glaze.Listed.rowOf f.check).l = (par (setOf r.core.format)).l ∧ (Glaze.Listed.rowOf f.check).k = (par (setOf r.core.format)).k := by
    rw [← hf.check.1.1]; exact ⟨rfl, rfl⟩
  have ex : (lones (par (setOf r.core.format)).l (polys r.core) a b).val.map ip = flat (Glaze.Listed.rowOf f.check) a.val b.val := by
    rw [lones_val a b pl.2, flat, lk.1, lk.2, List.map_map]
    exact List.map_congr_left fun j _ => by rw [Function.comp, ip_lone, apply_ite IScalar.val]
  refine ⟨a, b, c, _, const (load (Glaze.Listed.rowOf f.check) a.val b.val (scaleOf r)), ec, ec ▸ ⟨ha, hb⟩, pass.2.2.2.1, ?_, ?_⟩
  · rw [verdict, if_pos ⟨by show List.length _ = _; rw [lones_val a b pl.2, lk.1, lk.2]; simp [polys], by dsimp only; omega, by dsimp only; omega⟩, ex, ec]
    exact check_flat _ _ _ _ pass
  · rw [lk.1] at t1; rw [lk.2] at t2
    simp only [Thin, ex, sq_flat, flat, lk.1, lk.2, w, ec, List.getElem!_cons_succ, List.getElem!_cons_zero, not_or, not_lt, List.length_take, List.length_drop,
      List.length_map, List.length_range, add_tsub_cancel_left, min_eq_left (Nat.le_add_right _ _)]
    generalize (par (setOf r.core.format)).l = l, (par (setOf r.core.format)).k = k at *
    have flat_sum (n : ℕ) (c : ℤ) : (n : ℤ) * c = ∑ _ ∈ range n, c := by rw [sum_const, card_range, nsmul_eq_mul]
    refine ⟨t1.trans_eq ?_, t2.trans_eq ?_⟩ <;> rw [flat_sum] <;> refine sum_congr rfl fun j hj => ?_ <;> have := mem_range.1 hj
    · rw [List.getElem!_take_of_lt _ _ _ this, getElem!_pos _ j (by simp; omega), List.getElem_map, List.getElem_range, if_pos this, const_sq]
    · rw [List.getElem!_drop, getElem!_pos _ (l + j) (by simp; omega), List.getElem_map, List.getElem_range, if_neg (by omega), const_sq]

def sizes (n : ℕ) : Vec Usize := .from ((List.range (min n 32)).map fun i => UScalar.ofNatCore (i % 32) (by have := Nat.mod_lt i (show 0 < 32 by omega); scalar_tac))
  (by have := usize_big; simp; omega)
theorem sizes_nats {n : ℕ} (h : n ≤ 25) : nats (sizes n).val = List.range n := by
  rw [sizes, alloc.vec.Vec.from_val, min_eq_left (by omega), nats, List.map_map]
  exact (List.map_congr_left fun i hi => Nat.mod_eq_of_lt (by have := List.mem_range.1 hi; omega)).trans (List.map_id _)
/-- The keys with the bytes g 0, g 1 and so on. -/
def keyed (n : ℕ) (g : ℕ → ℕ) : Vec Pair := .from ((List.range (min n 32)).map fun i => Array.repeat 32#usize ⟨BitVec.ofNat 8 (g i)⟩) (by have := usize_big; simp; omega)
theorem keyed_strs {n : ℕ} (g) (h : n ≤ 25) : strs (keyed n g).val = (List.range n).map fun i => .replicate 32 (.ofNat 256 (g i)) := by
  rw [keyed, alloc.vec.Vec.from_val, min_eq_left (by omega), strs, List.map_map]
  exact List.map_congr_left fun i _ => by simp only [Function.comp, Array.repeat_val, bytes, List.map_replicate]; rfl
def alone (r : rows.Row) : keys.List := ⟨r.form, .from [r.core.number] (by have := usize_big; simp; omega), alloc.vec.Vec.new _⟩
theorem alone_spec (hr : IsRow r) : Checked (alone r) ∧ (alone r).row r.core.number = ok (some r) ∧ ∀ set : List ℕ, set.length = r.core.signers.val → Serves (alone r) r set := by
  have e : (alone r).rows.val = [r.core.number] := alloc.vec.Vec.from_val ..
  refine ⟨⟨by simp [e, nats], by simp [e, nats], by simp [alone, nats], r, fun n hn => ⟨r, ⟨hr, by simpa [e, nats, eq_comm] using hn, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩,
    by simp [alone, nats]⟩, ok_of (spec_mono (row_spec _ _) fun o ho => (ho r).2 ⟨by simp [e], hr, rfl, rfl⟩), fun set h => ⟨by simp [e], rfl, h, .inl rfl⟩⟩
theorem loadsMet : LoadsMet := by
  intro hw r f g hr hp hf
  have pl := polys_le r.core
  have sz := (row_sizes hr).signers
  have sc := (row_sizes hr).scale
  obtain ⟨a, b, c, κ, γ, ec, ⟨ha, hb⟩, hκ, ok', thick⟩ := rest_met hr hf
  obtain ⟨C, row, serves⟩ := alone_spec hr
  set x := lones (par (setOf r.core.format)).l (polys r.core) a b
  have lx : x.val.length = polys r.core := by rw [lones_val a b pl.2]; simp
  let k : Std.Array I32 128#usize := (Array.repeat 128#usize 0#i32).set 0#usize (IScalar.ofIntCore κ (by clear * - hκ; rw [abs_le] at hκ; simp only [IScalarTy.numBits]; omega))
  have ek : (const κ).toList.take 128 = ints k.val := List.ext_getElem (by rw [List.length_take, Vector.length_toList, ints, List.length_map, k.property]; rfl) fun t h1 h2 => by
    have ht : t < 128 := by rw [List.length_take] at h1; omega
    have t2 : t < 256 := by omega
    have g : k.val[t]! = _ := set_get (Array.repeat 128#usize 0#i32) 0#usize _ t (by decide)
    rw [Mldsa.repeat_get 128#usize _ _ ht, getElem!_pos k.val t (by rw [k.property]; exact ht)] at g
    rw [List.getElem_take, Vector.getElem_toList, ← getElem!_pos (const κ) t t2, const_get]
    simp only [ints, List.getElem_map, g, apply_ite IScalar.val, IScalar.ofInt_val_eq]; rfl
  let e (d) : keys.Entry := ⟨0#usize, r.core.number, r.form, sizes r.core.signers.val, x, x, c, k, keyed r.core.n.val (· + 1), d⟩
  have es := sizes_nats (show r.core.signers.val ≤ 25 by omega)
  have ep := keyed_strs (· + 1) sz.2.2.2.1
  have lp : (keyed r.core.n.val (· + 1)).val.length = r.core.n.val := by simpa [strs] using congrArg List.length ep
  obtain ⟨d, -, ed⟩ := spec_imp_exists (digest_spec hw g r hr (e g) (by dsimp only [e]; omega) (by dsimp only [e]; omega)
    (by rw [← nats_length, es]; simp; omega) fun j hj => by have := List.mem_range.1 (es ▸ mem_nats.1 hj); dsimp only [e]; omega)
  have apart : ∀ n ≤ 25, ∀ s ≤ n, Apart ((List.range n).map fun i => List.replicate 32 (Fin.ofNat 256 (i + 1))) (List.range s) 0 := by
    decide +kernel
  have main (P : Prop) (h : P → groupSize r = 0) : loaded r (alone r) f.check (bytes g.val) (e d) P = .ok (const κ) := by
    unfold loaded
    refine (if_neg (not_not.2 ⟨rfl, h, serves _ (by rw [es]; simp), ?_⟩)).trans ((if_neg fun z => z.2 ed.symm).trans ((if_pos ⟨⟨lones_le pl.2 (by omega) (by omega), fun _ => rfl⟩, ?_⟩).trans ?_))
    rotate_left
    · show Sized r (nats _) 0 _ _ _ _
      rw [es]
      exact ⟨List.mem_range.2 (by omega), List.pairwise_lt_range, fun i hi => by have := List.mem_range.1 hi; omega, lx, lx, lp, ec⟩
    · show Apart (strs _) (nats _) 0
      rw [ep, es]; exact apart _ sz.2.2.2.1 _ sz.2.2.1
    · simp only [e, passed, ok', Bind.bind, Except.bind, if_neg thick, pure, Except.pure, if_pos ek]
  exact ⟨alone r, e d, const κ, C, row, main _ nofun, fun z => main _ fun _ => z⟩
theorem entriesMet : EntriesMet := by
  intro hw r f hr hp hf num
  have all : ∀ x ∈ allRows, x.1[0]! = 207 → x.1[4]! = 5 ∧ x.1[5]! = 5 ∧ x.1[6]! = 5 ∧ x.2[0]! = 0 := by decide +kernel
  obtain ⟨u, v, w⟩ : ∃ u v, ints r.core.widths.val = [u, v] := List.length_eq_two.1 (by simp)
  have := all _ hr.1 (by simp [columns, num])
  simp only [columns, w, List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero] at this
  obtain ⟨t5, n5, s5, g0⟩ : r.core.t.val = 5 ∧ r.core.n.val = 5 ∧ r.core.signers.val = 5 ∧ groupSize r = 0 := ⟨by omega, by omega, by omega, this.2.2.2⟩
  have pl := polys_le r.core
  have D1 : scaleOf r = 1 := by rw [scaleOf, t5, n5]; decide
  obtain ⟨a, b, c, κ, γ, ec, ⟨ha, hb⟩, -, ok', thick⟩ := rest_met hr hf
  obtain ⟨C, row, serves⟩ := alone_spec hr
  rw [ec, D1] at ha hb
  obtain ⟨a', ea⟩ := word (5 * a.val) (by rw [abs_le] at ha; rw [abs_lt]; omega)
  obtain ⟨b', eb⟩ := word (5 * b.val) (by rw [abs_le] at hb; rw [abs_lt]; omega)
  set P := par (setOf r.core.format)
  set x := lones P.l (polys r.core) a b
  let s := lones P.l (polys r.core) a' b'
  have lx : x.val.length = polys r.core := by rw [lones_val a b pl.2]; simp
  obtain ⟨p, -, pf, kp, -, -, o1, o2⟩ := spec_imp_exists (of_key_spec hw r.core.format (Array.repeat 32#usize 0#u8) s.deref (by simp [s, lones_val a' b' pl.2]; rfl)
    fun y hy v hv => (lones_le (m := 1000) pl.2 (by rw [ea, abs_mul]; simp; omega) (by rw [eb, abs_mul]; simp; omega) y (by simpa using hy) v hv).trans_lt (by norm_num))
  rw [deref_val] at o1 o2
  set t := image (Mldsa.matrixOf P Fips204.real Mldsa.used _) fun j => ip s.val[j]!
  have l1 : P.k ≤ p.t1.val.length := kp.t1.1.1
  have same (i) (hi : i < P.k) : (p.t1.val.take P.k)[i]! = p.t1.val[i]! := by simp [List.getElem?_take_of_lt hi]
  have l0 : p.t0.val.length = P.k := by simpa using congrArg List.length o2
  have t0 (i : ℕ) (hi : i < P.k) (j : ℕ) (hj : j < 256) : (ip p.t0.val[i]!)[j] = (Fips204.power2Round t[i][j]).2 := by
    have := congrArg (·[i]!) o2
    rw [Glaze.Nonce.map_ip _ _ (by omega), getElem!_pos (Vector.toList _) i (by simpa using hi), Vector.getElem_toList, Vector.getElem_map] at this
    rw [this, Vector.getElem_map]
  let p' : glaze.fips.Public := { p with format := r.core.format, t1 := .from (p.t1.val.take P.k) (by have := p.t1.property; simp) }
  let m (i : Usize) : Member := ⟨i, x, x, c, keyed 5 fun j => 1 + 5 * min i.val j + max i.val j⟩
  let M := [0#usize, 1#usize, 2#usize, 3#usize, 4#usize].map m
  have iM : ids M = List.range 5 := rfl
  have each (y) (hy : y ∈ M) : ∃ i : Usize, i.val < 5 ∧ y = m i := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact ⟨i, by clear hy; revert i; decide, rfl⟩
  refine ⟨alone r, p', Mldsa.matrixOf P Fips204.real Mldsa.used _, M, .replicate 5 (const κ), C, row,
    ⟨kp.pk, kp.matrix, ⟨⟨by simp [p']; exact ⟨le_rfl, l1⟩, fun i hi => ?_⟩, ?_⟩, kp.tr, kp.rho⟩, ?_⟩
  · rw [alloc.vec.Vec.from_val, same i hi]; exact kp.t1.1.2 i hi
  · refine .trans (congrArg Vector.ofFn (funext fun i => ?_)) kp.t1.2
    rw [alloc.vec.Vec.from_val, same _ i.isLt]
  unfold entries
  refine (if_pos ⟨serves _ (by rw [iM, s5]; rfl), g0, ⟨rfl, by simp [p', l1, P], l0, rows_all.2 fun i hi j hj => ?_⟩, ⟨by simp; omega, nofun⟩, fun y hy => ?_, ?_,
    fun j => ip s.val[j]!, fun j hj i => ?_, ?_, ?_⟩).trans ?_
  · simp only [M, m, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, ok', if_neg thick]; rfl
  · have := Fips204.power2Round_spec t[i][j]
    rw [← ip_get _ j hj, t0 i (l0 ▸ hi) j hj]; dsimp only at this; omega
  · obtain ⟨i, hi, rfl⟩ := each y hy
    have ep := keyed_strs (fun j => 1 + 5 * min i.val j + max i.val j) (show 5 ≤ 25 by omega)
    refine ⟨⟨List.mem_range.2 hi, iM ▸ List.pairwise_lt_range, fun i hi => n5 ▸ List.mem_range.1 hi, lx, lx, ?_, ec⟩, lones_le pl.2 (by omega) (by omega), fun _ => rfl⟩
    rw [n5]; simpa [strs] using congrArg List.length ep
  · have none : outside M = [] := List.flatMap_eq_nil_iff.2 fun y hy => by
      obtain ⟨i, -, rfl⟩ := each y hy
      have ep := congrArg List.length (keyed_strs (fun j => 1 + 5 * min i.val j + max i.val j) (show 5 ≤ 25 by omega))
      rw [show (m i).pairs.length = 5 by simpa [strs] using ep, iM]; simp
    rw [Agree, none]
    simp only [List.append_nil, M, m, List.map_cons, List.map_nil, keyed_strs _ (show 5 ≤ 25 by omega), List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.drop_succ_cons, List.drop_zero, zero_add, Nat.reduceAdd]
    decide +kernel
  · simp only [M, m, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, x, s, lones_get _ _ pl.2 j hj, const_fin, D1, Option.elim_none, ea, eb]
    rw [abs_le] at ha hb
    split_ifs <;> omega
  · have z (j w) : floor r j w = 0 := if_neg (by omega)
    simp only [z]
    exact ⟨sum_nonneg fun _ _ => Glaze.Nonce.sq_nonneg' _, sum_nonneg fun _ _ => Glaze.Nonce.sq_nonneg' _⟩
  · have back := (Glaze.Steer.pk_back P (bytes (Array.repeat 32#usize 0#u8).val) (by simp) (t.map (·.map fun x => (Fips204.power2Round x).1)) fun k i => by
      have := Fips204.power2Round_spec t[k.val][i.val]
      simp only [Fin.getElem_fin, Vector.getElem_map]; dsimp only at this; omega).1
    refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
    have : ((t[i][j]).val : ℤ) = (Fips204.power2Round t[i][j]).1 * 2 ^ 13 + (Fips204.power2Round t[i][j]).2 := (Fips204.power2Round_spec t[i][j]).1
    have e : (Fips204.pkDecode P (text p.pk)).2 = t.map (·.map fun x => (Fips204.power2Round x).1) := by rw [o1]; exact congrArg Prod.snd back
    show t[i][j] = (Fips204.modq (.ofFn fun i : Fin P.k => .ofFn fun c => 2 ^ 13 * (Fips204.pkDecode P (text p.pk)).2[i][c] + (ip p.t0.val[i.val]!)[c]))[i][j]
    simp only [Fips204.modq, Fips204.toRq, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin, e, t0 i hi j hj]
    rw [mul_comm, ← this, Int.cast_natCast, ZMod.natCast_zmod_val]

end Refine.GlazeJoined.Held
