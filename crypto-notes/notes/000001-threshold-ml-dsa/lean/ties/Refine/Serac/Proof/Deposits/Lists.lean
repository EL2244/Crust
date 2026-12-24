import Refine.Serac.Statement.Answer
import Refine.SeedEngine.Proof.Prime
import Refine.Serac.Proof.Deposits.Loops
import Refine.Serac.Proof.Cells
import Refine.Serac.Proof.Profile
import Refine.Serac.Proof.View.Limits
import Refine.NunatakCores.Proof.Sign.Residues
/-! # Lists of values over P and in K -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

def lotOf : deposits.Places → Lot
  | .Pool => .pool
  | .Kit i => .kit i.val
  | .Nonce g i => .nonce (bytes g.val) i.val
/-- The sign of a pad. -/
def signOf (add : Bool) : ℤ := if add then 1 else -1

theorem bytes49_spec (W : Words64) (count : Usize) (h : count.val < 2 ^ 56) :
    seed_engine.wire.bytes count 49#usize ⦃ r => r.val = (count.val * 49 + 7) / 8 ⦄ := by
  unfold seed_engine.wire.bytes
  have := Put.usize_max W
  step*
theorem all₂_six {l : List (Array U64 6#usize)} {y : List Six} : List.Forall₂ IsSix l y ↔ RedSix l ∧ elsSix l = y := by
  induction l generalizing y with
  | nil => cases y <;> simp [RedSix, elsSix]
  | cons a l ih => cases y <;> simp [RedSix, elsSix, IsSix, ih, and_assoc, and_left_comm]
theorem all₂_K {l : List seed_engine.k.K} {y : List K} : List.Forall₂ (fun a x => elK a = x) l y ↔ elsK l = y := by
  induction l generalizing y with
  | nil => cases y <;> simp [elsK]
  | cons a l ih => cases y <;> simp [elsK, ih]
theorem _root_.Refine.Serac.Sized.lengths {x n} (h : Sized x n) : (both x).p.length = n.1 ∧ (both x).k.length = n.2 := by
  simpa [both, elsSix, elsK] using ⟨h.1, h.2.1⟩
theorem _root_.Refine.Serac.Sized.atP {x n} (h : Sized x n) {i : ℕ} (hi : i < n.1) : IsSix x.p.val[i]! (both x).p[i]! := 
  all₂_get (all₂_six.2 ⟨h.2.2, rfl⟩) (h.lengths.1 ▸ hi)
theorem _root_.Refine.Serac.Sized.atK {x n} (h : Sized x n) {i : ℕ} (hi : i < n.2) : elK x.k.val[i]! = (both x).k[i]! := 
  all₂_get (R := fun a x => elK a = x) (all₂_K.2 rfl) (h.lengths.2 ▸ hi)
/-- A value of the code from its entries. -/
theorem both_of {x : deposits.Both} {y : Both} (lp : x.p.val.length = y.p.length) (lk : x.k.val.length = y.k.length)
    (hp : ∀ i < y.p.length, IsSix x.p.val[i]! y.p[i]!) (hk : ∀ i < y.k.length, elK x.k.val[i]! = y.k[i]!) :
    Sized x (y.p.length, y.k.length) ∧ both x = y := by
  obtain ⟨a, b⟩ := all₂_six.1 (all₂_of lp hp)
  exact ⟨⟨lp, lk, a⟩, Both.ext b (all₂_K.1 (all₂_of lk hk))⟩
theorem kBytes_length (y : K) : (kBytes y).length = 32 := le_length _ _
theorem flatK_length (l : List K) : (l.flatMap kBytes).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, kBytes_length, List.length_cons]; omega
theorem write_length (y : Both) : y.write.length = bothBytes (y.p.length, y.k.length) := by
  rw [Both.write, List.length_append, sixesBytes_length, flatK_length, bothBytes]
theorem parse_lengths {n b y} (e : Both.parse n b = some y) : y.p.length = n.1 ∧ y.k.length = n.2 ∧ b.length = bothBytes n := by
  unfold Both.parse at e
  split_ifs at e with c
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 e
  simp [c]

theorem zeros_spec (a b : Usize) : deposits.Both.zeros (a, b) ⦃ r => Sized r (a.val, b.val) ∧ both r = .zeros (a.val, b.val) ⦄ := by
  unfold deposits.Both.zeros
  simp only [defaultSix_eq, bind_tc_ok]
  step with alloc.vec.from_elem_spec seed_engine.prime.Six.Insts.CoreCloneClone (Array.repeat 6#usize 0#u64) a rfl as ⟨v, hv, lv⟩
  step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO b rfl as ⟨w, hw, lw⟩
  refine ⟨⟨lv, lw, fun y hy => ?_⟩, Both.ext ?_ ?_⟩
  · rw [hv] at hy
    exact List.eq_of_mem_replicate hy ▸ isSix_zero.1
  · simp [both, Both.zeros, hv, elsSix, isSix_zero.2]
  · simp [both, Both.zeros, hw, elsK]
theorem shift_spec {n y s t} (x : deposits.Both) (sp sk : mldsa.keccak.Stream) (add : Bool) (hx : Sized x n) (hs : Gives sp s 0)
    (ht : Gives sk t 0) (e : (both x).shift s t (signOf add) = some y) :
    deposits.Both.shift x sp sk add ⦃ r => Sized r.1 n ∧ both r.1 = y ⦄ := by
  obtain ⟨p, ep, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨k, ek, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  obtain ⟨j, ep⟩ := run_some ep
  obtain ⟨j', ek⟩ := run_some ek
  unfold deposits.Both.shift deposits.Both.shift_loop0 deposits.Both.shift_loop1
  refine spec_bind (drawn_loop IsSix _ s _ x.p sp (all₂_six.2 ⟨hx.2.2, rfl⟩) hs ep ?_ ?_) ?_
  · intro i it it' w st a u u' a' hi en hu hst e
    obtain ⟨π, e0, rfl⟩ := map_some e
    obtain ⟨⟨l, b⟩, e1, e0⟩ := Option.map_eq_some_iff.1 e0
    cases e0
    simp only [deposits.Both.shift_loop0.body, en, bind_tc_ok]
    refine spec_bind (drawSix st hst e1) fun ⟨pad, st'⟩ ⟨hp, hst'⟩ => ?_
    refine spec_bind (Pₘ := fun c => IsSix c (u + signOf add • sixFrom l)) ?_ fun c hc => spec_bind (vec_put w i hi) fun ⟨_, back⟩ hb => ?_
    · cases add
      · exact spec_bind (vec_at w i hi) fun c ec => spec_mono (minusSix c pad (ec ▸ hu) hp) fun r hr => by simpa [signOf, sub_eq_add_neg] using hr
      · exact spec_bind (vec_at w i hi) fun c ec => spec_mono (plusSix c pad (ec ▸ hu) hp) fun r hr => by simpa [signOf] using hr
    · exact (spec_ok _).2 ⟨c, _, st', hc, hst', hb c, rfl⟩
  · intro it it' w st en
    simp [deposits.Both.shift_loop0.body, en]
  rintro ⟨v, sp'⟩ ⟨hv, lv, -⟩
  refine spec_bind (drawn_loop (fun a x => elK a = x) _ t _ x.k sk (all₂_K.2 rfl) ht ek ?_ ?_) ?_
  · intro i it it' w st a u u' a' hi en hu hst e
    cases e
    simp only [deposits.Both.shift_loop1.body, en, bind_tc_ok]
    refine spec_bind (vec_at w i hi) fun c ec => spec_bind (drawK_spec st hst) fun ⟨pad, st'⟩ ⟨hp, hst'⟩ => ?_
    refine spec_bind (plusK_spec c pad) fun d hd => spec_bind (vec_put w i hi) fun ⟨_, back⟩ hb => ?_
    exact (spec_ok _).2 ⟨d, _, st', by rw [hd, ec, hu, hp], hst', hb d, rfl⟩
  · intro it it' w st en
    simp [deposits.Both.shift_loop1.body, en]
  rintro ⟨w, sk'⟩ ⟨hw, lw, -⟩
  exact (spec_ok _).2 ⟨⟨lv.trans hx.1, lw.trans hx.2.1, (all₂_six.1 hv).1⟩, Both.ext (all₂_six.1 hv).2 (all₂_K.1 hw)⟩
theorem any_byte (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_mod 1 x.val, ← le_one, UScalar.cast_val_eq]; rfl
theorem handStream_spec (y : deposits.Places) (key : Array U8 32#usize) (s : String) (pool : Array U8 64#usize) (h l : Usize) (hs : Label s) :
    deposits.Places.stream y key (toStr s) pool h l
      ⦃ r => Gives r (prf (bytes key.val) s (bytes pool.val ++ (lotOf y).label h.val l.val)) 0 ⦄ := by
  unfold deposits.Places.stream
  refine spec_bind (Pₘ := fun r : U8 × Array U8 64#usize × Usize =>
    (lotOf y).label h.val l.val = bytes r.2.1.val ++ le 1 h.val ++ le 1 l.val ++ [byte r.1] ++ le 2 r.2.2.val) ?_ fun ⟨kind, g, i⟩ e => ?_
  · cases y <;> exact (spec_ok _).2 rfl
  simp only [lift, bind_tc_ok]
  refine spec_bind (Usize.ShiftRight_IScalar_spec i 8#i32 (by simp) (by cases System.Platform.numBits_eq <;> simp [*])) fun j ⟨hj, _⟩ => ?_
  refine spec_mono (prf_spec key s _ hs) fun r hr => ?_
  have e2 : le 2 i.val = [byte (UScalar.cast .U8 i), byte (UScalar.cast .U8 j)] := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Put.le_add, ← any_byte, show i.val / 256 ^ 1 = j.val by rw [hj, Nat.shiftRight_eq_div_pow]; rfl, ← any_byte]
    rfl
  rw [NunatakCores.Proof.Sign.joined_three] at hr
  rw [e, e2, ← any_byte, ← any_byte]
  simpa [bytes] using hr
theorem handed_spec {n z} (x : deposits.Both) (y : deposits.Places) (key : Array U8 32#usize) (pool : Array U8 64#usize) (h l : Usize)
    (hx : Sized x n) (e : handed none (bytes key.val) (bytes pool.val) (lotOf y) h.val l.val (both x) = some z) :
    deposits.Both.pad x y key pool h l ⦃ r => Sized r n ∧ both r = z ⦄ := by
  unfold deposits.Both.pad
  refine spec_bind (handStream_spec y key _ pool h l (by constructor <;> decide +kernel)) fun s hs => ?_
  refine spec_bind (handStream_spec y key _ pool h l (by constructor <;> decide +kernel)) fun t ht => ?_
  exact spec_bind (shift_spec x s t true hx hs ht e) fun ⟨r, _, _⟩ hr => (spec_ok _).2 hr
theorem under_spec {n z} (x : deposits.Both) (y : deposits.Places) (key : Array U8 32#usize) (kid pool : Array U8 64#usize) (h l : Usize)
    (hx : Sized x n) (e : handed (some (bytes kid.val)) (bytes key.val) (bytes pool.val) (lotOf y) h.val l.val (both x) = some z) :
    sealed.Both.pad_under x y key (kid, pool) h l ⦃ r => Sized r n ∧ both r = z ⦄ := by
  unfold sealed.Both.pad_under
  refine spec_bind (Pₘ := fun r : U8 × Array U8 64#usize × Usize =>
    (lotOf y).label h.val l.val = bytes r.2.1.val ++ le 1 h.val ++ le 1 l.val ++ [byte r.1] ++ le 2 r.2.2.val) ?_ fun ⟨kind, g, i⟩ e' => ?_
  · cases y <;> exact (spec_ok _).2 rfl
  simp only [lift, bind_tc_ok]
  refine spec_bind (Usize.ShiftRight_IScalar_spec i 8#i32 (by simp) (by cases System.Platform.numBits_eq <;> simp [*])) fun j ⟨hj, _⟩ => ?_
  have e2 : le 2 i.val = [byte (UScalar.cast .U8 i), byte (UScalar.cast .U8 j)] := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Put.le_add, ← any_byte, show i.val / 256 ^ 1 = j.val by rw [hj, Nat.shiftRight_eq_div_pow]; rfl, ← any_byte]
    rfl
  rw [handed, handTapes, e', e2, ← any_byte, ← any_byte] at e
  refine spec_bind (prf_spec key "serac/sealed-hand-p" _ (by constructor <;> decide +kernel)) fun s hs => ?_
  refine spec_bind (prf_spec key "serac/sealed-hand-k" _ (by constructor <;> decide +kernel)) fun t ht => ?_
  refine spec_bind (shift_spec x s t true hx hs ht ?_) fun ⟨r, _, _⟩ hr => (spec_ok _).2 hr
  simpa [joined, Rust.parts, bytes, signOf] using e
/-- The loop that appends elements of K. -/
theorem putK_loop (W : Words64) (body) (v : alloc.vec.Vec seed_engine.k.K) (out : alloc.vec.Vec U8) (h : out.val.length + 32 * v.val.length < 2 ^ 63)
    (hb : ∀ it o, body (it, o) = deposits.Both.encode_loop1.body v it o) :
    loop body (⟨0#usize, v.len⟩, out) ⦃ r => bytes r.val = bytes out.val ++ (elsK v.val).flatMap kBytes ⦄ := by
  have := Put.usize_max W
  refine index_loop _ (fun k o => bytes o.val = bytes out.val ++ (elsK (v.val.take k)).flatMap kBytes) _ _ _ _ (by simp) (by simp [elsK]) ?_ ?_
  · intro i it it' o hi en ho
    have hi : i.val < v.val.length := by simpa using hi
    have lo := congrArg List.length ho
    simp only [bytes_length, List.length_append, flatK_length, elsK, List.length_map, List.length_take] at lo
    simp only [hb, deposits.Both.encode_loop1.body, en, bind_tc_ok]
    refine spec_bind (vec_at v i hi) fun c ec => spec_bind (encodeK_spec c o (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho', ho, ec, take_next hi, elsK, elsK, List.map_append, List.flatMap_append, List.append_assoc]
    simp
  · intro it it' o en ho
    simp only [hb, deposits.Both.encode_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
theorem encodeBoth_spec (W : Words64) {n} (x : deposits.Both) (out : alloc.vec.Vec U8) (hx : Sized x n) (h1 : n.1 < 2 ^ 50) (h2 : n.2 < 2 ^ 50)
    (ho : out.val.length < 2 ^ 59) : deposits.Both.encode x out ⦃ r => bytes r.val = bytes out.val ++ (both x).write ⦄ := by
  have := Put.usize_max W
  obtain ⟨l1, l2, hr⟩ := hx
  unfold deposits.Both.encode deposits.Both.encode_loop0 deposits.Both.encode_loop1
  step
  step
  step
  refine spec_bind (index_loop _ (fun k a => a.val = (x.p.val.take k).flatMap (·.val)) (fun a => a.val = x.p.val.flatMap (·.val)) _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) fun all ha => ?_
  · intro i it it' a hi en ha
    have hi : i.val < x.p.val.length := by simpa using hi
    have la : a.val.length = 6 * i.val := by
      rw [ha, List.length_flatMap, List.map_congr_left fun y _ => y.property]; simp; omega
    simp only [deposits.Both.encode_loop0.body, en, bind_tc_ok, lift]
    refine spec_bind (vec_at x.p i hi) fun c ec => ?_
    refine spec_bind (extend_spec' _ (fun _ => rfl) a _ (by simp [la]; omega)) fun a' ha' => (spec_ok _).2 ?_
    exact ⟨_, rfl, by rw [ha', ha, ec, take_next hi, List.flatMap_append]; simp⟩
  · intro it it' a en ha
    simp only [deposits.Both.encode_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ha⟩
  have la : all.val.length = 6 * n.1 := by
    rw [ha, List.length_flatMap, List.map_congr_left fun y _ => y.property]; simp; omega
  refine spec_bind (putP_spec W out _ (by omega) (by simp; omega) fun y hy => ?_) fun o ho' => ?_
  · rw [deref_val, ha] at hy
    obtain ⟨c, hc, hy⟩ := List.mem_flatMap.1 hy
    exact hr c hc y hy
  have lo := congrArg List.length ho'
  simp only [bytes_length, List.length_append, Prime.pack_length, nats_length, deref_val] at lo
  refine spec_mono (putK_loop W _ x.k o (by omega) fun _ _ => rfl) fun r hr' => ?_
  rw [hr', ho', deref_val, ha, ← sixesBytes_els hr, List.append_assoc]; rfl
theorem addBoth_spec (W : Words64) {n} (x : deposits.Both) (b : Slice U8) (hx : Sized x n) (h1 : n.1 < 2 ^ 50) (h2 : n.2 < 2 ^ 50) :
    deposits.Both.add x b ⦃ r y => Sized y n ∧ match Both.parse n (bytes b.val) with
      | some z => r = .Ok () ∧ both y = (both x).add z
      | none => r = .Err .Malformed ∧ y = x ⦄ := by
  have := Put.usize_max W
  have ⟨l1, l2, hr⟩ := hx
  have ⟨m1, m2⟩ := hx.lengths
  unfold deposits.Both.add deposits.Both.add_loop0 deposits.Both.add_loop1 Both.parse
  step as ⟨i1, e1⟩
  refine spec_bind (bytes49_spec W i1 (by scalar_tac)) fun first ef => ?_
  have ef : first.val = bothBytes (n.1, 0) := by rw [ef, e1, bothBytes]; simp [l1]
  have bf : first.val < 2 ^ 58 := by rw [ef, bothBytes]; omega
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have e5 : i5.val = bothBytes n := by rw [e5, e4, ef, bothBytes, bothBytes]; simp [l2]
  by_cases c : b.val.length = bothBytes n
  swap
  · rw [if_pos (by scalar_tac), if_neg (by simpa using c)]
    exact (spec_ok _).2 ⟨hx, rfl, rfl⟩
  have lb : b.val.length = first.val + 32 * n.2 := by rw [c, ef, bothBytes, bothBytes]; simp
  rw [if_neg (by scalar_tac), if_pos (by simpa using c)]
  step as ⟨s, es, _⟩
  step as ⟨i7, e7⟩
  refine spec_bind (takeP_spec W s i7 (by scalar_tac)) fun r h => ?_
  rw [show bytes s.val = (bytes b.val).take (bothBytes (n.1, 0)) by rw [es, ← ef]; simp [bytes, List.slice],
    show i7.val = 6 * n.1 by rw [e7]; simp [l1]] at h
  rcases Take.cases h with ⟨rfl, e⟩ | ⟨all, l, rfl, e, rfl⟩
  · simp only [e, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 ⟨hx, rfl, rfl⟩
  have la : all.val.length = 6 * n.1 := by simpa using unpackP_length e
  simp only [e, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Option.map_some]
  refine spec_bind (map_loop IsSix id id _ x.p.len x.p (fun i => (both x).p[i]! + sixFrom ((nats all.val).drop (6 * i))) (by simp) ?_ ?_) ?_
  · intro i it it' w hi en lw ew
    have hi : i.val < n.1 := by simpa [l1] using hi
    simp only [deposits.Both.add_loop0.body, en, bind_tc_ok, id]
    refine spec_bind (vec_at w i (by omega)) fun u eu => ?_
    step as ⟨j, ej⟩
    step as ⟨t, et, _⟩
    refine spec_bind (ofSix_spec t (by simp [et]; omega)) fun y ey => ?_
    have hy : IsSix y (sixFrom ((nats all.val).drop (6 * i.val))) := by
      refine ⟨fun z hz => unpackP_lt e _ (List.mem_map_of_mem (List.mem_of_mem_drop (et ▸ List.mem_of_mem_take (ey ▸ hz)))), ?_⟩
      rw [elSix_eq, ey, et, ej]
      exact Finset.sum_congr rfl fun a ha => by simp [nats, List.getElem!_eq_getElem?_getD, Finset.mem_range.1 ha]
    refine spec_bind (plusSix u y (eu ▸ ew ▸ hx.atP hi) hy) fun z hz => spec_bind (vec_put' w i (by omega)) fun ⟨_, back⟩ hb => ?_
    exact (spec_ok _).2 ⟨z, _, hz, hb z, rfl⟩
  · intro it it' w en
    simp [deposits.Both.add_loop0.body, en]
  rintro v ⟨_, rfl, lv, hv, -⟩
  refine spec_bind (map_loop (fun a x => elK a = x) id id _ x.k.len x.k
    (fun i => (both x).k[i]! + kOf (((bytes b.val).drop (bothBytes (n.1, 0) + 32 * i)).take 32)) (by simp) ?_ ?_) ?_
  · intro i it it' w hi en lw ew
    have hi : i.val < n.2 := by simpa [l2] using hi
    simp only [deposits.Both.add_loop1.body, en, bind_tc_ok, id]
    refine spec_bind (vec_at w i (by omega)) fun u eu => ?_
    step as ⟨j, ej⟩
    step as ⟨j', ej'⟩
    step as ⟨t, et, _⟩
    refine spec_bind (decodeK_spec t (by simp [et]; omega)) fun y ey => spec_bind (plusK_spec u y) fun z hz => ?_
    refine spec_bind (vec_put' w i (by omega)) fun ⟨_, back⟩ hb => (spec_ok _).2 ⟨z, _, ?_, hb z, rfl⟩
    rw [hz, eu, ew, hx.atK hi, ey, et, ej', ej, ef]
    simp [bytes]
  · intro it it' w en
    simp [deposits.Both.add_loop1.body, en]
  rintro w ⟨_, rfl, lw, hw, -⟩
  have := both_of (x := ⟨v, w⟩) (y := (both x).add ⟨(List.range n.1).map fun i => sixFrom ((nats all.val).drop (6 * i)),
    (List.range n.2).map fun i => kOf (((bytes b.val).drop (bothBytes (n.1, 0) + 32 * i)).take 32)⟩) (by simp [Both.add, m1, lv, l1])
    (by simp [Both.add, m2, lw, l2]) (fun i hi => ?_) fun i hi => ?_
  · exact (spec_ok _).2 ⟨⟨lv.trans l1, lw.trans l2, this.1.2.2⟩, rfl, this.2⟩
  · have hi : i < n.1 := by simpa [Both.add, m1] using hi
    simpa [Both.add, m1, hi] using hv i (by simpa [l1] using hi)
  · have hi : i < n.2 := by simpa [Both.add, m2] using hi
    simpa [Both.add, m2, hi] using hw i (by simpa [l2] using hi)

end Refine.Serac.Proof
