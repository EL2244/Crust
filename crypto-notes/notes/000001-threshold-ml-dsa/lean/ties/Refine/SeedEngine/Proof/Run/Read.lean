import Refine.SeedEngine.Proof.Run.Base
import Refine.SeedEngine.Proof.Relay.Chain
/-! # A run: one place of a reply, from its bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof
open Refine.Mldsa (Gives read)
variable {r : run.Run} {x : Party}

/-- The bytes of a place, from byte a of the reply and byte b of the own lists on. -/
def Read.entry (s : Step) (v : ℕ) (reply own : Bytes) (a b : ℕ) : Bytes :=
  if IsLoose s then (reply.drop a).take (replied s v) else rebuild (portions s v) (reply.drop a) (own.drop b)
/-- What read gives: the vectors of the place, the next positions and the chain, or the refusal. -/
def Read.Gave (P : Plan) (s : Step) (v : ℕ) (reply own : Bytes) (a b n : ℕ) (g e : Bytes)
    (o : core.result.Result (store.Data × store.Data) Abort) (pos : Array Usize 2#usize) (c : mldsa.keccak.Xof) : Prop :=
  match o, Party.opened s v (Read.entry s v reply own a b) with
  | .Ok d, some y => IsVec (deg P) 1 s.ring s.count.val d.1 y.1 ∧ (¬ IsLoose s → y.1.There) ∧
      (∀ u ∈ s.voids, IsVec (deg P) 1 (shown P u.val).ring (shown P u.val).count.val d.2 y.2) ∧
      nats pos.val = [a + replied s v, b + ownBytes s v] ∧ Chains c n g (e ++ rebuild (portions s v) (reply.drop a) (own.drop b))
  | .Err err, none => err = .Malformed
  | _, _ => False

namespace Read
open Relay Codes
/-- The bytes that some pieces take from the reply, and from the own lists. -/
def theirs (l : List (Bool × ℕ × Bool)) : ℕ := (l.map fun x => if x.1 then 0 else x.2.1).sum
def mine (l : List (Bool × ℕ × Bool)) : ℕ := (l.map fun x => if x.1 then x.2.1 else 0).sum
theorem theirs_append (l l') : theirs (l ++ l') = theirs l + theirs l' := by simp [theirs]
theorem mine_append (l l') : mine (l ++ l') = mine l + mine l' := by simp [mine]
theorem rebuild_append (l l' : List (Bool × ℕ × Bool)) (x y : Bytes) :
    rebuild (l ++ l') x y = rebuild l x y ++ rebuild l' (x.drop (theirs l)) (y.drop (mine l)) := by
  induction l generalizing x y with
  | nil => simp [rebuild, theirs, mine]
  | cons a l ih =>
    obtain ⟨o, n, c⟩ := a
    cases o <;> simp [rebuild, ih, theirs, mine, List.drop_drop]
theorem count_lists (S : List ℕ) (hS : S.Nodup) (v L : ℕ) :
    theirs (S.map fun j => (decide (j = v), L, true)) = (S.toFinset.erase v).card * L ∧
    mine (S.map fun j => (decide (j = v), L, true)) = if v ∈ S then L else 0 := by
  induction S with
  | nil => simp [theirs, mine]
  | cons a S ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hS
    obtain ⟨i1, i2⟩ := ih h2
    rw [List.map_cons, ← List.singleton_append, theirs_append, mine_append, i1, i2, List.toFinset_cons]
    by_cases c : a = v
    · subst c
      rw [Finset.erase_insert (by simpa using h1), Finset.erase_eq_of_notMem (by simpa using h1)]
      simp [theirs, mine, h1]
    · rw [Finset.erase_insert_of_ne c, Finset.card_insert_of_notMem (by simp [h1]), Nat.succ_mul]
      simp [theirs, mine, c, Ne.symm c, Nat.add_comm]

theorem listed_spec (r : run.Run) (reply : Slice U8) (pos : Array Usize 2#usize) (p len : Usize) {a b : ℕ} (own : Bool)
    (ho : own = true ↔ p.val = r.me.val) (hpos : nats pos.val = [a, b]) (ha : a + theirs [(own, len.val, true)] ≤ reply.val.length)
    (hb : b + mine [(own, len.val, true)] ≤ r.lists.val.length) :
    run.Run.listed r reply pos p len ⦃ s pos' => bytes s.val = rebuild [(own, len.val, true)] ((bytes reply.val).drop a) ((bytes r.lists.val).drop b) ∧
      s.val.length = len.val ∧ nats pos'.val = [a + theirs [(own, len.val, true)], b + mine [(own, len.val, true)]] ⦄ := by
  obtain ⟨u, v, e⟩ : ∃ u v, pos.val = [u, v] := List.length_eq_two.1 (by simp)
  obtain ⟨rfl, rfl⟩ : u.val = a ∧ v.val = b := by simpa [e, nats] using hpos
  have := reply.property
  have := r.lists.property
  unfold run.Run.listed
  cases own
  · rw [if_neg fun c => by simp [c] at ho]
    simp only [theirs, mine, List.map_singleton, List.sum_singleton, Bool.false_eq_true, if_false, bind_tc_ok, rebuild, if_true, List.append_nil] at *
    step as ⟨i, hi⟩
    have hi : i = u := by simp [hi, e]
    subst hi
    step as ⟨j, hj⟩
    step as ⟨q, hq⟩
    have hq : q.val = [j, v] := by simp [hq, e]
    step as ⟨k, hk⟩
    have hk : k = j := by simp [hk, hq]
    subst hk
    step as ⟨m, hm⟩
    step as ⟨k', hk'⟩
    have hk' : k' = k := by simp [hk', hq]
    subst hk'
    have : k'.val ≤ reply.length := by show _ ≤ reply.val.length; omega
    step as ⟨s, s1, s2⟩
    step
    refine ⟨by rw [s1, List.slice, bytes_take, bytes_drop]; congr 2 <;> omega, by simp only [Slice.length] at s2; omega, by simp [hq, nats, hj]⟩
  · rw [if_pos (UScalar.eq_of_val_eq (ho.1 rfl))]
    simp only [theirs, mine, List.map_singleton, List.sum_singleton, if_true, rebuild, List.append_nil, alloc.vec.Vec.index,
      core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok] at *
    step as ⟨i, hi⟩
    have hi : i = v := by simp [hi, e]
    subst hi
    step as ⟨j, hj⟩
    step as ⟨q, hq⟩
    have hq : q.val = [u, j] := by simp [hq, e]
    step as ⟨k, hk⟩
    have hk : k = j := by simp [hk, hq]
    subst hk
    step as ⟨m, hm⟩
    step as ⟨k', hk'⟩
    have hk' : k' = k := by simp [hk', hq]
    subst hk'
    have : k'.val ≤ r.lists.slice.length := by show _ ≤ r.lists.val.length; omega
    step as ⟨s, s1, s2⟩
    step
    refine ⟨by rw [s1, List.slice, bytes_take, bytes_drop]; congr 2 <;> omega, by simp only [Slice.length] at s2; omega, by simp [hq, nats, hj]⟩

theorem not_me (W : Words64) {j : ℕ} (h : j < 32) : false = true ↔ core.num.Usize.MAX.val = j := by
  have : core.num.Usize.MAX.val = Usize.max := by scalar_tac
  rw [this, umax W]
  exact iff_of_false nofun (by omega)
/-- The end of read at a place that is not cut. -/
theorem decoded (W : Words64) (m : ℕ) (ring : Ring) (count : Usize) (hr : RingOk ring) (hc : count.val < cap) (s : Slice U8)
    (pos : Array Usize 2#usize) (c : mldsa.keccak.Xof) : (do
      let r ← store.Data.decode ring count s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (val, store.Data.None), pos, c)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (store.Data × store.Data) (core.convert.FromSame Abort) residual
        ok (r1, pos, c) : Result (core.result.Result (store.Data × store.Data) Abort × _ × _)) ⦃ o pos' c' => pos' = pos ∧ c' = c ∧
      ((o = .Err .Malformed ∧ decode ring count.val (bytes s.val) = none) ∨
        ∃ d y, o = .Ok (d, .None) ∧ decode ring count.val (bytes s.val) = some y ∧ IsVec m 1 ring count.val d y) ⦄ := by
  step with decode_spec W m ring count s hr (by rw [cap_eq] at hc; omega) as ⟨o, ho⟩
  rcases Take.cases ho with ⟨rfl, e⟩ | ⟨d, y, rfl, e, hd⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 ⟨rfl, rfl, .inl ⟨rfl, e⟩⟩
  · simp only [branch_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, .inr ⟨d, y, rfl, e, hd⟩⟩

theorem cut_loop (W : Words64) (m : ℕ) (r : run.Run) (hm : r.me.val < 32) (reply : Slice U8) (pos : Array Usize 2#usize) (c : mldsa.keccak.Xof)
    (kept count groups n : Usize) (senders : alloc.vec.Vec Usize) (voids : alloc.vec.Vec U64) {a b t L K : ℕ} {g e : Bytes}
    {A : List (Bool × ℕ × Bool)} {full : Bytes} (hn : n.val = senders.val.length) (h32 : n.val ≤ 32) (hk : kept.val ≤ 13) (hcap : count.val < cap)
    (hg : groups.val ≤ count.val) (hL : L = (groups.val + 7) / 8) (hK : K = (count.val * kept.val + 7) / 8)
    (hA : A = ((nats senders.val).map fun j => (decide (j = r.me.val), L, true)) ++ [(false, K, true)])
    (hf : full = rebuild A ((bytes reply.val).drop a) ((bytes r.lists.val).drop b))
    (hv : voids.val = List.replicate ((groups.val * n.val + 63) / 64) 0#u64) (hpos : nats pos.val = [a, b])
    (ha : a + theirs A ≤ reply.val.length) (hb : b + mine A ≤ r.lists.val.length) (hc : Chains c t g e) :
    run.Run.read_loop ⟨0#usize, n⟩ r kept count reply pos c core.num.Usize.MAX senders groups voids ⦃ o pos' c' =>
      (o = .Err .Malformed ∧ (((List.range n.val).mapM fun j => unpackBits groups.val (piece full (j * L) L)) = none ∨
        unpack kept.val count.val (full.drop (n.val * L)) = none)) ∨
      ∃ vals w l values, o = .Ok (.Residues vals, .Words w) ∧ ((List.range n.val).mapM fun j => unpackBits groups.val (piece full (j * L) L)) = some l ∧
        unpack kept.val count.val (full.drop (n.val * L)) = some values ∧ nats vals.val = values ∧
        Planes m 1 (groups.val * n.val) w.val ((List.range (groups.val * n.val)).map fun i => bitK (l[i / groups.val]!.testBit (i % groups.val))) ∧
        nats pos'.val = [a + theirs A, b + mine A] ∧ Chains c' t g (e ++ full) ⦄ := by
  have M := umax W
  have C := cap_eq
  have gn : groups.val * n.val ≤ count.val * 32 := Nat.mul_le_mul hg h32
  generalize hX : (bytes reply.val).drop a = X at *
  generalize hY : (bytes r.lists.val).drop b = Y at *
  let pre (k : ℕ) := ((nats senders.val).take k).map fun j => (decide (j = r.me.val), L, true)
  have cut (k : ℕ) (x) (rest) (e : A = pre k ++ [x] ++ rest) : a + theirs (pre k) + theirs [x] ≤ reply.val.length ∧
      b + mine (pre k) + mine [x] ≤ r.lists.val.length ∧ full = rebuild (pre k) X Y ++
        rebuild [x] ((bytes reply.val).drop (a + theirs (pre k))) ((bytes r.lists.val).drop (b + mine (pre k))) ++
        rebuild rest (X.drop (theirs (pre k ++ [x]))) (Y.drop (mine (pre k ++ [x]))) := by
    rw [e, theirs_append, theirs_append] at ha
    rw [e, mine_append, mine_append] at hb
    refine ⟨by omega, by omega, ?_⟩
    rw [hf, e, rebuild_append, rebuild_append, ← List.drop_drop, ← List.drop_drop, hX, hY]
  unfold run.Run.read_loop
  refine span_loop stepsSize _ (fun k (x : Array Usize 2#usize × mldsa.keccak.Xof × alloc.vec.Vec U64) => ∃ l : List ℕ,
    ((List.range k).mapM fun j => unpackBits groups.val (piece full (j * L) L)) = some l ∧ l.length = k ∧
      nats x.1.val = [a + theirs (pre k), b + mine (pre k)] ∧ Chains x.2.1 t g (e ++ rebuild (pre k) X Y) ∧ (rebuild (pre k) X Y).length = k * L ∧
      x.2.2.val.length = (groups.val * n.val + 63) / 64 ∧
      ∀ i, bit x.2.2.val i = (decide (i < groups.val * k) && l[i / groups.val]!.testBit (i % groups.val))) _ _ _ _
    ⟨[], rfl, rfl, by simpa [pre, theirs, mine] using hpos, by simpa [pre, rebuild] using hc, by simp [pre, rebuild], by simp [hv],
      fun i => by rw [hv, bit_zeros]; simp⟩ ?_ ?_
  · rintro j it it' ⟨p, ch, vo⟩ - hj e' ⟨l, g1, g2, g3, g4, g5, g6, g7⟩
    dsimp only at g3 g4 g6 g7
    have hj' : j.val < senders.val.length := by omega
    have gj : groups.val * (j.val + 1) ≤ groups.val * n.val := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_succ] at gj
    have nx : pre (j.val + 1) = pre j.val ++ [(decide (senders.val[j.val].val = r.me.val), L, true)] := by
      simp only [pre]
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hj'), List.map_append]
      simp [nats]
    obtain ⟨c1, c2, c3⟩ := cut j.val _ ((((nats senders.val).drop (j.val + 1)).map fun j => (decide (j = r.me.val), L, true)) ++ [(false, K, true)])
      (by rw [← nx, hA, ← List.append_assoc, ← List.map_append, List.take_append_drop])
    simp only [run.Run.read_loop.body, e', bind_tc_ok]
    step as ⟨s, hs⟩
    subst hs
    step with bytes_spec W groups 1#usize (by omega) (by simp) as ⟨len, h2⟩
    have h2 : len.val = L := by rw [h2, hL]; simp
    step with listed_spec r reply p senders.val[j.val] len (decide (senders.val[j.val].val = r.me.val)) (by simp) g3 (h2 ▸ c1) (h2 ▸ c2)
      as ⟨u, p', u1, u2, u3⟩
    rw [h2] at u1 u2 u3
    rw [← u1] at c3
    have eu : piece full (j.val * L) L = bytes u.val := by
      rw [piece, c3, List.append_assoc, List.drop_left' g5, List.take_left' (by rw [bytes_length, u2])]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    have : j.val * groups.val ≤ Usize.max := by rw [Nat.mul_comm]; omega
    step as ⟨i4, e4⟩
    rw [Nat.mul_comm] at e4
    step with take_bits_spec W u groups (by omega) as ⟨o, ho⟩
    rcases Take.cases ho with ⟨rfl, e1⟩ | ⟨w, y, rfl, e1, w1, w2⟩
    · simp only [branch_err, bind_tc_ok, passed_on]
      exact (spec_ok _).2 (.inr ⟨_, rfl, .inl ⟨rfl, .inl (Take.mapM_none _ _ (List.mem_range.2 hj) (by rw [eu, e1]))⟩⟩)
    simp only [branch_ok, bind_tc_ok]
    step with copy_bits_spec W vo.slice (alloc.vec.Vec.deref w) i4 0#usize groups (by show vo.val.length < _; omega) (by rw [deref_val]; omega)
      (by show _ ≤ 64 * vo.val.length; omega) (by rw [deref_val]; simp; omega) (fun i hi => by
        show bit vo.val _ = false
        rw [g7, decide_eq_false (by omega), Bool.false_and]) as ⟨vo', z3, z4⟩
    step with Chains.absorb g4 u as ⟨ch', hch⟩
    have en : rebuild (pre (j.val + 1)) X Y = rebuild (pre j.val) X Y ++ bytes u.val := by
      rw [nx, rebuild_append, u1, ← hX, ← hY, List.drop_drop, List.drop_drop]
    refine .inl ⟨_, rfl, l ++ [y], ?_, by simp [g2], ?_, by rw [en, ← List.append_assoc]; exact hch,
      by rw [en, List.length_append, g5, bytes_length, u2, Nat.succ_mul], z3.trans g6, fun i => ?_⟩
    · rw [mapM_some] at g1 ⊢
      rw [List.range_succ, List.map_append, g1, List.map_append, List.map_singleton, List.map_singleton, eu, e1]
    · rw [nx, theirs_append, mine_append, ← Nat.add_assoc, ← Nat.add_assoc]; exact u3
    · have z4 : bit vo'.val i = if i4.val ≤ i ∧ i < i4.val + groups.val then y.testBit (i - i4.val) else bit vo.val i := by
        rw [z4, deref_val]; simp [bit, w2]; rfl
      show bit vo'.val i = _
      rw [z4, e4, Nat.mul_succ]
      split
      · rename_i c
        have pos : 0 < groups.val := by omega
        have d : i / groups.val = j.val := by
          rw [Nat.div_eq_iff pos, Nat.mul_comm]; omega
        have md := Nat.div_add_mod i groups.val
        rw [d] at md
        rw [decide_eq_true c.2, Bool.true_and, d, ← g2, List.getElem!_eq_getElem?_getD, List.getElem?_concat_length, g2,
          show i % groups.val = i - groups.val * j.val by omega]
        rfl
      · rename_i c
        rw [g7]
        by_cases d : i < groups.val * j.val
        · have : i / groups.val < l.length := by rw [g2]; exact Nat.div_lt_of_lt_mul d
          rw [decide_eq_true d, decide_eq_true (by omega), List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
            List.getElem?_append_left this]
        · rw [decide_eq_false d, decide_eq_false (by omega), Bool.false_and, Bool.false_and]
  · rintro it it' ⟨p, ch, vo⟩ e' ⟨l, g1, g2, g3, g4, g5, g6, g7⟩
    rw [show max (0#usize).val n.val = n.val by simp] at g1 g2 g3 g4 g5 g7
    dsimp only at g3 g4 g6 g7
    have eA : A = pre n.val ++ [(false, K, true)] := by
      rw [hA]; simp only [pre]; rw [List.take_of_length_le (by simp [hn])]
    obtain ⟨c1, c2, c3⟩ := cut n.val _ [] (by rw [eA, List.append_nil])
    simp only [run.Run.read_loop.body, e', bind_tc_ok]
    step with bytes_spec W count kept (by omega) (by omega) as ⟨len, h2⟩
    rw [← hK] at h2
    step with listed_spec r reply p core.num.Usize.MAX len false (not_me W hm) g3 (h2 ▸ c1) (h2 ▸ c2)
      as ⟨u, p', u1, u2, u3⟩
    rw [h2] at u1 u3
    rw [← u1, show rebuild [] _ _ = [] from rfl, List.append_nil] at c3
    have eu : full.drop (n.val * L) = bytes u.val := by rw [c3, List.drop_left' g5]
    step with Chains.absorb g4 u as ⟨ch', hch⟩
    step with take_values_spec W u count kept (by omega) (by omega) as ⟨o, ho⟩
    rcases Take.cases ho with ⟨rfl, e1⟩ | ⟨vals, values, rfl, e1, w1⟩
    · simp only [branch_err, bind_tc_ok, passed_on]
      exact (spec_ok _).2 ⟨_, rfl, .inl ⟨rfl, .inr (by rw [eu, e1])⟩⟩
    simp only [branch_ok, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, .inr ⟨vals, vo, l, values, rfl, g1, by rw [eu, e1], w1, ⟨by rw [g6, one_mul], fun c hc i hi _ => ?_,
      List.map_congr_left fun i hi => ?_⟩, ?_, by rw [c3, ← List.append_assoc]; exact hch⟩⟩
    · obtain rfl : c = 0 := by omega
      rw [g7, decide_eq_false (by omega), Bool.false_and]
    · simp [g7, List.mem_range.1 hi]
    · rw [eA, theirs_append, mine_append, ← Nat.add_assoc, ← Nat.add_assoc]; exact u3
/-- The pieces of a place take what the reply and the own lists hold for it. -/
theorem portions_take {P : Plan} (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) {v : ℕ} (hv : v < 32) :
    theirs (portions (step P p) v) = replied (step P p) v ∧ mine (portions (step P p) v) = ownBytes (step P p) v := by
  have ok := (h.steps _ hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs := sent_of_kind h hp
  unfold portions replied ownBytes Sends
  cases e : (step P p).kind with
  | Input j => simp only [e] at ok hs ⊢; rw [hs nofun nofun, ok.2.1, Nat.testBit_two_pow]; by_cases c : j.val = v <;> simp [theirs, mine, c]
  | Note j => simp only [e] at ok hs ⊢; rw [hs nofun nofun, ok.2.1, Nat.testBit_two_pow]; by_cases c : j.val = v <;> simp [theirs, mine, c]
  | Cut k =>
    obtain ⟨a, b⟩ := count_lists _ (listed_nodup (step P p).senders.val) v (listBytes (step P p) k)
    simp only [theirs_append, mine_append, a, b, listed_toFinset, mem_listed, hv, true_and]
    simp [theirs, mine, listBytes]
  | _ => simp [theirs, mine]
/-- A place that is neither cut nor loose. -/
theorem whole_spec (W : Words64) {P : Plan} {s : Step} (hs : Sized s) (r : run.Run) (reply : Slice U8) (pos : Array Usize 2#usize)
    (c : mldsa.keccak.Xof) (j len : Usize) (own : Bool) {a b n : ℕ} {g e : Bytes} (ho : own = true ↔ j.val = r.me.val) (hl : len.val = size s)
    (hk : ∀ k, s.kind ≠ .Cut k) (hn : ¬ IsLoose s) (hv : s.voids = none) (hp : portions s r.me.val = [(own, size s, true)])
    (ht : theirs (portions s r.me.val) = replied s r.me.val ∧ mine (portions s r.me.val) = ownBytes s r.me.val) (hpos : nats pos.val = [a, b])
    (ha : a + replied s r.me.val ≤ reply.val.length) (hb : b + ownBytes s r.me.val ≤ r.lists.val.length) (hc : Chains c n g e) : (do
      let (bytes, at1) ← run.Run.listed r reply pos j len
      let chain1 ← mldsa.keccak.Xof.absorb c bytes
      if len = 0#usize then ok (core.result.Result.Ok (store.Data.None, store.Data.None), at1, chain1)
      else
        let r ← store.Data.decode s.ring s.count bytes
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => ok (core.result.Result.Ok (val, store.Data.None), at1, chain1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (store.Data × store.Data) (core.convert.FromSame Abort) residual
          ok (r1, at1, chain1)) ⦃ o pos' c' => Gave P s r.me.val (bytes reply.val) (bytes r.lists.val) a b n g e o pos' c' ⦄ := by
  have pos0 : 0 < size s := by
    have := ringBytes_pos hs.ring hs.pos
    unfold size
    split
    · exact absurd ‹_› (hk _)
    · exact this
  rw [← ht.1, hp, ← hl] at ha
  rw [← ht.2, hp, ← hl] at hb
  step with listed_spec r reply pos j len own ho hpos ha hb as ⟨u, p', u1, u2, u3⟩
  step with Chains.absorb hc u as ⟨c', hc'⟩
  rw [if_neg fun c => by rw [c] at hl; exact pos0.ne hl]
  rw [hl, ← hp] at u1 u3
  rw [ht.1, ht.2] at u3
  have eo : Party.opened s r.me.val (entry s r.me.val (bytes reply.val) (bytes r.lists.val) a b) =
      (decode s.ring s.count.val (bytes u.val)).map (·, .none) := by
    rw [entry, if_neg hn, ← u1, Party.opened]
    split
    · exact absurd ‹_› (hk _)
    · exact if_neg fun c => hn c.1
  refine spec_mono (decoded W (deg P) s.ring s.count hs.ring hs.count u p' c') ?_
  rintro ⟨o, p'', c''⟩ ⟨rfl, rfl, ⟨rfl, e1⟩ | ⟨d, y, rfl, e1, hd⟩⟩ <;> unfold Gave <;> rw [eo, e1]
  · rfl
  · exact ⟨hd, fun _ => (has_of_decode hs.ring e1).there, by simp [hv], u3, u1 ▸ hc'⟩
end Read

theorem read_spec (W : Words64) {P : Plan} (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) (hu : (step P p).unseen.val = 0) (r : run.Run) (hm : r.me.val < 32)
    (reply : Slice U8) (pos : Array Usize 2#usize) (c : mldsa.keccak.Xof) {a b n : ℕ} {g e : Bytes} (hpos : nats pos.val = [a, b])
    (ha : a + replied (step P p) r.me.val ≤ reply.val.length) (hb : b + ownBytes (step P p) r.me.val ≤ r.lists.val.length) (hc : Chains c n g e) :
    run.Run.read r (step P p) reply pos c ⦃ o pos' c' => Read.Gave P (step P p) r.me.val (bytes reply.val) (bytes r.lists.val) a b n g e o pos' c' ⦄ := by
  have M := umax W
  have C := cap_eq
  have hs := h.sized hp
  have ht := Read.portions_take h hp hm
  have hpos' := Relay.replied_pos h hp r.me.val
  have hrep := stepReplied_spec W _ r.me hs hm hu
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hvo, ok⟩ := h.steps p hp
  generalize step P p = s at *
  have nv (hk : ∀ k, s.kind ≠ .Cut k) : s.voids = none := Option.eq_none_iff_forall_ne_some.2 fun v e => (hvo v e).elim hk
  have nl (hk : ∀ k, s.kind ≠ .Loose k) : ¬ IsLoose s := fun ⟨t, e⟩ => hk t e
  unfold run.Run.read
  step with size_spec W s hs as ⟨len, hl⟩
  cases ek : s.kind with
  | Input j =>
    simp only [bind_tc_ok]
    exact Read.whole_spec W hs r reply pos c j len (decide (j.val = r.me.val)) (by simp) hl (by simp [ek]) (nl (by simp [ek])) (nv (by simp [ek]))
      (by simp [portions, ek]) ht hpos ha hb hc
  | Note j =>
    simp only [bind_tc_ok]
    exact Read.whole_spec W hs r reply pos c j len (decide (j.val = r.me.val)) (by simp) hl (by simp [ek]) (nl (by simp [ek])) (nv (by simp [ek]))
      (by simp [portions, ek]) ht hpos ha hb hc
  | Loose j =>
    have lo : IsLoose s := ⟨j, ek⟩
    have hp : portions s r.me.val = [(false, replied s r.me.val, false)] := by simp [portions, ek]
    have h0 : ownBytes s r.me.val = 0 := by simp [ownBytes, ek]
    obtain ⟨l, el, hl'⟩ := spec_imp_exists hrep
    simp only [el, bind_tc_ok]
    step with Read.listed_spec r reply pos core.num.Usize.MAX l false (Read.not_me W hm) hpos (by simpa [Read.theirs, hl'] using ha)
      (by simpa [Read.mine, h0] using hb) as ⟨u, p', u1, u2, u3⟩
    have u3 : nats p'.val = [a + replied s r.me.val, b + ownBytes s r.me.val] := by simpa [Read.theirs, Read.mine, hl', h0] using u3
    have ec : Chains c n g (e ++ rebuild (portions s r.me.val) ((bytes reply.val).drop a) ((bytes r.lists.val).drop b)) := by
      simpa [hp, rebuild] using hc
    have eo : Party.opened s r.me.val (Read.entry s r.me.val (bytes reply.val) (bytes r.lists.val) a b) =
        if ¬ Gets s r.me.val then some (.none, .none) else (decode s.ring s.count.val (bytes u.val)).map (·, .none) := by
      rw [Read.entry, if_pos lo, u1, Party.opened, hl']
      simp [ek, lo, rebuild]
    split <;> rename_i z
    · have : ¬ Gets s r.me.val := fun c => by have := hpos'.2 c; rw [← hl', z] at this; cases this
      rw [spec_ok]
      unfold Read.Gave
      rw [eo, if_pos this]
      exact ⟨trivial, fun c => (c lo).elim, by simp [nv (by simp [ek])], u3, ec⟩
    · have : Gets s r.me.val := hpos'.1 (Nat.pos_of_ne_zero fun c => z (UScalar.eq_of_val_eq (hl'.trans c)))
      refine spec_mono (Read.decoded W (deg P) s.ring s.count hs.ring hs.count u p' c) ?_
      rintro ⟨o, p'', c''⟩ ⟨rfl, rfl, ⟨rfl, e1⟩ | ⟨d, y, rfl, e1, hd⟩⟩ <;> unfold Read.Gave <;> rw [eo, if_neg (not_not.2 this), e1]
      · rfl
      · exact ⟨hd, fun c => (c lo).elim, by simp [nv (by simp [ek])], u3, ec⟩
  | Cut k =>
    rw [ek] at ok
    obtain ⟨hring, -, -, hg, -, -, hkb, hb13, -, w, hw, w1, w2, w3, -⟩ := ok
    have hcap := hs.count
    have gl : s.count.val / k.group.val ≤ s.count.val := Nat.div_le_self _ _
    have p13 : 2 ^ k.kept.val ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [bind_tc_ok]
    step as ⟨S, hS⟩
    step as ⟨groups, h1⟩
    have ln : S.val.length = (listed s.senders.val).length := by rw [← hS, nats_length]
    have l32 := listed_le s.senders.val
    have gn : groups.val * S.val.length ≤ s.count.val * 32 := Nat.mul_le_mul (by omega) (by omega)
    have : groups.val * S.len.val ≤ Usize.max := by simp; omega
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with fromElem_spec core.clone.CloneU64 0#u64 rfl i2 as ⟨vo, hv⟩
    have hp : portions s r.me.val = ((nats S.val).map fun j => (decide (j = r.me.val), listBytes s k, true)) ++
      [(false, (s.count.val * k.kept.val + 7) / 8, true)] := by simp [portions, ek, hS]
    refine spec_mono (Read.cut_loop W (deg P) r hm reply pos c k.kept s.count groups S.len S vo (by simp) (by simp; omega) (by omega) hcap
      (by omega) (by rw [listBytes, h1]) rfl hp rfl (by rw [hv, e2, e1]; rfl) hpos (ht.1 ▸ ha) (ht.2 ▸ hb) hc) ?_
    have en : S.len.val = (listed s.senders.val).length := by simpa using ln
    have no : ¬ IsLoose s := nl (by simp [ek])
    rintro ⟨o, p', c'⟩ (⟨rfl, z⟩ | ⟨vals, x, l, values, rfl, z1, z2, z3, z4, z5, z6⟩) <;> unfold Read.Gave <;>
      rw [Read.entry, if_neg no, Party.opened] <;> simp only [ek, ← en, ← h1]
    · rcases z with z | z <;> simp only [z, Option.bind_none, Option.map_none, Option.bind_fun_none] <;> rfl
    · rw [z1, Option.bind_some, z2, Option.map_some]
      obtain ⟨-, l1, l2, -⟩ := Codes.unpack_some z2
      refine ⟨?_, fun _ => by rw [Codes.residuesOf_eq]; nofun, fun u hu => ?_, ht.1 ▸ ht.2 ▸ z5, z6⟩
      · rw [hring, Codes.residuesOf_eq, ← z3]
        exact ⟨rfl, by rw [← l1, ← z3, nats_length], fun y hy => (l2 _ (z3 ▸ List.mem_map_of_mem hy)).trans (p13.trans_lt (by norm_num)),
          by simp [nats, res]⟩
      · obtain rfl : u = w := Option.some.inj ((Option.mem_def.1 hu).symm.trans hw)
        rw [w2, w3, ← listed_length, ← en, ← h1]
        exact ⟨rfl, z4⟩
  | _ =>
    simp only [bind_tc_ok]
    exact Read.whole_spec W hs r reply pos c _ len false (Read.not_me W hm) hl (by simp [ek]) (nl (by simp [ek])) (nv (by simp [ek]))
      (by simp [portions, ek]) ht hpos ha hb hc

end Refine.SeedEngine.Batch.Proof
