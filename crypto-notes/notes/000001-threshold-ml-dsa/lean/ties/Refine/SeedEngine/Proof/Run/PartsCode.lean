import Refine.SeedEngine.Statement.PartsTaken
import Refine.SeedEngine.Proof.Terms.Base
import Refine.SeedEngine.Proof.Bundle.Weights
import Refine.SeedEngine.Proof.PartHash
/-! # A run: the parts of a reply -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof

/-! ## The words -/
theorem all_or_none {f a b : U8} {k : ℕ} {c d : U64} (ha : a.val = f.val >>> k) (hb : b.val = (a &&& 1#u8).val) (hc : c.val = b.val)
    (hd : d.val = (2 ^ 64 - c.val) % 2 ^ 64) {t : ℕ} (ht : t < 64) : d.val.testBit t = f.val.testBit k := by
  have e : b.val = (f.val.testBit k).toNat := by
    rw [hb, UScalar.val_and, ha]
    show f.val >>> k &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
  rw [hd, hc, e]
  cases f.val.testBit k
  · simp
  · show (2 ^ 64 - 1).testBit t = true
    rw [Nat.testBit_two_pow_sub_one]; simpa using ht
theorem loop_spec {m : ℕ} (hm : m ≤ 8) (w : Usize) (x y : alloc.vec.Vec U64) (f : U8) (lx : x.val.length = m * w.val) (ly : y.val.length = w.val) :
    run.parts.Run.take_part_loop ⟨0#usize, x.len⟩ w x y f ⦃ z => z.val.length = x.val.length ∧ ∀ e < m, ∀ i < 64 * w.val,
      bit z.val (64 * (e * w.val) + i) = (bit x.val (64 * (e * w.val) + i) ^^ (bit y.val i && f.val.testBit e)) ⦄ := by
  unfold run.parts.Run.take_part_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec U64) => z.val.length = x.val.length ∧ ∀ t < x.val.length, ∀ b < 64, (z.val[t]!).val.testBit b =
    ((x.val[t]!).val.testBit b ^^ (decide (t < k) && ((y.val[t % w.val]!).val.testBit b && f.val.testBit (t / w.val))))) _ _ _ _
    (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' z hi e ⟨lz, I⟩
    have hi : i.val < x.val.length := by simpa using hi
    have w0 : 0 < w.val := Nat.pos_of_ne_zero fun c => by rw [c, Nat.mul_zero] at lx; omega
    have q8 : i.val / w.val < 8 := (Nat.div_lt_iff_lt_mul w0).2 (by have := Nat.mul_le_mul_right w.val hm; omega)
    have := Nat.mod_lt i.val w0
    simp only [run.parts.Run.take_part_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨i9, back, h9, eb⟩
    step as ⟨i10, h10⟩
    refine ⟨_, rfl, by simp [eb, lz], fun t ht b hb => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    by_cases c : t = i.val
    · subst c
      have old := I _ ht b hb
      rw [getElem!_pos z.val _ (by omega), ← h9] at old
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, h10, UScalar.val_xor, Nat.testBit_xor, old, h8, UScalar.val_and, Nat.testBit_and,
        all_or_none h4 h5 (by rw [h6]; simp) h7 hb, h3, ← h1, getElem!_pos y.val _ (by omega), h2]
      simp
    · have : (z.val.set i.val i10)[t]! = z.val[t]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
      rw [this, I t ht b hb, show decide (t < i.val + 1) = decide (t < i.val) from decide_eq_decide.2 (by omega)]
  · rintro it it' z e ⟨lz, I⟩
    simp only [run.parts.Run.take_part_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lz, fun e he i hi => ?_⟩
    have q : i / 64 < w.val := by omega
    have lt : e * w.val + i / 64 < x.val.length := by have := Nat.mul_le_mul_right w.val (show e + 1 ≤ m from he); rw [Nat.succ_mul] at this; omega
    have a1 : (64 * (e * w.val) + i) / 64 = e * w.val + i / 64 := by omega
    have a2 : (64 * (e * w.val) + i) % 64 = i % 64 := by omega
    rw [bit_eq, bit_eq, bit_eq, a1, a2, I _ lt _ (Nat.mod_lt _ (by norm_num)), Nat.mul_comm e, Nat.mul_add_mod, Nat.mod_eq_of_lt q,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt q]
    simp [Nat.mul_comm w.val, lt]
theorem planes_veiled {m c : ℕ} {a b r : List U64} {x y : List K} {f : U8} {φ : K} (ha : Planes m m c a x) (hb : Planes m 1 c b y)
    (hf : IsE m f φ) (hl : r.length = a.length) (h : ∀ e < m, ∀ i < 64 * ((c + 63) / 64),
      bit r (64 * (e * ((c + 63) / 64)) + i) = (bit a (64 * (e * ((c + 63) / 64)) + i) ^^ (bit b i && f.val.testBit e))) :
    Planes m m c r (List.zipWith (fun u v => u + φ * v) x y) := by
  refine ⟨hl.trans ha.1, fun e he i h1 h2 => by rw [h e he i h2, ha.2.1 e he i h1 h2, hb.high h1]; rfl, ?_⟩
  rw [ha.eq, hb.eq, zip_range]
  refine List.map_congr_left fun i hi => ?_
  have hi : i < 64 * ((c + 63) / 64) := by have := List.mem_range.1 hi; omega
  rw [pt_one, ← hf.2, inE, digits_eq _ hf.1, pt, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [h e (Finset.mem_range.1 he) i hi, bitK_xor]
  cases bit b i <;> cases f.val.testBit e <;> simp [bitK, add_mul]

/-! ## One place -/
theorem seen_kept {s : Step} (k : s.kind = .Kept) (v : ℕ) : seenBytes s v = if s.unseen.val.testBit v then 0 else size s := by
  simp [seenBytes, Hides, replied, k]

theorem takesPart_holds : TakesPart := by
  intro W r p a reply parts m n g E s h small me S room H y
  obtain ⟨kind, ring, c0, c1, slot⟩ := h.gate
  have big := umax W
  have cp := cap_eq
  have n31 := h.terms.2.2.1
  have dg := small.1.bounds
  unfold run.parts.Run.take_part
  step with step_at p h.place as ⟨t, ht⟩
  change t = s at ht
  subst ht
  rcases ea : s.mask with _ | u
  · exact (spec_ok _).2 (by simp [y, partTaken, ea, S])
  rcases eo : s.out with _ | o
  · exact (spec_ok _).2 (by simp [y, partTaken, ea, eo, S])
  obtain ⟨⟨u1, u2, u3⟩, o1, o2, o3⟩ := h.wires u ea o eo
  change s.kind = _ at kind
  change s.ring = _ at ring
  change 0 < s.count.val at c0
  change s.count.val < _ at c1
  change s.slot.val < _ at slot
  change _ = s.count.val at u3 o3
  have lp := S.points.1
  have same : ({ s with mask := some u, out := some o } : Step) = s := by rw [← ea, ← eo]
  dsimp only
  rw [same]
  step as ⟨d, back, hd, eb⟩
  step with stepSeen_spec W s r.me ⟨.inl (.inl ring), c0, c1, by simp [kind]⟩ (by omega) as ⟨len, hlen⟩
  step as ⟨w, hw⟩
  have hx := S.points.2 u.val (by omega)
  rw [← hd, u2, u3] at hx
  have S1 := S.set_point (w := u.val) (isVec_none.2 rfl) (a := back .None) (by simp [eb])
  have l1 : (back .None).val.length = r.plan.nodes.val.length := by simp [eb, lp]
  have keep (c : s.unseen.val.testBit r.me.val ∨ ¬ (m.points u.val).There) : (do
      let at1 ← a + len
      let (_, back1) ← (back .None).index_mut_usize o
      ok (core.result.Result.Ok (), { r with store := { r.store with points := back1 d } }, at1, parts) :
        Result (core.result.Result Unit Abort × run.Run × Usize × Slice mldsa.keccak.Xof)) ⦃ o r' a' parts' =>
      r' = { r with store := r'.store } ∧ Stands r.plan r'.store y.2 ∧ match y.1 with
        | .ok b => o = .Ok () ∧ a'.val = a.val + seenBytes s r.me.val ∧ parts'.val.length = parts.val.length ∧
            Hashing parts'.val n g (update E s.part.val (E s.part.val ++ b))
        | .error e => o = .Err e ⦄ := by
    have := reply.property
    step as ⟨a1, ha1⟩
    step as ⟨_, back1, _, e1⟩
    simp only [y, partTaken, ea, eo, if_pos c]
    refine ⟨S1.set_point (w := o.val) (o2 ▸ o3 ▸ hx) (a := back1 d) (by simp [e1]) fun k l q => ?_, ha1.trans (by rw [hlen]), by simpa using H⟩
    rw [q] at hx
    cases d <;> simp [IsVec] at hx
  by_cases th : (m.points u.val).There
  swap
  · obtain rfl : d = .None := by by_contra c; exact th (hx.there.1 c)
    exact keep (.inr th)
  obtain ⟨x, μ, rfl, eμ, px⟩ := Terms.bits_of hx th
  dsimp only
  have sz : size s = (s.count.val + 7) / 8 := by simp [size, kind, ring, ringBytes]
  split <;> rename_i pos
  swap
  · refine keep (.inl ?_)
    by_contra c
    rw [seen_kept kind, if_neg c, sz] at hlen
    scalar_tac
  have out : ¬ s.unseen.val.testBit r.me.val := fun c => by rw [seen_kept kind, if_pos c] at hlen; scalar_tac
  have := reply.property
  step as ⟨i, hi⟩
  step as ⟨b, hb, _⟩
  have eb' : bytes b.val = piece (bytes reply.val) a.val (seenBytes s r.me.val) := by
    rw [hb, piece, List.slice, hi, ← hlen]; simp [bytes, List.map_take, List.map_drop]
  step with take_bits_spec W b s.count (by omega) as ⟨q, hq⟩
  rw [eb'] at hq
  simp only [y, partTaken, ea, eo, out, th, not_true, or_self, if_false, Bool.false_eq_true, decode]
  cases eu : unpackBits s.count.val (piece (bytes reply.val) a.val (seenBytes s r.me.val)) with
  | none =>
    rw [eu] at hq
    cases q <;> simp only [Matches, orElse] at hq
    subst hq
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, Option.map_none]
    exact (spec_ok _).2 ⟨rfl, S1, rfl⟩
  | some N =>
    rw [eu] at hq
    rcases q with v | _ <;> simp only [Matches, orElse] at hq
    have pv : Planes (deg r.plan) 1 s.count.val v.val (bitsOf s.count.val N).ks := planes_one.2 ⟨hq.1, by
      rw [hq.2]; unfold unpackBits at eu; split at eu <;> simp_all, by rw [hq.2]; rfl⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Option.map_some]
    step with slot_spec _ s.slot h.terms slot as ⟨z, hz⟩
    step with phiE_spec r.plan.terms.n.val r.small s.unseen r.me z small hz (points_fit h.terms) h.part.1 me (by omega) as ⟨f, hf⟩
    have lt := h.part.2
    step as ⟨x1, back1, hx1, e1⟩
    step as ⟨i2, hi2⟩
    step as ⟨b1, hb1, _⟩
    have eb1 : bytes b1.val = piece (bytes reply.val) a.val (seenBytes s r.me.val) := by
      rw [hb1, piece, List.slice, hi2, ← hlen]; simp [bytes, List.map_take, List.map_drop]
    step with InPart.absorb (hx1 ▸ H _ lt) b1 as ⟨x2, hx2⟩
    have ew : w.val = (s.count.val + 63) / 64 := by omega
    step with loop_spec (m := deg r.plan) (by omega) w x v f (ew ▸ px.1) (ew ▸ hq.1) as ⟨x3, l3, h3⟩
    step as ⟨a1, ha1⟩
    step as ⟨_, back2, _, e2⟩
    refine ⟨S1.set_point (w := o.val) (d := .Words x3) ?_ (a := back2 (.Words x3)) (by simp [e2]) (by simp [veiled]), ha1.trans (by rw [hlen]), by simp [e1], fun j hj => ?_⟩
    · rw [o2, o3, veiled, eμ]
      exact ⟨rfl, planes_veiled px pv hf l3 (ew ▸ h3)⟩
    · simp only [e1, Slice.set_val_eq, List.length_set] at hj ⊢
      by_cases c : j = s.part.val
      · subst c
        rw [List.getElem_set_self, update_self, ← eb1]; exact hx2
      · rw [List.getElem_set_ne (Ne.symm c), update_of_ne c]; exact H j hj

/-! ## The end of the round -/
theorem holds_true (r : run.Run) (u : U64) : run.Run.holds r u ⦃ b => b = true ⦄ := by
  unfold run.Run.holds
  step as ⟨b, hb⟩
  simp [hb]
theorem closesParts_holds : ClosesParts := by
  intro r Z parts rest c n g e E me lp H hc room
  unfold run.parts.Run.close_parts run.parts.Run.close_parts_loop
  have ev : ((alloc.vec.Vec.deref_mut parts).2 (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut parts).1)).val = parts.val.reverse := by
    simp [alloc.vec.Vec.deref_mut, core.slice.Slice.reverse]; rfl
  simp only [lift, bind_tc_ok, Aeneas.Std.uncurry_apply_pair]
  let piece (i : ℕ) : Bytes := if (nats Z.val)[i]!.testBit r.me.val then (bytes rest.val).take 64 else partHash n g i (E i)
  refine index_loop _ (fun k (y : alloc.vec.Vec mldsa.keccak.Xof × mldsa.keccak.Xof) => y.1.val = (parts.val.drop k).reverse ∧
    Chains y.2 n g (e ++ (List.range k).flatMap piece)) _ _ _ _ (by simp) ⟨ev, by simpa using hc⟩ ?_ ?_
  · rintro i it it' ⟨l, ch⟩ hi nx ⟨I1, I2⟩
    have hi : i.val < Z.val.length := by simpa using hi
    dsimp only at I1 I2
    simp only [run.parts.Run.close_parts_loop.body, nx, bind_tc_ok, rule.PART_HASHES]
    step as ⟨o, l', ho, hl'⟩
    rw [I1, List.drop_eq_getElem_cons (by omega), List.reverse_cons] at ho hl'
    rw [List.getLast?_concat] at ho
    rw [List.dropLast_concat] at hl'
    step as ⟨u, hu⟩
    step with holds_true as ⟨b, hb⟩
    subst ho hb
    simp only [if_true]
    step with InPart.digest (H i.val (by omega)) as ⟨own, hown⟩
    step as ⟨U, hU⟩
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    have bt := bit_one ha ha1
    have eZ : (nats Z.val)[i.val]! = U.val := by rw [getElem!_pos _ _ (by simpa using hi), hU]; simp [nats]
    split <;> rename_i q
    · have inn : U.val.testBit r.me.val = true := by
        rw [q] at bt
        by_contra c
        rw [Bool.eq_false_iff.2 c] at bt
        cases bt
      have := room ⟨U, hU ▸ List.getElem_mem hi, inn⟩
      step as ⟨s, hs, _⟩
      step with Chains.absorb I2 s as ⟨ch', hch⟩
      refine ⟨_, rfl, hl', ?_⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
      have : piece i.val = bytes s.val := by simp only [piece, eZ, inn, if_true]; simp [hs, List.slice, bytes, List.map_take]
      rwa [this]
    · have out : U.val.testBit r.me.val = false := by
        by_contra c
        rw [Bool.not_eq_false] at c
        exact q (UScalar.eq_of_val_eq (by rw [bt, c]; rfl))
      step as ⟨s, hs⟩
      step with Chains.absorb I2 s as ⟨ch', hch⟩
      refine ⟨_, rfl, hl', ?_⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
      rw [hs, to_slice_val, hown] at hch
      have : piece i.val = partHash n g i.val (E i.val) := by simp only [piece, eZ, out, Bool.false_eq_true, if_false]
      rwa [this]
  · rintro it it' ⟨l, ch⟩ nx ⟨-, I2⟩
    simp only [run.parts.Run.close_parts_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [closing, piece] using I2⟩

theorem readsAll_holds : ReadsAll := fun Z j r g E T rest h =>
  List.flatMap_congr fun i hi => by
    have := h i (List.mem_range.1 hi)
    split <;> rename_i c
    · rwa [if_pos c] at this
    · rw [if_neg c] at this; rw [this]

/-! ## The rules on plans -/
theorem entered (l : List Step) (one : ∀ s ∈ l, ∀ s' ∈ l, s.unseen.val ≠ 0 → s'.unseen.val ≠ 0 → s'.part = s.part → s'.unseen = s.unseen) :
    ∀ s ∈ l, s.unseen.val ≠ 0 → s.part.val < (l.foldl enterPart []).length ∧ (l.foldl enterPart [])[s.part.val]! = s.unseen.val := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | append_singleton l a ih =>
    intro s hs nz
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, enterPart]
    have ih := ih fun s h s' h' => one s (List.mem_append_left _ h) s' (List.mem_append_left _ h')
    generalize l.foldl enterPart [] = Z at ih ⊢
    split <;> rename_i c
    · rcases List.mem_append.1 hs with h | h
      exacts [ih s h nz, absurd (List.mem_singleton.1 h ▸ c) nz]
    by_cases e : a.part = s.part
    · have lt : s.part.val < Z.length + (s.part.val + 1 - Z.length) := by omega
      rw [one s hs a (by simp) nz c e, e]
      simp [lt]
    · have ne : a.part.val ≠ s.part.val := fun q => e (UScalar.eq_of_val_eq q)
      obtain ⟨h1, h2⟩ := ih s ((List.mem_append.1 hs).resolve_right fun h => e (List.mem_singleton.1 h ▸ rfl)) nz
      refine ⟨by simp; omega, ?_⟩
      rw [← h2]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne ne, List.getElem?_append_left h1]
theorem partsFit_holds : PartsFit := by
  intro P h ok p hp s nz lt
  obtain ⟨kind, ring, -, one⟩ := ok p hp nz
  obtain ⟨-, c0, c1, r1, r2, -, -, slot, -, -, -, -, mask, out, -⟩ := h.steps p hp
  have mem : ∀ q, q ∈ places P s.round.val ↔ q < P.steps.val.length ∧ (step P q).round.val = s.round.val := fun q => by
    rw [h.rounds _ r1 r2]; simp [s]
  have key := entered ((places P s.round.val).map (step P)) (fun a ha b hb na nb e => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    exact (ok x ((mem x).1 hx).1 na).2.2.2 y ((mem y).1 hy).1 nb (UScalar.eq_of_val_eq (((mem y).1 hy).2.trans ((mem x).1 hx).2.symm)) e)
    s (List.mem_map_of_mem ((mem p).2 ⟨hp, rfl⟩)) nz
  exact ⟨⟨h.terms, hp, ⟨kind, ring, c0, c1, slot⟩, ⟨lt, key.1⟩, fun a ha o ho => ⟨ring ▸ (mask a ha).1, ring ▸ out o ho⟩⟩, key.2⟩

end Refine.SeedEngine.Batch.Proof.Parts
