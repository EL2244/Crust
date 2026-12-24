import Refine.MoulinMajorityFull.Proof.AuditDrawLoops
import Refine.MoulinMajorityFull.Proof.Quorum
open MoulinMajority
open _root_.Rust moulin_majority_full.audit
noncomputable section
namespace Refine.MoulinMajorityFull.Audit
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext]

@[step] theorem seed_hash_spec (seed nonce : Slice U8) (seat : U16) (c : Usize) (hc : c.val < 2 ^ 16) :
    audit.seed_hash seed nonce seat c ⦃ r =>
      bytes r.val = (X.gOf "seed" [bytes seed.val, bytes nonce.val, MoulinMajority.le 2 seat.val, MoulinMajority.le 2 c.val]).read 0 192 ⦄ := by
  unfold audit.seed_hash
  have e : (UScalar.cast .U16 c).val = c.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hc
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (g_under_spec seed (spells_toStr "seed" (by decide +kernel)) _) fun s hs => ?_
  replace hs : Opens s (X.gOf "seed" [bytes seed.val, bytes nonce.val, MoulinMajority.le 2 seat.val, MoulinMajority.le 2 c.val]) := by
    rw [← e, ← u16_to_le, ← u16_to_le]
    simpa [parts, Array.make] using hs
  generalize X.gOf "seed" _ = g at hs ⊢
  step with hs.at.bytes 192#usize (by simp) as ⟨a, _, h, _⟩
  exact h
omit X in
theorem rounds_spec {c R no} (h : Rounders c R no) (place : Usize) : is_rounder c place ⦃ b => b = decide (place.val < R) ⦄ := by
  unfold is_rounder
  refine spec_bind h.places fun r ⟨_, e⟩ => (spec_ok _).2 ?_
  rw [← e]; simp
def auditsOf : task.Kind → ℕ → ℕ | .Packed, K => max 4 (K / 4) | _, K => K
omit X in
theorem auditsOf_le (kind) {K} (h : K ≤ 32) : auditsOf kind K ≤ 32 := by cases kind <;> simp only [auditsOf] <;> omega
omit X in
theorem audits_spec (kind : task.Kind) (tries : Usize) : audit.audits kind tries ⦃ n => n.val = auditsOf kind tries.val ⦄ := by
  unfold audit.audits
  have e : task.Kind.Insts.CoreCmpPartialEqKind.eq kind .Packed = ok (kind matches .Packed) := by
    cases kind <;> simp [task.Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, task.Kind.read_discriminant]
  rw [e]
  cases kind <;> simp only [bind_tc_ok, if_true, auditsOf, Bool.false_eq_true, if_false] <;> step* <;> scalar_tac
omit X in
theorem candidates_spec (kind : task.Kind) (tries : Usize) (ht : tries.val ≤ 32) : audit.candidates kind tries ⦃ n =>
    n.val = tries.val + auditsOf kind tries.val ⦄ := by
  unfold audit.candidates
  have := Code.usize_big
  step with audits_spec as ⟨i, e⟩
  have := auditsOf_le kind ht
  step as ⟨n, en⟩
  rw [en, e]
omit X in
theorem audits_kind {G : Setup} (t : MoulinMajority.Task G) : auditsOf (kindOf t) t.attempts = t.audits := by
  unfold Task.audits
  split
  · have := mt kindOf_packed.1 (not_not.2 ‹t.slots = 0›)
    cases e : kindOf t <;> first | rfl | exact absurd e this
  · rw [kindOf_packed.2 ‹_›]; rfl
omit X in
theorem seeds_of_spec {G : Setup} {t : MoulinMajority.Task G} {c R no} (h : Rounders c R no) (hk : c.kind = kindOf t) (place tries : Usize)
    (e : tries.val = t.attempts) (ht : t.attempts ≤ 32) : audit.seeds_of c place tries ⦃ n => n.val = if place.val < R then t.candidates else 0 ⦄ := by
  unfold audit.seeds_of
  step with rounds_spec h as ⟨b, eb⟩
  split
  · step with candidates_spec c.kind tries (by omega) as ⟨n, en⟩
    rw [if_pos (by simpa [eb] using ‹b = true›), en, hk, e, audits_kind]; rfl
  · rw [if_neg (by simpa [eb] using ‹¬ b = true›)]; exact (spec_ok _).2 rfl
theorem stream_spec (on : audit.Rounding) (seed : Slice U8) (seat : U16) (c : Usize) (hc : c.val < 2 ^ 16) (j : U16) :
    on.stream seed seat c j ⦃ s => Opens s
      (X.gOf "dither" [bytes seed.val, bytes on.rid.val, bytes on.first_salt.val, MoulinMajority.le 2 seat.val, MoulinMajority.le 2 c.val, MoulinMajority.le 2 j.val]) ⦄ := by
  unfold audit.Rounding.stream
  have e : (UScalar.cast .U16 c).val = c.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hc
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (g_under_spec seed (spells_toStr "dither" (by decide +kernel)) _) fun s hs => ?_
  rw [← e, ← u16_to_le, ← u16_to_le, ← u16_to_le]
  simpa [parts, Array.make] using hs
theorem part_spec (on : audit.Rounding) {f} (hk : Thins on f) (seed : Slice U8) (seat : U16) (c : Usize)
    (hc : c.val < 2 ^ 16) (part : Usize) (hp : part.val = 1 ∨ part.val = 2) : on.part seed seat c part ⦃ v =>
      let g (j : ℕ) := X.gOf "dither" [bytes seed.val, bytes on.rid.val, bytes on.first_salt.val, MoulinMajority.le 2 seat.val, MoulinMajority.le 2 c.val, MoulinMajority.le 2 j]
      ints (show alloc.vec.Vec I64 from v).val = if part.val = 1 then (List.range 1280).map (drawGa g (Draw.thin f).d1)
        else (List.range 1536).map (drawGa (after 4 g) (Draw.thin f).d2) ⦄ := by
  unfold audit.Rounding.part
  have e : (UScalar.cast .U16 part).val = part.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  simp only [Std.lift, bind_tc_ok]
  generalize UScalar.cast .U16 part = p at e ⊢
  have p1 : 1 ≤ p.val := by omega
  have p2 : p.val ≤ 2 := by omega
  step as ⟨i1, e1⟩
  step as ⟨first, e0⟩
  have f4 : first.val ≤ 4 := by omega
  refine spec_bind (stream_spec on seed seat c hc first) fun s0 h0 => ?_
  step as ⟨j1, f1⟩
  refine spec_bind (stream_spec on seed seat c hc j1) fun s1 h1 => ?_
  step as ⟨j2, f2⟩
  refine spec_bind (stream_spec on seed seat c hc j2) fun s2 h2 => ?_
  step as ⟨j3, f3⟩
  refine spec_bind (stream_spec on seed seat c hc j3) fun s3 h3 => ?_
  refine spec_mono (Draw.dither_opens _ _ part (g := fun j => X.gOf "dither"
    [bytes seed.val, bytes on.rid.val, bytes on.first_salt.val, MoulinMajority.le 2 seat.val, MoulinMajority.le 2 c.val, MoulinMajority.le 2 (first.val + j)]) (fun j hj => ?_) hk.1 hk.2 hp) fun v hv => ?_
  · have : j < 4 := by simpa using hj
    rw [f1] at h1; rw [f2] at h2; rw [f3] at h3
    interval_cases j
    exacts [h0, h1, h2, h3]
  · rw [hv]
    split
    · simp only [show first.val = 0 by omega, Nat.zero_add]
    · rw [show first.val = 4 by omega]; rfl
omit X in
theorem tab_ints {l : List I64} {n f} (h : ints l = (List.range n).map f) : Tab IsZ l n f := by
  have e : l.length = n := by simpa using congrArg List.length h
  refine ⟨e, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simpa [IsZ, ints, List.getElem?_eq_getElem hi, List.getElem?_range (e ▸ hi)] using this
theorem dithers_spec (on : audit.Rounding) {f} (hk : Thins on f) (seed : Slice U8) (seat : U16) (c : Usize)
    (hc : c.val < 2 ^ 16) : on.dithers seed seat c ⦃ v => Tab IsZ (show alloc.vec.Vec I64 from v).val 2816
      (flat (dithersOf X.toTables (Draw.thin f) (bytes on.rid.val) (bytes on.first_salt.val) (bytes seed.val) seat.val c.val)) ⦄ := by
  unfold audit.Rounding.dithers
  step with part_spec on hk seed seat c hc 1#usize (by simp) as ⟨a, ha⟩
  step with part_spec on hk seed seat c hc 2#usize (by simp) as ⟨b, hb⟩
  rw [if_pos trivial] at ha
  rw [if_neg (by decide)] at hb
  have la : a.val.length = 1280 := by simpa using congrArg List.length ha
  have lb : b.val.length = 1536 := by simpa using congrArg List.length hb
  have := Code.usize_big
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
  refine spec_bind (extend_any _ (fun _ => rfl) a b.deref (by rw [deref_val]; omega)) fun v e => (spec_ok _).2 ?_
  show Tab IsZ v.val (1280 + 1536) _
  rw [e, deref_val]
  refine ((tab_ints ha).congr fun i hi => ?_).append ((tab_ints hb).congr fun i hi => ?_)
  · simp [flat, dithersOf, ditherOf, nth, hi]
  · simp only [flat, dithersOf, ditherOf, nth, Nat.add_sub_cancel_left, if_neg (show ¬ 1280 + i < 1280 by omega),
      dif_pos (show i < 6 * 256 from hi)]
omit X in
theorem dithers_lt (X : Tables) {f} (hf : 1 ≤ f ∧ f ≤ 63) (rid nu seed seat c) {g : ℕ} (hg : g < 2816) :
    |flat (dithersOf X (Draw.thin f) rid nu seed seat c) g| < 2 ^ 62 := by
  unfold dithersOf
  generalize (fun j => X.gOf "dither" [seed, rid, nu, MoulinMajority.le 2 seat, MoulinMajority.le 2 c, MoulinMajority.le 2 j]) = s
  by_cases h : g < 1280
  · simp only [flat, ditherOf, nth, if_pos h, dif_pos (show g < 5 * 256 from h)]
    exact Draw.dither_lt hf s (d := (Draw.thin f).d1) (i := g) (by simp) (by omega)
  · simp only [flat, ditherOf, nth, if_neg h, dif_pos (show g - 1280 < 6 * 256 by omega)]
    exact Draw.dither_lt hf (after 4 s) (d := (Draw.thin f).d2) (i := g - 1280) (by simp) (by omega)
theorem counted_spec (rid : Array U8 64#usize) (dr : Slice U8) {T : ℕ} (hT : T ≤ 32) (K C : Usize) (ht : K.val ≤ 32) (hC : C.val = T + K.val)
    (keepers : Bool) (hs : Served (X.gOf "audit" [bytes rid.val, bytes dr.val]) K.val (T + K.val) 0) :
    audit.Drawn.counted rid dr (Array.make 2#usize [K, C]) keepers ⦃ d => let a := X.gOf "audit" [bytes rid.val, bytes dr.val]
      let drawn := audited a K.val (List.range (T + K.val)) 0
      DrawnOf d T K.val drawn.1 (fun g n => (nth a (drawn.2 + (2816 * K.val * g + n) / 8)).val.testBit (n % 8)) ∧ d.signers = keepers ⦄ := by
  unfold audit.Drawn.counted
  step as ⟨tries, e0⟩
  step as ⟨n, e1⟩
  obtain rfl : tries = K := e0
  obtain rfl : n = C := e1
  have big := Code.usize_big
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (g_spec (spells_toStr "audit" (by decide +kernel)) _) fun s ho => ?_
  replace ho : Opens s (X.gOf "audit" [bytes rid.val, bytes dr.val]) := by simpa [parts, Array.make] using ho
  generalize X.gOf "audit" [bytes rid.val, bytes dr.val] = a at *
  step as ⟨taken, ht1, ht2⟩
  step with all_spec n as ⟨live, hl⟩
  refine spec_bind (draws_spec hT tries ht s live taken ho.at hs (hC ▸ hl) (by
    rw [Marks, ht1, hC]; exact Tab.replicate fun i _ => by simp)) ?_
  rintro ⟨s', live', taken'⟩ ⟨A, start, m, r, l, t⟩
  dsimp only at r l t ⊢
  unfold audit.ROWS dist.COORDINATES
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨rows, hr1, hr2⟩
  step with marked_spec n (hC ▸ t) as ⟨aud, ha⟩
  have len : rows.val.length = 14080 * tries.val := by scalar_tac
  have st : start ≤ 1026 * 32 := m.2.2.1.trans (by omega)
  simp only [alloc.vec.Vec.deref_mut]
  refine spec_bind (r.fill rows.slice (by show start + rows.val.length ≤ _; omega)) ?_
  rintro ⟨_, o⟩ ⟨eo, -⟩
  replace eo : bytes o.val = a.read start (14080 * tries.val) := len ▸ eo
  have lo : o.val.length = 14080 * tries.val := by simpa [Stream.read] using congrArg List.length eo
  refine (spec_ok _).2 ?_
  dsimp only
  rw [m.end]
  have card : #A = tries.val := by
    have h1 := m.1
    have h2 := List.length_eq_length_filter_add (l := List.range (T + tries.val)) (· ∈ A)
    rw [inside_sort m.2.1, length_sort, List.length_range] at h2
    simp only [outside, decide_not] at h1
    omega
  refine ⟨⟨hT, ht, card, m.2.1, by rw [ha, hC, inside_sort m.2.1], l, lo, fun g hg n hn => ?_⟩, rfl⟩
  have lt : (2816 * tries.val * g + n) / 8 < 14080 * tries.val := by
    have : 2816 * tries.val * g ≤ 2816 * tries.val * 39 := Nat.mul_le_mul_left _ (by omega)
    omega
  have := congrArg (·[(2816 * tries.val * g + n) / 8]?) eo
  simp only [bytes, Stream.read, List.getElem?_map, List.getElem?_range lt, List.getElem?_eq_getElem (lo ▸ lt), Option.map_some,
    Option.some.injEq] at this
  rw [← this]
  show _ = (o.val[(2816 * tries.val * g + n) / 8]!).val.testBit _
  rw [getElem!_pos o.val _ (lo ▸ lt), byte_val]
theorem new_spec {G : Setup} {t : MoulinMajority.Task G} (hk : t.slots = 0) (rid : Array U8 64#usize) (dr : Slice U8) (tries : Usize) (e : tries.val = t.attempts)
    (ht : t.attempts ≤ 32) (hs : Served (X.gOf "audit" [bytes rid.val, bytes dr.val]) t.audits t.candidates 0) :
    audit.Drawn.new rid dr tries ⦃ d => let a := X.gOf "audit" [bytes rid.val, bytes dr.val]
      let drawn := audited a t.audits (List.range t.candidates) 0
      DrawnIs d t drawn.1 fun g n => (nth a (drawn.2 + (2816 * t.audits * g + n) / 8)).val.testBit (n % 8) ⦄ := by
  unfold audit.Drawn.new
  step with audits_spec as ⟨K, eK⟩
  step with candidates_spec _ tries (by omega) as ⟨C, eC⟩
  have a : K.val = t.audits := by rw [eK, Task.audits, e]; simp [hk, auditsOf]
  refine spec_mono (counted_spec rid dr ht K C (eK ▸ auditsOf_le _ (e ▸ ht)) (by rw [eC, eK, e]) _ (a ▸ hs)) fun d h => ?_
  rw [a] at h
  exact ⟨h.1, by rw [h.2]; simp [hk]⟩
theorem packed_spec {G : Setup} {t : MoulinMajority.Task G} (hk : t.slots ≠ 0) (rid : Array U8 64#usize) (dr : Slice U8) (tries : Usize) (e : tries.val = t.attempts)
    (ht : t.attempts ≤ 32) (hs : Served (X.gOf "audit" [bytes rid.val, bytes dr.val]) t.audits t.candidates 0) :
    audit.Drawn.packed rid dr tries ⦃ d => let a := X.gOf "audit" [bytes rid.val, bytes dr.val]
      let drawn := audited a t.audits (List.range t.candidates) 0
      DrawnIs d t drawn.1 fun g n => (nth a (drawn.2 + (2816 * t.audits * g + n) / 8)).val.testBit (n % 8) ⦄ := by
  unfold audit.Drawn.packed
  step with audits_spec as ⟨K, eK⟩
  step with candidates_spec _ tries (by omega) as ⟨C, eC⟩
  have a : K.val = t.audits := by rw [eK, Task.audits, e]; simp [hk, auditsOf]
  refine spec_mono (counted_spec rid dr ht K C (eK ▸ auditsOf_le _ (e ▸ ht)) (by rw [eC, eK, e]) _ (a ▸ hs)) fun d h => ?_
  rw [a] at h
  exact ⟨h.1, by rw [h.2]; simp [hk]⟩
end Refine.MoulinMajorityFull.Audit
