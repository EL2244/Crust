import Refine.GlazeSamples.Proof.Proved.Forms
import Refine.MoulinCore.Proof.Fips.BitsRead
import Refine.MoulinCore.Proof.Pack.Fits
import Refine.MoulinCore.Proof.Pack.Values
import Refine.MoulinCore.Proof.Field.Fp
/-! # The verifier: fields, read and the digit test -/
noncomputable section
namespace Refine.GlazeSamples.Prover.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Flow Runs Words64 cshake digest draws sq stream text)
open GlazeLasting.Setup.Turns
open MoulinUnaided.Wire (Holding)
open Moulin.Bits (num taken Held FitsAll lenOf win)
open moulin_mpc.ring.int192 (I192)
open Score
attribute [local irreducible] Glaze.Runs

theorem num_eq (y : Bytes) : num y = number y := rfl
theorem taken_eq (b n : ℕ) (y : Bytes) : taken b n y = (List.range n).map fun i => number y / 2 ^ (b * i) % 2 ^ b := by
  rw [taken, List.ofFn_eq_map]; exact List.ext_getElem (by simp) fun i _ _ => by simp [win, num_eq]
/-- One vector fits just where the text reads it. -/
theorem fits_one (v : moulin_core.pack.Vector) (y : Bytes) : FitsAll [v] y ↔ ∃ x ∈ Packed.readSamples v.bits.val v.count.val y, v.modulus.val ≠ 0 → ∀ a ∈ x, a < v.modulus.val := by
  have : FitsAll [v] y ↔ Held v y := by
    simp only [FitsAll, List.drop_eq_nil_iff]
    exact ⟨fun ⟨a, b⟩ => by rwa [List.take_of_length_le b] at a, fun a => ⟨by rwa [List.take_of_length_le a.1.le], a.1.le⟩⟩
  rw [this, Held, lenOf, taken_eq, num_eq, Packed.readSamples, mul_comm v.count.val]
  split <;> simp_all
theorem read_some {b n y x} (h : Packed.readSamples b n y = some x) : x = taken b n y ∧ x.length = n ∧ ∀ a ∈ x, a < 2 ^ b := by
  refine ⟨?_, (Packed.claim.2.1.2.1 _ _ _ _ h).2⟩
  rw [Packed.readSamples] at h; split at h <;> cases h; exact (taken_eq ..).symm
theorem moved_spec (m : alloc.vec.Vec U64) (l : m.val.length = 59) (h : ∀ a ∈ nats m.val, a < 2 ^ 25) (z : alloc.vec.Vec I64) (hz : z.val = []) :
    relation.fields_loop ⟨0#usize, relation.values.ROWS⟩ m z ⦃ r => ints r.val = (nats m.val).map fun a : ℕ => (a : ℤ) - 2 ^ 24 ⦄ := by
  have := rows_val; have big := usize_big; obtain ⟨t, et, bt⟩ := test_bits
  unfold relation.fields_loop
  refine range_loop _ 59 (fun k (r : alloc.vec.Vec I64) => ints r.val = ((nats m.val).take k).map fun a : ℕ => (a : ℤ) - 2 ^ 24) _ _ _ this (by simp) (by simp [ints, hz]) ?_ ?_
  · rintro j it it' r hj e I
    have lr : r.val.length ≤ 59 := by have := congrArg List.length I; simp [ints] at this; omega
    unfold relation.fields_loop.body
    simp only [e, et, bt, bind_tc_ok, Std.lift, alloc.vec.Vec.index_slice_index]
    step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨c, ec⟩
    have := h a.val (ea ▸ List.mem_map_of_mem (List.getElem_mem _))
    have vc : c.val = 2 ^ 24 := by rw [ec, show b.val = 24 by omega]; simp [I64.size, I64.numBits]; rfl
    have va : (UScalar.hcast .I64 a).val = a.val := by rw [UScalar.hcast_val_eq]; exact GlazeJoined.Prover.bmod_id (n := 63) (by rw [abs_lt]; omega)
    step as ⟨d, ed⟩; step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [nats]; omega), List.map_append, ← I, er]
    simp only [nats, ints, List.map_append, List.map_cons, List.map_nil, List.getElem_map, Option.toList_some, ← ea, ed, va, vc]
  · rintro it r e I
    unfold relation.fields_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [nats]; omega)] at I⟩

variable [Ext] [W : Wide.Laws] [B : Packed.Laws]
omit B in
theorem front_spec : relation.FRONT ⦃ r => r.val = 258 ⦄ := by
  have := masks_val; have big := usize_big
  unfold relation.FRONT
  refine spec_bind (Pₘ := fun r => r.val = 59) (by
    unfold wide.Modulus.BITS.default; refine spec_bind W.onP.cut fun c hc => ?_
    replace hc : c.val = 117 := hc; step as ⟨r, e⟩; omega) fun b hb => ?_
  simp only [Std.lift, bind_tc_ok]
  have c : (UScalar.cast .Usize b).val = 59 := by rw [← hb]; scalar_tac
  step as ⟨a, ea⟩; rw [this, c] at ea; step as ⟨a', ea'⟩; step as ⟨d, ed⟩; step as ⟨d', ed'⟩; step as ⟨r, er⟩; omega
theorem values_eq : moulin_core.pack.Vector.values relation.MASKS = ok ⟨relation.MASKS, 44#u32, 16476570255361#u64⟩ := by
  unfold moulin_core.pack.Vector.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.BITS moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
  rw [Moulin.P_eq, bind_tc_ok]
/-- What fields gives. -/
def FieldsAre (n : ℕ) (r : alloc.vec.Vec I192 × alloc.vec.Vec I64 × samples.Counters × alloc.vec.Vec U64) (y : List ℤ × List ℤ × List ℕ × List F) : Prop :=
  (Bigs r.1.val y.1 ∧ y.1.length = n + 20 ∧ Fit y.1) ∧ (ints r.2.1.val = y.2.1 ∧ y.2.1.length = 59 ∧ ∀ a ∈ y.2.1, |a| ≤ 2 ^ 24) ∧
  (nats r.2.2.1.val = y.2.2.1 ∧ y.2.2.1.length = 20 * ((n + 47) / 28)) ∧ Holding r.2.2.2.val y.2.2.2 ∧ y.2.2.2.length = 20
theorem fields_spec (n : Usize) (listed handed : Slice U8) (hn : n.val ≤ 557) (l1 : 185 ≤ listed.length) (l2 : 322 ≤ handed.length ∧ handed.length < 2 ^ 32) :
    relation.fields n listed handed ⦃ r => Option.Rel (FieldsAre n.val) r (fields n.val (bytes listed.val) (bytes handed.val)) ⦄ := by
  have mv := masks_val; have rv := rows_val; have big := usize_big; have := W.onP
  have bl : (bytes listed.val).length = listed.val.length := by simp [bytes]
  have bh : (bytes handed.val).length = handed.val.length := by simp [bytes]
  replace l1 : 185 ≤ listed.val.length := l1; replace l2 : 322 ≤ handed.val.length ∧ handed.val.length < 2 ^ 32 := l2
  unfold relation.fields fields
  simp only [core.slice.index.Slice.index, Std.lift, bind_tc_ok, z_form_eq, values_eq]
  refine spec_bind z_bytes_val fun zb ezb => ?_
  step as ⟨e, ee⟩
  replace ee : e.val = listed.val.length - 185 := by rw [ee, ezb]; rfl
  refine spec_bind (size_spec _ (by omega)) fun cut ecut => spec_bind (slice_to listed e (by omega)) fun s es => ?_
  replace ecut : cut.val = 148 := by omega
  refine spec_bind (B.unpack modP onP IsP s n (by omega)) fun o ho => ?_
  rw [show bytes s.val = (bytes listed.val).take ((bytes listed.val).length - 185) by rw [es, bl, ee, bytes, bytes, List.map_take], show onP.bits = 59 from rfl] at ho
  generalize q1 : Packed.readSamples 59 n.val _ = y1 at ho ⊢
  cases ho with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | @some a A ha => ?_
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  refine spec_bind (slice_to handed cut (by omega)) fun s1 es1 => spec_bind (B.unpack modP onP IsP s1 _ (by omega)) fun o ho => ?_
  rw [show bytes s1.val = (bytes handed.val).take 148 by rw [es1, ecut, bytes, bytes, List.map_take], show onP.bits = 59 from rfl, mv] at ho
  generalize q2 : Packed.readSamples 59 20 _ = y2 at ho ⊢
  cases ho with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | @some b C hb => ?_
  obtain ⟨-, la, fa⟩ := read_some q1; obtain ⟨-, lb, fb⟩ := read_some q2
  have la' : a.val.length = n.val := by rw [← la, ← List.length_map (f := Nat.cast (R := ℤ)), ← show a.val.map _ = _ from ha, List.length_map]
  have lb' : b.val.length = 20 := by rw [← lb, ← List.length_map (f := Nat.cast (R := ℤ)), ← show b.val.map _ = _ from hb, List.length_map]
  simp only [bind_tc_ok]
  refine spec_bind (append_spec _ (fun _ => rfl) a _ (by simp; omega)) fun all eall => ?_
  step as ⟨e2, ee2⟩
  replace ee2 : e2.val = handed.val.length - 64 := by rw [ee2]; rfl
  refine spec_bind front_spec fun fr efr => spec_bind (slice_range handed fr e2 (by omega)) fun s3 es3 => ?_
  step as ⟨m, em⟩
  refine spec_bind (B.read s3 m (by simp [es3]; omega) (by omega)) fun o ho => ?_
  rw [show bytes s3.val = ((bytes handed.val).take ((bytes handed.val).length - 64)).drop 258 by
    rw [es3, bh, efr, ee2, bytes, bytes, List.map_take, List.map_drop, List.drop_take], show (m.val + 27) / 28 = (n.val + 47) / 28 by omega] at ho
  simp only [Option.bind_eq_bind, Option.bind_some]
  generalize q3 : Packed.readCounters _ _ = y3 at ho ⊢
  cases o with
  | none => subst ho; simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | some t => ?_
  subst ho
  have lt := (Packed.claim.2.1.2.2.2 _ _ _ q3).1
  simp only [bind_tc_ok, Option.map_some, Option.bind_some]
  refine spec_bind (slice_from listed e (by omega)) fun s5 es5 => ?_
  have b5 : bytes s5.val = (bytes listed.val).drop ((bytes listed.val).length - 185) := by rw [es5, bl, ee, bytes, bytes, List.map_drop]
  refine spec_bind (Moulin.Bits.fits_spec _ s5 (by simp [Moulin.Bits.Sane, rv]; omega) (by simp [Moulin.Bits.lenAll, lenOf, rv]; omega)) fun f1 ef1 => ?_
  simp only [Array.val_to_slice, Array.make, Array.from_val, fits_one, b5, rv, UScalar.ofNatCore_val_eq, ne_eq, not_true, false_imp_iff, and_true] at ef1
  generalize q4 : Packed.readSamples 25 59 _ = y4 at ef1 ⊢
  split
  case isFalse h => cases y4 with
    | none => exact (spec_ok _).2 .none
    | some x => exact absurd (ef1.2 ⟨x, rfl⟩) h
  obtain ⟨Z, rfl⟩ := ef1.1 ‹_›
  obtain ⟨eZ, lZ, fZ⟩ := read_some q4
  refine spec_bind front_spec fun fr efr => spec_bind (slice_range handed cut fr (by omega)) fun s7 es7 => ?_
  have b7 (s : Slice U8) (k : Usize) (hk : k.val = 258) (h : s.val = (handed.val.drop cut.val).take (k.val - cut.val)) : bytes s.val = ((bytes handed.val).take 258).drop 148 := by
    rw [h, hk, ecut, bytes, bytes, List.map_take, List.map_drop, List.drop_take]
  refine spec_bind (Moulin.Bits.fits_spec _ s7 (by simp [Moulin.Bits.Sane, mv]; omega) (by simp [Moulin.Bits.lenAll, lenOf, mv]; omega)) fun f2 ef2 => ?_
  simp only [Array.val_to_slice, Array.make, Array.from_val, fits_one, b7 s7 fr efr es7, mv, UScalar.ofNatCore_val_eq] at ef2
  simp only [Option.bind_some]
  generalize q5 : Packed.readSamples 44 20 _ = y5 at ef2 ⊢
  have pv : Moulin.P = 16476570255361 := rfl
  split
  case isFalse h => cases y5 with
    | none => exact (spec_ok _).2 .none
    | some x => rw [Option.bind_some, if_neg fun t => h (ef2.2 ⟨x, rfl, fun _ => t⟩)]; exact (spec_ok _).2 .none
  obtain ⟨U, rfl, fU⟩ := ef2.1 ‹_›
  obtain ⟨eU, lU, -⟩ := read_some q5
  rw [Option.bind_some, if_pos (fU (by decide))]
  refine spec_bind (slice_from listed e (by omega)) fun s8 es8 => ?_
  refine spec_bind (Moulin.Bits.read_words_spec _ s8 (by simp) (by simp [es8, rv]; omega) (by simp [rv]; omega)) fun mo emo => ?_
  have emo' : nats mo.val = Z := by rw [emo, eZ, show bytes s8.val = bytes s5.val by rw [es8, es5], b5]; simp [rv]
  refine spec_bind (moved_spec mo (by rw [← lZ, ← emo', nats, List.length_map]) (emo' ▸ fZ) _ rfl) fun z ez => ?_
  refine spec_bind front_spec fun fr' efr' => spec_bind (slice_range handed cut fr' (by omega)) fun s9 es9 => ?_
  have l9 : s9.val.length = 110 := by simp [es9]; omega
  refine spec_bind (Moulin.Bits.read_into_spec Moulin.fpLaws (b := 44#u32) (by simp [moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.BITS]) (by simp) (by simp) s9 _
    (by omega) (by simp [l9]; omega)) ?_
  rintro op ⟨l, el, good, vals⟩
  refine (spec_ok _).2 (.some ⟨⟨?_, by simp [la, lb], ?_⟩, ⟨by rw [ez, emo'], by simp [lZ], ?_⟩, ⟨rfl, lt⟩, ?_, by simp [lU]⟩)
  · rw [Bigs, eall, List.map_append, List.map_append, show a.val.map _ = _ from ha]; exact congrArg _ (by simpa using (show b.val.map _ = _ from hb))
  · intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := (List.mem_append.1 hx).elim (fa x) (fb x); omega
  · intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := fZ x hx; rw [abs_le]; omega
  · rw [l9, b7 s9 fr' efr' es9, show 8 * 110 / (44#u32).val = 20 from rfl, show (44#u32).val = 44 from rfl, ← eU] at vals
    rw [Holding, ← vals, el, List.map_map]
    exact (by simp : nats _ = nats l).trans (List.map_congr_left fun a ha => (ZMod.val_cast_of_lt (good a ha)).symm)

variable [V : Values] [S : Signed] [Q : Weigh]
theorem Fit.sub {x y : List ℤ} (h : Fit y) (s : x ⊆ y) : Fit x := fun a ha => h a (s ha)
theorem read_runs {p P} (s : relation.Statement) (path : Usize) (listed handed : Slice U8) (ok : InputOk s) (sh : (input s).Short) (hp : PlacesIs p P)
    (lp : path.val < 2 ^ 16) (lh : handed.length < 2 ^ 32) :
    Runs (relation.read s p path listed handed) (readProof (input s) P path.val (bytes listed.val) (bytes handed.val)) (Option.Rel ReadIs) := by
  have := y_val; have := top_val; have := salt_val; have big := usize_big
  have bl : (bytes listed.val).length = listed.val.length := by simp [bytes]
  have bh : (bytes handed.val).length = handed.val.length := by simp [bytes]
  unfold relation.read readProof
  simp only [core.slice.index.Slice.index, alloc.vec.Vec.index, Std.lift, bind_tc_ok, zd]
  refine Runs.step (spec_mono (formed_spec s) fun b hb => ?_)
  split
  case isFalse h => rw [if_pos (.inl (mt hb.2 h))]; exact Runs.ok .none
  have f := hb.1 ‹_›
  refine Runs.step (spec_mono (listed_spec _ f.2.2.2.1) fun lb ⟨e1, e2⟩ => Runs.step ?_)
  step as ⟨all, ea⟩
  have row : (input s).row = numbersOf s.numbers := rfl
  split
  case isTrue h => rw [if_pos (.inr (.inl (by rw [bl, row, ← e1]; scalar_tac)))]; exact Runs.ok .none
  have ll : listed.val.length = path.val + lb.val := by scalar_tac
  refine Runs.step (spec_mono front_spec fun fr efr => Runs.step ?_)
  step as ⟨least, el⟩
  split
  case isTrue h => rw [if_pos (.inr (.inr (by rw [bh]; scalar_tac)))]; exact Runs.ok .none
  have l2 : 322 ≤ handed.val.length := by scalar_tac
  rw [if_neg (by rw [bl, bh, row, ← e1]; simp only [f, not_true, false_or, not_or]; omega)]
  refine Runs.step (spec_mono (V.count _ f.2.2.2.1) fun n ⟨en, n1, n2⟩ => Runs.step ?_)
  have cn : count (input s).row.slack = n.val := en.symm
  have lbv : lb.val = 32 + (59 * n.val + 7) / 8 + 185 := by rw [e1, listedBytes, ← row, cn]
  step as ⟨j, ej⟩
  refine Runs.step (spec_mono (slice_from listed j (by omega)) fun body eb => Runs.step (spec_mono (fields_spec n body handed n2 (by simp [eb]; omega) ⟨l2, lh⟩) fun o ho => ?_))
  rw [show bytes body.val = (bytes listed.val).drop (path.val + 32) by rw [eb, ej, salt_val, bytes, bytes, List.map_drop]] at ho
  simp only [cn]
  generalize fields n.val _ _ = y at ho
  cases ho with
  | none => simp only [branch_none, from_residual_eq, bind_tc_ok]; exact Runs.ok .none
  | @some x y h => ?_
  obtain ⟨xs, z, t, op⟩ := x; obtain ⟨A, Z, T, U⟩ := y
  obtain ⟨⟨a1, a2, a3⟩, ⟨z1, z2, z3⟩, t1, u1⟩ := h
  dsimp only at a1 a2 a3 z1 z2 z3 t1 u1
  have lx : xs.val.length = n.val + 20 := by rw [← a2, ← a1, List.length_map]
  have lz : z.val.length = 59 := by rw [← z2, ← z1, ints, List.length_map]
  simp only [branch_some, bind_tc_ok, uncurry_apply_pair]
  refine Runs.step (spec_mono (S.bounded z.deref (by simpa using lz) fun a ha => z3 _ (z1 ▸ List.mem_map_of_mem (by simpa using ha))) fun c hc => ?_)
  replace hc : c = true ↔ sq Z ≤ bound := by rw [← z1]; simpa using hc
  split
  case isFalse h => rw [if_pos (not_le.1 (mt hc.2 h))]; exact Runs.ok .none
  rw [if_neg (not_lt.2 (hc.1 ‹_›))]
  refine Runs.step (spec_mono (slice_to xs.slice _ (by show _ ≤ xs.val.length; omega)) fun s0 e0 => Runs.step (spec_mono (packed_spec s0 (v := A.take 400)
    (by rw [Bigs, e0, List.map_take, y_val]; exact congrArg _ a1) (a3.sub (List.take_subset ..)) (by simp [e0]; omega)) fun h0 p0 => ?_))
  refine Runs.step (spec_mono (opening_spec _ "glaze-samples/matrix" (by decide) (by decide) (by decide) s _ (by have := p0.2; simp; omega)) fun x0 g0 => ?_)
  refine Runs.step (spec_mono (slice_range xs.slice _ _ (by show _ ∧ _ ≤ xs.val.length; omega)) fun s1 e1 => Runs.step (spec_mono (packed_spec s1 (v := (A.drop 400).take 66)
    (by rw [Bigs, e1, List.map_take, List.map_drop, y_val, top_val]; exact congrArg (fun l => (List.drop 400 l).take 66) a1)
    (a3.sub (List.Subset.trans (List.take_subset ..) (List.drop_subset ..))) (by simp [e1]; omega)) fun h1 p1 => ?_))
  refine Runs.step (spec_mono (stream_spec g0 _ (by have := p1.2; simp; omega)) fun st g1 => ?_)
  simp only [alloc.vec.Vec.deref, Slice.from_val, p0.1, p1.1] at g1
  refine Runs.bind (S.matrix st g1) ?_
  rintro ⟨g, _⟩ G - ⟨rfl, lG, bG⟩
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (slice_to xs.slice n (by show _ ≤ xs.val.length; omega)) fun s8 e8 => ?_)
  refine Runs.bind (weighed_runs s ok f listed path s8 (A := A.take n.val) g.deref z.deref (by rw [Bigs, e8, List.map_take]; exact congrArg _ a1) (a3.sub (List.take_subset ..))
    (by simp; omega) (by simp only [Slice.length]; omega) ⟨by simpa [ints] using lG, fun a ha => bG _ (List.mem_map_of_mem (by simpa using ha))⟩ (by simpa using lz)) ?_
  rintro ⟨pd, ctx, Wt⟩ ⟨PD, CTX, chi⟩ - ⟨w1, w2, w3⟩
  refine Runs.some ?_
  simp only [uncurry_apply_pair]
  step as ⟨j', ej'⟩
  refine spec_bind (slice_range listed path j' (by omega)) fun salt es => ?_
  refine spec_bind (leaf_digest_spec _ _ salt _ (by simp [es]; omega) (by have := p0.2; simp; omega)) fun lf hl => spec_bind (to_vec_spec _ (fun _ => rfl) handed) fun hv eh => ?_
  refine (spec_ok _).2 (.some ⟨⟨rfl, ok, f, sh⟩, hp, ⟨?_, w2, w1, by rw [Glaze.text, eh]⟩, ⟨bh ▸ l2, bh ▸ lh⟩, by simpa [z1] using w3, ⟨a1, by rw [cn]; exact a2, a3⟩,
    by rw [cn]; exact t1, u1⟩)
  have : bytes salt.val = ((bytes listed.val).drop path.val).take 32 := by rw [es, bytes, bytes, List.map_take, List.map_drop]; congr 1; omega
  simpa [this, p0.1, input] using hl

omit W B V S Q in
theorem group_spec (v : alloc.vec.Vec U64) {U} (h : Holding v.val U) (l : U.length = 20) :
    relation.test_loop ⟨0#usize, 15#usize⟩ v (Array.repeat 3#usize field.K.ZERO) ⦃ r => AreE r.val 3 ((Kq.group (U.drop 5) 3)[·]!) ⦄ := by
  have five := hashed_val; have big := usize_big; have hv := holds_of h l
  unfold relation.test_loop
  refine range_loop _ 15 (fun k (u : Std.Array field.K 3#usize) => ∀ a < 3, ∀ b < 5, 5 * a + b < k → IsP u.val[a]!.val[b]! U[5 + (5 * a + b)]!) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro x it it' u hx e I
    have lu : u.val.length = 3 := u.property
    unfold relation.test_loop.body
    simp only [e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    have := hv.1
    step as ⟨i, ei⟩; step as ⟨f, ef⟩; step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨k, back, k1, k2⟩
    have lk : k.val.length = 5 := k.property
    step as ⟨k', ek⟩
    refine ⟨_, rfl, fun a' ha b' hb hk => ?_⟩
    rw [k2, Array.set_val_eq, getElem!_pos _ a' (by simp; omega), List.getElem_set]
    split
    · rw [ek, Array.set_val_eq, getElem!_pos _ b' (by simp; omega), List.getElem_set]
      split
      · have := hv.2 i.val (by omega); rw [← ef] at this; rwa [show 5 + (5 * a' + b') = i.val by omega]
      · have := I a' ha b' hb (by omega); rwa [show a' = a.val by omega, getElem!_pos u.val _ (by omega), ← k1, getElem!_pos k.val, ← show a' = a.val by omega] at this
    · have := I a' ha b' hb (by omega); rwa [getElem!_pos u.val] at this
  · rintro it u e I
    unfold relation.test_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, u.property, fun a ha b => ?_⟩
    have la : a < 3 := (show u.val.length = 3 from u.property) ▸ ha
    have := I a la b b.2 (by omega)
    rw [getElem!_pos u.val a ha] at this
    dsimp only; rw [Kq.group, getElem!_pos _ a (by simpa using la), List.getElem_map, Kq.coords_of, List.getElem_range, getElem!_pos (U.drop 5) _ (by simp; omega), List.getElem_drop]
    rwa [getElem!_pos U _ (by omega)] at this
omit W B V S Q in
theorem long_short {x : List I32} {y : Side} (h : x.map (·.val) = y.long) (ok : y.Ok) : Inner.Short x 39 20 (y.long[·]!) := by
  have l : x.length = 199680 := by rw [← ok.1, ← h, List.length_map]
  refine ⟨⟨l, fun i hi => by dsimp only; rw [← h, getElem!_pos _ i (by simpa using hi), List.getElem_map]⟩, by decide, fun i hi => ?_⟩
  have := ok.2.1 y.long[i]! (by rw [getElem!_pos _ i (by rw [ok.1]; omega)]; exact List.getElem_mem _)
  dsimp only; rw [abs_le]; omega
omit W B V S Q in
theorem parts_within {n i stop : ℕ} (hn : n ≤ 557) (hi : 557 + 20 * (i + 1) ≤ stop) (s : stop ≤ 2 ^ 20) :
    Inner.Within [(0, stop)] (parts n i) ∧ (Inner.places (parts n i)).length = n + 20 := by
  refine ⟨⟨⟨by simp [parts], by simp [parts, Inner.places]; omega, by simp [parts]; omega⟩, fun v hv => ?_⟩, by simp [parts, Inner.places]⟩
  simp only [parts, Inner.places, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hv
  exact hv.elim (within (by omega) s v) (within (by omega) s v)
omit W B V S Q in
theorem joined_parts {x : List field.K} {n} {f : ℕ → F} (h : Tags.Holds IsK x (n + 20) fun v => Tags.joinK fun c => f (c * (n + 20) + v)) :
    AreE (x.take n) n (joined (n + 20) f) ∧ AreE (x.drop n) 20 fun c => joined (n + 20) f (n + c) := by
  have := h.1
  refine ⟨⟨by simp; omega, fun i hi => ?_⟩, by simp; omega, fun i hi => ?_⟩
  · rw [List.getElem_take, IsE, joined, Kq.coords_of]; exact h.2 i _
  · rw [List.getElem_drop, IsE]; dsimp only; rw [joined, Kq.coords_of]; exact h.2 _ _

variable [GlazeLasting.Streams.Laws] [T : Tags.Laws modP onP IsP] [J : Tags.Joins] [I : Inner.Laws] [C : Inner.Columns]
omit V S in
attribute [local irreducible] Packed.sums sums solved lanes vectors joined Inner.table Tags.key maskKey Kq.group split in
theorem test_runs {x y on} {p : Partner} (h slice : Usize) (r : ReadIs x y) (hs : slice.val < 32) (ho : IsOn on p)
    (hd : p.digits.length = 20 ∧ ∀ v ∈ p.digits, -1024 ≤ v ∧ v < 1024) (hk : p.keys.Ok) (cn : 556 ≤ count y.s.row.slack ∧ count y.s.row.slack ≤ 557) :
    Runs (relation.test x h slice on) (fails y h.val slice.val p) fun r b => r.val = 0 ↔ b = false := by
  have mv := masks_val; have five := hashed_val; have big := usize_big
  obtain ⟨⟨i1, i2, i3, i4⟩, hp, ⟨-, s2, s3, s4⟩, ⟨z1, z2⟩, hw, ⟨a1, a2, a3⟩, ⟨t1, t2⟩, u1, u2⟩ := r
  generalize en : count y.s.row.slack = N at *
  have lx : x.samples.val.length = N + 20 := by rw [← a2, ← a1, List.length_map]
  have lh : x.handed.val.length = y.handed.length := by rw [← s4, Glaze.text, bytes, List.length_map]
  have sm (b : ℤ) (hb : 1024 ≤ b) : Tags.Smalls on.digits.deref.val (p.digits[·]!) b := by
    have l : on.digits.val.length = 20 := by rw [← hd.1, ← ho.1, List.length_map]
    refine ⟨⟨by simpa using l, fun i hi => ?_⟩, fun c hc => ?_⟩
    · dsimp only; rw [← ho.1, getElem!_pos _ i (by simpa using hi)]; simp
    · have := hd.2 p.digits[c]! (by rw [getElem!_pos _ c (by omega)]; exact List.getElem_mem _); dsimp only; rw [abs_le]; omega
  unfold relation.test fails keyAt
  simp only [alloc.vec.Vec.index, Std.lift, bind_tc_ok, zd, zn, sd, slices_eq, en]
  refine Runs.step ?_; step as ⟨n, e0⟩
  obtain rfl : N = n.val := by scalar_tac
  refine Runs.step ?_; step as ⟨e, ee⟩
  replace ee : e.val = y.handed.length - 64 := by rw [ee, ← lh]; rfl
  refine Runs.step ?_; step as ⟨a, ea⟩; refine Runs.step ?_; step as ⟨b, eb⟩; refine Runs.step ?_; step as ⟨stop, es⟩
  replace es : stop.val = 557 + 20 * (slice.val + 1) := by rw [es, eb, ea, mv]
  rw [← es]
  refine Runs.bind (vectors_runs hp stop (by omega)) fun vs Vs _ hv => ?_
  refine Runs.step ?_; step as ⟨c, ec⟩; refine Runs.step ?_; step as ⟨d, ed⟩
  obtain ⟨pw, pl⟩ := parts_within (i := slice.val) cn.2 es.ge (by omega)
  have sp : Inner.spans (Array.make 2#usize [(⟨0#usize, n⟩ : inner.Part), ⟨d, relation.MASKS⟩]).to_slice.val = parts n.val slice.val := by
    simp [Inner.spans, parts, Array.make, ed, ec, mv]
  have key := C.keys modP onP IsP on.digits.deref on.long.deref _ x.samples.deref x.counters hv (sp ▸ pw) (long_short (by simpa using ho.2.1) hk) (sm _ (by decide))
    (sm := (y.samples[·]!))
  simp only [sp, pl] at key
  refine Runs.step (spec_mono (key (by simpa using bigs_of a1 a2) (fun i hi => a3 _ (by rw [getElem!_pos _ i (by omega)]; exact List.getElem_mem _))
    (by rw [← List.length_map (f := fun a : U8 => a.val), show x.counters.val.map _ = _ from t1, t2])) fun keys hkeys => ?_)
  rw [t1] at hkeys
  obtain ⟨K, eK, hkeys⟩ : ∃ K : ℕ → F, _ = K ∧ Tags.IsTable IsP keys (n.val + 20) K := ⟨_, rfl, hkeys⟩
  refine Runs.step (spec_mono (size_spec _ (by omega)) fun cut ecut => Runs.step (spec_mono (slice_to x.handed.slice cut (by show _ ≤ x.handed.val.length; omega)) fun sent e1 => ?_))
  refine Runs.step (spec_mono front_spec fun fr efr => Runs.step (spec_mono (slice_range x.handed.slice fr e (by show _ ∧ _ ≤ x.handed.val.length; omega)) fun cnt e2 => Runs.step ?_))
  step as ⟨m, em⟩
  have q1 : bytes sent.val = (y.handed.take (y.handed.length - 64)).take 148 := by
    rw [e1, List.take_take, min_eq_left (by omega), ← s4, show cut.val = 148 by omega, Glaze.text, bytes, bytes, List.map_take]; rfl
  have q2 : bytes cnt.val = (y.handed.take (y.handed.length - 64)).drop 258 := by
    rw [e2, List.drop_take, ← ee, efr, ← s4, Glaze.text, bytes, bytes, List.map_take, List.map_drop]; rfl
  have key := lanes_runs x.pd x.places.prover h sent cnt m (by simp [e1]; omega) (by have : cnt.val.length ≤ x.handed.val.length := by rw [e2]; simp; omega
                                                                                     simp; omega) (by omega)
  have pp : y.P.prover = x.places.prover.val := by rw [hp.1]
  rw [q1, q2, s3, ← pp, show m.val = n.val + 20 by omega] at key
  refine Runs.bind key fun ls L _ hL => Runs.some ?_
  refine spec_bind (J.join_k (by omega) hkeys) fun jn hj => spec_bind (group_spec _ u1 u2) fun u hu => ?_
  obtain ⟨j1, j2⟩ := joined_parts hj
  refine spec_bind (C.digit_k _ (sm _ (by decide))) fun dg hdg => spec_bind (slice_from jn.slice n (by show _ ≤ jn.val.length; rw [hj.1]; omega)) fun s5 e5 => ?_
  refine spec_bind (Q.keys s5 20 _ (e5 ▸ j2) (by decide)) fun mk hmk => spec_bind (split_spec x.st (i1 ▸ i3) (i1 ▸ i4)) fun pr hpr => ?_
  refine spec_bind (slice_to jn.slice n (by show _ ≤ jn.val.length; rw [hj.1]; omega)) fun s6 e6 => ?_
  have key := (hw x.st pr _ i1 i2 hpr).2 s6 u.to_slice dg mk.val (joined (n.val + 20) K) (.of (Tags.joinK (p.digits[·]!))) _ ((Kq.group (y.opened.drop 5) 3)[·]!)
    (by rw [en, e6]; exact j1) (by rwa [IsE, Kq.coords_of]) hmk (by rw [Array.val_to_slice]; exact hu)
  refine spec_bind key fun so hso => spec_bind (slice_to x.opened.slice _ (by show _ ≤ x.opened.val.length; rw [Holding.length u1]; omega)) fun s10 e10 => ?_
  refine spec_bind (T.expected ls.deref on.digits.deref s10 (m := 5) (w := fun l v => (L[l]!)[v]!) (u := (y.opened[·]!)) (by omega) (by decide) hkeys (by rw [dv]; exact hL.lanes) (sm _ (by decide)) ?_) fun ex hex => ?_
  · have := holds_of u1 u2
    exact ⟨by rw [e10, five]; simp [show x.opened.slice.val = x.opened.val from rfl, this.1], fun i hi => by
      simp only [e10, List.getElem_take]; exact this.2 i _⟩
  refine spec_bind (sums_spec ex.deref so (f := fun j => column L (n.val + 20) K j - p.digits[j / 5]! * y.opened[j % 5]!) (by rw [dv]; unfold column; exact hex) hso) fun due hdue => ?_
  refine spec_bind (slice_to x.handed.slice e (by show _ ≤ x.handed.val.length; omega)) fun s14 e14 => ?_
  refine spec_bind (B.hash _ s14 _ _ _ (by simp) (by have : s14.val.length ≤ x.handed.val.length := by rw [e14, List.length_take]; exact min_le_right ..
                                                     simp; omega) (by simpa using hdue.2)) fun hh ehh => ?_
  refine spec_bind (slice_from x.handed.slice e (by show _ ≤ x.handed.val.length; omega)) fun s16 e16 => spec_mono (B.differ hh s16) fun r er => ?_
  have q3 : bytes s14.val = y.handed.take (y.handed.length - 64) := by rw [e14, ← ee, ← s4, Glaze.text, bytes, bytes, List.map_take]; rfl
  have q4 : bytes s16.val = y.handed.drop (y.handed.length - 64) := by rw [e16, ← ee, ← s4, Glaze.text, bytes, bytes, List.map_drop]; rfl
  rw [er, ehh, q3, q4, decide_eq_false_iff_not, not_not, pp, dv, hdue.1, Array.val_to_slice, s2, i1]; subst eK; rfl

end Refine.GlazeSamples.Prover.Own
