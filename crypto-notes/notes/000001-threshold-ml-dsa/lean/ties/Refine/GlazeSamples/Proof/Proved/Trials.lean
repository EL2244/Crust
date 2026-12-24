import Refine.GlazeSamples.Proof.Proved.Forms
import Refine.Glaze.Proof.Normal
/-! # Leaves, the start of a proof and its trials -/
noncomputable section
namespace Refine.GlazeSamples.Prover.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Flow Runs Words64 cshake sq stream strings)
open Glaze.Argument (many After)
open GlazeJoined (residues)
open GlazeLasting (DrawsIs)
open GlazeLasting.Relation (Short leafOf LeafOk)
open GlazeLasting.Setup.Turns
open MoulinUnaided.Wire (Holding)
open moulin_mpc.ring.int192 (I192)
open Score
attribute [local irreducible] Glaze.Runs

/-- The list holds [os] at n places from first on. -/
def Owns (x : List I192) (V : ℕ → List ℕ) (os : List ℤ) (first n : ℕ) : Prop := Bigs x ((List.range n).map fun i => Inner.value V 39 (os[·]!) (first + i))
theorem Owns.length {x V os a n} (h : Owns x V os a n) : x.length = n := by simpa using congrArg List.length h
theorem Owns.part {x V os a n} (h : Owns x V os a n) (k m : ℕ) (e : k + m ≤ n) : Owns ((x.drop k).take m) V os (a + k) m := by
  rw [Owns, Bigs, List.map_take, List.map_drop, show x.map _ = _ from h]
  exact List.ext_getElem (by simp; omega) fun i _ _ => by simp [add_assoc]
theorem Holding.take {x : List U64} {v : List F} (h : Holding x v) (k) : Holding (x.take k) (v.take k) := by rw [Holding, nats, List.map_take, List.map_take]; exact congrArg _ h
theorem Holding.drop {x : List U64} {v : List F} (h : Holding x v) (k) : Holding (x.drop k) (v.drop k) := by rw [Holding, nats, List.map_drop, List.map_drop]; exact congrArg _ h
theorem Holding.set {x : List U64} {v : List F} (h : Holding x v) (k) {a : U64} {b : F} (e : MoulinUnaided.Word a b) : Holding (x.set k a) (v.set k b) := by
  rw [Holding, nats, List.map_set, List.map_set, show a.val = b.val from e]; exact congrArg (List.set · _ _) h
theorem Holding.append {x y : List U64} {v w : List F} (a : Holding x v) (b : Holding y w) : Holding (x ++ y) (v ++ w) := by
  rw [Holding, nats, List.map_append, List.map_append]; exact congrArg₂ _ a b
theorem SentIs.lengths {s c} (h : SentIs s c) : s.samples.val.length = c.length ∧ s.rests.val.length = c.length :=
  ⟨by simpa using congrArg List.length h.1, by simpa using congrArg List.length h.2⟩

variable [Ext] [W : Wide.Laws] [B : Packed.Laws] [L : GlazeLasting.Streams.Laws] [C : GlazeLasting.Streams.Wide] (w64 : Words64)
include w64
theorem leaf_spec {d key V os w} (hd : DrawsIs d key) (own : Slice I192) (x : Slice U64) (a : U64) (ho : Owns own.val V os 0 400) (hx : Holding x.val w) (l : w.length = 400) :
    relation.leaf d own x a ⦃ s salt => SentIs s (commit V os key "leaf" a.val 0 w) ∧ bytes salt.val.val = saltOf key a.val ⦄ := by
  have ca : (UScalar.cast .Usize a).val = a.val := by
    have : System.Platform.numBits = 64 := w64
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; simpa [UScalarTy.numBits, this] using a.hBounds
  unfold relation.leaf
  simp only [zn, zm, sd, Std.lift, bind_tc_ok, full_mut, uncurry_apply_pair]
  refine spec_bind (L.bytes _ _ hd (named "salt" (by simp))) fun y ⟨y1, y2⟩ => spec_bind error_spec fun c hc => ?_
  refine spec_bind (chain_spec _ _ hd (named "leaf" (by simp)) hc (by rw [y_val]; decide)) fun er he => ?_
  rw [ca, y_val, ← l] at he
  refine spec_bind (commit_spec own _ x (by rw [l]; exact ho) hx (by rw [dv]; exact he)) fun s hs => (spec_ok _).2 ⟨hs, ?_⟩
  have : (Array.repeat 32#usize 0#u8).to_slice.length = 32 := by simp
  rw [this] at y1 y2
  rw [back_val _ _ y1, y2, ca, saltOf]

variable [I : Inner.Laws] [Vl : Values]
theorem leaves_runs {p P own os} b (first : U64) (x : Slice glaze_lasting.relation.Pre) (hp : PlacesIs p P) (ho : Own own os) (hf : first.val + x.length < 2 ^ 64)
    (hx : ∀ y ∈ x.val, LeafOk y) : Runs (relation.leaves p own b first x) (leaves P os (blockOf b) first.val (x.val.map leafOf))
      fun r y => List.Forall₂ Short r.val y ∧ y.length = x.length := by
  have yv := y_val; have mx := max64 w64
  unfold relation.leaves leaves
  rw [← yv]
  refine Runs.map (vectors_runs hp _ (by omega)) fun v V _ hv => ?_
  refine spec_bind (I.all hv) fun a ha => ?_
  have key := at_spec hv ho 0#usize relation.values.at.Y (by simp) (by omega)
  obtain rfl : a = ⟨0#usize, relation.values.at.Y⟩ := by
    obtain ⟨f, c⟩ := a; simp only [List.getElem!_cons_zero, Prod.mk.injEq] at ha
    rw [show f = 0#usize from UScalar.eq_of_val_eq ha.1, UScalar.eq_of_val_eq ha.2]
  unfold relation.at_places at key
  simp only [Std.lift, bind_tc_ok, sn] at key ⊢
  refine spec_bind key fun held hh => spec_bind (draws_spec (named _ (by simp)) b.context _ (by simp) hp) fun d hd => ?_
  replace hh : Owns held.val V os 0 400 := by rw [yv] at hh; exact hh
  refine spec_bind (filled _ _ rfl _) fun vals ev => ?_
  rw [Array.val_to_slice] at hd
  set key := keyOf "glaze-samples/block-draws" (bytes b.context.val) (bytes b.seed.val) P
  set g := fun (y : GlazeLasting.Merged.Leaf × ℕ) => leafDigest (bytes b.context.val) (first.val + y.2) (saltOf key (first.val + y.2))
    (packed ((commit V os key "leaf" (first.val + y.2) 0 (leafValues (ints b.kappa.val) y.1)).map (·.1)))
  show _ ⦃ (r : alloc.vec.Vec (Std.Array U8 64#usize)) => List.Forall₂ Short r.val ((x.val.map leafOf).zipIdx.map g) ∧ ((x.val.map leafOf).zipIdx.map g).length = x.length ⦄
  unfold relation.leaves_loop
  refine range_loop _ x.length (fun k (s : alloc.vec.Vec (Std.Array U8 64#usize) × alloc.vec.Vec U64) =>
    List.Forall₂ Short s.1.val (((x.val.map leafOf).zipIdx.map g).take k) ∧ ∃ u : List F, Holding s.2.val u ∧ u.length = 400) _ _ _ rfl (by simp)
    ⟨by simp, .replicate 400 0, by rw [ev, yv, Holding, nats, List.map_replicate, List.map_replicate]; simp [moulin_core.field.Fp.ZERO], by simp [-List.reduceReplicate]⟩ ?_ ?_
  · rintro k it it' ⟨o, vs⟩ hk e ⟨I1, u, I2, I3⟩
    have lo : o.val.length = k.val := by rw [I1.length_eq]; simp; exact hk.le
    unfold relation.leaves_loop.body
    simp only [e, bind_tc_ok, sd, sm, zd, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, full_at]
    step as ⟨y, ey⟩
    have oy := hx y (ey ▸ List.getElem_mem _)
    refine spec_bind (Vl.leaf b.kappa y vs.slice u oy I2 I3.ge) fun s1 h1 => ?_
    have lv : (leafValues (ints b.kappa.val) (leafOf y)).length = 400 := by simp [leafValues, residues, bits, leafOf, ints]
    rw [List.drop_of_length_le I3.le, List.append_nil] at h1
    have ck : (UScalar.cast .U64 k).val = k.val := usize_cast_u64 k
    have : k.val < x.length := hk
    step as ⟨a, ea⟩
    refine spec_bind (leaf_spec w64 hd _ _ a (by rw [dv]; exact hh) (by rw [dv]; exact h1) lv) ?_
    rintro ⟨s, salt⟩ ⟨c1, c2⟩
    simp only [uncurry_apply_pair]
    step as ⟨a', ea'⟩
    refine spec_bind (packed_spec _ (by rw [dv]; exact c1.1) (commit_fit ..).1 (by have := c1.lengths.1; rw [commit_length] at this; simp; omega)) fun z hz => ?_
    refine spec_bind (leaf_digest_spec b.context a' _ _ (by simp) (by have := hz.2; simp; omega)) fun dg hdg => ?_
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_, _, h1, lv⟩
    rw [eo, List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]
    refine List.rel_append I1 (.cons ?_ .nil)
    rw [dv, hz.1, Array.val_to_slice, c2, ea', ea, ck] at hdg
    simpa [g, ey] using hdg
  · rintro it ⟨o, vs⟩ e ⟨I1, -⟩
    unfold relation.leaves_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at I1, by simp⟩

/-- What stays the same through the trials. -/
structure BegunIs (b : relation.Begun) (s : Input) (V : ℕ → List ℕ) (os : List ℤ) (stop n : ℕ) (key salt : Bytes) (leaf : List (ℤ × ℤ)) : Prop where
  (vectors : Inner.IsPublic b.vectors 39 [(0, stop)] V) (held : Owns b.held.val V os 0 n) (first : SentIs b.first leaf) (salt : bytes b.salt.val.val = salt)
  (draws : DrawsIs b.of_call key) (opened : After b.opened "glaze-samples/matrix" (strings [s.binding, packed (leaf.map (·.1))]))
omit Vl in
theorem begin_runs {p P own os w} (st : relation.Statement) (b : relation.Block) (x : Slice U64) (seed : Slice U8) (k : Usize) (hp : PlacesIs p P) (ho : Own own os)
    (hx : Holding x.val w) (lw : 466 ≤ w.length ∧ w.length ≤ 557) (hs : seed.length < 2 ^ 32) (hk : k.val < 32) :
    let block := keyOf "glaze-samples/block-draws" (bytes b.context.val) (bytes b.seed.val) P
    Runs (relation.begin st p own b x seed k) (vectors P (557 + 20 * k.val)) fun r V => BegunIs r (input st) V os (557 + 20 * k.val) w.length
      (keyOf "glaze-samples/call-draws" (bytes b.context.val) (bytes seed.val) P) (saltOf block st.attempt.val) (commit V os block "leaf" st.attempt.val 0 (w.take 400)) ∧
      Gives r.d (stream cshake "glaze-samples/trial" [bytes b.context.val, bytes seed.val]) 0 := by
  intro block
  have yv := y_val; have mv := masks_val; have big := usize_big; have lx := Holding.length hx
  unfold relation.begin
  simp only [slices_eq, Std.lift, bind_tc_ok, sd, zd, core.slice.index.Slice.index, alloc.vec.Vec.index]
  refine Runs.step ?_; step as ⟨a, ea⟩; refine Runs.step ?_; step as ⟨stop, es⟩
  replace es : stop.val = 557 + 20 * k.val := by rw [es, ea, mv]
  rw [← es]
  refine after (vectors_runs hp stop (by omega)) fun v V hv => ?_
  refine spec_bind (at_spec hv ho 0#usize x.len (by simp; omega) (by omega)) fun held hh => ?_
  replace hh : Owns held.val V os 0 w.length := by rw [← lx]; exact hh
  refine spec_bind (draws_spec (named _ (by simp)) b.context _ (by simp) hp) fun d hd => ?_
  refine spec_bind (slice_to held.slice _ (by show _ ≤ held.val.length; rw [hh.length]; omega)) fun s1 e1 => spec_bind (slice_to x _ (by omega)) fun s2 e2 => ?_
  refine spec_bind (leaf_spec w64 (V := V) (os := os) (w := w.take 400) hd s1 s2 st.attempt (by rw [e1, yv]; exact hh.part 0 400 (by omega))
    (by rw [e2, yv]; exact Holding.take hx _) (by simp; omega)) ?_
  rintro ⟨s, salt⟩ ⟨c1, c2⟩
  simp only [uncurry_apply_pair]
  rw [Array.val_to_slice] at c1 c2
  refine spec_bind (draws_spec (named _ (by simp)) b.context seed hs hp) fun d' hd' => ?_
  refine spec_bind (packed_spec _ (by rw [dv]; exact c1.1) (commit_fit ..).1 (by have := c1.lengths.1; rw [commit_length] at this; simp at this ⊢; omega)) fun z hz => ?_
  refine spec_bind (Glaze.draw_new_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun D g => ?_
  refine spec_bind (opening_spec _ "glaze-samples/matrix" (by decide) (by decide) (by decide) st _ (by have := hz.2; simp; omega)) fun op hop => ?_
  exact (spec_ok _).2 ⟨⟨hv, hh, c1, c2, hd', by rwa [dv, hz.1] at hop⟩, by simpa [Rust.parts, Array.make] using g⟩

/-- The witness with the values m at y and the sign. -/
def Filled (x : relation.values.Witness) (w m : List F) (v : List ℤ) : Prop := Holding x.values.val (w.take 400 ++ m ++ w.drop 460) ∧ m.length = 60 ∧ ints x.x.val = v
/-- One trial: what it gives, whether it is kept, and the place in D after it. -/
def oneTrial (s : Input) (V : ℕ → List ℕ) (os : List ℤ) (key : Bytes) (leaf : List ℤ) (g : List F) (x : List ℤ) (D : Flow) (t i : ℕ) : Option (Kept × Bool × ℕ) := do
  let (y, i) ← many 59 (maskEntry D) i
  let e : ℤ := 1 - 2 * (number (read D i 8) % 2 : ℕ)
  let values := residues (y ++ [e]) ++ g
  let sent := commit V os key "first" t 400 values
  let G ← testMatrix s leaf (sent.map (·.1))
  let v := times G x; let z := (List.range 59).map fun j => y[j]! + e * v[j]!
  pure (⟨values, sent, G, z⟩, Keeps z v D (i + 8), i + 56)
omit W B L C w64 I Vl in
theorem trials_succ (s V os key leaf g x D n t i) : trials s V os key leaf g x D (n + 1) t i =
    oneTrial s V os key leaf g x D t i >>= fun p => if p.2.1 then some (some p.1) else trials s V os key leaf g x D n (t + 1) p.2.2 := by
  rw [trials, oneTrial]
  cases many 59 (maskEntry D) i with
  | none => rfl
  | some p =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases testMatrix s leaf _ with
    | none => rfl
    | some G => simp only [Option.bind_some, Option.pure_def, decide_eq_true_eq]
/-- The state after a trial holds k. -/
structure Tried (sent : samples.Sent) (x : relation.values.Witness) (g : List I16) (z : List I64) (w : List F) (v : List ℤ) (k : Kept) (kept : Bool) : Prop where
  (sent : SentIs sent k.sent) (fit : Fit (k.sent.map (·.1)) ∧ (∀ y ∈ k.sent.map (·.2), |y| < 2 ^ 150) ∧ k.sent.length = 66)
  (values : ∃ m, Filled x w m v ∧ k.values = m ++ (w.drop 460).take 6) (g : ints g = k.G ∧ g.length = 59 * 391 ∧ ∀ a ∈ g, |a.val| ≤ 190)
  (z : ints z = k.z ∧ z.length = 59 ∧ (kept → ∀ a ∈ z, |a.val| < 2 ^ 24))
omit W B L C w64 I Vl in
theorem signed_loop (y u' : Slice I64) (sg : I64) {Y U : List ℤ} {E : ℤ} (y1 : ints y.val = Y) (ly : y.val.length = 59) (y3 : ∀ a ∈ Y, |a| ≤ 2 ^ 26) (u1 : ints u'.val = U)
    (lu' : u'.val.length = 59) (u2 : ∀ a ∈ u'.val, |a.val| ≤ 2 ^ 25) (vs : sg.val = E) (bE : E = 1 ∨ E = -1) :
    relation.trial_loop1 ⟨0#usize, relation.values.ROWS⟩ y u' sg ⦃ z' => ints z'.val = ((List.range 59).map fun j => Y[j]! + E * U[j]!) ∧ ∀ a ∈ z'.val, |a.val| ≤ 2 ^ 27 ⦄ := by
  have rv := rows_val; have y2 : Y.length = 59 := by rw [← y1, ints, List.length_map, ly]
  set Z := (List.range 59).map fun j => Y[j]! + E * U[j]!
  unfold relation.trial_loop1
  refine range_loop _ 59 (fun k (q : Slice I64) => q.val.length = 59 ∧ ∀ i < 59, (q.val[i]!.val = if i < k then Z[i]! else Y[i]!) ∧ |q.val[i]!.val| ≤ if i < k then 2 ^ 27 else 2 ^ 26)
    _ _ _ rv (by simp) ⟨ly, fun i hi => ?_⟩ ?_ ?_
  · have : y.val[i]!.val = Y[i]! := by rw [← y1, GlazeJoined.Prover.ints_get _ _ (by omega), getElem!_pos]
    simp only [this, UScalar.ofNatCore_val_eq, Nat.not_lt_zero, if_false, true_and]
    exact y3 _ (by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
  · rintro k it it' q hk e ⟨I1, I2⟩
    unfold relation.trial_loop1.body
    simp only [e, bind_tc_ok, Std.lift]
    step as ⟨a, ea⟩; step as ⟨c, ec⟩; step as ⟨q', eq⟩
    obtain ⟨a1, a2⟩ := I2 k.val hk
    rw [if_neg (lt_irrefl _), getElem!_pos _ _ (by omega), ← ea] at a1 a2
    have c1 := abs_le.1 (u2 c (ec ▸ List.getElem_mem _)); have a3 := abs_le.1 a2
    have m1 : (core.num.I64.wrapping_mul sg c).val = E * c.val := by rw [GlazeJoined.Prover.mul64 _ _ (by rw [vs, abs_lt]; rcases bE with h | h <;> subst h <;> omega), vs]
    have m2 : |E * c.val| ≤ 2 ^ 25 := by rw [abs_le]; rcases bE with h | h <;> subst h <;> omega
    have m3 := abs_le.1 m2
    refine ⟨_, rfl, by simp [eq, I1], fun i hi => ?_⟩
    rw [eq, Slice.set_val_eq, getElem!_pos _ i (by simp; omega), List.getElem_set]
    split
    · obtain rfl : k.val = i := ‹_›
      rw [GlazeJoined.Prover.add64 _ _ (by rw [m1, abs_lt]; omega), m1, if_pos (Nat.lt_succ_self _), if_pos (Nat.lt_succ_self _), getElem!_pos Z _ (by simpa [Z] using hk)]
      exact ⟨by simp only [Z, List.getElem_map, List.getElem_range]; rw [a1, ← u1, GlazeJoined.Prover.ints_get _ _ (by omega), ec], by rw [abs_le]; omega⟩
    · have := I2 i hi; rw [getElem!_pos q.val] at this
      have q : i < k.val + 1 ↔ i < k.val := by omega
      simp only [q]; exact this
  · rintro it q e ⟨I1, I2⟩
    unfold relation.trial_loop1.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [ints, Z, I1]) fun i h1 h2 => ?_, fun a ha => ?_⟩
    · have hi : i < 59 := by simpa [Z] using h2
      have := (I2 i hi).1; rw [if_pos hi, getElem!_pos q.val, getElem!_pos Z i h2] at this; simpa [ints] using this
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have := (I2 i (by omega)).2; rwa [if_pos (by omega), getElem!_pos q.val] at this
omit W B L C w64 I in
theorem mask_loop {x w m v} (y : Slice I64) {Y : List ℤ} (hx : Filled x w m v) (l4 : (w.take 400).length = 400) (y1 : ints y.val = Y) (y2 : Y.length = 59)
    (y3 : ∀ a ∈ Y, |a| ≤ 2 ^ 26) : relation.trial_loop0 ⟨0#usize, relation.values.ROWS⟩ x y ⦃ x1 => ∃ a, Filled x1 w (residues Y ++ [a]) v ⦄ := by
  have yv := y_val; have rv := rows_val; have big := usize_big; have ly : y.val.length = 59 := by rw [← y2, ← y1, ints, List.length_map]
  unfold relation.trial_loop0
  refine range_loop _ 59 (fun k (x1 : relation.values.Witness) => Filled x1 w (residues (Y.take k) ++ m.drop k) v) _ _ _ rv (by simp) (by simpa [residues] using hx) ?_ ?_
  · rintro k it it' x1 hk e ⟨I1, I2, I3⟩
    have lx := Holding.length I1
    unfold relation.trial_loop0.body
    simp only [e, bind_tc_ok, sm, alloc.vec.Vec.index_mut_slice_index, uncurry_apply_pair]
    step as ⟨a, ea⟩
    have ya : Y[k.val]'(by omega) = a.val := by simp [← y1, ints, ea]
    refine spec_bind (Vl.residue a (by have := y3 _ (List.getElem_mem (show k.val < Y.length by omega)); rw [ya] at this; omega)) fun f hf => ?_
    step as ⟨q, eq⟩
    refine spec_bind (vec_mut _ q (by rw [lx]; simp only [List.length_append, I2, l4]; omega)) ?_
    rintro ⟨_, back⟩ ⟨-, c4⟩
    have lm := hx.2.1
    have st : (residues (Y.take k.val) ++ m.drop k.val).set k.val (a.val : F) = residues (Y.take (k.val + 1)) ++ m.drop (k.val + 1) := by
      rw [List.set_append_right _ _ (by simp [residues]), List.drop_eq_getElem_cons (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega), ya]
      simp [residues, min_eq_left (show k.val ≤ Y.length by omega), -List.getElem_cons_drop]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by rw [← st, List.length_set, I2], I3⟩
    have := Holding.set I1 q.val hf
    rw [List.set_append_left _ _ (by simp only [List.length_append, I2, l4]; omega), List.set_append_right _ _ (by omega), show q.val - (w.take 400).length = k.val by omega, st] at this
    exact (c4 f).symm ▸ this
  · rintro it x1 e I
    unfold relation.trial_loop0.body
    simp only [e, bind_tc_ok]
    have lm := hx.2.1
    rw [List.take_of_length_le y2.le, List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)] at I
    exact (spec_ok _).2 ⟨_, rfl, _, I⟩
variable [S : Signed]
omit L I w64 in
theorem trial_runs {b s V os stop key salt leaf x w m v D i r} (hb : BegunIs b s V os stop w.length key salt leaf) (gd : Gives b.d D i) (hx : Filled x w m v)
    (lw : 466 ≤ w.length) (hv : v.length = 391 ∧ sq v ≤ 2 ^ 26) (hr : Glaze.Normal.IsRounder r) (t : Usize) (g : Slice I16) (z u : Slice I64)
    (lg : g.length = 59 * 391) (lz : z.length = 59) (lu : u.length = 59) :
    Runs (relation.trial b x r t g z u) (oneTrial s V os key (leaf.map (·.1)) ((w.drop 460).take 6) v D t.val i) fun a y =>
      a.1.2 = y.2.1 ∧ BegunIs a.2.1 s V os stop w.length key salt leaf ∧ Gives a.2.1.d D y.2.2 ∧ Tried a.1.1 a.2.2.1 a.2.2.2.1.val a.2.2.2.2.1.val w v y.1 y.2.1 ∧
        a.2.2.2.2.2.length = 59 := by
  have yv := y_val; have tv := top_val; have sv := sign_val; have rv := rows_val; have big := usize_big
  obtain ⟨T, eT, -, mask⟩ := S.mask b.d r z gd hr
  unfold relation.trial oneTrial
  simp only [eT, Std.lift, bind_tc_ok, sd, sm, zd, alloc.vec.Vec.index_mut_slice_index]
  rw [lz] at mask
  refine Runs.bind mask ?_
  rintro ⟨d, y⟩ ⟨Y, j⟩ - ⟨g1, y1, y2, y3⟩
  dsimp only at g1 y1 y2 y3
  have ly : y.val.length = 59 := by rw [← y2, ← y1, ints, List.length_map]
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (Glaze.u64_spec d g1) ?_)
  rintro ⟨c, d1⟩ ⟨ec, g2⟩
  simp only [uncurry_apply_pair]
  refine Runs.step ?_; step as ⟨c2, e2⟩
  have low : (c &&& 1#u64).val = number (read D j 8) % 2 := by rw [UScalar.val_and, ← ec]; exact Nat.and_one_is_mod _
  have v2 : c2.val = 2 * (number (read D j 8) % 2) := by rw [e2, low, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]; omega
  generalize eE : (1 : ℤ) - 2 * (number (read D j 8) % 2 : ℕ) = E
  have vs : (core.num.I64.wrapping_sub 1#i64 (UScalar.hcast .I64 c2)).val = E := by
    have : (UScalar.hcast .I64 c2).val = c2.val := by rw [UScalar.hcast_val_eq]; exact GlazeJoined.Prover.bmod_id (n := 63) (by rw [abs_lt]; omega)
    rw [GlazeJoined.Prover.sub64 _ _ (by rw [this, abs_lt]; simp; omega), this, ← eE, v2]; simp
  have bE : E = 1 ∨ E = -1 := by omega
  generalize core.num.I64.wrapping_sub 1#i64 (UScalar.hcast .I64 c2) = sg at vs
  have l4 : (w.take 400).length = 400 := by simp; omega
  refine Runs.step (spec_mono (P₀ := fun x1 => ∃ a, Filled x1 w (residues Y ++ [a]) v) ?_ ?_)
  · exact mask_loop y hx l4 y1 y2 y3
  rintro x1 ⟨a0, I1, I2, I3⟩
  have lx := Holding.length I1
  refine Runs.step (spec_mono (Vl.residue sg (by rw [vs]; rcases bE with h | h <;> simp [h])) fun f hf => ?_)
  refine Runs.step (spec_mono (vec_mut _ _ (by rw [lx]; simp only [List.length_append, I2, l4]; omega)) ?_)
  rintro ⟨_, back⟩ ⟨-, c4⟩
  have lr : (residues Y).length = 59 := by simp [residues, y2]
  have now : Holding (back f).val (w.take 400 ++ residues (Y ++ [E]) ++ w.drop 460) := by
    have := Holding.set I1 relation.values.at.SIGN.val hf
    rw [List.set_append_left _ _ (by simp only [List.length_append, I2, l4]; omega), List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega),
      show relation.values.at.SIGN.val - (w.take 400).length - (residues Y).length = 0 by omega, vs] at this
    rw [c4, residues, List.map_append]; exact this
  have lm : (residues (Y ++ [E])).length = 60 := by simp [residues, y2]
  simp only [uncurry_apply_pair, alloc.vec.Vec.index]
  refine Runs.step ?_; step as ⟨n, en⟩
  set vals := residues (Y ++ [E]) ++ (w.drop 460).take 6
  have lvals : vals.length = 66 := by simp only [vals, List.length_append, lm]; simp; omega
  refine Runs.step (spec_mono error_spec fun c hc => Runs.step (spec_mono (chain_spec t n hb.draws (named "first" (by simp)) hc (by omega)) fun er he => ?_))
  rw [show n.val = vals.length by omega] at he
  refine Runs.step (spec_mono (slice_range b.held.slice _ _ (by show _ ∧ _ ≤ b.held.val.length; rw [hb.held.length]; omega)) fun s0 e0 => ?_)
  refine Runs.step (spec_mono (slice_range (back f).slice _ _ (by
    show _ ∧ _ ≤ (back f).val.length; rw [Holding.length now]; simp only [List.length_append, lm, l4, List.length_drop]; omega)) fun s2 e2 => ?_)
  refine Runs.step (spec_mono (commit_spec (V := V) (os := os) (first := 400) s0 _ s2 (by rw [lvals, e0, yv, tv]; exact hb.held.part 400 66 lw) ?_ (by rw [dv]; exact he)) fun sent hs => ?_)
  · have := Holding.take (Holding.drop now 400) 66
    rw [List.append_assoc, List.drop_left' l4, List.take_append, List.take_of_length_le (l := residues _) (by omega), lm] at this
    rw [e2, yv, tv]; exact this
  have ls := hs.lengths.1; rw [commit_length] at ls
  refine Runs.step (spec_mono (packed_spec _ (by rw [dv]; exact hs.1) (commit_fit ..).1 (by simp; omega)) fun pk hp => ?_)
  refine Runs.step (spec_mono (stream_spec hb.opened _ (by have := hp.2; simp; omega)) fun st g3 => ?_)
  rw [dv, hp.1] at g3
  refine Runs.bind (S.hidden st g g3 lg) ?_
  rintro ⟨_, g'⟩ G - ⟨rfl, lG, bG⟩
  have lg' : g'.val.length = 59 * 391 := by simpa [ints] using lG
  have bg' : ∀ a ∈ g'.val, |a.val| ≤ 190 := fun a ha => bG _ (List.mem_map_of_mem ha)
  refine Runs.some ?_
  simp only [uncurry_apply_pair]
  refine spec_bind (S.times g' _ u lg' bg' (by rw [← hv.1, ← I3]; simp [ints]) (by rw [dv, I3]; exact hv.2) lu) fun u' ⟨u1, u2⟩ => ?_
  rw [dv, I3] at u1
  have lu' : u'.val.length = 59 := by have := congrArg List.length u1; rwa [ints, times, List.length_map, List.length_map, List.length_range] at this
  set Z := (List.range 59).map fun j => Y[j]! + E * (times (ints g'.val) v)[j]!
  refine spec_bind (Pₘ := fun z' => ints z'.val = Z ∧ ∀ a ∈ z'.val, |a.val| ≤ 2 ^ 27) ?_ fun z' ⟨z1, z2⟩ => ?_
  · exact signed_loop y u' sg y1 ly y3 u1 lu' u2 vs bE
  have lz' : z'.val.length = 59 := by have := congrArg List.length z1; rwa [ints, List.length_map, List.length_map, List.length_range] at this
  refine spec_bind (S.keep d1 z' u' g2 lz' lu' z2 u2) ?_
  rintro ⟨kept, d2⟩ ⟨k1, g4⟩
  rw [z1, u1] at k1
  refine (spec_ok _).2 ⟨by simpa using Bool.eq_iff_iff.2 (k1.trans decide_eq_true_iff.symm), ⟨hb.1, hb.2, hb.3, hb.4, hb.5, hb.6⟩, g4,
    ⟨hs, ⟨(commit_fit ..).1, (commit_fit ..).2, by rw [commit_length, lvals]⟩, ⟨_, ⟨now, lm, I3⟩, rfl⟩, ⟨rfl, lg', bg'⟩, z1, lz', fun h a ha => ?_⟩, lu'⟩
  have := (of_decide_eq_true h).2.2.2.2 a.val (z1 ▸ List.mem_map_of_mem ha)
  exact this.trans_lt (by decide)

omit L I in
theorem trials_runs {b s V os stop key salt leaf x w m v D} (hb : BegunIs b s V os stop w.length key salt leaf) (gd : Gives b.d D 0) (hx : Filled x w m v)
    (lw : 466 ≤ w.length) (hv : v.length = 391 ∧ sq v ≤ 2 ^ 26) :
    Runs (relation.trials b x) (trials s V os key (leaf.map (·.1)) ((w.drop 460).take 6) v D 4096 0 0) fun a y => match a.1, y with
      | .Ok k, some y => BegunIs a.2.1 s V os stop w.length key salt leaf ∧ Tried k.sent a.2.2 k.g.val k.z.val w v y true
      | .Err e, none => e = .Tries
      | _, _ => False := by
  have rv := rows_val; have big := usize_big
  have tr : glaze_joined.short.TRIALS ⦃ n => n.val = 4096 ⦄ := by
    unfold glaze_joined.short.TRIALS
    have : System.Platform.numBits = 64 := w64
    step as ⟨n, e⟩
    rw [e, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  have te : relation.values.TESTED ⦃ r => r.val = 391 ⦄ := by
    have := dim_val; unfold relation.values.TESTED; step as ⟨a, ea⟩; step as ⟨c, ec⟩; omega
  have zl (a : Std.Array I64 59#usize) : a.to_slice.length = 59 := by simp
  unfold relation.trials
  refine Runs.step (spec_mono Glaze.rounder_new_spec fun r hr => Runs.step (spec_mono te fun n en => Runs.step ?_))
  step as ⟨c, ec⟩
  refine Runs.step (spec_mono (filled _ _ rfl c) fun g0 eg => ?_)
  simp only [zn, zm, zd, Std.lift, bind_tc_ok, full_mut, full_at, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have key : ∀ n (b : relation.Begun) x (g : zeroize.Zeroizing (alloc.vec.Vec I16)) (z u : zeroize.Zeroizing (Std.Array I64 59#usize)) sent kept (t : Usize) i k,
      t.val + n = 4096 → BegunIs b s V os stop w.length key salt leaf → Gives b.d D i → Tried sent x g.val.val z.val.val w v k kept →
      Runs (relation.trials_loop b x r g z u (sent, kept) t) (if kept then some (some k) else trials s V os key (leaf.map (·.1)) ((w.drop 460).take 6) v D n t.val i)
        fun a y => BegunIs a.1 s V os stop w.length key salt leaf ∧ a.2.2.2.2.2 = y.isSome ∧ ∀ k ∈ y, Tried a.2.2.2.2.1 a.2.1 a.2.2.1.val.val a.2.2.2.1.val.val w v k true := by
    intro n
    induction n with
    | zero =>
      intro b x g z u sent kept t i k ht hb gd h
      rw [relation.trials_loop, Glaze.loop_turn]; show Runs (relation.trials_loop.body r b x g z u (sent, kept) t >>= _) _ _; rw [relation.trials_loop.body]
      cases kept
      · simp only [uncurry_apply_pair, Bool.false_eq_true, if_false, trials, bind_assoc_eq]
        refine Runs.step (spec_mono tr fun N eN => ?_)
        rw [if_neg (by scalar_tac), bind_tc_ok]; exact Runs.ok ⟨hb, rfl, by simp⟩
      · simp only [uncurry_apply_pair, if_true, bind_tc_ok]; exact Runs.ok ⟨hb, rfl, by simpa using h⟩
    | succ n ih =>
      intro b x g z u sent kept t i k ht hb gd h
      rw [relation.trials_loop, Glaze.loop_turn]; show Runs (relation.trials_loop.body r b x g z u (sent, kept) t >>= _) _ _; rw [relation.trials_loop.body]
      cases kept
      · simp only [uncurry_apply_pair, Bool.false_eq_true, if_false, trials_succ, bind_assoc_eq]
        refine Runs.step (spec_mono tr fun N eN => ?_)
        rw [if_pos (by scalar_tac)]
        simp only [zm, Std.lift, bind_tc_ok, full_mut, alloc.vec.Vec.deref_mut, uncurry_apply_pair, bind_assoc_eq]
        obtain ⟨m, hm, -⟩ := h.values
        refine Runs.bind (trial_runs hb gd hm lw hv hr t g.val.slice _ _ h.g.2.1 (zl _) (zl _)) ?_
        rintro ⟨⟨s', k'⟩, b', x', g', z', u'⟩ ⟨K, kp, j⟩ - ⟨rfl, h1, h2, h3, h4⟩
        simp only [uncurry_apply_pair, bind_assoc_eq]
        refine Runs.step ?_
        step as ⟨t', et⟩
        have := ih b' x' ⟨⟨g'⟩⟩ ⟨z.val.from_slice z'⟩ ⟨u.val.from_slice u'⟩ s' k' t' j K (by omega) h1 h2 (by rw [back_val _ _ h3.z.2.1]; exact h3)
        rw [et] at this; exact this
      · simp only [uncurry_apply_pair, if_true, bind_tc_ok]; exact Runs.ok ⟨hb, rfl, by simpa using h⟩
  rw [trials_succ]
  refine Runs.bind (trial_runs hb gd hx lw hv hr 0#usize g0.slice _ _ (by show g0.val.length = _; rw [eg, List.length_replicate, ec, rv, en]) (zl _) (zl _)) ?_
  rintro ⟨⟨s', k'⟩, b', x', g', z', u'⟩ ⟨K, kp, j⟩ - ⟨rfl, h1, h2, h3, h4⟩
  simp only [uncurry_apply_pair]
  refine after (key 4095 b' x' ⟨⟨g'⟩⟩ ⟨(Array.repeat 59#usize 0#i64).from_slice z'⟩ _ s' k' 1#usize j K rfl h1 h2 (by rw [back_val _ _ h3.z.2.1]; exact h3)) ?_
  rintro ⟨b2, x2, g2, z2, s2, f⟩ y ⟨q1, rfl, q3⟩
  cases y with
  | none => simp
  | some y =>
    simp only [uncurry_apply_pair, Option.isSome_some, if_true, ct.open_slice, bind_tc_ok]
    refine spec_bind (to_vec_spec _ (fun _ => rfl) _) fun a ea => spec_bind (to_vec_spec _ (fun _ => rfl) _) fun c ec => (spec_ok _).2 ⟨q1, ?_⟩
    rw [dv] at ea; rw [Array.val_to_slice] at ec
    dsimp only; rw [ea, ec]; exact q3 y rfl

end Refine.GlazeSamples.Prover.Own
