import Refine.SeedEngineFirm.Proof.Message.Moves
/-! # One pad on one part -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Message
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Terms Parts
open Refine.Mldsa (read)
variable {ring : Batch.Ring} {c : ℕ} {v : Vec}

/-- The rings whose parts take pads, and the values of a stream that c values take. -/
def Padded (ring : Batch.Ring) : Prop := PlainRing ring ∨ ShortRing ring ∨ ∃ n, (ring = .Z n ∨ ring = .L n) ∧ n.val ≤ 32
def padCount : Batch.Ring → ℕ → ℕ
  | .Z n, c => units n.val * c
  | .L n, c => units n.val * 256 * c
  | .Bit, c => (c + 7) / 8
  | .K, c => 32 * c
  | .F, c => 11 * c
  | .P26, c => 26 * c
  | _, c => c
/-- The bytes or the words hold the first values of a stream. -/
def Streamed (cl : firm.pads.Class) (val : ℕ → ℕ) (most : ℕ) (b : Slice U8) (w : Slice U32) : Prop := match cl with
  | .Bits => nats b.val = (List.range most).map val
  | _ => nats w.val = (List.range most).map val

theorem spare_lt (key x : Bytes) (short : Bool) (i : ℕ) : padSpare key x short i < if short then 1021 else q := by
  unfold padSpare
  cases h : firstGood short (read (padTape key x (i + 1)) 0 128) with
  | none => cases short <;> decide
  | some y => simpa using List.find?_some h
theorem long_lt (key x : Bytes) (i : ℕ) : padValue key x .Long i < q := by
  unfold padValue; dsimp only; split
  · assumption
  · exact spare_lt key x false i
theorem short_lt (key x : Bytes) (i : ℕ) : padValue key x .Short i < 1021 := by
  unfold padValue; dsimp only; split
  · assumption
  · exact spare_lt key x true i
theorem wide_lt (key x : Bytes) (i : ℕ) : padValue key x .Wide i < 2 ^ 16 := by
  have := number_lt (read (padTape key x 0) (2 * i) 2)
  simpa [padValue, Refine.Mldsa.read] using this
theorem at_range {ty} {l : List (UScalar ty)} {val : ℕ → ℕ} {most : ℕ} (h : nats l = (List.range most).map val) :
    l.length = most ∧ ∀ i < most, (nats l)[i]! = val i :=
  ⟨by simpa using congrArg List.length h, fun i hi => by rw [h, getElem!_pos _ i (by simpa using hi)]; simp⟩

theorem bytes_loop (x : alloc.vec.Vec U8) (b : Slice U8) (a : Usize) {t : Tape} {most : ℕ}
    (S : nats b.val = (List.range most).map fun i => (t i).val) (fit : a.val + x.val.length ≤ most) :
    run.firm.add_pad_loop0 ⟨0#usize, x.len⟩ a b x ⦃ y => bytes y.val = xorBytes (bytes x.val) (read t a.val x.val.length) ⦄ := by
  obtain ⟨lb, eb⟩ := at_range S
  have := b.property
  unfold run.firm.add_pad_loop0
  refine spec_mono (write_loop (·.val) _ (fun j (z : U8) => z.val = (x.val[j]!).val ^^^ (t (a.val + j)).val) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [run.firm.add_pad_loop0.body, e, bind_tc_ok]
    have : i.val < x.val.length := by simpa using hi
    step as ⟨k, hk⟩
    step as ⟨u, hu⟩
    step as ⟨w, back, hw, hb⟩
    step as ⟨z, hz⟩
    refine ⟨_, z, rfl, by simp [hb], ?_⟩
    rw [← p, getElem!_pos s.val _ (by omega), ← hw, hz, UScalar.val_xor, ← hk, ← eb _ (by omega), Residue.nats_get,
      getElem!_pos b.val _ (by omega), hu]
  · rintro it it' s e
    simp [run.firm.add_pad_loop0.body, e]
  · rintro r ⟨l, p, -⟩
    refine List.ext_getElem (by simp [xorBytes, l, Refine.Mldsa.read]) fun j j1 j2 => Fin.ext ?_
    have hj : j < x.val.length := by simpa [l] using j1
    have := p j (by simpa using hj)
    rw [getElem!_pos r.val _ (by omega), getElem!_pos x.val _ hj] at this
    have lt : (r.val[j]).val < 256 := UScalar.hBounds _
    simp only [xorBytes, bytes, Refine.Mldsa.read, List.getElem_map, List.getElem_zipWith, List.getElem_ofFn, byte_val, Fin.val_ofNat, ← this]
    exact (Nat.mod_eq_of_lt lt).symm

theorem subS : Does (·.val < 1021) resS fp.sub (· - ·) := fun a b ha hb => fp.sub_spec a b ⟨ha, rfl⟩ ⟨hb, rfl⟩
/-- x[i] becomes x[i] plus or minus w[a + i], modulo M. -/
theorem values_loop {M : ℕ} {add sub : U32 → U32 → Result U32}
    (h1 : Does (·.val < M) (fun a => ((a.val : ℕ) : ZMod M)) add (· + ·)) (h2 : Does (·.val < M) (fun a => ((a.val : ℕ) : ZMod M)) sub (· - ·))
    (x : alloc.vec.Vec U32) (w : Slice U32) (a : Usize) (plus : Bool) {val : ℕ → ℕ} {most : ℕ} (rx : ∀ y ∈ x.val, y.val < M)
    (hv : ∀ i, val i < M) (S : nats w.val = (List.range most).map val) (fit : a.val + x.val.length ≤ most) : loop (fun (it, s) => do
      let (o, it') ← nextOf it
      match o with
      | none => ok (.done s)
      | some i =>
        let y ← if plus then (do let u ← cell s i; let k ← a + i; let z ← Slice.index_usize w k; add u z)
          else (do let u ← cell s i; let k ← a + i; let z ← Slice.index_usize w k; sub u z)
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) s i
        ok (.cont (it', back y))) (⟨0#usize, x.len⟩, x) ⦃ y =>
      nats y.val = moved M plus (nats x.val) ((List.range x.val.length).map fun i => val (a.val + i)) ⦄ := by
  obtain ⟨lb, eb⟩ := at_range S
  have := w.property
  refine spec_mono (write_loop (·.val) _ (fun j (z : U32) => z.val < M ∧ ((z.val : ℕ) : ZMod M) =
    ((x.val[j]!).val : ℕ) + if plus then ((val (a.val + j) : ℕ) : ZMod M) else -(val (a.val + j) : ℕ)) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have : i.val < x.val.length := by simpa using hi
    simp only [e, bind_tc_ok]
    apply spec_bind (Pₘ := fun z : U32 => z.val < M ∧ ((z.val : ℕ) : ZMod M) =
      ((x.val[i.val]!).val : ℕ) + if plus then ((val (a.val + i.val) : ℕ) : ZMod M) else -(val (a.val + i.val) : ℕ))
    · split
      all_goals
        refine spec_bind (cell_spec s i (by omega)) fun u hu => ?_
        step as ⟨k, hk⟩
        step as ⟨z, hz⟩
        have ez : z.val = val (a.val + i.val) := by
          rw [← hk, ← eb _ (by omega), Residue.nats_get, getElem!_pos w.val _ (by omega), hz]
        rw [p] at hu
        have gu : u.val < M := hu ▸ get_all (G := fun a : U32 => a.val < M) rx this
      · exact spec_mono (h1 u z gu (ez.trans_lt (hv _))) fun r hr => ⟨hr.1, by rw [← hu, ← ez]; exact hr.2⟩
      · exact spec_mono (h2 u z gu (ez.trans_lt (hv _))) fun r hr => ⟨hr.1, by rw [← hu, ← ez, ← sub_eq_add_neg]; exact hr.2⟩
    · intro z hz
      step as ⟨_, back, _, hb⟩
      exact ⟨_, z, rfl, by simp [hb], hz⟩
  · rintro it it' s e
    simp [e]
  · rintro r ⟨l, p, -⟩
    refine moved_of_vals plus l (by simp) (fun y hy => ?_) fun j hj => ?_
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy; exact hv _
    · rw [getElem!_pos (List.map _ _) j (by simpa using hj), List.getElem_map, List.getElem_range]
      exact p j (by simpa using hj)

theorem wide_loop (W : Words64) (U : PadUnits) (x : alloc.vec.Vec U64) (w : Slice U32) (a n : Usize) (whole plus : Bool) {val : ℕ → ℕ}
    {most : ℕ} (hv : ∀ i, val i < 2 ^ 16) (S : nats w.val = (List.range most).map val) (hx : x.val.length < 2 ^ 60)
    (fit : a.val + (if 16 < n.val then 2 else 1) * x.val.length ≤ most) :
    run.firm.add_pad_loop2 ⟨0#usize, x.len⟩ whole a plus w x n ⦃ y => nats y.val = moved (2 ^ 64) plus (nats x.val)
      ((List.range x.val.length).map fun i => if whole then (if 16 < n.val then wideAt n.val 1 val (a.val + 2 * i) else val (a.val + i))
        else wideAt n.val x.val.length val (a.val + i)) ⦄ := by
  obtain ⟨lb, eb⟩ := at_range S
  have um := umax W
  generalize hf : (fun i => if whole then (if 16 < n.val then wideAt n.val 1 val (a.val + 2 * i) else val (a.val + i))
    else wideAt n.val x.val.length val (a.val + i)) = f
  unfold run.firm.add_pad_loop2
  refine spec_mono (write_loop (·.val) _ (fun j (z : U64) =>
    z.val = (if plus then (x.val[j]!).val + f j else (x.val[j]!).val + (2 ^ 64 - f j)) % 2 ^ 64) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have : i.val < x.val.length := by simpa using hi
    simp only [run.firm.add_pad_loop2.body, e, bind_tc_ok]
    have fit' : a.val ≤ most := by omega
    step as ⟨t, ht, lt⟩
    have lt : t.val.length = most - a.val := by rw [ht, List.length_drop, lb]
    have et : ∀ j, a.val + j < most → (nats t.val)[j]! = val (a.val + j) := fun j hj => by
      rw [← eb _ hj, Residue.nats_get, Residue.nats_get, ht, getElem!_pos _ j (by rw [List.length_drop]; omega),
        getElem!_pos w.val _ (by omega), List.getElem_drop]
    apply spec_bind (Pₘ := fun g : Usize => g.val = if whole then 0 else x.val.length)
    · cases whole
      · exact (spec_ok _).2 (by simpa using l)
      · exact (spec_ok _).2 rfl
    intro g hg
    refine spec_bind (Pₘ := fun z : U64 => z.val = f i.val) (spec_mono (U.2 t n i g (fun y hy => ?_) ?_ ?_) fun z hz => ?_) fun z hz => ?_
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      have := et j (by omega)
      rw [Residue.nats_get, getElem!_pos t.val j hj] at this
      exact this ▸ hv _
    · split_ifs at hg ⊢ <;> omega
    · split_ifs at hg fit ⊢ <;> omega
    · rw [hz, ← hf]
      simp only [wideAt]
      split_ifs at hg fit ⊢ <;> first | omega | exact et _ (by omega) | skip
      · rw [et _ (by omega), et _ (by omega), hg]; rfl
      · rw [et _ (by omega), et _ (by omega), hg, max_eq_left (by omega), Nat.add_assoc]
    apply spec_bind (Pₘ := fun y : U64 => y.val = (if plus then (x.val[i.val]!).val + f i.val else (x.val[i.val]!).val + (2 ^ 64 - f i.val)) % 2 ^ 64)
    · cases plus <;> simp only [Bool.false_eq_true, if_false, if_true] <;> refine spec_bind (cell_spec s i (by omega)) fun u hu => (spec_ok _).2 ?_
      · rw [sub64, hu, p, hz]
      · rw [add64, hu, p, hz]
    intro y hy
    step as ⟨_, back, _, hb⟩
    exact ⟨_, y, rfl, by simp [hb], hy⟩
  · rintro it it' s e
    simp [run.firm.add_pad_loop2.body, e]
  · rintro r ⟨l, p, -⟩
    refine moved_words plus l (by simp) fun j hj => ?_
    rw [getElem!_pos (List.map _ _) j (by simpa using hj), List.getElem_map, List.getElem_range]
    exact p j (by simpa using hj)

theorem wideAt_lt {val : ℕ → ℕ} (hv : ∀ i, val i < 2 ^ 16) (n g i : ℕ) : wideAt n g val i < 2 ^ 64 := by
  have := hv i; have := hv (i + g)
  unfold wideAt; split <;> omega
theorem units_eq {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 32) : units n = if 16 < n then 2 else 1 := by
  unfold units Check.upto; split <;> omega

/-- add_pad moves a part by the pad from value a of the stream on. -/
theorem add_pad_spec (W : Words64) (U : PadUnits) {part} (h : IsPart ring c part v) (hr : Padded ring) (hc : c < cap) (whole : Bool)
    (hw : ∀ n, (ring = .Z n → whole = false) ∧ (ring = .L n → whole = true)) (b : Slice U8) (w : Slice U32) (a : Usize) (plus : Bool)
    {key x : Bytes} {most : ℕ} (S : Streamed (classAt ring) (padValue key x (classAt ring)) most b w) (fit : a.val + padCount ring c ≤ most) :
    run.firm.add_pad part whole (b, w) a plus ⦃ r => IsPart ring c r (v.move plus (padOf key x ring c a.val)) ⦄ := by
  rw [cap_eq] at hc
  have mem {f : ℕ → ℕ} {n M : ℕ} (hf : ∀ i, f i < M) : ∀ y ∈ (List.range n).map f, y < M := fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy; exact hf i
  unfold run.firm.add_pad
  rcases hr with (rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨n, rfl | rfl, n32⟩ <;> cases part <;> try exact h.elim
  all_goals
    rename_i y
    have len := h.1
    simp only [padCount] at fit
  · exact spec_bind (bytes_loop y b a (t := padTape key x 0) (most := most) S (by omega)) fun z hz => (spec_ok _).2
      (by have := moved_bytes plus h (by simp [Refine.Mldsa.read]) hz; rwa [len] at this)
  · exact spec_bind (values_loop addQ subQ y w a plus h.2.1 (long_lt key x) (most := most) S (by omega)) fun z hz => (spec_ok _).2
      (by have := moved_values plus h (by simp) (mem fun _ => long_lt ..) hz; rwa [len] at this)
  · exact spec_bind (bytes_loop y b a (t := padTape key x 0) (most := most) S (by omega)) fun z hz => (spec_ok _).2
      (by have := moved_bytes plus h (by simp [Refine.Mldsa.read]) hz; rwa [len] at this)
  · exact spec_bind (values_loop addQ subQ y w a plus h.2.1 (long_lt key x) (most := most) S (by omega)) fun z hz => (spec_ok _).2
      (by have := moved_values plus h (by simp) (mem fun _ => long_lt ..) hz; rwa [len] at this)
  · refine spec_bind (values_loop Dots.addS subS y w a plus h.2.1 (short_lt key x) (most := most) S (by omega)) fun z hz => (spec_ok _).2 ?_
    have := moved_short plus h (by simp) (mem fun _ => short_lt ..) hz
    rw [len] at this
    exact this
  · exact spec_bind (values_loop Dots.addS subS y w a plus h.2.1 (short_lt key x) (most := most) S (by omega)) fun z hz => (spec_ok _).2
      (by have := moved_short plus h (by simp) (mem fun _ => short_lt ..) hz; rwa [len] at this)
  · obtain ⟨rfl, n1, -⟩ := h.2.1
    rw [units_eq n1 n32] at fit
    obtain rfl := (hw _).1 rfl
    exact spec_bind (wide_loop W U _ w a y false plus (wide_lt key x) (most := most) S (by omega) (by rwa [len])) fun z hz => (spec_ok _).2
      (by have := moved_wide plus h (by simp) (mem fun _ => wideAt_lt (wide_lt key x) ..) hz; rwa [len] at this)
  · obtain ⟨rfl, n1, -⟩ := h.2.1
    rw [units_eq n1 n32, Nat.mul_assoc] at fit
    obtain rfl := (hw _).2 rfl
    refine spec_bind (wide_loop W U _ w a y true plus (wide_lt key x) (most := most) S (by omega) (by rwa [len])) fun z hz => (spec_ok _).2 ?_
    have := moved_wide plus h (by simp) (mem fun i => ?_) hz
    · rwa [len] at this
    · have := wide_lt key x (a.val + i)
      simp only [if_true]
      split
      · exact wideAt_lt (wide_lt key x) ..
      · omega

end Refine.SeedEngineFirm.Proof.Message
