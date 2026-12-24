import Refine.SeedEngineFirm.Proof.Account.Answer
import Refine.SeedEngineFirm.Proof.Claims
/-! # The prover -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book overTwo IsPile ArePiles PileOn Each IsBook)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
open Sheet (add_bytes byte_cast four_bytes rings_val lend lend' fits_spec)
open Refine.Mldsa (Gives)
open Sheet (kept_on rules)
variable {v : firm.account.shape.Shape} {s : Shape}

theorem asList_at {β : Type → Type} {α : Type} [Inhabited α] (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → α) (x : Prove.Six β) {i : ℕ} (hi : i < 6) :
    (asList (inTurn (M := Id) (γ := fun _ => α) f x))[i]! = pick f x i := by interval_cases i <;> rfl
/-- The count of ring i in the part after the inputs and l levels. -/
def countAt (s : Shape) (l i : ℕ) : ℕ :=
  if l < s.blocks[i]!.length then 2 * (s.blocks[i]!)[l]! - 2 else if l = s.levels ∧ s.blocks[i]! ≠ [] then 1 else 0
theorem part_bytes (h : IsShape v s) {l : ℕ} (hl : l ≤ s.levels) :
    partBytes s.parts[1 + l]! = ((List.range 6).map fun i => ringBytes accountRings[i]! (countAt s l i)).sum := by
  unfold countAt
  obtain ⟨_, _, _, _, _, _, e⟩ : ∃ a b c d e f, s.blocks = [a, b, c, d, e, f] := by
    match s.blocks, h.six with
    | [a, b, c, d, e, f], _ => exact ⟨_, _, _, _, _, _, rfl⟩
  rw [Nat.add_comm, Shape.parts, List.getElem!_cons_succ, get_eq (by simp; omega), List.getElem_map, List.getElem_range, e]
  exact Nat.zero_add _
theorem flat_step {α : Type} (g : ℕ → List α) (k : ℕ) : (List.range (k + 1)).flatMap g = (List.range k).flatMap g ++ g k := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
theorem sum_step (g : ℕ → ℕ) (k : ℕ) : ((List.range (k + 1)).map g).sum = ((List.range k).map g).sum + g k := by
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
theorem sum_le (g : ℕ → ℕ) {k n : ℕ} (h : k ≤ n) : ((List.range k).map g).sum ≤ ((List.range n).map g).sum :=
  ((List.range_sublist.2 h).map g).sum_le_sum fun _ _ => Nat.zero_le _
theorem minus_short (a : alloc.vec.Vec U32) {x} (ha : Prove.Shorts a.val x) {m p c d y} (hd : IsVec m p .Short c d y) (hl : x.length ≤ y.ss.length) :
    firm.account.forms.minus .Short (.Residues a) d ⦃ r => ∃ u, r = .Residues u ∧ Prove.Shorts u.val (List.zipWith (· - ·) x y.ss) ⦄ := by
  obtain ⟨g, rfl⟩ := ha
  have q := IsVec.tenIn hd
  simp only [firm.account.forms.minus, Mirror.copy_eq, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (residues_spec d) fun u hu => spec_bind (zip_less (G := fun a : U32 => a.val < 1021) (φ := resS) (f := (· - ·))
    (fun a b ha hb => fp.sub_spec a b ⟨ha, rfl⟩ ⟨hb, rfl⟩) a.slice u g (hu ▸ q.2.1) ?_) fun r hr => (spec_ok _).2 ⟨⟨r⟩, rfl, hr.1, ?_⟩
  · rw [← q.1, List.length_map, List.length_map, ← hu] at hl; exact hl
  · rw [← q.1, ← hu]; exact hr.2

/-- The values of level l, and the step of the prover at this level. -/
def valuesAt (s : Shape) (l : ℕ) {R : Type} [CommRing R] (C : Checks R) (i : ℕ) (p : Check.Parts R) : List R :=
  if l < s.blocks[i]!.length then p.values C (s.blocks[i]!)[l]! else []
theorem values_length {l i : ℕ} {R : Type} [CommRing R] (C : Checks R) (p : Check.Parts R) (h : l < s.blocks[i]!.length) :
    (valuesAt s l C i p).length = 2 * (s.blocks[i]!)[l]! - 2 := by rw [valuesAt, if_pos h, Check.Parts.values, List.length_map, List.length_range']
def partAt (s : Shape) (μ : ℕ → Vec) (l : ℕ) (c : Prove.Six Check.Parts) : Bytes :=
  bytesOf (fun C i p => List.zipWith (· - ·) (valuesAt s l C i p) (C.values (s.kept μ l i))) c
def levelAt (s : Shape) (μ : ℕ → Vec) (x : Prove.Six Check.Parts × Bytes × Bytes) (l : ℕ) : Tried (Prove.Six Check.Parts × Bytes × Bytes) := do
  return (← folded s l ((asList (inTurn (M := Id) (γ := fun _ => Vec) (fun C i p => C.wrap (valuesAt s l C i p)) x.1))[·]!)
    (nextDigest x.2.1 (partAt s μ l x.1)) x.1, nextDigest x.2.1 (partAt s μ l x.1), x.2.2 ++ partAt s μ l x.1)
/-- The result, the claims and the message after all levels. -/
def Leveled (s : Shape) (z : Except Abort (Prove.Six Check.Parts × Bytes × Bytes)) (r : core.result.Result (Array U8 64#usize) Abort) (c : check.prove.Piles)
    (o : alloc.vec.Vec U8) : Prop := match z with
  | .ok y => (∃ a, r = .Ok a) ∧ ArePiles c y.1 ∧ Busy s y.1 ∧ bytes o.val = y.2.2 ∧ o.val.length = ((s.parts.take (1 + s.levels)).map partBytes).sum
  | .error e => r = .Err e
variable (W : Words64) (H : Prove.Piled) (h : IsShape v s)
include W H h
theorem put_inputs_spec (inner masks : Slice store.Data) {u : alloc.vec.Vec U32} {d z e μ} (hi : inner.val = .Residues u :: d) (hz : Prove.Shorts u.val z)
    (he : Each Field.Holds d e) (lz : z.length = s.inputs[0]!) (le : ∀ i < 6, pick (fun _ _ l => l.length) e i = s.inputs[1 + i]!) (hm : Fresh s masks.val μ)
    (out : alloc.vec.Vec U8) (ho : out.val = []) : firm.account.prover.put_inputs inner masks out ⦃ o => bytes o.val =
      encode 2 .Short (.ten (List.zipWith (· - ·) z (μ 0).ss)) ++ bytesOf (fun C i a => List.zipWith (· - ·) a (C.values (μ (1 + i)))) e ∧
      o.val.length = partBytes s.inputs ⦄ := by
  have small := part_le h.seven ((parts_small h).2 _ (by simp [Shape.parts])).2
  have ld : d.length = 6 := by obtain ⟨_, _, _, _, _, _, rfl, -⟩ := he; rfl
  unfold firm.account.prover.put_inputs firm.account.prover.put_inputs_loop
  rw [part_sum h.seven] at small ⊢
  refine seven fun n hn => index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = (List.range k).flatMap (fun i => if i = 0 then
    encode 2 .Short (.ten (List.zipWith (· - ·) z (μ 0).ss)) else pick (fun C i a => encode 2 C.whole (C.wrap (List.zipWith (· - ·) a
      (C.values (μ (1 + i)))))) e (i - 1)) ∧ o.val.length = ((List.range k).map fun i => ringBytes inputRings[i]! s.inputs[i]!).sum) _ _ n out (by simp)
    (by simp [ho]) ?_ ?_
  · intro i it it' o lt c ⟨h1, h2⟩
    rw [hn] at lt
    have b := sum_le (fun i => ringBytes inputRings[i]! s.inputs[i]!) lt.le
    have := h.input i.val
    simp only [firm.account.prover.put_inputs_loop.body, c, bind_tc_ok]
    refine inputs_at i lt (inputs_at i lt (spec_bind (Residue.slice_at_spec inner i (by simp [hi]; omega)) fun a ea =>
      spec_bind (Residue.slice_at_spec masks i (hm.1 ▸ lt)) fun a' ea' => ?_))
    rw [flat_step, sum_step, ← h1, ← h2]
    rcases q : i.val with _ | j <;> rw [q, hi] at ea <;> rw [q] at ea' this <;> subst ea ea'
    · obtain ⟨m, m1, m2⟩ := hm.2 0 (by omega)
      have l0 : (μ 0).ss.length = s.inputs[0]! := by
        by_cases t : (μ 0).There
        · rw [← (IsVec.tenIn m1).1, List.length_map, (IsVec.tenIn m1).2.2 t]; rfl
        · rw [(Terms.none_of m1 t).2]; exact (not_not.1 (mt m2 t)).symm
      refine spec_bind (minus_short u hz m1 (by omega)) ?_
      rintro _ ⟨w, rfl, w1, w2⟩
      have lw : w.val.length = s.inputs[0]! := by simpa [lz, l0] using congrArg List.length w2
      refine spec_bind (put_short W o _ w (by omega) w1 (by omega)) fun o' e' => (spec_ok _).2 ⟨o', rfl, w2 ▸ e', ?_⟩
      simpa [encode, Vec.ss, lw, inputRings, ringBytes] using congrArg List.length e'
    · obtain ⟨k, rfl⟩ := as_word (show j < 2 ^ 32 by omega)
      have hk : k.val < 6 := by omega
      obtain ⟨R, T, _, C, get, set, see, put, L⟩ := lanes W H k hk
      obtain ⟨g1, g2, -⟩ := L.mask hk masks hm
      have l1 := le _ hk
      rw [L.pick] at l1
      have l2 : (see e).length ≤ (C.values (μ (1 + k.val))).length := by rw [l1]; exact (Nat.le_add_right ..).trans g2
      rw [show inputRings[k.val + 1]! = C.whole from L.ring, if_neg k.val.succ_ne_zero, Nat.add_sub_cancel, L.pick, Nat.add_comm k.val] at *
      refine spec_bind (L.carries.minus _ _ _ _ (by rw [Nat.add_comm]; exact L.each _ _ _ he) g1 l2) fun w hw => ?_
      refine spec_bind (L.carries.put o _ _ (.inl hw) (by omega) (by simp; omega)) fun o' e' => (spec_ok _).2 ⟨o', rfl, e', ?_⟩
      have q := congrArg List.length e'
      rwa [bytes_length, List.length_append, bytes_length, L.carries.length, List.length_zipWith, min_eq_left l2, l1] at q
  · intro it it' o c ⟨h1, h2⟩
    simp only [firm.account.prover.put_inputs_loop.body, c, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, hn, bytesOf_eq]; rfl, hn ▸ h2⟩
variable {c p} (hc : ArePiles c p) (busy : Busy s p)
include hc busy
theorem put_lefts_spec (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 50) : firm.account.prover.put_lefts v c out ⦃ o =>
    bytes o.val = bytes out.val ++ bytesOf (fun _ i p => if s.blocks[i]! = [] then [] else [p.xw.getD 0 0]) p ∧
      o.val.length = out.val.length + partBytes s.parts[1 + s.levels]! ⦄ := by
  unfold firm.account.prover.put_lefts firm.account.prover.put_lefts_loop
  rw [part_bytes h le_rfl, bytesOf_eq]
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ (List.range k).flatMap (pick (fun C i p => encode 2 C.whole
    (C.wrap (if s.blocks[i]! = [] then [] else [p.xw.getD 0 0]))) p) ∧ o.val.length ≤ out.val.length + 1312 * k ∧ o.val.length = out.val.length +
      ((List.range k).map fun i => ringBytes accountRings[i]! (countAt s s.levels i)).sum) _ _ _ out (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ⟨h1, h2, h3⟩
    rw [count_val] at hi
    obtain ⟨R, T, _, C, get, set, see, put, L⟩ := lanes W H i hi
    have := ringBytes_le L.carries.ring.1.ok 1
    simp only [firm.account.prover.put_lefts_loop.body, e, bind_tc_ok]
    rw [flat_step, sum_step, ← List.append_assoc, ← h1, ← Nat.add_assoc, ← h3, L.pick, countAt, if_neg (show ¬ s.levels < _ by have := (h.block hi).2.2; omega), L.ring]
    refine spec_bind (h.has i _ hi) fun b hb => ?_
    rw [show (0#usize).val = 0 from rfl, List.length_pos_iff] at hb
    split
    · have ne := hb.1 ‹_›
      refine spec_bind (rings_at i hi) fun r hr => spec_bind ((L.pile c _ (L.read hc)).1 (mt (L.idle hi busy).1 ne)).1 fun d hd => ?_
      rw [hr, L.ring, if_neg ne, if_pos ⟨rfl, ne⟩]
      refine spec_bind (L.carries.put o _ _ (.inl hd) (by omega) (by simp)) fun o' e' => ?_
      have l := congrArg List.length e'
      simp only [bytes_length, List.length_append, L.carries.length, List.length_singleton] at l
      exact (spec_ok _).2 ⟨o', rfl, e', by omega, l⟩
    · have z := not_not.1 (mt hb.2 ‹_›)
      have e0 := L.carries.length []
      rw [List.length_nil, ← L.ring, (account_ok hi).2.2, L.ring, List.length_eq_zero_iff] at e0
      rw [if_pos z, if_neg (by simp [z]), e0, ← L.ring, (account_ok hi).2.2]
      exact (spec_ok _).2 ⟨o, rfl, by simp, by omega, rfl⟩
  · intro it it' o e ⟨h1, _, h3⟩
    simp only [firm.account.prover.put_lefts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, count_val ▸ h1, count_val ▸ h3⟩
theorem level_values_spec (masks : Slice store.Data) {μ} (hm : Fresh s masks.val μ) (l : Usize) (hl : l.val < s.levels) (out : alloc.vec.Vec U8)
    (ho : out.val.length < 2 ^ 50) : firm.account.prover.level_values v c masks l out ⦃ d o => bytes o.val = bytes out.val ++ partAt s μ l.val p ∧
      o.val.length = out.val.length + partBytes s.parts[1 + l.val]! ∧
      Kept s l.val d.val ((asList (inTurn (M := Id) (γ := fun _ => Vec) (fun C i p => C.wrap (valuesAt s l.val C i p)) p))[·]!) ⦄ := by
  have := umax W
  unfold firm.account.prover.level_values firm.account.prover.level_values_loop
  rw [part_bytes h hl.le, partAt, bytesOf_eq]
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × alloc.vec.Vec store.Data) => bytes x.1.val = bytes out.val ++ (List.range k).flatMap (pick
    (fun C i p => encode 2 C.whole (C.wrap (List.zipWith (· - ·) (valuesAt s l.val C i p) (C.values (s.kept μ l.val i))))) p) ∧
    x.1.val.length ≤ out.val.length + 18368 * k ∧ x.1.val.length = out.val.length + ((List.range k).map fun i => ringBytes accountRings[i]!
      (countAt s l.val i)).sum ∧
    x.2.val.length = k ∧ ∀ (i : Usize) {R T : Type} [CommRing R] (C : Field R T) get set see put, Lane i C get set @see @put → i.val < k →
      l.val < s.blocks[i.val]!.length → C.Holds x.2.val[i.val]! (valuesAt s l.val C.toChecks i.val (see p))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨o, d⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    rw [count_val] at hi
    dsimp only at h1 h2 h3 h4 h5
    obtain ⟨R, T, _, C, get, set, see, put, L⟩ := lanes W H i hi
    simp only [firm.account.prover.level_values_loop.body, e, bind_tc_ok, firm.account.prover.level_in, uncurry_apply_pair, bind_assoc]
    rw [flat_step, sum_step, ← List.append_assoc, ← h1, ← Nat.add_assoc, ← h3, L.pick, countAt, if_neg (mt And.left hl.ne), L.ring]
    have fin (x) (o' : alloc.vec.Vec U8) {A B : Prop} (a : A) (a' : o'.val.length ≤ o.val.length + 18368) (b : B)
        (hx : ∀ {R T : Type} [CommRing R] (C : Field R T) get set see put, Lane i C get set @see @put → l.val < s.blocks[i.val]!.length →
          C.Holds x (valuesAt s l.val C.toChecks i.val (see p))) : (do let u ← alloc.vec.Vec.push d x; ok (cont (it', o', u))) ⦃
        (r : ControlFlow _ (alloc.vec.Vec store.Data × alloc.vec.Vec U8)) => ∃ y : alloc.vec.Vec U8 × alloc.vec.Vec store.Data, r = cont (it', y) ∧
          (y.1 = o' ∧ A) ∧ y.1.val.length ≤ out.val.length + 18368 * (i.val + 1) ∧ B ∧ y.2.val.length = i.val + 1 ∧
          ∀ (j : Usize) {R T : Type} [CommRing R] (C : Field R T) get set see put, Lane j C get set @see @put → j.val < i.val + 1 →
            l.val < s.blocks[j.val]!.length → C.Holds y.2.val[j.val]! (valuesAt s l.val C.toChecks j.val (see p)) ⦄ := by
      refine spec_bind (alloc.vec.Vec.push_spec d x (by omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ⟨rfl, a⟩, a'.trans (by
        rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_le_add_right h2 _), b, by simp [hu, h4], ?_⟩
      intro j R T _ C _ _ _ _ L' hj lt
      rw [hu, snoc_get, h4]
      split_ifs with q
      · obtain rfl : j = i := UScalar.eq_of_val_eq q
        exact hx C _ _ _ _ L' lt
      · exact h5 j C _ _ _ _ L' (by omega) lt
    refine spec_bind (h.has i l hi) fun b hb => ?_
    split
    · have lt := hb.1 ‹_›
      have bd := h.entry hi lt
      simp only [bind_assoc]
      refine spec_bind (h.block_at i hi) fun a ha => spec_bind (nats_at ha l lt) fun n hn => ?_
      rw [← get_eq] at hn
      have one {R T : Type} [CommRing R] (C : Field R T) (get set see put) (L : Lane i C get set @see @put) :
          check.prove.Piles.values c i n ⦃ x => C.Holds x (valuesAt s l.val C.toChecks i.val (see p)) ⦄ := by
        rw [valuesAt, if_pos lt, ← hn]
        exact (((L.pile c _ (L.read hc)).1 (mt (L.idle hi busy).1 (List.length_pos_iff.1 (by omega)))).2 n (by omega) (by omega)).1
      obtain ⟨x, ex, hx⟩ := spec_imp_exists (one C _ _ _ _ L)
      have lv : (valuesAt s l.val C.toChecks i.val (see p)).length = 2 * (s.blocks[i.val]!)[l.val]! - 2 := values_length _ _ lt
      rw [ex, bind_tc_ok, if_pos lt]
      refine spec_bind (rings_at i hi) fun r hr => spec_bind (rings_at i hi) fun r' hr' => spec_bind (L.kept hi W h masks hm l lt) fun k ⟨k1, k2⟩ => ?_
      rw [hr, hr', L.ring]
      refine spec_bind (L.carries.minus _ _ _ _ hx (.inl k1) (by omega)) fun w hw => spec_bind (L.carries.put o _ _ (.inl hw) (by omega) (by simp; omega))
        fun o' e' => ?_
      have q := congrArg List.length e'
      have := ringBytes_le L.carries.ring.1.ok (2 * (s.blocks[i.val]!)[l.val]! - 2)
      simp only [bytes_length, List.length_append, L.carries.length, List.length_zipWith, lv, k2, min_self] at q
      simp only [bind_tc_ok, uncurry_apply_pair]
      exact spec_mono (fin x o' e' (by omega) q fun C _ _ _ _ L' _ => by have := one C _ _ _ _ L'; rwa [ex, spec_ok] at this) fun _ ⟨y, a, ⟨b, b'⟩, c, d, e⟩ =>
        ⟨y, a, b ▸ b', c, b ▸ d, e⟩
    · have nl := mt hb.2 ‹_›
      have e0 := L.carries.length []
      rw [List.length_nil, ← L.ring, (account_ok hi).2.2, L.ring, List.length_eq_zero_iff] at e0
      rw [valuesAt, if_neg nl, if_neg nl, List.zipWith_nil_left, e0, ← L.ring, (account_ok hi).2.2, List.append_nil]
      simp only [bind_tc_ok, uncurry_apply_pair]
      exact spec_mono (fin .None o trivial (by omega) trivial fun _ _ _ _ _ _ lt => (nl lt).elim) fun _ ⟨y, a, ⟨b, _⟩, c, _, e⟩ => ⟨y, a, b ▸ rfl, c, b ▸ rfl, e⟩
  · rintro it it' ⟨o, d⟩ e ⟨h1, -, h3, h4, h5⟩
    simp only [firm.account.prover.level_values_loop.body, e, bind_tc_ok]
    rw [count_val] at h1 h3 h4 h5
    refine (spec_ok _).2 ⟨_, rfl, h1, h3, h4, fun i R T _ C _ _ _ _ L hi lt => ?_⟩
    dsimp only
    rw [asList_at _ _ hi, L.pick, L.carries.back]
    exact ⟨h5 i C _ _ _ _ L hi lt, values_length _ _ lt⟩
theorem levels_spec (masks : Slice store.Data) {μ} (hm : Fresh s masks.val μ) (g : Array U8 64#usize) (out : alloc.vec.Vec U8)
    (ho : out.val.length = partBytes s.inputs) {z} (hz : ((List.range s.levels).foldlM (levelAt s μ) (p, bytes g.val, bytes out.val)).run = some z) :
    firm.account.prover.levels v c masks g out ⦃ r c' o => Leveled s z r c' o ⦄ := by
  have := parts_le h
  have lp := (parts_small h).1
  rw [← h.levels] at hz
  unfold firm.account.prover.levels firm.account.prover.levels_loop
  refine tried_range _ _ (fun l (x : check.prove.Piles × Array U8 64#usize × alloc.vec.Vec U8) y => ArePiles x.1 y.1 ∧ Busy s y.1 ∧
    bytes x.2.1.val = y.2.1 ∧ bytes x.2.2.val = y.2.2 ∧ x.2.2.val.length = ((s.parts.take (1 + l)).map partBytes).sum)
    (fun z (x : _ × _ × _) => Leveled s z x.1 x.2.1 x.2.2) _ (c, g, out) _ ⟨hc, busy, rfl, rfl, by simpa [Shape.parts] using ho⟩ hz ?_ ?_
  · rintro l it it' ⟨c, g, o⟩ ⟨y, y1, y2⟩ z hl e ⟨a1, a2, rfl, rfl, a5⟩ hz
    rw [h.levels] at hl
    dsimp only at a1 a2 a5
    have le := ((List.take_sublist (1 + l.val) s.parts).map partBytes).sum_le_sum fun _ _ => Nat.zero_le _
    simp only [firm.account.prover.levels_loop.body, e, bind_tc_ok, firm.account.prover.level, uncurry_apply_pair, bind_assoc]
    refine spec_bind (level_values_spec W H h a1 a2 masks hm l hl o (by omega)) fun ⟨d, o'⟩ ⟨b1, b2, b3⟩ => ?_
    have cut : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) o' ⟨o.len⟩ ⦃ x => bytes x.val = partAt s μ l.val y ⦄ := by
      step as ⟨x, hx⟩
      rw [hx, bytes_drop, b1, List.drop_left' (by simp)]
    simp only [uncurry_apply_pair, bind_assoc]
    refine spec_bind cut fun _ _ => spec_bind (ct.open_slice_spec _ _) fun _ _ => spec_bind cut fun x hx => spec_bind (step_spec g x) fun g' hg => ?_
    refine spec_bind (coins_spec g') fun st hst => ?_
    rw [hx] at hg
    obtain ⟨a, z1, rfl⟩ | ⟨y', z1, hz⟩ := bind_some hz <;> refine spec_bind (fold_spec W H h a1 a2 l d.deref (by rwa [deref_val]) (hg ▸ hst) z1) ?_ <;>
      rintro ⟨r, c', _⟩ f
    · obtain rfl : r = _ := f
      simp only [branch_err, passed_on, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    obtain ⟨rfl, f1, f2⟩ := f
    obtain rfl := Option.some.inj hz
    simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, f1, f2, hg, b1, ?_⟩
    rw [← Nat.add_assoc, List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append, ← a5, ← get_eq]
    simpa using b2
  · rintro it it' ⟨c, g, o⟩ y e ⟨a1, a2, -, a4, a5⟩
    simp only [firm.account.prover.levels_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ⟨_, rfl⟩, a1, a2, a4, h.levels ▸ a5⟩

end Refine.SeedEngineFirm.Proof.Account
