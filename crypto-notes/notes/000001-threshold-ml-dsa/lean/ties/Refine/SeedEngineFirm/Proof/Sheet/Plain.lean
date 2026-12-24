import Refine.SeedEngineFirm.Proof.Sheet.Add
import Refine.SeedEngineFirm.Statement.SheetCalls
/-! # A new sheet, and the calls on rows with no place -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Book IsRows IsBook overTwo)
open seed_engine.firm.account.sheet (Sheet)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
variable {R T : Type} [CommRing R] {C : Field R T} {s : Sheet} {p : Page}

/-- No rule is left out. -/
theorem kept_on {β : Type} {i : Result U64} (h : i ⦃ _ => True ⦄) (without : U64) {f : Bool → Result β} {post} (hf : f false ⦃ post ⦄) :
    (do let i ← i; let b ← rule.off without i; f b) ⦃ post ⦄ :=
  spec_bind h fun i _ => spec_bind (off_spec without i) fun _ e => e ▸ hf
theorem rules : firm.rule.POWER ⦃ _ => True ⦄ ∧ firm.rule.TRUE_ROWS ⦃ _ => True ⦄ ∧ firm.rule.SIGNED ⦃ _ => True ⦄ ∧ firm.rule.VEIL ⦃ _ => True ⦄ ∧
    firm.rule.THETA ⦃ _ => True ⦄ := by
  unfold firm.rule.POWER firm.rule.TRUE_ROWS firm.rule.SIGNED firm.rule.VEIL firm.rule.THETA
  exact ⟨spec_mono (shl_one _ 51 rfl (by omega)) fun _ _ => trivial, spec_mono (shl_one _ 59 rfl (by omega)) fun _ _ => trivial,
    spec_mono (shl_one _ 60 rfl (by omega)) fun _ _ => trivial, spec_mono (shl_one _ 61 rfl (by omega)) fun _ _ => trivial,
    spec_mono (shl_one _ 62 rfl (by omega)) fun _ _ => trivial⟩
theorem owner_spec (keys : Option keys.Keys) :
    firm.account.sheet.owner keys ⦃ o => o.map (fun a => (bytes a.1.val, a.2.val)) = ownerOf keys ⦄ := by
  cases keys <;> exact (spec_ok _).2 rfl
theorem empty_ok : Book.empty.Ok ∧ Book.empty.Closed := by
  have e {R : Type} [CommRing R] : (⟨[], [], [], [], []⟩ : Rows R).Ok := ⟨rfl, rfl, by simp [cap], by simp, by simp⟩
  exact ⟨⟨⟨e, e, e, e, e, e⟩, ⟨nofun, nofun, nofun⟩, by simp [Book.empty, Book.sizes, cap]⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem new_spec (W : Words64) (B : Prove.Books) (t) (j : Usize) (keys) :
    firm.account.sheet.Sheet.new t j keys ⦃ s => IsSheet s ⟨t, j.val, ownerOf keys, .empty, []⟩ ⦄ :=
  spec_bind (owner_spec keys) fun _ ho => spec_bind (B W).1 fun _ hb => (spec_ok _).2 ⟨⟨rfl, rfl, ho, rfl⟩, hb, empty_ok.1, empty_ok.2, nofun⟩
theorem fits_spec (h : IsSheet s p) (keys) : firm.account.sheet.Sheet.fits s keys ⦃ r => (r = true ↔ p.owner = ownerOf keys) ⦄ := by
  unfold firm.account.sheet.Sheet.fits
  refine spec_bind (owner_spec keys) fun o ho => spec_mono (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ (fun x y => ?_) _ _) fun r e => ?_
  · obtain ⟨b, e, h⟩ := spec_imp_exists (Pair.Insts.CoreCmpPartialEqPair.eq_spec (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
      core.cmp.PartialEqUsize x y _ (decide (x.2 = y.2)) (array_eq x.1 y.1) rfl)
    exact e.trans (by simp [h, Prod.ext_iff])
  · rw [e, decide_eq_true_eq, ← ho, ← h.fixed.2.2.1]
    refine (Option.map_injective fun a b e => ?_).eq_iff.symm
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (Std.Array.ext _ _ (bytes_injective e1)) (UScalar.eq_of_val_eq e2)

variable (W : Words64)
include W
/-- Some bytes and a count join the name. -/
theorem titled {β : Type} (h : IsSheet s p) (hn : p.named.length < 2 ^ 40) {N} (a : Array U8 N) (hN : N.val ≤ 8) (count : Usize) {b}
    (e : bytes a.val = b) {f : alloc.vec.Vec U8 → Result β} {post}
    (hf : ∀ v, v.val.length ≤ p.named.length + 12 → IsSheet { s with named := v } (p.note (b ++ le 4 count.val)) → f v ⦃ post ⦄) : (do
      let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 s.named a.to_slice
      let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (core.num.U32.to_le_bytes (UScalar.cast .U32 count)).to_slice
      f v1) ⦃ post ⦄ := by
  have l : s.named.val.length = p.named.length := by rw [← h.fixed.2.2.2, bytes_length]
  refine spec_bind (add_bytes W _ _ (by simp; omega)) fun v hv => spec_bind (add_bytes W _ _ (by simp at hv ⊢; omega)) fun u hu => ?_
  refine hf u (by have := hv.2; have := hu.2; simp at *; omega) (noted h ?_)
  rw [hu.1, hv.1, four_bytes, to_slice_val, e, List.append_assoc]
theorem plain_spec (h : IsSheet s p) (hn : p.named.length < 2 ^ 40) (ring) (count : Usize) (d) {post : _ → Prop}
    (hf : ∀ v, IsSheet { s with named := v } (p.note (le 1 3 ++ le 1 (ringByte ring) ++ le 1 (decide (IsWholeRing ring)).toNat ++ le 4 count.val)) →
      firm.account.sheet.Sheet.add { s with named := v } ring count d ⦃ post ⦄) :
    firm.account.sheet.Sheet.plain s ring count d ⦃ post ⦄ := by
  unfold firm.account.sheet.Sheet.plain
  refine spec_bind (mark_spec ring) fun i hi => ?_
  simp only [whole_eq, lift, bind_tc_ok]
  refine titled W h hn _ (by simp) count ?_ fun v _ => hf v
  rw [← hi]
  cases decide (IsWholeRing ring) <;> rfl
theorem gather_spec (x : Array U64 8#usize) (rows : Slice U64) (m count i shift : Usize) (hm : m.val ≤ 8) (hl : rows.val.length = m.val * count.val)
    (hi : i.val < count.val) (hs : shift.val < 64) : firm.account.rows.gather x rows m count i shift ⦃ r =>
      ∀ c < m.val, (nats r.val)[c]! = (nats rows.val)[c * count.val + i.val]! * 2 ^ shift.val % 2 ^ 64 ⦄ := by
  unfold firm.account.rows.gather firm.account.rows.gather_loop
  refine spec_mono (fill_loop _ (fun c (v : U64) => v.val = (nats rows.val)[c * count.val + i.val]! * 2 ^ shift.val % 2 ^ 64) _ m x (by simp)
    hm ?_ ?_) fun r h c hc => by rw [Residue.nats_get]; exact h.1 c (by simp) hc
  · intro c it it' y _ hc e _ _
    have := Words.Rings.plane_lt hc hi
    have := rows.property
    simp only [firm.account.rows.gather_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine spec_bind (Residue.slice_at_spec rows b (by omega)) fun u hu => ?_
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    exact ⟨v, by rw [hv, Residue.nats_get, ← ha, ← hb, ← hu, Nat.shiftLeft_eq]; simp [U64.size, U64.numBits], by rw [hz]⟩
  · intro it it' y e
    simp [firm.account.rows.gather_loop.body, e]
theorem wide_rows_spec {m : ℕ} (hm : Degree m) (z : Slice lam.Lam) (rows : Slice U64) (mm count shift n : Usize) (em : mm.val = m) (h1 : 1 ≤ n.val)
    (hn : n.val < 64) (hz : ArePowersL m n.val z.val) (hl : rows.val.length = m * count.val) (hs : shift.val < 64) {r y}
    (h : IsRows (overTwo n.val) r y) (hy : Fine y) (room : size y + count.val < 2 ^ 56) :
    firm.account.rows.wide_rows z rows (Array.make 4#usize [mm, count, shift, n]) r ⦃ u =>
      IsRows (overTwo n.val) u (rowsOn y ((pointsZ m n.val m count.val rows.val).map (2 ^ shift.val * ·))) ⦄ := by
  unfold firm.account.rows.wide_rows
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  simp only [Array.make, List.getElem_cons_succ, List.getElem_cons_zero] at ha hb hc hd
  subst ha hb hc hd
  unfold firm.account.rows.wide_rows_loop
  refine Batch.Proof.list_loop ((pointsZ m d.val m b.val rows.val).map (2 ^ c.val * ·)) _ (fun l u => IsRows (overTwo d.val) u (rowsOn y l)) _ b r
    (by simp) h ?_ ?_
  · intro i it it' u hi e hu sub
    have lt : i.val < b.val := by simpa using hi
    simp only [firm.account.rows.wide_rows_loop.body, e, bind_tc_ok]
    refine spec_bind (gather_spec W _ rows a b i c (em ▸ hm.bounds.2.1) (em ▸ hl) lt hs) fun x hx => ?_
    refine spec_bind (Polys.lam_embed hm z x d h1 hn hz) fun l hl => ?_
    refine spec_bind (Prove.row_of W wipesL hu (((longer_rows y _).1 hy).room (by rw [(size_rows ..).1]; simp; omega)) ⟨trivial, hl.2⟩) ?_
    rintro ⟨_, u'⟩ ⟨-, hu'⟩
    refine spec_bind (clear_array _ (fun _ => by simp [zeroize.Zeroize.Blanket.zeroize]) x) fun _ _ => (spec_ok _).2 ⟨u', rfl, ?_⟩
    rw [rowsOn, List.foldl_concat]
    refine (congrArg (fun z => IsRows (overTwo d.val) u' (Rows.row _ z)) ?_).mpr hu'
    rw [elG, intoL_along hm h1]
    simp only [pointsZ, List.getElem_map, List.getElem_range, along, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k (em ▸ Finset.mem_range.1 hk), cast_mod_pow (two_pow_L (by omega))]
    push_cast; ring
  · intro it it' u e hu
    simp only [firm.account.rows.wide_rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hu⟩
theorem plain_in_spec (h : IsSheet s p) (count held bits : Usize) (hr : p.Room (2 * count.val + 8)) (x : Slice U64) :
    firm.account.sheet.Sheet.plain_in s held bits count x ⦃ r s' =>
      if 1 ≤ held.val ∧ held.val ≤ bits.val ∧ (bits.val = 17 ∨ bits.val = 22) ∧ x.val.length = degreeOf p.terms * count.val then
        let rows (n : ℕ) := (pointsZ (degreeOf p.terms) n (degreeOf p.terms) count.val x.val).map (2 ^ (n - held.val) * ·)
        Added p (le 1 5 ++ le 1 held.val ++ le 1 bits.val ++ le 4 count.val) (some (if bits.val = 17 then { p.book with a := rowsOn p.book.a (rows 17) }
          else { p.book with b := rowsOn p.book.b (rows 22) })) r s' else r = .Err .Order ∧ s' = s ⦄ := by
  obtain ⟨ht, r1, r2⟩ := hr
  have := umax W
  unfold firm.account.sheet.Sheet.plain_in
  refine spec_bind (small_spec _ (h.fixed.1 ▸ ht)) fun e he => ?_
  rw [h.fixed.1] at he
  have m8 : e.m.val * count.val ≤ 8 * count.val := Nat.mul_le_mul_right _ (he.2.1 ▸ he.1.bounds.2.1)
  have stop {c : Prop} [Decidable c] {Q : _ → _ → Prop} (hc : ¬ c) : (ok (.Err .Order, s) : Result (core.result.Result Unit Abort × Sheet)) ⦃ r s' =>
    if c then Q r s' else r = .Err .Order ∧ s' = s ⦄ := (spec_ok _).2 (by simp [hc])
  split
  · exact stop (by scalar_tac)
  split
  · exact stop (by scalar_tac)
  by_cases b2 : bits = 17#usize ∨ bits = 22#usize
  swap
  · rw [if_pos (by simp at b2 ⊢; exact b2.1), if_pos (by simp at b2 ⊢; exact b2.2)]
    exact stop (by simp only [nums] at b2; tauto)
  have main (k : ℕ) (hk : bits.val = k) (k' : k = 17 ∨ k = 22) {get set see put} (S : Shelf (overTwo k) get set see put) (hl : x.val.length = e.m.val * count.val)
      {v} (hv : IsSheet { s with named := v } (p.note (le 1 5 ++ le 1 held.val ++ le 1 bits.val ++ le 4 count.val))) (z : alloc.vec.Vec lam.Lam)
      (hz : ArePowersL (degreeOf p.terms) bits.val z.val) (shift : Usize) (hs : shift.val = bits.val - held.val) : (do
        let r ← firm.account.rows.wide_rows z.deref x (Array.make 4#usize [e.m, count, shift, bits]) (get s.book)
        ok (core.result.Result.Ok (), { s with book := set s.book r, named := v })) ⦃ r s' => Added p (le 1 5 ++ le 1 held.val ++ le 1 bits.val ++
          le 4 count.val) (some (put p.book (rowsOn (see p.book) ((pointsZ (degreeOf p.terms) k (degreeOf p.terms) count.val x.val).map
            (2 ^ (k - held.val) * ·))))) r s' ⦄ := by
    subst hk
    have f := fine (S.ok h.book.2.1)
    have c := S.count p.book
    refine spec_bind (wide_rows_spec W he.1 z.deref x e.m count shift bits he.2.1 (by omega) (by omega) (by rwa [deref_val]) (he.2.1 ▸ hl) (by omega)
      (S.read h.book.1) f (by have := (c (see p.book)).2; omega)) fun u hu => (spec_ok _).2 ⟨rfl, ?_⟩
    rw [hs] at hu
    exact S.sheet hv hu (longer_rows ..) (closed_rows f (S.closed h.book.2.2.1) _) (by
      have := (c (rowsOn (see p.book) ((pointsZ (degreeOf p.terms) bits.val (degreeOf p.terms) count.val x.val).map (2 ^ (bits.val - held.val) * ·)))).1
      rw [(size_rows ..).1, List.length_map, pointsZ_length] at this
      exact lt_of_le_of_lt (Nat.le_of_add_le_add_right (this.le.trans (by omega))) (show entries p.book + count.val < _ by omega))
  have b3 : bits.val = 17 ∨ bits.val = 22 := by simpa only [nums] using b2
  have e2 : ∀ a b : Result (core.result.Result Unit Abort × Sheet), (if bits != 17#usize then if bits != 22#usize then a else b else b) = b := by
    rcases b2 with rfl | rfl <;> simp
  rw [e2]
  step as ⟨i, hi⟩
  split
  · exact stop (by rw [← he.2.1]; scalar_tac)
  have hl : x.val.length = e.m.val * count.val := by scalar_tac
  simp only [lift, bind_tc_ok, if_pos (show 1 ≤ held.val ∧ held.val ≤ bits.val ∧ (bits.val = 17 ∨ bits.val = 22) ∧
    x.val.length = degreeOf p.terms * count.val from ⟨by scalar_tac, by scalar_tac, b3, he.2.1 ▸ hl⟩)]
  refine titled W h (by omega) _ (by simp) count (b := le 1 5 ++ le 1 held.val ++ le 1 bits.val) (by rw [← byte_cast, ← byte_cast]; rfl) fun v _ hv => ?_
  refine spec_bind (Polys.lam_powers W e he bits (by omega) (by omega)) fun z hz => kept_on rules.1 _ ?_
  simp only [Bool.false_eq_true, if_false]
  step as ⟨shift, hs⟩
  split
  · rw [if_pos (by scalar_tac)]
    exact main 17 (by scalar_tac) (.inl rfl) (shelfA 2) hl hv z hz shift hs
  · rw [if_neg (by scalar_tac)]
    exact main 22 (by scalar_tac) (.inr rfl) shelfB hl hv z hz shift hs

end Refine.SeedEngineFirm.Proof.Sheet
