import Refine.Freshet.Proof.Carry.Vouch.Senders
import Freshet.Dealing.Proof.Tests
import Freshet.Proof.Basic
/-! # The rows of a party outside the base -/
noncomputable section
namespace Refine.Freshet.Whole.Vouch
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals SeedsFit)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}
variable {T : Y.Table} {a : Rho × Mat} {g : Group} {κ : Fin Y.U} {l : Party Y} {s : State Y} {t : Kept Y} {m : Dealing.State Y.G}

/-- The pads of columns in the game and in the reduction. -/
def truePads (s : State Y) (κ : Fin Y.U) (l : Party Y) (x : Prepare.Opened) : Mark :=
  padMark x.links.back fun j => if j ∈ Y.C then none else some (s.pads κ j l)
def keptPads (t : Kept Y) (κ : Fin Y.U) (l : Party Y) (z : Prepare.Opened) : Mark :=
  padMark z.links.back fun j => some (if j ∈ Y.C then
    addVals (columnPad Y.O z.links.back[j.val]! (36 * Y.G.V)) (honestPart κ l t z.base j) else t.pads κ j l)
/-- The request by which the model's party decodes. -/
def decodeAsk (t : Kept Y) (κ : Fin Y.U) (l : Party Y) (z : Prepare.Opened) : Dealing.Ask Y.G :=
  .decode (Finset.univ.filter fun j => j ≠ l ∧ (j ∈ Y.C ∨ (t.notes κ j).columns l ≠ []))
    fun j => if j ∈ Y.C then fieldsOf (honestPart κ l t z.base j) + fieldsOf (Y := Y) z.rows[0]! else fieldsOf (Y := Y) z.rows[0]! - fieldsOf (t.parts κ j l)

section Senders
open Oracle Columns
variable (ok : Y.Ok) (hg : g.s = Y.s) (hl : l ∉ Y.C) (facts : SessionFacts T a g κ s t m) {z x : Prepare.Opened}
  (rel : OpenedRel T g κ l t m z x) {π : Dealing.Plan Y.G} (hπ : π ∈ (t.notes κ l).plan) (out : l ∉ π.deal.base)
include ok facts rel hπ
/-- The own column, and the part of honest dealers in the column of a corrupt party. -/
theorem known (out : l ∉ π.deal.base) : let H := honestRow T κ l π.deal.base
    x.rows[0]!.length = 36 * Y.G.V ∧ z.rows[0]!.length = 36 * Y.G.V ∧
    fieldsOf x.rows[0]! = (fun v c => (m.proc κ l).column π.deal v c (Y.G.x l)) ∧
    (fieldsOf x.rows[0]! = fieldsOf (Y := Y) z.rows[0]! + fun v c => Locks.evalRow (H v c) (Y.G.x l)) ∧
    ∀ j ∈ Y.C, honestPart κ l t z.base j = rowVals fun v c => Locks.evalRow (H v c) (Y.G.x j) := by
  obtain ⟨π', h', -, -, -, -, base, -, -, -, -, -, cols, rows, -⟩ := rel.plan
  obtain rfl : π = π' := Option.mem_unique hπ h'
  rw [if_neg out] at rows
  obtain ⟨nd, hB⟩ := sorted_base π.deal.base
  have ez : z.rows[0]! = rowVals fun v c => ∑ b ∈ π.deal.base, Locks.lag Y.G.x π.deal.base b (Y.G.x l) *
      (if b ∈ Y.C then (m.proc κ l).pt b else 0) v c := by
    rw [rows.2, base]
    exact blend_rowVals ok nd hB (r := fun b => if b ∈ Y.C then (m.proc κ l).pt b else 0)
      (fun b hb k _ => by rw [(cols b).2.1, if_pos hb, Nat.zero_add]) l
  have ex : x.rows[0]! = rowVals fun v c => (m.proc κ l).column π.deal v c (Y.G.x l) := by rw [rows.1]; rfl
  refine ⟨ex ▸ rowVals_length _, ez ▸ rowVals_length _, ex ▸ fieldsOf_rowVals ok _, ?_, fun j hj => ?_⟩
  · rw [ex, ez, fieldsOf_rowVals ok, fieldsOf_rowVals ok]
    funext v c
    rw [column_split (T := T) (κ := κ) (j := l) fun b hb c => ((cols b).2.2 hb c).1, Finset.sum_filter]
    simp only [Pi.add_apply, ite_apply, Pi.zero_apply, mul_ite, mul_zero]
  · rw [rel.same.2.2.2.2.1, base]
    exact honestPart_eq ok (fun b => (facts.each b).out) (fun b hb c => ((cols b).2.2 hb c).2) hj
include hl in
/-- The columns of an honest sender. -/
theorem honest {j : Party Y} (hj : (t.notes κ j).columns l ≠ []) : ∃ y key u, y.length = 36 * Y.G.V ∧
    (t.notes κ j).columns l = pack y ++ stamp Y.O key (pack y) ∧ (m.proc κ l).inbox j = some u ∧ subVals y (s.pads κ j l) = rowVals u ∧
    (s.pads κ j l).length = 36 * Y.G.V ∧ subVals y (t.pads κ j l) = t.parts κ j l ∧ (t.pads κ j l).length = 36 * Y.G.V ∧
    u = fieldsOf (t.parts κ j l) + fun v c => Locks.evalRow (honestRow T κ l π.deal.base v c) (Y.G.x j) := by
  obtain ⟨π', h', -, hd, -⟩ := rel.plan
  obtain rfl : π = π' := Option.mem_unique hπ h'
  obtain ⟨d, e, y, hd', -, -, pt, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (facts.each j).columns l hl hj
  obtain rfl : π.deal = d := (Dealing.agree _ (fit ok).1 m κ l j).1 _ _ hd hd'
  refine ⟨y, _, _, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rw [h8]
  funext v c
  exact column_split pt v c
include hg hl out in
/-- What each sender gives in both runs. -/
theorem senders {req : Slice U8} {columns : Refine.RangeKeys.Strings} (gen : Genuine g (t.notes κ) l (.opened x) (.vouch req columns))
    (T' : Y.Table) (sid : Bytes) (pd pd' : Dig) (j : Party Y) :
    let u := sent (tabled a T κ sid [] pd (truePads s κ l x)) x (owned columns.val) (j + 1)
    let u' := sent (tabled a T' κ sid [] pd' (keptPads t κ l z)) z (owned columns.val) (j + 1)
    u = [] ∧ u' = [] ∨ j ∈ insert l (Finset.univ.filter fun j => j ≠ l ∧ (j ∈ Y.C ∨ (t.notes κ j).columns l ≠ [])) ∧
      u.length = 36 * Y.G.V ∧ u'.length = 36 * Y.G.V ∧
      fieldsOf u = fieldsOf u' + fun v c => Locks.evalRow (honestRow T κ l π.deal.base v c) (Y.G.x j) := by
  obtain ⟨k1, k2, -, k3, k4⟩ := known ok facts rel hπ out
  obtain ⟨es, el, -⟩ := rel.same
  have me : x.session.me = l + 1 := by rw [rel.session]
  have views : x.session.shape.views = Y.G.V := by rw [rel.session]; exact (sizes ok hg κ).views
  have f1 : Fair (truePads s κ l x) := (only_pads _ _).mono
  have f2 : Fair (keptPads t κ l z) := (only_pads _ _).mono
  simp only [sent, es, el, me, Nat.add_right_cancel_iff, Nat.add_sub_cancel]
  by_cases c : j = l
  · subst c
    rw [if_pos rfl, if_pos rfl]
    exact .inr ⟨Finset.mem_insert_self .., k1, k2, k3⟩
  have c' : j.val ≠ l.val := fun e => c (Fin.ext e)
  rw [if_neg c', if_neg c']
  split
  swap
  · exact .inl ⟨rfl, rfl⟩
  rename_i heard
  have st : stamp (tabled a T κ sid [] pd (truePads s κ l x)) = stamp Y.O := (tabled_fixed f1).stamp
  refine (uncover_cases (st.trans (tabled_fixed f2).stamp.symm) el es (j + 1) _).imp id fun ⟨v, e1, e2, e3, e4, e5⟩ => ?_
  rw [Nat.add_sub_cancel, views] at *
  rw [e4, e5]
  have one {j' : Party Y} (e : x.links.back[j'.val]! = x.links.back[j.val]!) : j' = j := back_inj ok rel.linked heard.2 e
  have kept : keptPads t κ l z "freshet/column" x.links.back[j.val]! = some ([], if j ∈ Y.C then
      addVals (columnPad Y.O x.links.back[j.val]! (36 * Y.G.V)) (honestPart κ l t z.base j) else t.pads κ j l) := by
    rw [keptPads, el]
    exact pads_hit rfl fun j' v' h e => by obtain rfl := one e; exact (Option.some.inj h).symm
  have lp : (columnPad Y.O x.links.back[j.val]! (36 * Y.G.V)).length = 36 * Y.G.V := by simp [columnPad, valsG]
  by_cases hj : j ∈ Y.C
  · have lh := k4 j hj ▸ rowVals_length (Y := Y) _
    have la : (addVals (columnPad Y.O x.links.back[j.val]! (36 * Y.G.V)) (honestPart κ l t z.base j)).length = 36 * Y.G.V := by
      simp only [addVals, List.length_zipWith, lp, lh, min_self]
    rw [if_pos hj] at kept
    have miss : truePads s κ l x "freshet/column" x.links.back[j.val]! = none :=
      pads_miss fun j' h e => by obtain rfl := one e; simp [hj] at h
    rw [columnPad_read (tabled_hit f2 kept) la, show columnPad _ _ _ = columnPad Y.O x.links.back[j.val]! (36 * Y.G.V) from
      (tabled_miss f1 miss).vals 0 _]
    refine ⟨Finset.mem_insert_of_mem (by simp [c, hj]), by simp only [subVals, List.length_zipWith, e3, lp, min_self],
      by simp only [subVals, List.length_zipWith, e3, la, min_self], ?_⟩
    rw [← fieldsOf_rowVals ok fun v c => Locks.evalRow _ _, ← k4 j hj]
    refine fieldsOf_add fun k hk => ?_
    rw [sub_get (by omega) (by omega), sub_get (by omega) (by omega), add_get (by omega) (by omega)]; ring
  · have lc : j.val < columns.val.length := by simpa [owned] using Nat.lt_of_succ_le heard.1
    have same := gen j hj c lc heard.2 (st ▸ e1)
    have ne : (t.notes κ j).columns l ≠ [] := fun e => by
      have := congrArg List.length e1
      rw [same, e] at this
      simp [stamp, Prepare.Laying.bytesG_length] at this
    obtain ⟨y, key, u, h1, h2, -, h4, h5, h6, h7, h8⟩ := honest ok hl facts rel hπ ne
    obtain rfl : v = y := by
      rw [same, h2, List.length_append, stamp, Prepare.Laying.bytesG_length, Nat.add_sub_cancel, List.take_left, ← h1,
        Refine.RangeKeys.unpack_pack] at e2
      exact (Except.ok.inj e2).symm
    rw [if_neg hj] at kept
    have hit : truePads s κ l x "freshet/column" x.links.back[j.val]! = some ([], s.pads κ j l) :=
      pads_hit (if_neg hj) fun j' v' h e => by obtain rfl := one e; rw [if_neg hj] at h; exact (Option.some.inj h).symm
    rw [columnPad_read (tabled_hit f2 kept) h7, columnPad_read (tabled_hit f1 hit) h5, h4, h6]
    refine ⟨Finset.mem_insert_of_mem (by simp [c, ne]), rowVals_length _, by rw [← h6]; simp only [subVals, List.length_zipWith, h1, h7, min_self],
      (fieldsOf_rowVals ok u).trans h8⟩
end Senders

theorem evalRow_single {f : ℕ} (u y : F) : Locks.evalRow (Pi.single (0 : Fin (f + 1)) u) y = u := by
  rw [Locks.evalRow, Finset.sum_eq_single 0 (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul]) (by simp)]; simp
/-- Both runs refuse alike, or both decode, the model's party decodes too, and the true rows are its rows plus the kept offsets. -/
theorem decoded (ok : Y.Ok) (hg : g.s = Y.s) (hl : l ∉ Y.C) (facts : SessionFacts T a g κ s t m) {z x : Prepare.Opened}
    (rel : OpenedRel T g κ l t m z x) (good : x.Ok g) {π : Dealing.Plan Y.G} (hπ : π ∈ (t.notes κ l).plan) (out : l ∉ π.deal.base)
    {req : Slice U8} {columns : Refine.RangeKeys.Strings} (gen : Genuine g (t.notes κ) l (.opened x) (.vouch req columns))
    (T' : Y.Table) (sid : Bytes) (pd pd' : Dig) (seed : Bytes) :
    let O := tabled a T κ sid [] pd (truePads s κ l x); let O' := tabled a T' κ sid [] pd' (keptPads t κ l z)
    (∃ e, x.decodeRows O g (owned columns.val) seed = .error e ∧ z.decodeRows O' g (owned columns.val) seed = .error e) ∨
    ∃ X Z, x.decodeRows O g (owned columns.val) seed = .ok X ∧ z.decodeRows O' g (owned columns.val) seed = .ok Z ∧
      X.length = Y.s.f + 1 ∧ Z.length = Y.s.f + 1 ∧ ∀ m' : Dealing.State Y.G, m'.HoldsDeal κ l π.deal →
        (m'.proc κ l).got = (m.proc κ l).got → (m'.proc κ l).inbox = (m.proc κ l).inbox → (m'.proc κ l).rows = none →
        ∃ r, Common.fixed T (Dealing.act m' κ l a (decodeAsk t κ l z)) =
            PMF.pure ((some () : Option Unit), m'.put κ l { m'.proc κ l with rows := some r }) ∧
          ∀ (v : Fin Y.G.V) (c : Fin 4) (y : F), Locks.evalRow (fun e : Fin (Y.s.f + 1) => ofVals X[e.val]! (36 * v.val + 9 * c.val)) y =
            Locks.evalRow (r v c) y + (Locks.evalRow (fun e : Fin (Y.s.f + 1) => ofVals Z[e.val]! (36 * v.val + 9 * c.val)) y -
              ofVals z.rows[0]! (36 * v.val + 9 * c.val)) := by
  intro O O'
  have views : x.session.shape.views = Y.G.V := by rw [rel.session]; exact (Oracle.sizes ok hg κ).views
  have f1 : Oracle.Fair (truePads s κ l x) := (Oracle.only_pads _ _).mono
  have f2 : Oracle.Fair (keptPads t κ l z) := (Oracle.only_pads _ _).mono
  refine (rows_shift ok hg views rel.same.1 ((Oracle.tabled_fixed f1).coins.trans (Oracle.tabled_fixed f2).coins.symm) _ _
    (senders ok hg hl facts rel hπ out gen T' sid pd pd')).imp id fun ⟨X, Z, e1, e2, l1, l2, many, e⟩ =>
      ⟨X, Z, e1, e2, l1, l2, fun m' hd got inbox rows => ?_⟩
  obtain ⟨-, -, k1, k2, k3⟩ := known ok facts rel hπ out
  let own := fieldsOf (Y := Y) z.rows[0]!
  let r (v : Fin Y.G.V) (c : Fin 4) : Dealing.Row Y.G := honestRow T κ l π.deal.base v c + Pi.single 0 (own v c)
  have er (v c y) : Locks.evalRow (r v c) y = Locks.evalRow (honestRow T κ l π.deal.base v c) y + own v c := by
    exact (Locks.evalRow_add ..).trans (congrArg _ (evalRow_single ..))
  have col : (m'.proc κ l).column = (m.proc κ l).column := by
    funext d v c y; simp only [Dealing.Process.column, Dealing.Process.pt, got]
  let A := insert l (Finset.univ.filter fun j => j ≠ l ∧ (j ∈ Y.C ∨ (t.notes κ j).columns l ≠ []))
  let P (rows : Fin Y.G.V → Fin 4 → Dealing.Row Y.G) : Prop := ∀ j ∈ A, ∀ v c, Locks.evalRow (rows v c) (Y.G.x j) =
    (if j = l then fun v k => (m'.proc κ l).column π.deal v k (Y.G.x l) else
      let w := if j ∈ Y.C then fieldsOf (honestPart κ l t z.base j) + own else own - fieldsOf (t.parts κ j l)
      if j ∈ Y.C then w else ((m'.proc κ l).inbox j).getD 0 + w) v c
  have fits : P r := fun j hj v c => by
    rw [er]
    by_cases h : j = l
    · rw [if_pos h, col, h]; exact (add_comm ..).trans (congrFun₂ (k2.symm.trans k1) v c)
    rw [if_neg h]
    by_cases h' : j ∈ Y.C
    · simp only [if_pos h', k3 j h', fieldsOf_rowVals ok, Pi.add_apply]
    · obtain ⟨y, key, u, -, -, h3, -, -, -, -, h8⟩ := honest ok hl facts rel hπ
        ((Finset.mem_filter.1 ((Finset.mem_insert.1 hj).resolve_left h)).2.2.resolve_left h')
      simp only [if_neg h', inbox, h3, h8, Option.getD_some, Pi.add_apply, Pi.sub_apply]; ring
  refine ⟨epsilon P, ?_, fun v c y => ?_⟩
  · simp only [decodeAsk, Dealing.act, hd.1]
    rw [if_pos ⟨hd, out, rows, many, fun j hj h _ => by
      obtain ⟨y, key, u, -, -, h3, -⟩ := honest ok hl facts rel hπ ((Finset.mem_filter.1 hj).2.2.resolve_left h)
      rw [inbox, h3]; rfl, r, fits⟩]
    rfl
  · rw [Dealing.evalRow_eq_of_agree (fit ok).1 A (Nat.succ_le_of_lt ((Nat.le_mul_of_pos_left _ two_pos).trans_lt many)) _ (r v c)
      (fun j hj => (epsilon_spec ⟨r, fits⟩ j hj v c).trans (fits j hj v c).symm), er]
    simp only [e, Locks.evalRow, add_mul, Finset.sum_add_distrib, own, fieldsOf]; ring

end Refine.Freshet.Whole.Vouch
