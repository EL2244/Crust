import Refine.SeedEngineFirm.Statement.Account
/-! # The calls on sheets

Each call names its rows, and adds them to the book. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.record (Record Sent)
open seed_engine.firm.mirror (Mirror)
open seed_engine.firm.words (Ask)

/-- The label of the words of round r. -/
def roundLabel (y : Log) (r : ℕ) : Bytes := wordLabel y.views[0]! r y.views[r - 1]!
/-- The words that wait in a mirror are those of the round, the label and the marks in their title. -/
def Waiting (aes : Cipher) (keys : Option keys.Keys) (P : Plan) (M : Mirror) : Prop :=
  M.provers.val &&& preparers P = M.provers.val ∧ ∀ e ∈ M.words.val, e.2.2.val ≠ [] → ∀ k ∈ keys, ∃ r < 2 ^ 32, ∃ label, ∃ marks : List Bool,
    label.length = 64 ∧ bytes e.1.val = le 4 r ++ label ++ marks.flatMap (le 1 ·.toNat) ∧
    AreWords aes k label (preparers P) (asks P r) marks e.2.1.val e.2.2.val
/-- What a call on a run reads: the keys, the mirror, the names of the attempts, the record and the messages. -/
structure Reading where
  keys : Option keys.Keys
  g : Glass
  names : List Bytes
  record : Record
  closed : Bool
  msg : ℕ → ℕ → Bytes
namespace Reading
variable (aes : Cipher) (u : Reading) (p : Page)
def scene (x : Mem) (check : Option ℕ) : Scene := ⟨u.g.bent, x, p.j, u.record.views.deref, (u.msg · p.j), u.keys.map fun k r n =>
  wordOf aes k (roundLabel (logIn u.record) r) (preparers u.g.plan) (asks u.g.bent r) n p.j, check⟩
def last : ℕ := min (logIn u.record).done (rounds u.g.plan)
/-- The result, the sheet and the mirror after the rows of these lines, and of a check if there is one. The caller has filled the mirror with
all that the check reads, and else nothing is claimed. -/
def rows (lines : List ℕ) (check : Option ℕ) : Option (Except Abort Unit × Page × Glass) :=
  let P := u.g.plan; let c := u.scene aes p u.g.mem check
  if u.closed = true ∧ P.run = true ∧ P.terms = p.terms ∧ p.j ∈ members (preparers P) ∧ c.commit ≤ u.last then
    let y := u.g.form aes u.keys u.names (c.wanted lines u.last)
    let c := u.scene aes p y.2.mem check
    if ¬ y.1 then some (.error .Order, p, y.2) else if c.Ready then
      (c.all lines u.last (logIn u.record) ⟨p.book, noVecs, [], []⟩).map fun z => (z.1, { p with book := z.2.book }, y.2) else none
  else some (.error .Order, p, u.g)
/-- What names these rows. -/
def title (kind number : ℕ) : Bytes := le 1 kind ++ le 1 u.names.length ++ le 4 number ++ u.names.flatten ++ (logIn u.record).bytes
/-- The rows of check c, and those of an attempt that closed after round done. -/
def check (c : ℕ) : List ℕ × Option ℕ × Option Bytes :=
  (under u.g.plan c, some c, if p.owner = ownerOf u.keys ∧ c < (tallies u.g.plan).length ∧ u.names.length ≤ 255 then some (u.title 1 c) else none)
def closedAt (attempt done : ℕ) : List ℕ × Option ℕ × Option Bytes := (audited u.g.plan done attempt, none,
  if p.owner = ownerOf u.keys ∧ done ≤ (logIn u.record).done ∧ attempt < 2 ^ 16 ∧ u.names.length ≤ 255 then some (u.title 2 (attempt + 2 ^ 16 * done)) else none)
end Reading
/-- A call on lines, a check and a name, which it refuses if there is none. -/
def RowsOn (aes : Cipher) (u : Reading) (p : Page) (M : Mirror) (a : List ℕ × Option ℕ × Option Bytes)
    (call : Result (core.result.Result Unit Abort × Sheet × Mirror)) : Prop := ∀ y, Waiting aes u.keys u.g.bent M →
  a.2.2.elim (some (.error .Order, p, u.g)) (fun b => u.rows aes (p.note b) a.1 a.2.1) = some y → y.2.1.Room 0 →
  call ⦃ r s M' => Matches (fun _ _ => True) r y.1 ∧ IsSheet s y.2.1 ∧ IsMirror M' y.2.2 ∧ Waiting aes u.keys u.g.bent M' ∧
    M'.provers = M.provers ∧ M'.words.val.length ≤ M.words.val.length + 2 ^ 13 ⦄
/-- The most entries that a grid with its inputs, the rows of a place and the rows of a test add to a book. -/
def dotRoom (d : Dot) : ℕ := 1 + d.outer.val * (2 * d.rows.val * d.cols.val + d.inner.val * (1 + d.rows.val + d.cols.val))
def placeRoom (P : Plan) (s : Step) : ℕ :=
  (if s.ring = .Bit then s.count.val * s.dot.elim 0 (·.inner.val) else s.dot.elim 0 fun d => s.count.val + dotRoom d + s.inner.elim 0 dotRoom) +
    (s.form.bind (·.star)).elim 0 fun a => (node P a.1.val).count.val + (node P a.2.val).count.val
def testRoom (P : Plan) (t : program.firm.Test) : ℕ := 5 * ((Slots.order t).map fun i => Check.starLanes P i + Check.joined P i).sum + 2 ^ 15
/-- The same for all vectors that have rows up to round last, and all tests of the check. -/
def Scene.room (c : Scene) (lines : List ℕ) (last : ℕ) : ℕ := ((List.range' 1 last).map fun r => ((c.taken lines r).map fun i =>
  let l := (loads c.P r)[i]!; 1 + l.count + ((l.places c.P).map fun a => placeRoom c.P (step c.P a.1)).sum).sum).sum + (c.tests.map (testRoom c.P)).sum

/-- **A new sheet, and rows with no place.** The calls plain and plain_in refuse a vector of another form or length, and row is claimed only on vectors of its ring and length. -/
def Plains : Prop := Words64 → (∀ t (j : Usize) keys, firm.account.sheet.Sheet.new t j keys ⦃ s => IsSheet s ⟨t, j.val, ownerOf keys, .empty, []⟩ ⦄) ∧
  ∀ s p (count : Usize), IsSheet s p → p.Room (2 * count.val + 8) → let m := degreeOf p.terms
    (∀ ring d, let title := le 1 3 ++ le 1 (ringByte ring) ++ le 1 (decide (IsWholeRing ring)).toNat ++ le 4 count.val
      (∀ v, AreRows m ring count.val d v → firm.account.sheet.Sheet.plain s ring count d ⦃ r s' => Added p title (plainRows ring v p.book) r s' ⦄) ∧
      (¬ Sized m ring count.val d → firm.account.sheet.Sheet.plain s ring count d ⦃ r s' => Added p title none r s' ⦄)) ∧
    (∀ (held bits : Usize) (x : Slice U64), firm.account.sheet.Sheet.plain_in s held bits count x ⦃ r s' =>
      if 1 ≤ held.val ∧ held.val ≤ bits.val ∧ (bits.val = 17 ∨ bits.val = 22) ∧ x.val.length = m * count.val then
        let rows (n : ℕ) := (pointsZ m n m count.val x.val).map (2 ^ (n - held.val) * ·)
        Added p (le 1 5 ++ le 1 held.val ++ le 1 bits.val ++ le 4 count.val) (some (if bits.val = 17 then { p.book with a := rowsOn p.book.a (rows 17) }
          else { p.book with b := rowsOn p.book.b (rows 22) })) r s' else r = .Err .Order ∧ s' = s ⦄) ∧
    ∀ ring a b c x y z, IsVec m 1 ring count.val a x → IsVec m 1 ring count.val b y → IsVec m 1 ring 1 c z → x.There → y.There → z.There →
      firm.account.sheet.Sheet.row s ring a b c ⦃ r s' => if ring ∈ [program.Ring.K, .F, .P26, .Large6] then
        Added p (le 1 6 ++ le 1 (ringByte ring) ++ le 4 count.val) (some (productRow ring x y z p.book)) r s' else r = .Err .Order ∧ s' = s ⦄

/-- **The row on the word of a tally of a batch.** A holder takes its keys, and a shadow the claim of j. -/
def WordRows : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → ∀ s p keys (rid g : Array U8 64#usize) (round : Usize) (U : U32) (rings : Slice Ring) ring claim v,
  IsSheet s p → p.Room 200 → (∀ k ∈ keys, Seeded k ∧ k.terms = p.terms) → (∀ d ∈ claim, AreRows (degreeOf p.terms) ring 1 d v) →
  let t := p.terms; let i := rings.val.idxOf ring
  let title := le 1 4 ++ le 1 rings.val.length ++ le 1 i ++ bytes rid.val ++ bytes g.val ++ le 4 U.val ++ le 4 round.val ++ rings.val.flatMap (le 1 <| ringByte ·)
  let row := match keys, claim with
    | some k, none => some (weighedWord t ring 1 U.val p.j (wordOf aes k (wordLabel (bytes rid.val) round.val (bytes g.val)) U.val
        (rings.val.map fun r => askFor r (wordCount (degreeOf t) r 1) (0, 1)) i p.j))
    | none, some _ => some v.neg
    | _, _ => none
  firm.account.sheet.Sheet.word s keys (rid, round, g) (U, rings, ring) claim ⦃ r s' =>
    if p.j ∈ members U.val ∧ U.val < 2 ^ t.n.val ∧ 2 * t.f.val < (members U.val).card ∧ rings.val.length ≤ 3 ∧ rings.val.Nodup ∧ ring ∈ rings.val ∧
      (∀ a ∈ rings.val, a ∈ [program.Ring.K, .F, .P26, .L 17#usize, .L 22#usize]) ∧ p.owner = ownerOf keys then
      Added p title (row.bind (plainRows ring · p.book)) r s' else r = .Err .Order ∧ s' = s ⦄

/-- **The rows of a check that failed and of closed attempts,** on firm plans. -/
def RunRows : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ (S : Type) (inst : Sent S) (sent : S) s p M (u : Reading)
  (names : Slice (Array U8 64#usize)), IsSheet s p → IsMirror M u.g → FirmOk u.g.plan → Rowed u.g.plan → Serves u.g.plan u.keys → Tells inst sent u.closed u.msg →
  names.val.map (bytes ·.val) = u.names → u.record.views.val ≠ [] → u.record.views.val.length ≤ 2 ^ 16 → M.words.val.length < 2 ^ 40 →
  (∀ c : Usize, RowsOn aes u p M (u.check p c.val) (firm.account.sheet.Sheet.check inst s u.keys M (names, u.record) sent c)) ∧
  (u.g.plan.run = true → ∀ a : Usize,
    RowsOn aes u p M (u.closedAt p a.val (logIn u.record).done) (firm.account.sheet.Sheet.closed inst s u.keys M (names, u.record) sent a) ∧
    ∀ d : Usize, RowsOn aes u p M (u.closedAt p a.val d.val) (firm.account.sheet.Sheet.closed_at inst s u.keys M (names, u.record) sent (a, d)))

/-- **On coins with enough good strings rows give a result,** once the mirror holds all that the check reads. -/
def RowsTotal : Prop := Coined → ∀ aes (u : Reading) p lines check,
  (u.scene aes p (u.g.form aes u.keys u.names ((u.scene aes p u.g.mem check).wanted lines u.last)).2.mem check).Ready → (u.rows aes p lines check).isSome

/-- **The rows of one call fit a bound on the plan.** They leave the terms and the name of the sheet. -/
def RowsFit : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ M (u : Reading) (names : Slice (Array U8 64#usize)) p lines check y,
  IsMirror M u.g → FirmOk u.g.plan → Rowed u.g.plan → Serves u.g.plan u.keys → names.val.map (bytes ·.val) = u.names →
  (∀ i ∈ lines, i < u.g.plan.lines.val.length) → (∀ c ∈ check, c < (tallies u.g.plan).length) → u.rows aes p lines check = some y → y.2.1.terms = p.terms ∧ y.2.1.named = p.named ∧
    entries y.2.1.book ≤ entries p.book + (u.scene aes p u.g.mem check).room lines u.last

end Refine.SeedEngineFirm
