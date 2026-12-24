import Refine.Freshet.Proof.Carry.Votes.Hashes
import Refine.Freshet.Proof.Game.Voted
/-! # A holding votes as the model's party does -/
noncomputable section
namespace Refine.Freshet.Whole.Votes
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
variable [Lock] {Y : Setting}
open Dealt Polynomial

variable {T : Y.Table} {a : Rho × Mat} {κ : Fin Y.U} {sid : Bytes} {l : Party Y} {τ : Table} {y : Holding}
theorem x_eq (j : Party Y) : Y.G.x j = ((j.val + 1 : ℕ) : F) := map_natCast (algebraMap Fq F) _
theorem x_injective (ok : Y.Ok) : Injective Y.G.x := fun i j e => by
  have := ok.size.2
  have hi : i.val < Y.s.n := i.isLt
  have hj : j.val < Y.s.n := j.isLt
  rw [x_eq, x_eq] at e
  exact Fin.ext (Nat.succ_injective (cast_injOn (show _ < 8380417 by omega) (show _ < 8380417 by omega) e))
theorem partyAt_succ (j : Party Y) : partyAt Y (j.val + 1) = some j := dif_pos ⟨Nat.le_add_left .., j.isLt⟩
/-- The values u of the base parties, in the order of the table. -/
def atBase (τ : Table) (u : Party Y → F) : List F := τ.base.map fun b => ((partyAt Y b).map u).getD 0
/-- The table τ of the session, with the base B. -/
structure Based (τ : Table) (B : Finset (Party Y)) : Prop where
  (ok : Y.Ok) (table : τ.Ok) (s : τ.s = Y.s) (tab : τ.tab.length = 64) (base : τ.base = (B.sort (· ≤ ·)).map (·.val + 1))
variable {B : Finset (Party Y)}
theorem Based.across (h : Based τ B) (u : Party Y → F) (x : ℕ) :
    τ.across (atBase τ u) x = ∑ b ∈ B, Locks.lag Y.G.x B b x * u b := by
  have inj := x_injective h.ok
  have card : τ.base.length = B.card := by rw [h.base, List.length_map, Finset.length_sort]
  have pos : 0 < B.card := by
    have := h.ok.size.sizes
    rw [← card, h.table.2.2.1, h.s]; omega
  let P : F[X] := Lagrange.interpolate B Y.G.x u
  have hP : P.degree < B.card := Lagrange.degree_interpolate_lt _ inj.injOn
  have hu : ∀ b ∈ B, P.eval (Y.G.x b) = u b := fun b hb => Lagrange.eval_interpolate_at_node _ inj.injOn hb
  have e : atBase τ u = τ.base.map fun b : ℕ => P.eval (b : F) := List.map_congr_left fun b hb => by
    rw [h.base] at hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
    rw [partyAt_succ, ← x_eq, hu j ((Finset.mem_sort _).1 hj)]; rfl
  rw [Table.across, e, carry_eval (h.s ▸ h.table.2.1) h.ok.size P (card ▸ hP), ← Locks.lag_reproduces Y.G.x inj B P (by
    by_cases z : P = 0
    · rw [z, natDegree_zero]; exact pos
    · exact (natDegree_lt_iff_degree_lt z).2 hP)]
  exact Finset.sum_congr rfl fun b hb => by rw [hu b hb]
theorem Based.length (h : Based τ B) (u : Party Y → F) : (atBase τ u).length = Y.s.t := by
  rw [atBase, List.length_map, h.table.2.2.1, h.s]
/-- A row has one list of coefficients. -/
theorem epsilon_row (ok : Y.Ok) (c : Fin (Y.s.f + 1) → F) {row : F → F} (h : Locks.evalRow c = row) :
    (epsilon fun c' : Fin (Y.s.f + 1) → F => ∀ y, Locks.evalRow c' y = row y) = c := by
  subst h
  have e := epsilon_spec (p := fun c' : Fin (Y.s.f + 1) → F => ∀ y, Locks.evalRow c' y = Locks.evalRow c y) ⟨c, fun _ => rfl⟩
  have hf := ok.size.sizes.2.1
  refine Locks.row_ext_of_agree _ _ ((Finset.range (Y.s.f + 1)).image Nat.cast) ?_ fun y _ => e y
  rw [Finset.card_image_of_injOn (cast_injOn.mono fun k hk => ?_), Finset.card_range]
  have : k < Y.s.f + 1 := by simpa using hk
  show k < 8380417
  omega
/-- The ballot on a row and a column. -/
theorem Based.ballot (h : Based τ B) (me : y.me = l + 1) (final : Bool) (d : Dig) {c : Fin (Y.s.f + 1) → F} {u : Party Y → F}
    {row col : F → F} (hrow : Locks.evalRow c = row) (hcol : (fun x => ∑ b ∈ B, Locks.lag Y.G.x B b x * u b) = col) :
    let O := voting a T κ sid (cut y.bytes 65 32)
    y.ballot O τ final.toNat (.ofFn d) (.ofFn c) (atBase τ u) = ballotBytes y final (.ofFn d) (check O (.ofFn d) final.toNat (l + 1) (col 0))
      row fun j => T (.g (.tag d final l j (col (Y.G.x j)))) := by
  subst hrow hcol
  have e : τ.s.parties = .ofFn fun j : Party Y => j.val + 1 := by
    rw [h.s]
    exact List.ext_getElem (by simp [Spec.Setting.parties]) fun k _ _ => by simp [Spec.Setting.parties, Nat.add_comm]
  simp only [Holding.ballot, ballotBytes, h.across, Nat.cast_zero, e, List.flatMap_def, List.map_ofFn, me, spice_eq,
    epsilon_row h.ok c rfl]
  congr 3
  funext j
  exact (tag_eq h.ok ..).trans (by rw [x_eq])
theorem read_add {x : Bytes} {p n k : ℕ} {u v : List F} (hu : readElems x p n = .ok u) (hv : readElems x (p + 26 * n) k = .ok v) :
    readElems x p (n + k) = .ok (u ++ v) := by
  rw [readElems_ok] at hu hv ⊢
  refine ⟨by rw [List.length_append, hu.1, hv.1], ?_⟩
  rw [encs_append, hu.2, hv.2, cut, cut, cut, Nat.mul_add, List.take_add, List.drop_drop]
theorem parts_ok {p b n : ℕ} {u v : List F} : y.parts τ p b n = .ok (u, v) ↔
    readElems y.bytes (τ.recordAt p + τ.s.rowLen * b) ((τ.s.f + 1) * n) = .ok u ∧
      readElems y.bytes (τ.recordAt p + τ.s.rowLen * 4 + 26 * τ.s.t * b) (τ.s.t * n) = .ok v := by
  rw [Holding.parts]
  rcases readElems y.bytes (τ.recordAt p + τ.s.rowLen * b) ((τ.s.f + 1) * n) with _ | u' <;>
    rcases readElems y.bytes (τ.recordAt p + τ.s.rowLen * 4 + 26 * τ.s.t * b) (τ.s.t * n) with _ | v' <;>
    simp [Bind.bind, Except.bind, pure, Except.pure]
theorem parts_three {p : ℕ} {u v : Fin 4 → List F} (h : ∀ c : Fin 4, y.parts τ p c 1 = .ok (u c, v c)) :
    y.parts τ p 0 3 = .ok (u 0 ++ u 1 ++ u 2, v 0 ++ v 1 ++ v 2) := by
  obtain ⟨u0, v0⟩ := parts_ok.1 (h 0)
  obtain ⟨u1, v1⟩ := parts_ok.1 (h 1)
  obtain ⟨u2, v2⟩ := parts_ok.1 (h 2)
  have r : τ.s.rowLen = 26 * (τ.s.f + 1) := rfl
  refine parts_ok.2 ⟨?_, ?_⟩
  · have := read_add (read_add u0 (by convert u1 using 2; simp [r])) (by convert u2 using 2; simp [r]; omega)
    convert this using 2 <;> first | rfl | omega
  · have := read_add (read_add v0 (by convert v1 using 2; simp)) (by convert v2 using 2; simp; omega)
    convert this using 2 <;> first | rfl | omega
/-- The rows R and the points u of the base are those that the holding y keeps for the view at place p. -/
def Keeps (y : Holding) (τ : Table) (p : ℕ) (R : Fin 4 → F → F) (u : Party Y → Fin 4 → F) : Prop :=
  ∀ c : Fin 4, ∃ row : Fin (Y.s.f + 1) → F, Locks.evalRow row = R c ∧ y.parts τ p c 1 = .ok (.ofFn row, atBase τ (u · c))
/-- The column of part c at x. -/
def column (B : Finset (Party Y)) (u : Party Y → Fin 4 → F) (c : Fin 4) (x : F) : F := ∑ b ∈ B, Locks.lag Y.G.x B b x * u b c
/-- The notarize vote on the digest d. -/
def firstVote (T : Y.Table) (l : Party Y) (B : Finset (Party Y)) (R : Fin 4 → F → F) (u : Party Y → Fin 4 → F) (y : Holding) (d : Dig) : Bytes :=
  let mix := Dealing.mix (G := Y.G) (T (.g (.mult d)))
  ballotBytes y false (.ofFn d) (.ofFn (T (.g (.check d l (mix fun c => column B u c 0))) : Fin 32 → Fin 256)) (fun z => mix fun c => R c z)
    fun j => T (.g (.tag d false l j (mix fun c => column B u c (Y.G.x j))))
theorem Based.notarize (h : Based τ B) (me : y.me = l + 1) (tab : y.tab = τ.tab) {M : Bytes} {p : ℕ} (e : τ.placeOf M = .ok p) {R u}
    (keeps : Keeps y τ p R u) {d : Dig} (hd : d = T (.g (.digest (τ.tab ++ M)))) :
    y.notarize (voting a T κ sid (cut y.bytes 65 32)) τ M = (mark y.first p (.ofFn d)).map fun l' =>
      (firstVote T l B R u y d, { y with first := l' }) := by
  choose row hrow parts using keeps
  have hα := multiplier_eq (T := T) (a := a) (κ := κ) (sid := sid) (own := cut y.bytes 65 32) h.ok d
  let α : Fin 2 → F := T (.g (.mult d))
  have rows : mix (voting a T κ sid (cut y.bytes 65 32)) (.ofFn (row 0) ++ .ofFn (row 1) ++ .ofFn (row 2)) (τ.s.f + 1) (.ofFn d) =
      .ofFn fun k => row 0 k + α 0 * row 1 k + α 1 * row 2 k := by
    rw [h.s, mix_append _ List.length_ofFn List.length_ofFn, show multiplier _ _ 0 = α 0 from hα 0, show multiplier _ _ 1 = α 1 from hα 1]
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    have hk : k < Y.s.f + 1 := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, getElem!_pos, List.length_ofFn, hk, List.getElem_ofFn]
    ring
  have cols : mix (voting a T κ sid (cut y.bytes 65 32)) (atBase τ (u · 0) ++ atBase τ (u · 1) ++ atBase τ (u · 2)) τ.s.t (.ofFn d) =
      atBase τ fun b => u b 0 + α 0 * u b 1 + α 1 * u b 2 := by
    rw [h.s, mix_append _ (h.length _) (h.length _), show multiplier _ _ 0 = α 0 from hα 0, show multiplier _ _ 1 = α 1 from hα 1]
    refine List.ext_getElem (by simp [h.length]) fun k h1 h2 => ?_
    have hk : k < τ.base.length := by simpa [atBase] using h2
    simp only [List.getElem_map, List.getElem_range, getElem!_pos, atBase, List.length_map, hk]
    cases partyAt Y τ.base[k] <;> simp [mul_comm]
  have col (x : F) : ∑ b ∈ B, Locks.lag Y.G.x B b x * (u b 0 + α 0 * u b 1 + α 1 * u b 2) =
      Dealing.mix (G := Y.G) α fun c => column B u c x := by
    simp only [Dealing.mix, column, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have er : (Locks.evalRow fun k => row 0 k + α 0 * row 1 k + α 1 * row 2 k) = fun z => Dealing.mix (G := Y.G) α fun c => R c z := by
    funext z
    simp only [Dealing.mix, ← hrow, Locks.evalRow, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hb := h.ballot (a := a) (T := T) (κ := κ) (sid := sid) me false d er (funext col)
  simp only [Bool.toNat_false, check_eq h.ok] at hb
  have ht : y.on τ = .ok () := if_pos tab
  simp only [Holding.notarize, ht, e, parts_three parts, tab, digest_eq h.ok, ← hd, Bind.bind, Except.bind, rows, cols, hb]
  cases mark y.first p (.ofFn d) <;> rfl
/-- The finalize vote on the digest d, with the share z. -/
def secondVote (T : Y.Table) (l : Party Y) (B : Finset (Party Y)) (R : Fin 4 → F → F) (u : Party Y → Fin 4 → F) (y : Holding) (d : Dig)
    (z : Vals) : Bytes :=
  ballotBytes y true (.ofFn d) (.ofFn (T (.g (.key d l (column B u 3 0))) : Fin 24 → Fin 256)) (R 3)
    (fun j => T (.g (.tag d true l j (column B u 3 (Y.G.x j))))) ++
  pack (addVals (.ofFn (T (.g (.pad d l (column B u 3 0))) : Vec Y.s.groups Fq)) z)
omit [Lock] in
theorem addVals_ofFn {n : ℕ} (u v : Fin n → Fq) : addVals (.ofFn u) (.ofFn v) = .ofFn (u + v) :=
  List.ext_getElem (by simp [addVals]) fun k _ _ => by simp [addVals]
theorem pad_add (ok : Y.Ok) {s : Spec.Setting} (hs : s = Y.s) {own : Bytes} (d : Dig) (w : F) (z : Vec s.groups Fq) :
    (List.ofFn fun i => (pad (voting a T κ sid own) (.ofFn d) (l + 1) w s.width)[i.val]! + z i) =
      addVals (.ofFn (T (.g (.pad d l w)) : Vec Y.s.groups Fq)) (.ofFn z) := by
  subst hs
  simp only [pad_eq ok]
  exact (addVals_ofFn (n := Y.s.groups * 256) _ _).symm
theorem Based.finalize (h : Based τ B) (me : y.me = l + 1) (tab : y.tab = τ.tab) {o : Spec.Opened} {ch : Challenge} {R u}
    (e : o.challenge (voting a T κ sid (cut y.bytes 65 32)) τ = .ok ch) (keeps : Keeps y τ ch.place R u) {d : Dig} (hd : o.dig = .ofFn d) :
    y.finalize (voting a T κ sid (cut y.bytes 65 32)) τ o.message o = (mark y.second ch.place ch.mu).map fun l' =>
      (secondVote T l B R u y d (.ofFn (y.nonceShare τ ch.place + scale ch.c (y.keyShare τ ch.place))), { y with second := l' }) := by
  obtain ⟨row, hrow, parts⟩ := keeps 3
  have hb := h.ballot (a := a) (T := T) (κ := κ) (sid := sid) me true d hrow (u := (u · 3)) (col := column B u 3) rfl
  simp only [Bool.toNat_true, key_eq h.ok] at hb
  have ht : y.on τ = .ok () := if_pos tab
  replace parts : y.parts τ ch.place 3 1 = _ := parts
  simp only [Holding.finalize, ht, e, parts, hd, Bind.bind, Except.bind, hb, ne_eq, not_true, if_false, me, pad_add h.ok h.s, h.across, Nat.cast_zero]
  cases mark y.second ch.place ch.mu <;> rfl

end Refine.Freshet.Whole.Votes
