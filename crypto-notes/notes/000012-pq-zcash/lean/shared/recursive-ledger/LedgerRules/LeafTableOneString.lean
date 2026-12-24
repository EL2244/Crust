import LedgerRules.ExpandedTableGlue
import TowerProofs.LeafFromBytes
import TowerProofs.LeafStepHalfWeight
/-! The leaf record and the table come from one byte string. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf TowerProofs.SliceQuantum
theorem le_eq (b) : ∀ n o, le b o n = TowerProofs.KeccakPrograms.ByteWires.le b o n
  | 0, _ => rfl
  | n + 1, o => by rw [le, TowerProofs.KeccakPrograms.ByteWires.le, le_eq b n]
theorem wd_eq (b : ByteArray) (i : Nat) : ((Array.range (b.size / 8)).map fun i => TowerProofs.KeccakPrograms.ByteWires.le b (8 * i) 8)[i]! = wd b i := by
  rw [getElem!_def, Array.getElem?_map, Array.getElem?_range, wd, le_eq]; split_ifs <;> rfl
theorem rowsF_eq (b) : ∀ (l : List Nat) o a, (rowsF b l.length o a).1.size ≤ a.size + l.length ∧ ((rowsF b l.length o a).1.size = a.size + l.length →
    (rowsF b l.length o a).1.toList = a.toList ++ (l.scanl (fun o _ => o + 1 + 4 * (wd b o >>> 44)) o).dropLast.map (rowAt b))
  | [], _, _ => by simp [rowsF]
  | _ :: l, o, a => by
    rw [List.length_cons, rowsF]; split
    · exact ⟨by simp, fun h => by simp at h⟩
    · have := rowsF_eq b l (o + 1 + 4 * (wd b o >>> 44)) (a.push (rowAt b o))
      rw [Array.size_push] at this
      refine ⟨by omega, fun h => ?_⟩
      rw [this.2 (by omega), List.scanl_cons, List.dropLast_cons_of_ne_nil List.scanl_ne_nil]; simp
theorem nlOf_fits {b} (h : exact b = true) (sh) : (parse b).Fits (nlOf sh b) ∧ (nlOf sh b).NB = (parse b).NB ∧ (nlOf sh b).NI = (parse b).NI := by
  simp only [exact, Bool.and_eq_true, decide_eq_true_eq] at h
  have r := rowsF_eq b (List.range (min (wd b 4) (b.size / 8))) 5 #[]
  have e : (rowsF b (min (wd b 4) (b.size / 8)) 5 #[]).1.size = wd b 4 := h.1.2
  rw [List.length_range] at r
  refine ⟨⟨?_, (wd_eq b 3).trans h.1.1.2.symm⟩, wd_eq b 0, (wd_eq b 1).trans h.1.1.1.symm⟩
  show _ = List.map GR.toG (rowsF b _ 5 #[]).1.toList
  rw [r.2 (by have := r.1; simp only [List.size_toArray, List.length_nil] at *; omega)]
  simp only [nlOf, wd_eq, Array.size_map, Array.size_range, List.nil_append, List.map_map]; rfl
/-- what Lf.Cell says, on the table -/
structure OnTab (R : Array Row) (cap : Nat) (id : Nat) (y : Dg) (w : Nat → K) : Prop where
  one : w 168 = 1#64
  bk : ∀ b < cap, BK RealLg (blk w b)
  rows : ∀ r ∈ R, r.Holds w
  pub : d4 w 169 = y
  id : w 173 = .ofNat 64 id
theorem cell_iff {l : Lf} {x : Xp} (pm : l.pm = id) (zb : l.zb = 0) (h : x.Fits l.nl) {y w} : l.Cell y w ↔ OnTab (table x 8192) l.cap l.nl.id y w := by
  have o : l.o = 168 := by rw [Lf.o, pm]; rfl
  unfold Lf.Cell Leaf.Sat Lf.g; rw [o, zb, pm, ← table_iff w h]
  exact ⟨fun c => ⟨c.1.1, fun b => c.1.2.1 b b.zero_le, c.1.2.2, c.2.1, c.2.2⟩, fun c => ⟨⟨c.1, fun b _ => c.2 b, c.3⟩, c.4, c.5⟩⟩
/-- the advice of lfOf with blocks numbered as loaded -/
def plain (a : AdF) : AdF := { a with pm := id, inst := id, zb := 0, cap := (parse a.ex).NB }
/-- R = the parsed verifier program, c = circuit bytes, a.ex = expanded circuit; cid is computed from a.sh, c, a.ex -/
theorem cell_bytes {R c a} (h : exact a.ex = true) {y w} : (lfOf R c (plain a)).norm.Cell y w ↔ OnTab (table (parse a.ex) 8192) (parse a.ex).NB (a.sh.getD 7 0) y w :=
  cell_iff (l := (lfOf R c (plain a)).norm) rfl rfl (nlOf_fits h a.sh).1
/-- the leaf of the byte strings p (verifier program), c (circuit), a.ex -/
def leafOf (p c : ByteArray) (a : AdF) : Lf := (lfOf (TowerProofs.KeccakPrograms.ByteWires.parse p) c (plain a)).norm
/-- the tests of the leaf side (no cell text), and exact -/
def okF {τ ρ} (p c : ByteArray) (a : AdF) (d : AdL τ ρ) : Bool := exact a.ex && tasks ((leafOf p c a).parts d)
theorem okF_ok {τ ρ p c a} {d : AdL τ ρ} (h : okF p c a d = true) : exact a.ex = true ∧ (leafOf p c a).Ok :=
  have := Bool.and_eq_true_iff.1 h; ⟨this.1, Lf.ok_of rfl (tasks_iff.1 this.2)⟩
/-- every record that the check on bytes accepts on calls of the log D decodes to an assignment with F (item, w) -/
def KnowF {p c a} (h : (leafOf p c a).Ok) (F : Dg → (Nat → K) → Prop) (D : (leafOf p c a).Lg) : Prop :=
  ∀ b, (TowerProofs.KeccakPrograms.ByteWires.check (TowerProofs.KeccakPrograms.ByteWires.parse p) b).Runs (TowerProofs.KeccakPrograms.ByteWires.onL (TowerProofs.FamilyFormats.prim (leafOf p c a).κ (· ∈ D))) true → ∃ w, Lf.Dec h D w ∧ F (itemB b) w
variable {p c a} (e : exact a.ex = true) (h : (leafOf p c a).Ok) {F : Dg → (Nat → K) → Prop} (f : ∀ y w, OnTab (table (parse a.ex) 8192) (parse a.ex).NB (a.sh.getD 7 0) y w → F y w)
include e f
theorem knowF {D} (k : Lf.Know h D) : KnowF h F D := fun _ r =>
  have ⟨_, x⟩ := row_of (l := leafOf p c a) rfl r; (k _ _ x).imp fun _ z => ⟨z.1, f _ _ ((cell_bytes e).1 z.2)⟩
/-- The first step, for any consequence F of the table's rows. Keccak-f ideal, Q calls; BLAKE3 in the rows is the real one. -/
theorem step0F {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (A : TowerProofs.OP (TowerProofs.FamilyFormats.St ⊕ TowerProofs.FamilyFormats.St) (TowerProofs.FamilyFormats.St × TowerProofs.FamilyFormats.Cell (leafOf p c a).κ) β) (hQ : ∀ ω, (A.calls ((leafOf p c a).I.ans ω)).length ≤ Q) :
    (leafOf p c a).I.Pr (fun ω => ¬ KnowF h F ((leafOf p c a).I.log ω A ∅)) ≤ TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) 1 Q :=
  ((leafOf p c a).I.Pr_mono fun _ => mt (knowF e h f)).trans (Lf.step0 h q0 A hQ)
/-- the same at weight 1/2 -/
theorem step0F' {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (A : TowerProofs.OP (TowerProofs.FamilyFormats.St ⊕ TowerProofs.FamilyFormats.St) (TowerProofs.FamilyFormats.St × TowerProofs.FamilyFormats.Cell (leafOf p c a).κ) β) (hQ : ∀ ω, (A.calls ((leafOf p c a).I1.ans ω)).length ≤ Q) :
    (leafOf p c a).I1.Pr (fun ω => ¬ KnowF h F ((leafOf p c a).I1.log ω A ∅)) ≤ TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) Q :=
  ((leafOf p c a).I1.Pr_mono fun _ => mt (knowF e h f)).trans (Lf.step0' h q0 A hQ)
#print axioms step0F'
#print axioms cell_bytes
#print axioms okF_ok
#print axioms step0F
end CompiledCircuits
