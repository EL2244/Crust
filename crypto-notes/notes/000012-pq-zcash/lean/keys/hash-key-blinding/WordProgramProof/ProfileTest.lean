import WordProgramProof.EndTheorem
import WordProgramProof.TextTreeSafety
import WordProgramProof.RelationToRows
import WordProgramProof.NoIdleRow
import WordProgramProof.RowProofHiding
/-! The mechanical check of the circuit files (an image), for three levels. In the byte layout of an image, section 15 holds the S side; sections 17, 18 and words 80-87 hold the circuit and shape of the link L; section 10 holds the shape and word program of the key proof (row). The check computes both format identifiers (cid) from these bytes. -/
set_option maxRecDepth 20000
namespace TowerProofs.SlotPrograms
open SliceQuantum ByteImages ByteImages.FTwoLanes ByteImages.FTwoLanes.Im ByteImages.FTwoLanes.OneAttackerJoin KeccakPrograms.ByteWires
open LedgerRules.ChainCircuits (W4 tagCv decW)
/-- the file x of section 10 (name 24 B, length, bytes) -/
def file (m : ByteArray) (x : String) : ByteArray := let s := sec m 10; let n := x.toUTF8
  ((((List.range 64).scanl (fun o _ => o + 32 + if o + 32 ≤ s.size then le s (o + 24) 8 else 0) 0).find? fun o => o + 32 ≤ s.size ∧ le s o 24 = le n 0 n.size).map fun o => s.extract (o + 32) (o + 32 + le s (o + 24) 8)).getD .empty
variable (b : ByteArray)
def wpW : Array ℕ := (Array.range (b.size / 8)).map fun i => le b (8 * i) 8
/-- d, t, w, m, rho, gq + 2^32 (x - 4), profile, place of the inputs; the program; five words that only the cid reads -/
def shOf : Sh := let h := ((wpW b).getD · 0); ⟨h 0, h 1, h 2, h 3, h 4 - 1, h 5 % 2 ^ 32, h 1 + h 3 + 3 * h 4 - 1, 4, 4 + h 5 / 2 ^ 32⟩
def prOf : Prog := Prog.read ((wpW b).extract 8 b.size)
/-- cidR by calls: the program (kind 8), then the shape (kind 7) -/
def crP : OP (List TowerField.K) (List TowerField.K) (List TowerField.K) := let w := wpW b; let h := (w.getD · 0); let n := b.size / 8 - 13
  (chainP 8 (fun i => .ofNat 64 (h (8 + i))) n (List.range ((n + 15) / 16)) [0, 0, 0, 0]).bind (chainP 7 (fun i => .ofNat 64
    ([0x67725057 + h 0 <<< 32, h 1 + h 2 <<< 32, h 3 + h 4 <<< 32, 1 + h 5 <<< 32, 4 + h 5 / 2 ^ 32 + 3 <<< 32, 2 + 1 <<< 32, 1 <<< 32, h 6 + h (12 + n) <<< 32, h (8 + n), h (9 + n), h (10 + n), h (11 + n)].getD i 0)) 16 [0])
def cidR : Rows.D := let s := (crP b).run KeccakPerm.kL; ⟨s.getD 0 0, s.getD 1 0, s.getD 2 0, s.getD 3 0⟩
/-- the calls behind the three cids are off the slice and fit one permutation -/
def setR (I : Im) : Bool := let u := (cdP I 0).callT KeccakPerm.kL ((cdP I 1).callT KeccakPerm.kL ((crP b).callT KeccakPerm.kL []))
  (u.all fun c => (c.1.getD 20 0).toNat / 2 ^ 32 % 2 ^ 8 = 0 ∨ 5 < (c.1.getD 20 0).toNat / 2 ^ 32 % 2 ^ 8) && asc ((u.map fun c => FTwoLanes.ky fun i => c.1.getD i 0).mergeSort Nat.ble) && asc ((u.map fun c => FTwoLanes.ky fun i => c.2.getD i 0).mergeSort Nat.ble) && u.length ≤ 2 ^ 32
/-- a set-up log that meets the premises of the step with devices and holds these calls -/
def SetK (I : Im) : Prop := ∀ π hK, π.kf = false → ∃ D0, (∃ ω, ω ∈ (FamilyFormats.ideal π hK).con D0) ∧ D0.card ≤ 2 ^ 32 ∧ (∀ e ∈ D0, ¬ FamilyFormats.Wf π e.1) ∧ ∀ p ∈ [cdP I 0, cdP I 1, crP b], p.Runs (onL (FamilyFormats.prim π (· ∈ D0))) (p.run KeccakPerm.kL)
attribute [local irreducible] cdP crP FTwoLanes.ky asc OP.calls KeccakPerm.kL in
theorem setR_ok {b I} (h : setR b I = true) : SetK b I := fun π hK k => by
  simp only [setR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, OP.callT_eq, List.append_nil] at h
  obtain ⟨⟨⟨c, d⟩, e⟩, n⟩ := h
  obtain ⟨D, x1, x2, x3, x⟩ := setK (π := π) (hJ := hK) ((((cdP I 0).calls KeccakPerm.kL).reverse ++ (((cdP I 1).calls KeccakPerm.kL).reverse ++ ((crP b).calls KeccakPerm.kL).reverse)).map fun c => (fun i => c.1.getD i 0, fun i => c.2.getD i 0))
    (List.forall_mem_map.mpr fun y m => by rw [FamilyFormats.kind, FamilyFormats.TL, k]; exact (c y m).imp_right Nat.lt_of_succ_lt) (by rw [List.map_map, List.map_map]; exact ⟨asc_nd FTwoLanes.ky d, asc_nd FTwoLanes.ky e⟩)
  refine ⟨D, x1, x2.trans (by rwa [List.length_map]), x3, fun p l => OP.runs_of_calls KeccakPerm.kL _ fun c m => x _ (List.mem_map_of_mem ?_)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at l; rcases l with rfl | rfl | rfl <;> simp [m]
def rwOf (s : Sh) (P : Prog) (c : Rows.D) : Rw := ⟨c, s.ncap, s.d / 2 - 1, s.hd, s.evs P, s.cks P⟩
noncomputable def rxOf (s : Sh) (P : Prog) (c : Rows.D) : Rx := ⟨rwOf s P c, exR (rwOf s P c).κ s P, P.Holds⟩
/-- the tests on shape and program: knowledge and relation; hiding, completeness, EUF -/
def okZ (s : Sh) (P : Prog) (net : UInt64) (chid : W4) (n : ℕ) : Bool := (P.ok && s.ok P && ReferenceVerifier.GeneratorTree.Ok ((s.evs P).drop (s.ncap + 1)) 16 && P.check n (tagCv net chid Ttk)) && (s.hz P && P.full n (tagCv net chid Ttk) && (3 ≤ s.w ∧ 0 < s.d ∧ 4 ≤ s.hd))
/-- on the file; profile and row number in the cid are p, j -/
def okJ (p j : ℕ) : Bool := (wpW b).getD 6 0 = p ∧ (wpW b).back? = some j
def okP (net : UInt64) (chid : W4) : Bool := okZ (shOf b) (prOf b) net chid ((wpW b).getD 7 0) && (okJ b 0 0 && (shOf b).m < 62 + 2 * (shOf b).LR)
/-- U holds the programs l at their places and nothing else (read by no proof: the heuristic step asks that no further row computes a hash as code) -/
def exact (U : KeccakPrograms.Prog) (l : List (KeccakPrograms.Prog × KeccakPrograms.Emb)) (x : ℕ) : Bool := [(U.w.size, fun y => (y.2.w0, y.1.w.size)), (U.az.length, fun y => (y.2.a0, y.1.az.length)), (U.fx.length - x, fun y => (y.2.f0, y.1.fx.length)), (U.ncall, fun y : KeccakPrograms.Prog × KeccakPrograms.Emb => (y.2.c0, y.1.ncall))].all
  fun z => (l.flatMap fun y => List.range' (z.2 y).1 (z.2 y).2).mergeSort Nat.ble = List.range z.1
variable {σ τ ρ : Type} (I : Im) (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ) (GC : List ℕ × List ℕ) (k : Lk) (kv : List KeccakPrograms.HI) (R : Rw) (r : ℕ) (lab : List TowerField.K) (pin : Rows.D)
/-- 0 okW, 1 okR, 2 set-up calls, 3 disjoint formats, 4-11 partsS, 12-15 no unused row -/
def partsE : List (Unit → Bool) := let l := fun j => (I.lf (pinF I f) j).norm
  [fun _ => okW I a f (aL 0) row GC pin, fun _ => okR I a f, fun _ => setB I, fun _ => I.disj] ++ partsS (l 0) (l 1) k R r lab kv (aL 1) (aL 2) ++ noIdle k.PR (aL 2) (lfL (l 1) k.PL) (aL 1) 0 R kv
/-- for a given row format R; a, f, aL, row, GC, k, kv are advice; the head tests are read by okF_fd only -/
def okF : Bool := (tie I.m && hdLanes I.m I.R I.K I.V I.S I.fdBatch I.f0 && exact I.S.P ((k.PL, k.em 0) :: (shaP lab, k.em (r + 1)) :: (List.range' 1 r).map fun n => (k.PR, k.em n)) 0) && tasks (partsE I a f aL row GC k kv R r lab pin)
/-- THE TEST; parameters: pin, r, network, chain id -/
def okE (net : UInt64) (chid : W4) (pin : Rows.D) : Bool := let b := file I.m "row"; (okP b net chid && setR b I) && okF I a f aL row GC k kv (rwOf (shOf b) (prOf b) (cidR b)) r (label net chid) pin
variable {aL row GC k kv R r lab pin} {adv : ByteArray → ListProofImage.Ad σ × (ℕ → AdF)} {m : ByteArray}
attribute [local irreducible] FTwoLanes.opn okW okR setB Im.disj partsS noIdle Im.lf pinF tLanes in
theorem okF_ok (o : okF (FTwoLanes.opn m) (adv m).1 (adv m).2 aL row GC k kv R r lab pin = true) : GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB m = pin ∧ setB (FTwoLanes.opn m) = true ∧
    ∃ i : (fam1 adv).ι, i.1 = m ∧ okR (FTwoLanes.opn i.1) (adv i.1).1 (adv i.1).2 = true ∧ OkS (lV i) (((fam1 adv).t i).lf 1) k R r lab := by
  simp only [okF, partsE, Bool.and_eq_true, tasks_iff, List.forall_mem_append, List.forall_mem_cons] at o
  obtain ⟨-, ⟨⟨u, v, w, -⟩, z⟩, -⟩ := o
  obtain ⟨p, i, rfl⟩ := OneFin.1 _ _ _ _ _ u
  exact ⟨p, w, i, rfl, v, by simp only [lV, lf_eq]; exact okS_of rfl z⟩
attribute [local irreducible] rawTop rngP rngK sec r32 rq d32 hw tasks tie exact FOneLane.Im.fdBatch OneAttackerJoin.parts in
/-- the digest that the batch's text holds is the format digest, so setB_ok speaks of it -/
theorem okF_fd {I : Im} {a : ListProofImage.Ad σ} {f} (o : okF I a f aL row GC k kv R r lab pin = true) : fdR I = I.fdBatch := by
  simp only [okF, Bool.and_eq_true] at o
  have n : hw I.m 13 ≠ 0 := fun e => by have := (of_decide_eq_true (Bool.and_eq_true_iff.1 (tasks_iff.1 o.2 _ (.head _))).1).2.2; rw [FOneLane.Im.nf, e, this.1] at this; exact this.2.false
  have h := o.1.1.2; simp only [hdLanes, Bool.and_eq_true, decide_eq_true_eq, if_neg n] at h
  exact h.1.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
attribute [local irreducible] okF setR okJ Prog.full Sh.hz Prog.check Sh.ok Prog.ok ReferenceVerifier.GeneratorTree.Ok file cidR prOf shOf in
/-- an image that passes meets every premise of OneFin (plain batch text) and FinE, and decoded rows are two BLAKE3 compressions -/
theorem okE_ok {net chid} (o : okE (FTwoLanes.opn m) (adv m).1 (adv m).2 aL row GC k kv r net chid pin = true) : let b := file m "row"; let R := rxOf (shOf b) (prOf b) (cidR b); let n := (wpW b).getD 7 0
    GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB m = pin ∧ (setB (FTwoLanes.opn m) = true ∧ SetK b (FTwoLanes.opn m)) ∧ R.Safe ∧ (okZ (shOf b) (prOf b) net chid n = true ∧ ∀ x c c', R.Rel x (pubR c c') → RowRel (tagCv net chid Ttk) (decW c) (decW c') (lane x 0 n) (lane x 0 (n + 8)) (lane x 32 n)) ∧
    ∃ i : (fam1 adv).ι, i.1 = m ∧ okR (FTwoLanes.opn i.1) (adv i.1).1 (adv i.1).2 = true ∧ OkS (lV i) (((fam1 adv).t i).lf 1) k R.toRw r (label net chid) := by
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 o; have v := okF_ok v
  simp only [okP, Bool.and_eq_true] at u; have z := u.1.1; simp only [okZ, Bool.and_eq_true] at z
  exact ⟨v.1, ⟨v.2.1, setR_ok u.2⟩, row_safe rfl z.1.1.1.1 z.1.1.1.2 z.1.1.2, ⟨u.1.1, fun _ _ _ => Prog.check_sound z.1.2⟩, v.2.2⟩
theorem okE_side {I : Im} {a : ListProofImage.Ad σ} {f net chid} (o : okE I a f aL row GC k kv r net chid pin = true) : let b := file I.m "row"; setR b I = true ∧ (shOf b).m < 62 + 2 * (shOf b).LR := by
  simp only [okE, okP, Bool.and_eq_true, decide_eq_true_eq] at o; exact ⟨o.1.2, o.1.1.2.2⟩
#print axioms okF_fd
#print axioms okE_ok
end TowerProofs.SlotPrograms
