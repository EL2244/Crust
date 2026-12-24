import WordProgramProof.SignatureSide
import WordProgramProof.GenericChain
import WordProgramProof.RowProfileFloor
/-! An image that passes coreE, under any reading of the three steps: the chain to the ledger. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe List TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.MaskedVerifierText
open TowerProofs.SlotPrograms (Ev Face label pubR)
section
variable (c : Cfg) (m : ByteArray) (d : AdE) (R : TowerProofs.SlotPrograms.Prog) {Λ : Type} (B : Λ → TowerProofs.KeccakPerm.S × TowerProofs.KeccakPerm.S → Prop) (Dn : Λ → Prop) (DV DL : Λ → Asg → Prop) (DR : Λ → Leaf.Dg → Leaf.Dg → Leaf.Dg → Leaf.Dg → Asg → Prop)
/-- the third step: V's assignment, or S's wires with L's assignment and the rows' witnesses; DV, DL, DR = how they are decoded from the log, the rows under ONE label rw = c (r + 1); c_0 and the txid hint are read off the SHA3 call -/
def stK : StpGeneric (TowerProofs.KeccakPerm.S × TowerProofs.KeccakPerm.S) Obj := ⟨Λ, B, Dn, fun D x => x.2.elim (fun w => x.1.1 = 0 ∧ DV D w ∧ Cel (opn m) 0 x.1.2 w) fun e => x.1.1 = 1 ∧
  Face c.r (label c.nt c.chid) (fun y w => DL D w ∧ Cel (opn m) 1 y w) (fun s u v x => DR D (e.c (c.r + 1)) s u v x ∧ R.Holds x (pubR u v)) x.1.2 e,
  (·.2.elim (fun _ => []) fun e => [TowerProofs.SlotPrograms.shaIn (label c.nt c.chid ++ (e.c 0).l ++ e.tx.l)])⟩
variable (Dc : Lg → Prop) (Gc : Lg → Asg → (ℕ → ℕ → UInt64) → Prop)
variable {c m d R B Dn DV DL DR Dc Gc} {n : c.ts = 1}
attribute [local irreducible] checkE checkP checkC sec EndN leafOf DecC opn Cel tagLift TowerProofs.SlotPrograms.Prog.check UOk DownGeneric ChainGeneric
theorem lawC (D) (k : DownC (sec m 7) d.L d.gh D n) (y w) (z : Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) (encW y) w) :
    ∃ T, c.DecC D (ev w (d.gh.2.var 247)) T ∧ VOk (IE n) c.P c.Hs c.Au y (c.rdV d (fun _ => T) w) := (k y w z).imp fun _ t => ⟨t.1, rdV_eq ▸ t.2.2⟩
theorem core_el (o : c.coreE m d R = true) : (c.ts = 1 ∧ c.ok = true ∧ c.r ≤ 12) ∧ c.checkC (sec m 6) (sec m 7) d.p d.L d.gh d.x d.μ d.g = true := by
  simp only [coreE, Bool.and_eq_true] at o; have k := o.2; unfold checkC checkP at k; simp only [Bool.and_eq_true, decide_eq_true_eq, cons.injEq] at k
  exact ⟨⟨k.1.1.1.1.1.1.2.1, (partsE o.1.2).1, (partsE o.1.2).2.1.2⟩, o.2⟩
theorem image_chain (o : c.coreE m d R = true) (h : c.ok = true) {t g a} (l : LawGeneric m t g a (c.stK m R B Dn DV DL DR))
    (lc : ∀ D, Dc D → ∀ y w, Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) (encW y) w → ∃ T, Gc D w T ∧ VOk (IE n) c.P c.Hs c.Au y (c.rdV d (fun _ => T) w)) :
    ∀ Ln, ChainGeneric (IE n) c.P c.Hs Ln (sE n) m t g a (c.stK m R B Dn DV DL DR) fun ch W => LastGeneric m Dc Gc W fun tb => EndN ch d.L' d.o n h (c.rdV d tb) W := by
  have rl := (core_el o).1.2.2
  simp only [coreE, headE, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at o
  obtain ⟨⟨⟨⟨⟨-, o1⟩, o2⟩, kr⟩, kl⟩, kv⟩ := o
  have k : c.checkP (cB m true) (aB m true).ex d.p d.L d.gh d.x = true := by unfold checkC at kv; simp only [Bool.and_eq_true, and_assoc] at kv; exact kv.1
  have x := Rel.exact (Bool.and_eq_true_iff.1 (partsP (fitInst n h c.chid QuadByteHash.p12) k).2.1).1
  have e : ∀ b, exact (aB m b).ex = true → ∀ {y w}, Cel (opn m) (if b then 0 else 1) y w → OnTab (table (parse (aB m b).ex) 8192) (parse (aB m b).ex).NB ((aB m b).sh.getD 7 0) y w := fun b x _ _ z => by
    rw [cel_leaf _ b x] at z; unfold leafOf at z; exact (cell_bytes x).1 z
  have z : ∀ DK (W : List Obj), (∀ w ∈ W, (c.stK m R B Dn DV DL DR).G DK w) → LastGeneric m Dc Gc W fun tb =>
      ∀ w ∈ W, w.2.elim (fun v => w.1.1 = 0 ∧ VOk (IE n) c.P c.Hs c.Au (decW w.1.2) (c.rdV d tb v))
        fun v => w.1.1 = 1 ∧ ∀ x, sE n x = decW w.1.2 → (c.euOf d.L' d.o x v).Ok c.nt c.chid (IE n).o c.P c.r c.d := fun DK W g D r k => by
    have f : ∀ y w, ((0, y), .inl w) ∈ W → Fill (TowerProofs.ChildLayoutSteps.prim (· ∈ D)) (sec m 7) y w := fun y w u => have t := e true x (g _ u).2.2
      ⟨⟨t.one, fun b l => ⟨r y w u b l (t.bk b l).1, (t.bk b l).2⟩, t.rows⟩, t.pub⟩
    choose! T t using fun w (z : Fill _ _ (Leaf.d4 w 169) w) => lc D k (decW (Leaf.d4 w 169)) w z
    refine ⟨T, fun y w u => (t w ⟨(f y w u).1, rfl⟩).1, ?_⟩
    rintro ⟨⟨j, y⟩, w | w⟩ u <;> obtain ⟨rfl, z⟩ := g _ u
    · exact ⟨rfl, (f _ w u).2 ▸ (t w ⟨(f _ w u).1, rfl⟩).2⟩
    · exact ⟨rfl, fun _ q => eu_ok kl kr (by rw [q]; exact ⟨z.1, e false (partsE kl).2.2.1 z.2.1.2, fun j l => (z.2.2 j l).2⟩)⟩
  have o2 : (opn m).h = pq ((IE n).cv DomainTagNumber.it) := by unfold opn; exact o2
  refine fun Ln => chainGeneric o1 o2 l fun DK W ch st g y => (z DK W g).mono fun T t => floorE h rl y ?_ ?_
  · rintro y (w | w) u; exacts [⟨w, rfl, (t _ u).2⟩, (nomatch (t _ u).1)]
  · rintro y (w | w) u; exacts [(nomatch (t _ u).1), ⟨w, rfl, (t _ u).2 _ rfl⟩]
end
#print axioms image_chain
end CompiledCircuits.Cfg
