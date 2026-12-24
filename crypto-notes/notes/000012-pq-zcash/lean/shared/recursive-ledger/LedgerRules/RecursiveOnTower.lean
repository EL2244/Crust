import LedgerRules.MergeBridge
import TowerBytes.TowerImageEnd
/-! The recursive design on the proof tower (TU.ladder: wrap > ranks > batch > leaves): from block bytes that the node accepts to witnesses of the chain, or a collision of the model's hash. -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum
open TowerProofs.SlotProgramsModel hiding Par Prog nat chain dg checkM
variable {I : Inst} {P : Par} {Hs : Hist} {Au : Auth} {Gs : Stm} {p' : Prog} {L' : Lay} {gs : List (Prog × Lay)} {t : TU}
variable (t) in
/-- the true calls of the decoded nodes, as a list -/
def calls (A : List t.Mu) : List (Rows.In × Rows.Out) := (A.flatMap fun m => let q := t.P m.1
  (List.range (2 * (2 ^ q.inb * q.ct.size))).filterMap fun c => q.ct[ctq q.inb c]?.map (Rows.gate (m.2.1.cal c))).filter fun g => g.2 = Rows.E g.1
theorem calls_mem {A g} : t.Cs A g → g ∈ calls t A
  | ⟨r, m, u, c, d, e, q⟩ => List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨m, u, List.mem_filterMap.2 ⟨c, List.mem_range.2 (by
      have := (Array.getElem?_eq_some_iff.1 e).1; unfold ctq at this
      have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (t.P m.1).inb)).1 (show c / 2 / 2 ^ (t.P m.1).inb < (t.P m.1).ct.size by omega)
      rw [Nat.mul_comm] at this; omega), by rw [e, q]; rfl⟩⟩, decide_eq_true r⟩
/-- lane 0 = V, lane 1 = S -/
def lanes (W : List (ℕ × (ℕ → K))) : List (Bool × (ℕ → K)) := W.map fun w => (w.1 == 0, w.2)
def qw (y : W4) : Q × Q := TL.pq (encW y)
theorem wq_qw (y) : wq (qw y) = y := by simp only [wq, qw, TL.pq, SlotProgramsModel.dg, BlakeCipher.cvD, d2, lo_q2, hi_q2]; rfl
/-- the check of the wrap on bytes; pf cuts the proof out of the evidence -/
def wrapM (J : ByteImages.MergeTowerImage.Im) (pf : LedgerRules.Bytes → ByteArray) (l : List W4) (ev : LedgerRules.Bytes) : OP Rows.In Rows.Out Bool := J.wrap (l.map qw) (pf ev)
theorem tree' (hP : P.Ok) (fit : FitU I P t.u) {l : Bool → Lf} (e : ∀ b : Bool, t.lf (!b).toNat = l b) {X W n} (B)
    (k : t.Tree (t.Cs X) (fun y => ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w) t.R (qw n)) : let C := B ++ kc (calls t X)
    LedgerRules.Chain.Tr (zero I.o) (HC I.o C) (UpC I.o P C) (LedgerRules.Chain.Base (zero I.o) (HC I.o C) (UpC I.o P C)
      fun y => (∃ w ∈ lanes W, (l w.1).Cell (encW y.1) w.2) ∧ ∃ w ∈ lanes W, (l w.1).Cell (encW y.2) w.2) t.R n := by
  intro C
  have i : ∀ a b y, HC I.o (kc (calls t X)) a b y → HC I.o C a b y := fun _ _ _ z => ⟨List.mem_append_right _ z.1, z.2⟩
  have j : ∀ a b, UpC I.o P (kc (calls t X)) a b → UpC I.o P C a b := fun _ _ ⟨l, x, z⟩ => ⟨l, x, fun _ r => List.mem_append_right _ (z r)⟩
  refine LedgerRules.Chain.Tr.mono i j (fun _ => LedgerRules.Chain.Base.mono i j fun _ => id) _ _ (wq_qw n ▸ tree (fun g m => of_decide_eq_true (p := g.2 = Rows.E g.1) (List.mem_filter.1 m).2) hP fit
    (fun y z => ?_) (k.mono (fun _ => calls_mem) fun _ => id))
  obtain ⟨⟨w, i, j⟩, w', i', j'⟩ := z
  exact ⟨⟨(true, w), List.mem_map_of_mem i, e true ▸ j⟩, (false, w'), List.mem_map_of_mem i', e false ▸ j'⟩
attribute [local irreducible] ByteImages.MergeTowerImage.Im.wrap leafOf checkM asked calls kc lanes Wits Cuts.runs Runs.stm Runs.calls Runs.items LedgerRules.Chain.Tr TU.Tree Lf.Cell OP.run in
/-- The merging profile on the node. The blocks xs pass checkBytes under checkM and the image's wrap check; D holds the oracle calls of these checks.
    uv = any reading of V's compiled circuit that is right on the decoded assignments (unitV_ok; unitP_ok and the child's step). -/
theorem nodeM (hP : P.Ok) (N : Slot I.o P Hs) {J : ByteImages.MergeTowerImage.Im} {f} (z : J.Sound f t) {v c : Bool → ByteArray} {a : Bool → AdF} (hA : Au.Nat)
    (ks : (sR P Au).checkG I.cv Gs (a false).ex 8192 p' L' gs = true) (fit : FitU I P t.u) (e : ∀ b : Bool, t.lf (!b).toNat = leafOf (v b) (c b) (a b))
    {aC Sg} (hs : Gives I P Au Gs (fun w : Bool × (ℕ → K) => sigs gs w.2) aC Sg) {M : Lim} (two : M.two = true) {Ln xs ch s pf} {adv : ℕ → List W4 → LedgerRules.Bytes → Cuts W4}
    (acc : AcceptedO I.o P Hs (fun _ => (P, Hs)) (fun _ => M) Ln (fun n => checkM I.o (adv n) fun l ev => (wrapM J pf l ev).run Rows.E) xs ch s) {D} (d : t.DownW D) :
    let A := asked I.o (fun _ => P) (fun _ => M) xs ch; let k := fun q : ℕ × List W4 × LedgerRules.Bytes => wrapM J pf ((adv q.1 q.2.1 q.2.2).runs.stm I.o) q.2.2
    (∀ q ∈ A, (k q).run Rows.E = true → (k q).Runs (BlakeCipher.prim t.π (· ∈ D)) true) →
    ∃ V, (V.length ≤ 1024 * A.length ∧ ∀ m ∈ V, t.DecW D m ∧ ∃ q ∈ A, m.2.2 ∈ ((adv q.1 q.2.1 q.2.2).runs.stm I.o).map qw) ∧ t.Walk t.R V fun V0 X => TU.Floor z.ok.1 V0 fun W => ∀ uv,
      (∀ y w, (true, w) ∈ lanes W → (leafOf (v true) (c true) (a true)).Cell (encW y) w → VOk I P Hs Au y (uv w)) → ∃ Ws ⊆ lanes W,
        Wits Au Gs ch true hP N (.inr ∘ unit2 P Au L' uv) (sigs gs ·.2) aC Sg (A.flatMap (fun q => (adv q.1 q.2.1 q.2.2).runs.calls I.o) ++ kc (calls t X)) Ws := by
  intro A k top
  obtain ⟨V, x1, x2⟩ := z.fin d (A.map fun q => (((adv q.1 q.2.1 q.2.2).runs.stm I.o).map qw, pf q.2.2))
  rw [List.length_map] at x1
  refine ⟨V, ⟨x1.1, fun m u => (x1.2 m u).imp_right fun ⟨_, v, w⟩ => (List.mem_map.1 v).imp fun _ v => ⟨v.1, by rw [← v.2] at w; exact w⟩⟩, x2.mono fun V0 X k D1 d1 e1 => (k D1 d1 e1).imp fun L y => ⟨y.1, fun D0 d0 e0 => (y.2 D0 d0 e0).imp fun W y => ⟨y.1, fun uv kv => ?_⟩⟩⟩
  refine floorM (Ln := Ln) (s := s) (n := t.R) (E := fun w y => (leafOf (v w.1) (c w.1) (a w.1)).Cell y w.2) hP N hs
    (fun w m y z => unit2_ok hP hA ks z fun b => by obtain ⟨_, w⟩ := w; cases b; exact kv y w m z) ?_
  rw [← two]
  refine led_bytes hP N acc fun q m g i u => ?_
  obtain ⟨g1, g2⟩ := checkM_ok I.o g
  exact ⟨_, g1 u, fun _ r => List.mem_append_left _ (List.mem_flatMap.2 ⟨q, m, r⟩), fun n r =>
    tree' (l := fun b => leafOf (v b) (c b) (a b)) hP fit e _ (y.2 _ (List.mem_map_of_mem m) (top q m g2) _ (List.mem_map_of_mem r))⟩
#print axioms nodeM
end CompiledCircuits
