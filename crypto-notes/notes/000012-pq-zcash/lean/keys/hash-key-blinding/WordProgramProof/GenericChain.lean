import WordProgramProof.RowProfileFloor
import LedgerRules.TwoLaneStamp
/-! THE CHAIN for any reading of the three steps: bytes > top > batch > lanes > objects. A step = the calls B that a log answers, its good event Dn, what is decoded (G), and the inputs of Keccak-f that an object names (sn): inputs of calls of ITS record, or of its lane table, which meets the rows on true calls. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe List
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
structure StpGeneric (C X : Type) where
  Lg : Type
  B : Lg → C → Prop
  Dn : Lg → Prop
  G : Lg → X → Prop
  sn : X → List TowerProofs.KeccakPerm.S
variable {Ω : Type} (I : Inst) (P : Par) (Hs : Hist) (Ln : Lane W4) (sw : SPub W4 UInt64 → W4) (m : ByteArray) (t : TLanes)
  (g : StpGeneric (TowerProofs.Rows.In × TowerProofs.Rows.Out) (Ob × TLanes.Lv × Bs)) (h : StpGeneric (TowerProofs.Rows.In × TowerProofs.Rows.Out) (Bs × TLanes.Lv)) (k : StpGeneric (TowerProofs.KeccakPerm.S × TowerProofs.KeccakPerm.S) (Ty × Ω))
/-- for a list A of stamps: each log answers the calls that check what was accepted or decoded, and is good; then the decoded objects give Φ -/
def DownGeneric (ptr : TowerProofs.ReferenceVerifier.Tm → ℕ) (pa : Array TowerProofs.Q → ℕ) (cut : CutTop) (A : List Ask) (Φ : List (Ty × Ω) → Prop) : Prop := let J := opn m; let lf := A.flatMap (lfs cut)
  ∀ DG, (∀ e ∈ A.flatMap (obs J cut), ∀ c ∈ (chkAt m ptr pa e).calls TowerProofs.GSeal.ImagePinning.gB, g.B DG c) → g.Dn DG →
  ∃ X : List (Ob × TLanes.Lv × Bs), X.map (·.1) = A.flatMap (obs J cut) ∧ (∀ x ∈ X, g.G DG x) ∧ let V := X.flatMap (·.2.2)
  ∀ DH, (∀ v ∈ V, ∀ c ∈ (J.cli v.1 v.2).calls TowerProofs.Rows.E, h.B DH c) → h.Dn DH → ∃ L', h.G DH (V, L') ∧ let L := X.flatMap (·.2.1) ++ L'
  ∀ DK, (∀ b ∈ lf, ∀ c ∈ (J.leaf b).calls TowerProofs.KeccakPerm.kL, TowerProofs.KeccakPrograms.ByteWires.onL (k.B DK) c) →
    (∀ y ∈ L, ∀ c < (t.lf y.1.1).KP.ncall, Bt.RealK (TowerProofs.KeccakPrograms.gate y.2 c) → k.B DK (TowerProofs.KeccakPrograms.gate y.2 c)) → k.Dn DK →
  ∃ W : List (Ty × Ω), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, k.G DK w ∧ ∀ z ∈ k.sn w, (∃ b ∈ lf, w.1 = (b.1, itemB b.2) ∧ ∃ c ∈ (J.leaf b).calls TowerProofs.KeccakPerm.kL, z = fun i : Fin 25 => c.1.getD i 0) ∨
    ∃ l, (w.1, l) ∈ L ∧ (t.lf w.1.1).Row Bt.RealK w.1.2 l ∧ ∃ c < (t.lf w.1.1).KP.ncall, z = (TowerProofs.KeccakPrograms.gate l c).1) ∧ Φ W
/-- from bytes that the node accepts under the real functions -/
def ChainGeneric (Φ : List (Blk W4 × List (Mt W4)) → List (Ty × Ω) → Prop) : Prop := ∀ ptr pa cut M ch st A, AccE I P Hs Ln sw M (stamp (opn m) cut ((opn m).pre ptr pa)) ch st A → DownGeneric m t g h k ptr pa cut A (Φ ch)
/-- what the good events give -/
structure LawGeneric : Prop where
  sz : m.size < 2 ^ 37
  nl : t.nL = 2
  kp : ∀ j < 2, (t.lf j).KP = ((opn m).kp j).P
  dg : ∀ D, g.Dn D → ∀ ptr pa o, (chkAt m ptr pa o).Runs (g.B D) true → ∃ L V, g.G D (o, L, V) ∧ (opn m).claim (fun y => t.EvBase Bt.RealK L y ∨ (opn m).EvC Nt.RealB V y) o
  dh : ∀ D, h.Dn D → ∀ V, ∃ L, h.G D (V, L) ∧ ∀ y, (opn m).EvC (h.B D) V y → t.EvBase Bt.RealK L y
  dk : ∀ D, k.Dn D → ∀ j < 2, ∀ y l, (t.lf j).Row Bt.RealK y l → (t.lf j).Row (k.B D) y l → ∃ w, k.G D ((j, y), w) ∧ ∀ z ∈ k.sn ((j, y), w), ∃ c < (t.lf j).KP.ncall, z = (TowerProofs.KeccakPrograms.gate l c).1
variable {I P Hs Ln sw m t g h k}
theorem DownGeneric.mono {ptr pa cut A Φ Φ'} (i : ∀ W, Φ W → Φ' W) (d : DownGeneric m t g h k ptr pa cut A Φ) : DownGeneric m t g h k ptr pa cut A Φ' := fun DG a b => (d DG a b).imp fun _ x => ⟨x.1, x.2.1,
  fun DH a b => (x.2.2 DH a b).imp fun _ x => ⟨x.1, fun DK a b c => (x.2 DK a b c).imp fun _ x => ⟨x.1, x.2.1, i _ x.2.2⟩⟩⟩
attribute [local irreducible] opn Im.chk Im.pre chkAt
theorem downQuad (n : I.cv DomainTagNumber.it ≠ Leaf.Z) (e : (opn m).h = pq (I.cv DomainTagNumber.it)) (l : LawGeneric m t g h k) {ptr pa cut A Φ} (x : ∀ q ∈ A, stamp (opn m) cut ((opn m).pre ptr pa) q = true)
    (f : ∀ D W, (∀ w ∈ W, k.G D w) → (∀ q ∈ A, HasTop I (ln fun y => ∃ w, (y, w) ∈ W) q.1) → Φ W) : DownGeneric m t g h k ptr pa cut A Φ := fun DG c d => by
  classical
  obtain ⟨sz, nl, kp, dg, dh, dk⟩ := l
  have x := fun q m => Bool.and_eq_true_iff.1 (x q m)
  obtain ⟨X, p, u⟩ := LedgerRules.Safe.table (Q := fun z : Ob × TLanes.Lv × Bs => g.G DG z ∧ (opn m).claim (fun y => t.EvBase Bt.RealK z.2.1 y ∨ (opn m).EvC Nt.RealB z.2.2 y) z.1)
    (A.flatMap (obs (opn m) cut)) fun o s => have ⟨q, v, w⟩ := mem_flatMap.1 s
      have ⟨L, V, z⟩ := dg _ d ptr pa o ((chkAt_eq sz).trans (all_eq_true.1 (x q v).2 o w) ▸ OP.runs_of_calls _ _ (c o s)); ⟨(L, V), z⟩
  refine ⟨X, u, fun z m => (p z m).1, fun DH r1 d1 => (dh _ d1 _).imp fun L' z => ⟨z.1, fun DK r0 r0' d0 => ?_⟩⟩
  replace d0 := dk _ d0
  let Sn := fun (y : Ty) (z : TowerProofs.KeccakPerm.S) => (∃ b ∈ A.flatMap (lfs cut), y = (b.1, itemB b.2) ∧ ∃ c ∈ ((opn m).leaf b).calls TowerProofs.KeccakPerm.kL, z = fun i : Fin 25 => c.1.getD i 0) ∨
    ∃ l, (y, l) ∈ X.flatMap (·.2.1) ++ L' ∧ (t.lf y.1).Row Bt.RealK y.2 l ∧ ∃ c < (t.lf y.1).KP.ncall, z = (TowerProofs.KeccakPrograms.gate l c).1
  obtain ⟨W, w1, w2, w3⟩ := pick (Q := fun y (w : Ty × Ω) => w.1 = y ∧ k.G DK w ∧ ∀ z ∈ k.sn w, Sn w.1 z) (((A.flatMap (lfs cut)).map (fun b => (b.1, itemB b.2)) ++ (X.flatMap (·.2.1) ++ L').map (·.1)).filter fun y => ∃ w, k.G DK (y, w) ∧ ∀ z ∈ k.sn (y, w), Sn y z)
    fun y m => (of_decide_eq_true (mem_filter.1 m).2).elim fun w v => ⟨(y, w), rfl, v⟩
  replace w2 : ∀ w ∈ W, k.G DK w ∧ ∀ z ∈ k.sn w, Sn w.1 z := fun w m => (w2 w m).elim fun _ => And.right
  have w4 := fun y m v => (w3 y (mem_filter.2 ⟨m, decide_eq_true v⟩)).elim fun w v => Exists.intro (p := fun w => (y, w) ∈ W) w.2 (v.2.1 ▸ v.1)
  refine ⟨W, w1.trans ((length_filter_le ..).trans (by simp)), w2, f DK W (fun w m => (w2 w m).1) fun q v => ?_⟩
  have b := Bool.and_eq_true_iff.1 (x q v).1
  have ev : ∀ y, t.EvBase Bt.RealK (X.flatMap (·.2.1) ++ L') y → ∃ w, (y, w) ∈ W := fun y ⟨l, _, m, s⟩ =>
    w4 y (mem_append_right _ (mem_map_of_mem m)) ((d0 _ (l.trans_eq nl) _ _ s ⟨s.1, fun c j => r0' _ m c j (s.2 c j)⟩).imp fun _ => .imp_right fun x z u => .inr ⟨_, m, s, x z u⟩)
  refine hasTop n e (of_decide_eq_true b.1) (fun z w => ?_) fun o w => ?_
  · have m := mem_flatMap.2 ⟨q, v, w⟩
    have l : z.1 < 2 := by
      unfold lfs at w; generalize cut q = z at w; cases z; swap; cases w
      obtain ⟨_, -, rfl⟩ := mem_map.1 w; exact Nat.mod_lt _ (by decide)
    obtain ⟨_, s⟩ := row_of (kp _ l) (B := fun c => Bt.RealK c ∧ k.B DK c ∧ Sn (z.1, itemB z.2) c.1) ((all_eq_true.1 b.2 z w) ▸ OP.runs_of_calls _ _ fun c u =>
      And.intro (by rw [OP.calls_fn _ _ c u]; exact TowerProofs.KeccakPerm.kL_f _) (And.intro (r0 z m c u) (show Sn _ _ from .inl ⟨z, m, rfl, c, u, rfl⟩)))
    exact w4 _ (mem_append_left _ (mem_map_of_mem m)) ((d0 _ l _ _ ⟨s.1, fun c j => (s.2 c j).1⟩ ⟨s.1, fun c j => (s.2 c j).2.1⟩).imp fun _ => .imp_right fun x z u => have ⟨c, j, e⟩ := x z u; e ▸ (s.2 c j).2.2)
  · obtain ⟨c, j, rfl⟩ := mem_map.1 (u ▸ mem_flatMap.2 ⟨q, v, w⟩ : o ∈ X.map (·.1))
    exact (p c j).2.mono fun y s => ev y (s.elim (fun ⟨l, _, p, s⟩ => ⟨l, _, mem_append_left _ (mem_flatMap.2 ⟨c, j, p⟩), s⟩) fun ⟨a, p, s, i⟩ => have p := mem_flatMap.2 ⟨c, j, p⟩
      have ⟨l, _, p, s⟩ := z.2 y ⟨a, p, Im.run_of s ▸ OP.runs_of_calls _ _ (r1 a p), i⟩; ⟨l, _, mem_append_right _ p, s⟩)
theorem chainGeneric (n : I.cv DomainTagNumber.it ≠ Leaf.Z) (e : (opn m).h = pq (I.cv DomainTagNumber.it)) (l : LawGeneric m t g h k) {Φ}
    (f : ∀ D W ch st, (∀ w ∈ W, k.G D w) → NodeE I P Hs Ln sw (HasTop I (ln fun y => ∃ w, (y, w) ∈ W)) ch st → Φ ch W) : ChainGeneric I P Hs Ln sw m t g h k Φ := fun _ _ _ _ ch st _ a =>
  downQuad n e l a.node.1 fun D W u v => f D W ch st u (a.node.2.mono (forall_mem_map.2 v))
#print axioms chainGeneric
end CompiledCircuits
