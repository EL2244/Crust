import LedgerRules.PlaysOnBytes
import LedgerRules.QuadHistorySlot
/-! The cores on the built slot hQuad are programs over Ops. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.dupNamespace false
set_option maxHeartbeats 400000
namespace LedgerRules.Law.MachineLibrary
open LedgerRules.ChainCircuits hiding S R
def dQuadS (P : Par) (two cv : Bool) (d m R : Nat) : Design := fun _ _ o => coreS o P (hQuad P two cv d m R) (fun _ => 0) (arch o P _)
def dQuadV (P : Par) (two cv : Bool) (d m R : Nat) (em : Bool) : Design := fun _ _ o => coreV o P em (hQuad P two cv d m R) (fun _ => 0) (arch o P _)
section
variable [S : Src] {Z : Par} [Emp Z] {two cv em : Bool} {Kc d m : Nat}
instance : Mp (Ch Term) fun t => Ch t.W := ⟨fun t x => ⟨mp t x.base, mp t x.last, mp t x.cur⟩⟩
instance {Z two cv d m Kc} : Mp ((hQuad Z two cv d m Kc).S Term) fun t => (hQuad Z two cv d m Kc).S t.W := inferInstanceAs (Mp (ChainCircuits.Win Term × Ch Term) fun t => ChainCircuits.Win t.W × Ch t.W)
theorem ProgramTerms.List.takeWhile {l : List Term} {f : Term → Bool} {f' : ∀ t : Tgt, t.W → Bool} (h : ∀ x, MachineLibrary.R (f x) fun t => f' t (mp t x)) : MachineLibrary.R (l.takeWhile f) fun t => (mp t l).takeWhile (f' t) := by ind l
theorem ProgramTerms.Except.map {α γ β δ} [Mp α β] [Mp γ δ] {x : Except Ck α} {f : α → γ} {f' : ∀ t : Tgt, β t → δ t} (h : ∀ x, MachineLibrary.R (f x) fun t => f' t (mp t x)) :
    MachineLibrary.R (x.map f) fun t => (mp t x).map (f' t) := by cases x; exact .all fun _ => rfl; exact (h _).mono fun _ e => congrArg _root_.Except.ok e
theorem ProgramTerms.LedgerRules.ChainCircuits.Row.w {r i} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Row.w (val S.o) r i) fun t => _root_.LedgerRules.ChainCircuits.Row.w (val t.o) (mp t r) i := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Row.n {r i} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Row.n (val S.o) r i) fun t => _root_.LedgerRules.ChainCircuits.Row.n (val t.o) (mp t r) i := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Row.b {r i} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Row.b (val S.o) r i) fun t => _root_.LedgerRules.ChainCircuits.Row.b (val t.o) (mp t r) i := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.rowQuad {c r} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.rowQuad (val S.o) Z cv d c r) fun t => _root_.LedgerRules.ChainCircuits.rowQuad (val t.o) Z cv d (mp t c) (mp t r) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.runsQuad {h l} : ∀ {a b c}, MachineLibrary.R (_root_.LedgerRules.ChainCircuits.runsQuad (val S.o) Z cv d h a b c l) fun t => _root_.LedgerRules.ChainCircuits.runsQuad (val t.o) Z cv d (mp t h) a (mp t b) (mp t c) (mp t l) := by ind l
theorem ProgramTerms.LedgerRules.ChainCircuits.innerQuad {h a b} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.innerQuad (val S.o) Z cv d h a b) fun t => _root_.LedgerRules.ChainCircuits.innerQuad (val t.o) Z cv d (mp t h) (mp t a) (mp t b) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.outerQuad {x a b} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.outerQuad (val S.o) two cv x a b) fun t => _root_.LedgerRules.ChainCircuits.outerQuad (val t.o) two cv x (mp t a) (mp t b) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.chkQuad {h x a b} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.chkQuad (val S.o) Z two cv d m h x a b) fun t => _root_.LedgerRules.ChainCircuits.chkQuad (val t.o) Z two cv d m (mp t h) x (mp t a) (mp t b) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.seqQuad {k i} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.seqQuad S.o k i) fun t => _root_.LedgerRules.ChainCircuits.seqQuad t.o (mp t k) i := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.nodeQuad {k l} : ∀ {p}, MachineLibrary.R (_root_.LedgerRules.ChainCircuits.nodeQuad S.o k l p) fun t => _root_.LedgerRules.ChainCircuits.nodeQuad t.o (mp t k) l p := by ind l
theorem ProgramTerms.LedgerRules.ChainCircuits.topQuad {k} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.topQuad S.o k) fun t => _root_.LedgerRules.ChainCircuits.topQuad t.o (mp t k) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.chQuad {fs : Nat → List Term} {fs' : ∀ t : Tgt, Nat → List t.W} (hf : ∀ x, MachineLibrary.R (fs x) fun t => fs' t (mp t x)) {n} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.chQuad S.o two fs n) fun t => _root_.LedgerRules.ChainCircuits.chQuad t.o two (fs' t) n := by
  induction n using Nat.strongRecOn with | _ n ih =>
  cases n with
  | zero => simp only [_root_.LedgerRules.ChainCircuits.chQuad]; par
  | succ w => have := ih (nxt two w) (by unfold nxt; split <;> omega); clear ih; simp only [_root_.LedgerRules.ChainCircuits.chQuad]; par
theorem ProgramTerms.LedgerRules.ChainCircuits.mkRowQuad {c ka w lw0 go ex ks i} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.mkRowQuad S.o d m c ka w lw0 go ex ks i) fun t => _root_.LedgerRules.ChainCircuits.mkRowQuad t.o d m (mp t c) (mp t ka) w lw0 go (mp t ex) (mp t ks) i := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.runQuad {fs : Nat → List Term} {fs' : ∀ t : Tgt, Nat → List t.W} (hf : ∀ x, MachineLibrary.R (fs x) fun t => fs' t (mp t x)) {ka b j n} : ∀ {go}, MachineLibrary.R (_root_.LedgerRules.ChainCircuits.runQuad S.o Z two cv d m fs ka b j go n) fun t => _root_.LedgerRules.ChainCircuits.runQuad t.o Z two cv d m (fs' t) (mp t ka) b j go n := by
  induction n using Nat.strongRecOn with | _ n ih =>
  intro go; cases n with
  | zero => simp only [_root_.LedgerRules.ChainCircuits.runQuad]; par
  | succ w => have := ih (nxt two w) (by unfold nxt; split <;> omega) (go := true); clear ih; simp only [_root_.LedgerRules.ChainCircuits.runQuad]; par
theorem ProgramTerms.LedgerRules.ChainCircuits.poolQuad {fs : Nat → List Term} {fs' : ∀ t : Tgt, Nat → List t.W} (hf : ∀ x, MachineLibrary.R (fs x) fun t => fs' t (mp t x)) {n l} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.poolQuad S.o Z two cv d m fs n l) fun t => _root_.LedgerRules.ChainCircuits.poolQuad t.o Z two cv d m (fs' t) n (mp t l) := by ind l
theorem ProgramTerms.LedgerRules.ChainCircuits.buildQuad {fs : Nat → List Term} {fs' : ∀ t : Tgt, Nat → List t.W} (hf : ∀ x, MachineLibrary.R (fs x) fun t => fs' t (mp t x)) {n l} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.buildQuad S.o Z two cv d m Kc fs n l) fun t => _root_.LedgerRules.ChainCircuits.buildQuad t.o Z two cv d m Kc (fs' t) n (mp t l) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Ch.step {c n s} : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Ch.step S.o Z two c n s) fun t => _root_.LedgerRules.ChainCircuits.Ch.step t.o Z two (mp t c) n (mp t s) := by unf; par
theorem ProgramTerms.LedgerRules.ChainCircuits.Pos.g0_2 {a3} {a4} {a5}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Pos.g0 (val S.o) Z (hQuad Z two cv d m Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Pos.g0 (val t.o) Z (hQuad Z two cv d m Kc) (mp t a3) a4 (mp t a5) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Pos.g0
theorem ProgramTerms.LedgerRules.ChainCircuits.Pos.g1_2 {a3} {a4} {a5}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Pos.g1 (val S.o) Z (hQuad Z two cv d m Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Pos.g1 (val t.o) Z (hQuad Z two cv d m Kc) (mp t a3) a4 (mp t a5) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Pos.g1
theorem ProgramTerms.LedgerRules.ChainCircuits.Pos.cks_2 {a3} {a4}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Pos.cks (val S.o) Z (hQuad Z two cv d m Kc) a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Pos.cks (val t.o) Z (hQuad Z two cv d m Kc) (mp t a3) (mp t a4) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Pos.cks
theorem ProgramTerms.LedgerRules.ChainCircuits.V_2 {a3} {a4}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.V (val S.o) Z (hQuad Z two cv d m Kc) a3 a4) fun t => _root_.LedgerRules.ChainCircuits.V (val t.o) Z (hQuad Z two cv d m Kc) (mp t a3) (mp t a4) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.V
theorem ProgramTerms.LedgerRules.ChainCircuits.R_2 {a4} {a5}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.R S.o Z (hQuad Z two cv d m Kc) box a4 a5) fun t => _root_.LedgerRules.ChainCircuits.R t.o Z (hQuad Z two cv d m Kc) box (mp t a4) (mp t a5) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.R
theorem ProgramTerms.LedgerRules.ChainCircuits.genesis_2   : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.genesis S.o Z (hQuad Z two cv d m Kc)) fun t => _root_.LedgerRules.ChainCircuits.genesis t.o Z (hQuad Z two cv d m Kc) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.genesis
theorem ProgramTerms.LedgerRules.ChainCircuits.St.sp_2 {a2 : St Term ((hQuad Z two cv d m Kc).S Term)}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.St.sp S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.St.sp t.o Z (mp t a2) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.St.sp
theorem ProgramTerms.LedgerRules.ChainCircuits.apply_2 {a3} {a4} {a5}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.apply S.o Z (hQuad Z two cv d m Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.apply t.o Z (hQuad Z two cv d m Kc) (mp t a3) (mp t a4) (mp t a5) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.apply
theorem ProgramTerms.LedgerRules.ChainCircuits.Plan.body_2 {a3} {a4} {a5} {a6}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Plan.body S.o Z (hQuad Z two cv d m Kc) a3 a4 a5 a6) fun t => _root_.LedgerRules.ChainCircuits.Plan.body t.o Z (hQuad Z two cv d m Kc) (mp t a3) a4 a5 (mp t a6) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Plan.body
theorem ProgramTerms.LedgerRules.ChainCircuits.Arch.push_2 {a3} {a4} {a5}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Arch.push S.o Z (hQuad Z two cv d m Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Arch.push t.o Z (hQuad Z two cv d m Kc) (mp t a3) (mp t a4) (mp t a5) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Arch.push
theorem ProgramTerms.LedgerRules.ChainCircuits.arch_2 {a3}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.arch S.o Z (hQuad Z two cv d m Kc) a3) fun t => _root_.LedgerRules.ChainCircuits.arch t.o Z (hQuad Z two cv d m Kc) (mp t a3) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.arch
theorem ProgramTerms.LedgerRules.ChainCircuits.Arch.find_2 {a2 : Arch Term ((hQuad Z two cv d m Kc).S Term)} {a3} {a4}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Arch.find S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Arch.find t.o Z (mp t a2) a3 (mp t a4) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Arch.find
theorem ProgramTerms.LedgerRules.ChainCircuits.Arch.lift_2 {a2 : Arch Term ((hQuad Z two cv d m Kc).S Term)} {a3} {a4}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Arch.lift S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Arch.lift t.o Z (mp t a2) a3 a4 := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Arch.lift
theorem ProgramTerms.LedgerRules.ChainCircuits.Arch.live_2 {a3 : Arch Term ((hQuad Z two cv d m Kc).S Term)} {a4}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Arch.live S.o Z (hQuad Z two cv d m Kc) a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Arch.live t.o Z (hQuad Z two cv d m Kc) (mp t a3) (mp t a4) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Arch.live
theorem ProgramTerms.LedgerRules.ChainCircuits.prove_2 {a3 : Arch Term ((hQuad Z two cv d m Kc).S Term)} {a5} {a6} {a7} {a8} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, MachineLibrary.R (fc x) fun t => fc' t (mp t x)) : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.prove S.o Z (hQuad Z two cv d m Kc) a3 fc a5 a6 a7 a8) fun t => _root_.LedgerRules.ChainCircuits.prove t.o Z (hQuad Z two cv d m Kc) (mp t a3) (fc' t) (mp t a5) (mp t a6) a7 a8 := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.prove
theorem ProgramTerms.LedgerRules.ChainCircuits.Arch.born_2 {a1 : Arch Term ((hQuad Z two cv d m Kc).S Term)} {a2}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Arch.born Z a1 a2) fun t => _root_.LedgerRules.ChainCircuits.Arch.born Z (mp t a1) (mp t a2) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Arch.born
theorem ProgramTerms.LedgerRules.ChainCircuits.Arch.store_2 {a3 : Arch Term ((hQuad Z two cv d m Kc).S Term)}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.Arch.store S.o Z (hQuad Z two cv d m Kc) a3) fun t => _root_.LedgerRules.ChainCircuits.Arch.store t.o Z (hQuad Z two cv d m Kc) (mp t a3) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.Arch.store
theorem ProgramTerms.LedgerRules.ChainCircuits.wants_2 {a3} {a4} {a5} {a6} {fc : Nat → Term} {fc' : ∀ t : Tgt, Nat → t.W} (hfc : ∀ x, MachineLibrary.R (fc x) fun t => fc' t (mp t x)) : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.wants S.o Z (hQuad Z two cv d m Kc) a3 a4 a5 a6 fc) fun t => _root_.LedgerRules.ChainCircuits.wants t.o Z (hQuad Z two cv d m Kc) (mp t a3) (mp t a4) a5 a6 (fc' t) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.wants
theorem ProgramTerms.LedgerRules.ChainCircuits.agg_2 {a2 : Arch Term ((hQuad Z two cv d m Kc).S Term)} {a3} {a4}  : MachineLibrary.R (_root_.LedgerRules.ChainCircuits.agg S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.agg t.o Z (mp t a2) a3 (mp t a4) := by unf; par
attribute [local irreducible] _root_.LedgerRules.ChainCircuits.agg
instance : CM (dQuadS Z two cv d m Kc Term S.o) fun t => dQuadS Z two cv d m Kc t.W t.o := ⟨mp (α := Note Term), mp (α := Body Term), mp (α := Pack Term), mp (α := Blk Term), mp (α := St Term ((hQuad Z two cv d m Kc).S Term)), mp (α := Fact Term), mp (α := Wit Term), mp (α := Term × LWit Term U Bool), mp (α := PK Term), mp (α := Plan Term), mp (α := SReq Term), mp (α := Unit), mp (α := Unit), mp (α := List (Nat × Term))⟩
instance lawsQuadS : Laws (dQuadS Z two cv d m Kc Term S.o) := by constructor <;> opn <;> first | infer_instance | par
instance : CM (dQuadV Z two cv d m Kc em Term S.o) fun t => dQuadV Z two cv d m Kc em t.W t.o := ⟨mp (α := Note Term), mp (α := Body Term), mp (α := Pack Term), mp (α := Blk Term), mp (α := St Term ((hQuad Z two cv d m Kc).S Term)), mp (α := Fact Term), mp (α := Wit Term), mp (α := Term × LWit Term U Bool), mp (α := PK Term), mp (α := Plan Term), mp (α := SReq Term), mp (α := Unit), mp (α := Unit), mp (α := List (Nat × Term))⟩
instance lawsQuadV : Laws (dQuadV Z two cv d m Kc em Term S.o) := by constructor <;> opn <;> first | infer_instance | par
instance {cap} : CM (node Z (hQuad Z two cv d m Kc) em cap Term S.o) fun t => node Z (hQuad Z two cv d m Kc) em cap t.W t.o := ⟨mp (α := Note Term), mp (α := Body Term), mp (α := Pack Term × List (Piece Term)), mp (α := Blk Term), mp (α := St Term ((hQuad Z two cv d m Kc).S Term)), mp (α := Fact Term), mp (α := Wit Term), mp (α := Term × LWit Term U Bool), mp (α := PK Term), mp (α := Plan Term), mp (α := SReq Term), mp (α := Unit), mp (α := Unit), mp (α := List (Nat × Term))⟩
instance lawsQuadN {cap} : Laws (node Z (hQuad Z two cv d m Kc) em cap Term S.o) := by constructor <;> opn <;> first | infer_instance | par
end
theorem progsQuad {Z : Par} (hv : Z.vt = .empty) (two cv d m R) : Prog (dQuadS Z two cv d m R) ∧ (∀ em, Prog (dQuadV Z two cv d m R em)) ∧ ∀ em cap, Prog (node Z (hQuad Z two cv d m R) em cap) :=
  have : Emp Z := ⟨hv⟩; ⟨fun _ => ⟨_, lawsQuadS⟩, fun _ _ => ⟨_, lawsQuadV⟩, fun _ _ _ => ⟨_, lawsQuadN⟩⟩
#print axioms progsQuad
end LedgerRules.Law.MachineLibrary
