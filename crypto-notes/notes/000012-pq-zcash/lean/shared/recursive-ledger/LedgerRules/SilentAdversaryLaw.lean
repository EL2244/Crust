import LedgerRules.StrangerStepsOpen
import LedgerRules.WordCoding
import LedgerRules.DesignEndTheorems
/-! Parts of the end theorem on the byte machine for adversaries that write nothing (dutyP, AdvB, open_N); QuietSlotMachine states it. Boxes ideal. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Law
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TypedClosure LedgerRules.Criterion LedgerRules.Criterion.TwoOrders.BlindTight LedgerRules.Criterion.UnseenMerges LedgerRules.Priv LedgerRules.Sort LedgerRules.Priv.TallyMatch List Classical MachineLibrary
theorem MachineLibrary.dutyP {W} [DecidableEq W] {o : Ops W} {P two R em E} {Q : W → Prop} (z : Q (zero o)) (s : Duty (designS P two R W o) E Q) (cap) : Duty (designN P two R em cap W o) E Q :=
  have pc : ∀ {y : Piece W}, DQ Q y.doc ↔ Q y.word ∧ AllQ Q y.live ∧ AllQ Q y.dead := fun {y} => by
    show DQ Q (.list [.w y.word, .n y.rank, .n y.anc, .ws y.live, .ws y.dead]) ↔ _; simp
  have id : ∀ k : Pack W, DQ Q (dPackS o P k) → AllQ Q (Doc.sortOn o.lt .w ((k.map (·.1)).map (·.m o P))) := fun k h x m => by
    obtain ⟨_, u, rfl⟩ := mem_map.1 (mem_sortOn.1 m); obtain ⟨y, v, rfl⟩ := mem_map.1 u; exact (dq_S.1 h y v).1.1
  have fs : ∀ {l}, ClPacks (c := designN P two R em cap W o) Q l → ClPacks (c := designS P two R W o) Q (l.map (·.1)) := fun h =>
    forall_mem_map.2 fun k m => (dq_cons.1 (h k m)).1
  { s with
    prove := fun p dk ch x ss hs f d t z a b k g h e0 => by
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
      have := s.prove p dk ch x ss _ f d t _ a b k g (fs h) e
      exact ⟨dq_cons.2 ⟨this.1, dq_dl.2 (forall_mem_singleton.2 (pc.2 ⟨s.coin .., id _ this.1, nofun⟩))⟩, fun s m => by have := this.2.1 s m; cases s <;> exact this, this.2.2⟩
    claims := fun k h => (dutyV (em := em) z s).claims _ (dq_cons.1 h).1
    agg := fun ch op l t z h k e0 => by
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
      have := s.agg ch op _ t _ h (fs k) e
      refine dq_cons.2 ⟨this, dq_dl.2 fun x m => ?_⟩
      rcases ite_mem m with m | m
      · exact mem_singleton.1 m ▸ pc.2 ⟨s.coin .., id _ this, nofun⟩
      · obtain ⟨u, v, rfl⟩ := mem_map.1 (mem_sortOn.1 m)
        obtain ⟨w, a, b⟩ := mem_flatMap.1 (mem_filter.1 v).1
        have := pc.1 (dq_dl.1 (dq_cons.1 (k w ((ite_mem a).elim (fun a => a) mem_of_mem_take))).2 u b)
        exact pc.2 ⟨this.1, fun x m => this.2.1 x (mem_filter.1 m).1, fun x m => (mem_append.1 (mem_sortOn.1 m)).elim (this.2.2 x) fun m => this.2.1 x (mem_filter.1 m).1⟩
    mkBlk := fun ch l h k => s.mkBlk _ _ h (fs k)
    serve := fun _ _ _ _ _ _ e => nomatch e }
section
variable {W G A : Type} [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] {a : Nat}
/-- Pr left ≤ Pr right + k / |W| on the byte machine, for every test on bytes seen and leak -/
def Exp.AdvB (X : Exp W A) (w' : A → Ev × Nat) (L : Leak) (e : Code W G a) (b : BAdv W A) (n : Nat) (U : Finset Term) (k : Nat) : Prop :=
  ∀ T : List A × Doc W → Doc Nat → Prop, (∀ o a b, LeakEq a b → T o a → T o b) → (Finset.univ.filter fun z => X.winB e b n L U T z).card * Fintype.card W ≤
    (Finset.univ.filter fun z => (X.other w').winB e b n L U T z).card * Fintype.card W + k * Fintype.card (Om W G a U)
end
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {D : Design} {mde : Mode} {B : List Ev → Bool}
theorem MachineLibrary.open_N (d : Dials P two) {cap} (p : Play (designN P two R em cap) accts roles) (a : p.x.all aggE = true) : Open p := by
  rw [Open, ← reverse_reverse p.ms]; exact run_opn (fun _ _ r => ⟨fun _ _ _ => rfl, fun n m x => rs_own (store_ok d.ok d.vt d.lag p.ord
    ((run_clean (dutyP ((knows_sym (accts := accts) (roles := roles) (lt := p.lt)).good.num _) (duty_word d.ok d.vt d.lag p.ord) cap) r fun _ _ => trivial).nodes n m) x)⟩) p.ms.reverse (by rw [reverse_reverse]; exact p.ok) (all_reverse ▸ a)
end LedgerRules.Law
