import LedgerRules.SessionHistories
import LedgerRules.SessionLedgerFit
/-! The session on the core's chain with slot hQuad: end statements. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ReadSession
open LedgerRules.ChainCircuits List
variable {N : Type} [DecidableEq N] {o : Ops W4} {P : Par} {cv : Bool} {d m M M' : Nat} {k : Keys N} {c c' : List Bk} {be be' : Bool} {pd pd' : Nat × Nat}
variable (o P d k c) in
/-- no collision or preimage of 0 among the chain's calls and those of the kept evidence, a list for each hash; Disc's finds are receipts -/
structure Clean (F : List (Fact N (Body W4) Ev)) : Prop where
  core : Safe.NC o.H (zero o) (chainC1 o P c ++ F.flatMap (factC1 o P k))
  file : Safe.NC o.H (zero o) (chainC2 o P c ++ F.flatMap (factC2 o d))
  disc : ∀ n t x, .found n t x ∈ F → (worldK o P k c).Rc n t
/-- growth or a reorg of any depth, Sync or send -/
theorem moveK {j F} (h : c.take j = c'.take j) (fk : pd'.2 ≤ j)
    (ne : ∀ t (B B' : Bk), j ≤ t → c[t]? = some B → c'[t]? = some B' → B.id ≠ B'.id) (a : ∀ f ∈ F, (envK o P cv d m M k c be pd).ok f = true) :
    Move (envK o P cv d m M k c be pd) (worldK o P k c) (envK o P cv d m M' k c' be' pd') (worldK o P k c') j F := by
  refine ⟨rfl, fun n _ l => iff_iff_implies_and_implies.1 (world_agree (o := o) (P := P) h l n ⟨⟨0, [], 0, 0, 0, 0, .z, []⟩, 0, [], 0, .z⟩).1.symm, fun n _ y l => (world_agree h l n y).2.2.1,
    fk, fun _ _ _ q u => ?_, fun _ _ _ q l => ?_⟩ <;> have a := a _ q
  · obtain ⟨_, x, y⟩ := hd_any.1 a; obtain ⟨_, x', y'⟩ := hd_any.1 u
    exact Nat.lt_of_not_le fun l => ne _ _ _ l x x' ((of_decide_eq_true y).1.symm.trans (of_decide_eq_true y').1)
  · obtain ⟨_, x, y⟩ := hd_any.1 a; exact hd_any.2 ⟨_, at_eq h l ▸ x, y⟩
variable (hP : P.Ok) (ho : Gap.Ord o.lt) (sp : Split o P cv) (ft : Fit o P d c) (hn : Safe.NumInj o)
include hP ho sp ft hn
theorem allT {F} (a : ∀ f ∈ F, (envK o P cv d m M k c be pd).ok f = true) (cl : Clean o P d k c F) :
    AllT (envK o P cv d m M k c be pd) (worldK o P k c) F := fun f q =>
  ok_true hP ho sp ft hn cl.core cl.file (append_subset.2 ⟨subset_append_left .., fun _ u => mem_append_right _ (mem_flatMap.2 ⟨f, q, u⟩)⟩)
    (append_subset.2 ⟨subset_append_left .., fun _ u => mem_append_right _ (mem_flatMap.2 ⟨f, q, u⟩)⟩) (fun _ _ _ e => cl.disc _ _ _ (e ▸ q)) (a f q)
variable (l : Led o P k c)
include l
/-- the safety statement: any servers, any cache -/
theorem safeK (S s) : let v := envK o P cv d m M k c be pd; Clean o P d k c (session v S s).F → Safe v (worldK o P k c) s (session v S s) :=
  fun cl => have := session_safe rfl (worldK_ok l) S s; this.2 (allT hP ho sp ft hn this.1 cl)
/-- the scan statement: after any history in which Disc was complete, true servers give Scan -/
theorem scanK {v0 w0 s j S} (r : Reach True v0 w0 s) : let v := envK o P cv d m M k c be pd; let w := worldK o P k c
    Move v0 w0 v w j s.F → S.True v w → Clean o P d k c (load v s).F → ∀ n t, (n, t) ∈ creds (session v S s).F ↔ Scan v w w.Rc n t :=
  fun mv tr cl n t => have := reach_scan r mv (worldK_ok l) rfl tr (allT hP ho sp ft hn (load_F rfl).2.1 cl) n t
    ⟨this.2, fun h => this.1 (h.bind fun _ _ q => .root (.inl q))⟩
/-- and the cached rows of unmarked notes pass the slot's check at any index whose files are out -/
theorem readyK {s S R x} {ps : Ps W4} (nt : Nat → N) (hx : x < 2^62) (lp : ps.length = P.C) (hm : P.C ≤ m) (le : nReads false x ps ≤ R) :
    let v := envK o P cv d m M k c be pd; let z := session v S s; let rs := feed o cv d m R (fun j => getK z.F (nt j)) x ps
    S.True v (worldK o P k c) → Clean o P d k c (load v s).F → (∀ e, e < x → v.out e = true) →
    (∀ y ∈ ps.zipIdx, y.1.1 = true → y.1.2.1 = k.mk' (nt y.2) ∧ marked v z.F (nt y.2) = false ∧ ∃ t, (nt y.2, t) ∈ creds z.F ∧ t / P.E ≤ y.1.2.2.toNat) →
    rs.map Row.shape = (hQuad P false cv d m R).shape ∧ P.ok (chkQuad (val o) P false cv d m (chQuad o false (filesK o P c) x) (.ofNat x) ps rs) = true :=
  fun tr cl out h => rows_feed hP (session_safe rfl (worldK_ok l) S s).1 hx nt lp hm le fun y my a =>
    let ⟨p, q, t, u, b⟩ := h y my a
    ⟨p, fun e i j => (((session_scan rfl (worldK_ok l) tr (allT hP ho sp ft hn (load_F rfl).2.1 cl)).2.2 _ t u).2 e (Nat.le_trans b i) (out e j)).resolve_left
      (by rw [q]; nofun)⟩
end LedgerRules.ReadSession
#print axioms LedgerRules.ReadSession.safeK
#print axioms LedgerRules.ReadSession.scanK
#print axioms LedgerRules.ReadSession.readyK
