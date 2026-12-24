import LedgerRules.TwinPassivePlays
import LedgerRules.SlotNaturality
import LedgerRules.SlotArchiveTwins
import LedgerRules.PaymentKeyStatements
/-! Twins for the core: passive plays of the same requests under any two orders. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.OrderedCore
open LedgerRules.PassiveSlot
open List LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {P : Par} {Hs : Hist} {Ok : OrdC}
def OkK (o : Ops W) (P : Par) (Hs : Hist) (ch : List (Blk W)) : Prop :=
  (∃ s, Chain o P (nrm P Hs) ch s) ∧ ViewQ (· ≠ zero o) (views o P ch)
theorem ar_of {ch ch'} (a : OkK o P Hs ch) (b : OkK (reO o l) P Hs ch') (r : BR ch ch') : AR (arch o P (nrm P Hs) ch) (arch (reO o l) P (nrm P Hs) ch') := by
  obtain ⟨⟨_, a⟩, _⟩ := a; obtain ⟨⟨_, b⟩, _⟩ := b
  refine ⟨?_, ?_⟩
  · rw [a.arch.2.2, b.arch.2.2]; exact r.rev.map fun _ _ _ _ p => by have := p.flatMap_right Body.leaves; simp only [flatMap_map] at this; exact this
  · rw [a.arch.2.1, b.arch.2.1]; exact r.rev.map fun _ _ _ _ p => by
      have := p.flatMap_right fun y => y.pairs.map fun g => (y.x.toNat, g); simp only [flatMap_map] at this; exact this
theorem at_lo {A A' : Arch W ((H1 P Hs).S W)} (h : AR A A') {ch ch' : List (Blk W)} (n : ch'.length = ch.length) (ks) :
    let x := coreAt o (emp P) (H1 P Hs) (fun _ => 0) fun _ => A; let y := coreAt (reO o l) (emp P) (H1 P Hs) (fun _ => 0) fun _ => A'
    (∀ b b', y.accept ks () ch' b' = x.accept ks () ch b) ∧ y.part ks () ch' = x.part ks () ch ∧ y.ask ks () ch' = x.ask ks () ch := by
  have e : ∀ z, A'.leaves.any (·.contains z) = A.leaves.any (·.contains z) := fun z => by
    have := congrArg (any · id) (h.has z); simp only [any_map] at this; exact this
  dsimp only [coreAt]; unfold accept; simp only [e]; rw [ar_live h, h.born, n]
  exact ⟨fun _ _ => by krfl, by krfl, by krfl⟩
variable (hn : Safe.NumInj o ∧ BLo (emp P) Hs Ok ∧ Ok o ∧ Ok (reO o l)) (hP : (emp P).Ok) (hl : PLaw (emp P) Hs Ok) (t0 : StrictTotal o.lt) (t : StrictTotal l)
include hn hP hl t0 t
theorem proveRel {ch ch'} (a : OkK o (emp P) Hs ch) (b : OkK (reO o l) (emp P) Hs ch') (r : BR ch ch') (nk p fee n) :
    OR (fun z z' => z'.1.map (·.1) = z.1.map (·.1) ∧ F2 (SRStep o l P Hs) z.2 z'.2) (prove o (emp P) (H1 P Hs) (arch o (emp P) (H1 P Hs) ch) nk p [] fee n)
    (prove (reO o l) (emp P) (H1 P Hs) (arch (reO o l) (emp P) (H1 P Hs) ch') nk p [] fee n) := by
  have A := archOk hP (hl.sound o (Safe.ord_of t0) hn.1) ch
  have A' := archOk hP (hl.sound (reO o l) (Safe.ord_of t) hn.1) ch'
  have ar := ar_of a b r
  obtain ⟨⟨_, a⟩, z⟩ := a; obtain ⟨⟨_, b⟩, z'⟩ := b; rw [← a.arch.2.1] at z; rw [← b.arch.2.1] at z'
  exact .of (fun _ e => prove_lo hP (Safe.ord_of t0) (Safe.ord_of t) hn.1 hl A A' ar z hn.2.1 hn.2.2.2 (arch_wide hP _) e) fun _ e =>
    let ⟨_, q, _⟩ := prove_lo (o := reO o l) (l := o.lt) hP (Safe.ord_of t) (Safe.ord_of t0) hn.1 hl A' A ar.symm z' hn.2.1 hn.2.2.1 (arch_wide hP _) e; Option.isSome_iff_exists.2 ⟨_, q⟩
theorem job3 {ch ch'} (a : OkK o (emp P) Hs ch) (b : OkK (reO o l) (emp P) Hs ch') (r : BR ch ch') (ks) :
    (designH (emp P) Hs W (reO o l)).job ks ch' = (designH (emp P) Hs W o).job ks ch := by
  funext p _ fee d
  have := proveRel hn hP hl t0 t a b r (fun j => (ks (0, j)).nk) p fee (ch.length - d)
  dsimp only [designH, core, coreAt]; rw [r.len]
  generalize prove o _ _ _ _ p [] fee _ = x at this; generalize prove (reO o l) _ _ _ _ p [] fee _ = y at this
  cases this with
  | none => rfl
  | some r => exact congrArg (fun s => (Doc.list s, [])) (r.2.map_eq fun _ _ _ _ q => by
      rcases q with ⟨_, _, _, _, rfl, rfl, _, _, e⟩ | ⟨_, _, rfl, rfl⟩; exact e; rfl)
theorem blind2_K : Blind2 (self (designH (emp P) Hs W o)) (altK o l (emp P) Hs) (OkK o (emp P) Hs) (OkK (reO o l) (emp P) Hs) where
  law := ⟨core_post o _ _ _ _, alt_eq o l P Hs ▸ core_post (reO o l) _ _ _ _⟩
  same a b r := ⟨fun ks _ _ => at_lo (ar_of a b r) (F2.len r) ks, job3 hn hP hl t0 t a b r⟩
  prove {ch ch'} a b r ks _ _ p _ _ _ fee d _ := by
    have := proveRel hn hP hl t0 t a b r (fun j => (ks (0, j)).nk) p fee (ch.length - d)
    conv at this => arg 3; rw [← F2.len r]
    exact this.map fun _ _ _ _ r => ⟨r.1, r.2.imp fun _ _ _ _ q => by
      rcases q with ⟨_, _, _, _, a, b, x, y, _⟩ | ⟨_, _, a, b⟩
      · exact ⟨_, _, _, _, a, b, y.trans x.symm⟩
      · exact ⟨_, _, _, _, a, b.trans a, rfl⟩⟩
  claims _ := rfl
  serve _ _ _ := rfl
  agg p e e' := by
    obtain ⟨y, u, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨y', u', rfl⟩ := Option.map_eq_some_iff.1 e'
    exact (((sortOn_perm ..).map _).trans (agg_lo p u u')).trans ((sortOn_perm ..).map _).symm
  apply := ⟨fun e => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl, fun e => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl⟩
  blk _ ks := ⟨((sortOn_perm ..).flatten.map _).trans (.of_eq map_flatten), ((sortOn_perm ..).flatten.map _).trans (.of_eq map_flatten)⟩
  tag _ _ _ _ _ := rfl
omit hn hP hl t0 t
theorem fineCell_K {lt accts roles} (hP : (emp P).Ok) (hl : PLaw (emp P) Hs Ok) (t : StrictTotal lt) (ms w)
    (r : run (symEnv accts roles lt) (World.start (designH (emp P) Hs Term (symOps lt))) ms = some w) :
    FineReach (symEnv accts roles lt) (OkK (symOps lt) (emp P) Hs) w := by
  have i := run_inv r; have f := fine_K (l := lt) (Q := fun _ => True) hP hl t ms w r
  refine ⟨fun n m => ⟨⟨_, f.ok n m⟩, fun g u => ?_⟩, f.pl, f.tn, fun j x _ ch _ fee _ _ z hx e g m => ?_⟩
  · have c : ∀ {D}, Safe.Cx (symOps lt) (emp P) D := ⟨nc_sym lt _, numInj_sym lt, hP⟩
    obtain ⟨Z, _, H, _⟩ := Safe.node_ok (N := .plain (hl.sound (symOps lt) (Safe.ord_of t) (numInj_sym lt)) rfl) c (Subset.refl _) i m
    have : ∀ d ∈ dated g, d.2 ≠ zero (symOps lt) := fun d q => let ⟨z, mz, _, ma, e⟩ := H.shown c (mem_flatMap.2 ⟨g, u, q⟩); (H.body z mz).1.word_nz c ma e
    exact ⟨this _ (.head _), this _ (.tail _ (.head _))⟩
  · obtain ⟨⟨k, st⟩, pv, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨an, ws, _, hw, _, rfl, rfl⟩ := prove_inv _ _ _ pv
    obtain ⟨_, _, _, _, _, _, _, _, B⟩ := plan_built hP i hx
    obtain ⟨y, my, rfl⟩ := mem_map.1 ((Perm.of_eq (B.ok.facts (Hs := H1 P Hs) hP hw _ fee _ _)).subset m)
    exact ⟨y.2, mem_map_of_mem my⟩
end LedgerRules.Criterion.TwoOrders.OrderedCore
