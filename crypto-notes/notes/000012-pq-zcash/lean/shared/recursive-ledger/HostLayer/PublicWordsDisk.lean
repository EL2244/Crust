import HostLayer.OneDesignNode
import LedgerRules.AllGames
/-! The node nodeHE with the host disk of public words and pointers: all 30 games MET, stolen disks in every play. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Criterion LedgerRules.SortingForm List
section
variable [SvOrd] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {em : Bool} (full : Bool)
variable (o P) in
def stepsHE (p : Plan W) (st : List (Stp W)) : List (Step (FactW W) (WitW W) (OpB W)) :=
  (st.filter noS).map stepB ++ ((Plan.links o P (p.fin o P)).flatMap (rowsB o)).map fun z => .own z.1 z.2
def Cached.he (X : Cached (nodeS P Hs em W o)) : Cached (nodeHE P Hs em full W o) :=
  ⟨X.D, X.d0, X.doc, X.accept, X.part, fun k d ch p ss _ fee dp co => (X.prove k d ch (Plan.fin o P p) ss [] fee dp co).map fun r => (r.1, stepsHE o P p r.2.1, r.2.2),
    X.ask, fun k d ch _ => X.absorb k d ch []⟩
theorem valid_HE {ch s} (v : Valid (nodeHE P Hs em full W o) ch s) : Valid (nodeS P Hs em W o) ch s := by
  induction v with
  | nil => exact .nil
  | cons _ e i => obtain ⟨y, a, q⟩ := Option.map_eq_some_iff.1 e; cases q; exact .cons (x := y.2) i a
theorem map_via {A B C D D' : Type} (f : B → C) {a : Option (A × B × D)} {b : Option (A × B × D')} (h : a.map (fun r => (r.1, r.2.1)) = b.map fun r => (r.1, r.2.1)) :
    (a.map fun r => (r.1, f r.2.1, r.2.2)).map (fun r => (r.1, r.2.1)) = (b.map fun r => (r.1, f r.2.1, r.2.2)).map fun r => (r.1, r.2.1) := by
  cases a <;> cases b <;> simp_all
theorem Cached.Law.he {X : Cached (nodeS P Hs em W o)} {I} (L : X.Law false I) : (X.he full).Law false I := have u := @valid_HE _ W _ o P Hs em full
  ⟨L.unit, L.bare, L.inv0, fun b x i v => L.accept b x i (u v), fun b x i v => L.acceptAny b x i (u v), fun q co i v => L.part q co i (u v),
    fun p sg _ fee dp co i v => have g := L.prove (Plan.fin o P p) sg [] fee dp co i (u v)
      ⟨map_via (stepsHE o P p) g.1, fun _ m => by obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 m; exact g.2 y a⟩,
    fun x pol e co i v => L.ask x pol e co i (u v), fun _ i v => L.absorb [] i (u v)⟩
theorem cover_HE (hP : P.Ok) : Cover (nodeHE P Hs em full W o) := fun p0 ps od (pl : Plan W) j ks ch sg fee dp co r e => by
  obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨y, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨an, ws, _, hw, _, ek, es⟩ := prove_inv o P Hs (k := y.1) (st := y.2) e2
  have l := mapM_len hw
  obtain ⟨lo, l1, l2, l3⟩ : pl.q.lo = 0 ∧ pl.q.hd.As.length = pl.q.cells.length ∧ ws.length = pl.q.cells.length ∧ pl.q.cells.length < 2 ^ 64 := by
    obtain ⟨p, e3, rfl⟩ := Option.map_eq_some_iff.1 (LedgerRules.ite_some j).2
    obtain ⟨_, _, e3⟩ := bind_some e3; obtain ⟨_, _, e3⟩ := bind_some e3
    cases e3; simp [Plan.shut, Plan.fin, Plan.withMemo, mkCells_len] at l ⊢
    exact ⟨l, by rw [Safe.chunks_len]; exact Nat.lt_of_le_of_lt (cells_le hP.C.1 _).1 (UInt64.toNat_lt _)⟩
  refine ⟨fun s m => (mem_append.1 m).elim (fun m => ?_) fun m => let ⟨_, _, q⟩ := mem_map.1 m; ⟨_, _, q.symm⟩, fun f m => ?_⟩
  · obtain ⟨s, m9, rfl⟩ := mem_map.1 m
    obtain ⟨_, _, rfl⟩ := mem_map.1 ((Perm.of_eq es).subset (mem_filter.1 m9).1); exact ⟨_, _, rfl⟩
  replace m : f ∈ (if Pack.door o P em y.1 then Pack.factsB o P y.1 else [.k (noFact o P)]) := m
  rw [ek, if_pos (Variants.door_one _)] at m
  obtain ⟨_, u, q⟩ := mem_flatMap.1 m
  cases mem_singleton.1 u
  obtain ⟨g, mg, q⟩ := mem_flatMap.1 q
  obtain ⟨i, lt, rfl | rfl⟩ := (Variants.CoreGames.StampAggGame.fact_iff hP).1 mg <;> replace lt : i < pl.q.cells.length := l1 ▸ lt
  · cases mem_singleton.1 q
    exact ⟨_, mem_append_left _ (mem_map.2 ⟨_, mem_filter.2 ⟨(Perm.of_eq es).symm.subset (mem_map_of_mem
      ((mem_tabOf o P).2 ⟨i, _, getElem?_eq_getElem (l2 ▸ lt), .inl rfl⟩)), rfl⟩, rfl⟩)⟩
  · have cc := Variants.CoreGames.fin_cc (o := o) (P := P) pl
    replace lo : (pl.fin o P).q.lo = 0 := lo
    replace lt : i < (pl.fin o P).q.cells.length := lt
    replace l1 : (pl.fin o P).q.hd.As.length = (pl.fin o P).q.cells.length := l1
    replace l3 : (pl.fin o P).q.cells.length < 2 ^ 64 := l3
    suffices h : f ∈ (((pl.fin o P).links o P).flatMap (rowsB o)).map (·.1) from
      let ⟨z, a, b⟩ := mem_map.1 h; ⟨z.2, mem_append_right _ (mem_map.2 ⟨z, a, b ▸ rfl⟩)⟩
    clear e e2 hw es ek l e1 m mg
    generalize pl.fin o P = p at *
    have lf : (p.links o P).map (·.1) = (range p.q.cells.length).map (p.q.hd.spub o P) := by
      have : (p.q.cells.zip (p.q.cells.take 1 ++ p.q.cells)).length = p.q.cells.length := by simp
      rw [← this, range_eq_range', ← zipIdx_map_snd, Plan.links, map_map, map_map]
      exact map_congr_left fun _ _ => by simp [lo]
    obtain ⟨z, ez, e1⟩ := Option.map_eq_some_iff.1 (getElem?_map.symm.trans ((congrArg (·[i]?) lf).trans (by rw [getElem?_map, getElem?_range lt]; rfl)))
    have v : p.q.hd.cc.getD (UInt64.ofNat i).toNat (zero o) = ccw o z := by
      rw [cc, show (UInt64.ofNat i).toNat = i by simp; omega, Plan.cc, getD_eq_getElem?_getD, getElem?_map, getElem?_range (l1 ▸ lt)]
      simp [ez]
    have q : f ∈ (rowsB o z).map (·.1) := by simp only [expB, rowsB, body_hd, e1, Hd.spub, v] at q ⊢; exact q
    exact map_subset _ (fun _ m => mem_flatMap.2 ⟨z, mem_of_getElem? ez, m⟩) q
theorem dutyHE {E : Env W} {Q} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : ChainCircuits.Sound o P Hs) : Duty (nodeHE P Hs em full W o) E Q :=
  X.SignedPlans.dutyB (dutyDL k pl vp hP law) (Variants.WideSignerGames.dutyW k pl vp hP law) k.good.zero fun _ a => ⟨Variants.CoreGames.ccQ k.good vp a,
    fun c m => k.good.h2 (dq_plan.1 a).2.2.1.2 (dq_cell.1 ((dq_plan.1 a).2.1.req.2 c m)).2.2.1.1⟩
def HE2 (P Hs) : Fam (nodeHE P Hs true true) := fun W _ o => (L2 P Hs true W o).he true
theorem he_law (ok : P.Ok) : (HE2 P Hs).Law false := fun W _ o => let ⟨_, L⟩ := l2_law (Hs := Hs) (em := true) ok W o; ⟨_, L.he true⟩
end
variable (s : Sw) (mde : Mode)
abbrev H1 := (HE2 s.par (S1 s)).design
abbrev Ht := (@HE2 endOrd s.par (Sb s).ended).design
theorem he_disk : ∀ D ∈ [H1 s, Ht s], HasDisk D := fun D m => hasDisk_of <| by
  refine all_eq_true.1 ?_ D m
  clear m; obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> kernel_rfl
/-- MET: all 30 games, both modes, every order of words, hGap and hQuad (16,384 rows, read with ends) -/
theorem he_met (g) : Met (H1 s) mde g ∧ Met (Ht s) mde g :=
  have a := fun g => (meets_on _ (he_law s.ok.ok) (fun _ _ _ => cover_HE true s.ok.ok) (fun lt _ _ t => dutyHE true knows_sym (hGap_pub ..) (virtPub_empty s.ok.vt) s.ok.ok
    (hGap_sound _ _ s.ok.ok _ (ord_of t) (numInj_sym lt) s.ok.lag)) ((solo_iff).2 (Variants.CoreGames.std_games s mde g).1)).all.meets
  have b := fun g => letI := endOrd; (meets_on _ (he_law s.ok.ok) (fun _ _ _ => cover_HE true s.ok.ok) (fun lt _ _ t => dutyHE true knows_sym (hQuad_pub ..).ended (virtPub_empty s.ok.vt) s.ok.ok
    (Nd.duties_end (s.quadOk false _) t).choose.toSound) ((solo_iff).2 (Variants.CoreGames.std_games s mde g).2)).all.meets
  have p := Variants.CoreGames.met_B s mde .key nofun
  ⟨met_of p.1.1 (a g) (he_disk s _ (.head _)) fun _ => a _, met_of p.2.1 (b g) (he_disk s _ (.tail _ (.head _))) fun _ => b _⟩
/-- class I in the MeetsAll form (hGap) -/
theorem he_any (g : Game) (h : g.classI = true) : MeetsAll (H1 s) mde g 0 (2 ^ 256) 1 fun W _ o E ms =>
    (Variants.CoreGames.finder s.par s.two true true s.rows W o E (ms.map reM)).map fun a => .h a.1 a.2 :=
  meets_theft _ (he_law s.ok.ok) (fun _ _ _ => rfl) h (Variants.CoreGames.class_B (by obtain ⟨_ | _, _, _, _⟩ := s <;> exact (by decide : 4095 < 32768)) s.ok.ok s.ok.toLive s.ok.lag g h)
theorem he_laws (W) [DecidableEq W] (o) : (Wire (H1 s W o) ∧ PostLaw (H1 s W o)) ∧ Wire (Ht s W o) ∧ PostLaw (Ht s W o) :=
  ⟨⟨wire_c (Variants.CoreGames.laws_B (Hs := S1 s) (cv := false) (d := 0) (m := 0)).1 (doc_inj nid2_inj), fun _ _ _ => X.SignedPlans.post_B⟩,
   letI := endOrd; wire_c (Variants.CoreGames.laws_B (Hs := S1 s)).2.1 (doc_inj nid2_inj), fun _ _ _ => X.SignedPlans.post_B⟩
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.he_met
#print axioms LedgerRules.HostCore.he_any
#print axioms LedgerRules.HostCore.he_laws
