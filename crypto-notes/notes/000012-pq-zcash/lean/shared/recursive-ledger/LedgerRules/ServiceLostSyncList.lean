import LedgerRules.ServiceTraceStart
import LedgerRules.NodeOrderWithEnds
import LedgerRules.ViewAllGames
import LedgerRules.SortingFormGames
import LedgerRules.TermOrder
/-! LOST: syncList, for cores like the recursive design's whose asks are private reads in every mode. Plan, join and press of a deposit run in the kernel at the standard dials;
    it is mined and credited, and lag + E empty blocks age it, by the games that are met; it is swept; no list session exists. -/
namespace LedgerRules.ChainCircuits.Boxed
open Safe List SortingForm
variable {P : Par} {Hs : Hist} {em : Bool} {cap : Option Nat} {mde : Mode}
def depositMoves {c : Core Term} : List (Move c) :=
  [.plan 0 0 0 { ins := [], outs := [(.acct (0, 1), 5, 0)], pub := -5, cap := 0, chg := .acct (0, 0), ext := { coin := 1 } } 0, .join 0 [] [], .press 0 []]
abbrev env (lt : Term → Term → Bool) := symEnv [(0, 0), (0, 1)] [] lt
def ready (Y : X.Kind P Hs) (lt : Term → Term → Bool) (mde : Mode) : Bool :=
  (run (env lt) (World.start (X.coreX (Y Term (symOps lt)))) depositMoves).any (primed (env lt) mde fun p : Plan Term => p.q.hd.coin)
/-- a fair run reaches a list session, with the birth row, over a closed epoch -/
def Listed (D : Design) (mde : Mode) (lt : Term → Term → Bool) : Prop := ∃ ms w, run (env lt) (World.start (D Term (symOps lt))) ms = some w ∧ fair mde w = true ∧
  ∃ a m hi t, 0 < hi ∧ (session (env lt) w a m 0 0 hi true t 0).isSome = true
theorem Listed.no {D lt} (b : LedgerRules.Boxed (D Term (symOps lt))) : ¬ Listed D mde lt := fun ⟨_, _, _, _, _, _, _, _, l, h⟩ => by rw [session_none b l] at h; cases h
theorem run_X [Flo P Hs] {Y : X.Kind P Hs} {lt} (t : StrictTotal lt) (L : Variants.Lv (Y Term (symOps lt)))
    (hP : P.Ok) (pv : P.Live) (law : Law (symOps lt) P Hs) (du : ∀ ok, Decl law ok) (lg : P.lag + P.E + 2 < 2 ^ 24) (h : ready Y lt mde = true) :
    Meets Y.design mde .syncList → Listed Y.design mde lt := fun k => by
  have ev : EnvOk _ (env lt) := envOk_sym t
  let N : Slot _ P Hs := .plain law.toSound (by rw [pv.vt]; rfl)
  have lv := fun mde g (hg : g ∈ lively) ms w (r : run (env lt) (World.start _) ms = some w) => Variants.live_X (mde := mde) (N := N) L law (du _) pv.n pv.win ev
    ⟨nc_sym lt _, ev.num, hP⟩ r hg (fun _ => Variants.tmp_sym _ hP (run_inv r)) (Subset.refl _)
  obtain ⟨_, h⟩ := aged_start rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ ch _ _ _ _ _ z e => by
      obtain ⟨_, e, _⟩ := L.inv e
      obtain ⟨_, _, _, _, q, _⟩ := prove_mem e
      have u := congrArg (fun b : Blk Term => b.flatten.map Prod.fst) ((L.mk1 ch ch z.1).1.trans (congrArg ([·]) q))
      exact ⟨_, u, rfl⟩)
    (forall_mem_cons.2 ⟨lv _ _ (by decide), forall_mem_cons.2 ⟨fun _ _ r => X.no_win (N := N) L.like ⟨nc_sym lt _, ev.num, hP⟩ (Subset.refl _) (run_inv r) ev _ _ (by decide),
      forall_mem_singleton.2 (lv _ _ (by decide))⟩⟩) h
  obtain ⟨ms, w, r, f, z⟩ := list_run (fun ch => congrArg (fun b : Blk Term => b.flatten.map (·.1)) (L.mk0 ch).1) P.E_pos (show 1 + (P.lag + 1) + P.E < _ by omega)
    (lv _ _ (by decide)) (fun _ _ _ _ _ r f hn hy => Variants.swept (N := N) L law (du _) ev pv.n pv.win ⟨nc_sym lt _, ev.num, hP⟩ (run_inv r) f
      (subset_append_left _ _) hn hy (subset_append_right _ _)) h
  exact ⟨ms, w, r, f, z.resolve_left (Bool.eq_false_iff.1 ((solo_iff fun _ => rfl).2 k lt _ _ ms w t r))⟩
theorem many {W : Type} [DecidableEq W] {o : Ops W} {k n b lo hi co} (l : lo < hi) : 1 < (wants o P Hs k n b { lo, hi, mode := 0, birth := true } co).length := by
  simp [wants]; omega
theorem ord : StrictTotal Term.lt := ⟨Term.slt_irrefl, Term.slt_trans, fun a b => by
  cases h : a.slt b; cases g : b.slt a
  exacts [.inl (Term.slt_total a b h g), .inr (.inr g), .inr (.inl h)]⟩
/-- both views -/
theorem lost_views [Flo P Hs] {lt} (t : StrictTotal lt) (hP : P.Ok) (pv : P.Live) (law : Law (symOps lt) P Hs) (du : ∀ ok, Decl law ok) (lg : P.lag + P.E + 2 < 2 ^ 24)
    (h : (ready (Nd.kind P Hs em cap) lt mde && ready (Vw.kind P Hs em) lt mde) = true) :
    ¬ Meets (node P Hs em cap) mde .syncList ∧ ¬ Meets (nodeC P Hs em) mde .syncList := have h := Bool.and_eq_true_iff.1 h
  ⟨fun k => Listed.no (fun _ _ _ _ _ _ _ _ _ l e => by cases e; exact many l) (run_X (Y := Nd.kind P Hs em cap) t (Variants.lvV.prof cap) hP pv law du lg h.1 k),
   fun k => Listed.no (fun _ _ _ _ _ _ _ _ _ l e => by cases e; exact many l) (run_X (Y := Vw.kind P Hs em) t Variants.lvV hP pv law du lg h.2 k)⟩
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
/-- the 16 settings, both modes, tower and recursive view: hGap; hQuad at 16,384 rows, read with ends -/
theorem list_lostGap (s : Sw) (mde) : let H := hGap s.par s.two s.rows
    ¬ Meets (node s.par H true none) mde .syncList ∧ ¬ Meets (nodeC s.par H true) mde .syncList :=
  lost_views ord s.ok.ok s.ok.toLive (hGap_law _ _ s.ok.ok _ (ord_of ord) (numInj_sym _) s.ok.lag) (fun _ => (decl_hGap s.ok.ok s.ok.lag).any _)
    (by dials s <;> decide) (by dials s <;> cases mde <;> decide +kernel)
theorem list_lostQuad (s : Sw) (mde) : let H := (hQuad s.par s.two false 13 8 16384).ended
    ¬ Meets (node s.par H true none) mde .syncList ∧ ¬ Meets (nodeC s.par H true) mde .syncList :=
  let ⟨law, dl, _⟩ := Nd.duties_end (s.quadOk false 16384) ord
  lost_views ord s.ok.ok s.ok.toLive law dl (by dials s <;> decide) (by dials s <;> cases mde <;> decide +kernel)
/-- hQuad, under an order with ends -/
theorem list_lostQuad' (s : Sw) (mde) : let H := hQuad s.par s.two false 13 8 16384
    ¬ Meets (node s.par H true none) mde .syncList ∧ ¬ Meets (nodeC s.par H true) mde .syncList :=
  have h := s.quadOk false 16384; have ⟨hl, hm, hw, hr⟩ := hQuad_start h.start; have e := ended_ok ord; have ho : Gap.Ord (symOps _).lt := ord_of e.1
  lost_views e.1 h.ok h.live (hQuad_law _ h.ok hl 13 8 16384 ho (numInj_sym _) (split_plain _ _) hm hw)
    (fun _ => hQuad_declA h.ok hl ho _ _ hm hw e.2 hr fun _ _ _ => ⟨nofun, nofun⟩) (by clear h hl hm hw hr; dials s <;> decide) (by clear h hl hm hw hr; dials s <;> cases mde <;> decide +kernel)
end LedgerRules.ChainCircuits.Boxed
#print axioms LedgerRules.ChainCircuits.Boxed.list_lostQuad'
#print axioms LedgerRules.ChainCircuits.Boxed.list_lostGap
#print axioms LedgerRules.ChainCircuits.Boxed.list_lostQuad
