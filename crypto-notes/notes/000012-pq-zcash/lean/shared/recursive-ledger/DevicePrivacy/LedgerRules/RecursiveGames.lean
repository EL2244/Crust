import DevicePrivacy.LedgerRules.SafeNodeLemmas
import DevicePrivacy.LedgerRules.SafeAuthGames
import LedgerRules.SafeMeets
import LedgerRules.LiveLaw
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! The recursive design in the games: the integrity games are not won. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {N : Slot o P Hs} {D : List (Call W)}
  {E : Env W} {w : World (coreR o P Hs low)} {G : Ghost (coreR o P Hs low)} {n : Node (coreR o P Hs low)}
/-- the clear calls of a run: chains, devices, keys, named notes, Scan -/
def runB (N : SC o P Hs) (E : Env W) (w : World (coreR o P Hs low)) (G : Ghost (coreR o P Hs low)) : List (Call W) := w.nodes.flatMap (fun n => chainC N n.chain) ++ clearC E w G N ++
  w.credits.flatMap fun y => (DomainTagNumber.dig, [y.2.1.rcm, y.2.1.psi]) :: openC o (keys (coreR o P Hs low) E y.1.1 y.1) y.2.1

variable (c : Cx o P D) (k : runB N.sc E w G ++ (wits w).flatMap (witC N.sc) ⊆ D) (I : Inv E w G)
include c k I
/-- every node is a witnessed chain -/
theorem node_ok (m : n ∈ w.nodes) : ∃ Z pl, COk box N (SigOk E w) D (leaves o P n.chain) (views o P n.chain) Z ∧
    n.exec = Z.map (ex o P Hs low pl) ∧ Chain o P Hs n.chain n.st := by
  obtain ⟨i, ls, h⟩ := I.wch m
  simp only [runB, append_subset] at k
  exact wch_ok c h (fun _ q => k.1.1.1 (mem_flatMap.2 ⟨n, m, q⟩)) k.2
theorem leds : Leds w := fun _ m => let ⟨_, _, H, e, _⟩ := node_ok c k I m; e ▸ H.led c
theorem linked : Linked N D E w := fun n m x mx => by
  obtain ⟨Z, pl, H, e, _⟩ := node_ok c k I m
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (e ▸ mx)
  exact ⟨z, (H.body z mz).1, rfl, rfl, H.age z mz⟩
omit c I in
theorem credit_calls {y} (m : y ∈ w.credits) : (DomainTagNumber.dig, [y.2.1.rcm, y.2.1.psi]) ∈ D ∧ openC o (keys (coreR o P Hs low) E y.1.1 y.1) y.2.1 ⊆ D :=
  cons_subset.1 fun _ q => k (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩)))
/-- Scan is sound -/
theorem creditSound : CreditSound E w := fun y my n e => by
  obtain ⟨_, n', _, _, e', _, a, _⟩ := I.credit y my
  cases e.symm.trans e'
  obtain ⟨Z, pl, H, ex', ch⟩ := node_ok c k I (mem_of_getElem? e)
  have oc := (credit_calls k my).2
  change accept o P Hs (arch o P Hs n.chain) _ _ = true at a
  simp only [accept, Arch.live, c.ok.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem, all_eq_true,
    ch.arch.2.1, ch.arch.2.2] at a
  obtain ⟨⟨pk, l, ml, m⟩, u⟩ := a
  obtain ⟨z, mz, x, mx, e1, _, e2, _⟩ := H.leaf_made c oc ml m
  refine ⟨pk, ex' ▸ mem_flatMap.2 ⟨_, mem_map_of_mem mz, (ex_reads c (H.body z mz).1).2 ▸ mem_map.2 ⟨x, mx, by rw [e1, e2]; rfl⟩⟩, fun q => ?_⟩
  obtain ⟨t, q, e3⟩ := mem_map.1 q
  obtain ⟨_, q1, q⟩ := mem_flatMap.1 q
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (ex' ▸ q1)
  obtain ⟨a, ma, rfl⟩ := mem_map.1 q
  obtain ⟨g, mg, le, e4⟩ := H.spent_shows c oc pk mz ma ((note_cm (mem_filter.1 ma).2).symm.trans e3)
  obtain ⟨v, mv, mg⟩ := mem_flatMap.1 mg
  have := u v mv g mg
  rw [getElem?_map, getElem?_range (by omega), e4] at this
  simp at this
/-- credited notes of one class are one note -/
theorem clsInj : ClsInj w := fun n m x mx y my px py _ e => by
  obtain ⟨Z, pl, H, ex', _⟩ := node_ok c k I m
  have born : ∀ x ∈ w.credits, x.2.2 ∈ n.path → ∃ z ∈ Z, ∃ b ∈ z.mks o P, b.cm o = Note.cm o x.2.1 ∧ b.psi = x.2.1.psi := by
    intro x mx px
    obtain ⟨n', e', a⟩ := I.tree.anc n m _ px
    have : sv x.2.1 ∈ made n.exec := by rw [a, made_append]; exact mem_append_left _ (creditSound c k I x mx n' e').2.1
    obtain ⟨_, q1, q⟩ := mem_flatMap.1 this
    obtain ⟨z, mz, rfl⟩ := mem_map.1 (ex' ▸ q1)
    obtain ⟨b, mb, q⟩ := mem_map.1 ((ex_reads c (H.body z mz).1).2 ▸ q)
    have q : b.cm o = Note.cm o x.2.1 := congrArg Prod.fst q
    exact ⟨z, mz, b, mb, q, (c.cm ((H.body z mz).1.made c mb).1 ((credit_calls k mx).2 (.head _)) q).2.1⟩
  obtain ⟨z, mz, b, mb, e1, e2⟩ := born x mx px
  obtain ⟨z', mz', b', mb', e1', e2'⟩ := born y my py
  cases H.psi c mz mz' mb mb' (by rw [e2, e2', (c.two (credit_calls k mx).1 (credit_calls k my).1 e).2])
  exact nidInj (E := E) (G := G) (N := N) c (fun _ q => k (by simp [runB, q])) _ (I.creditIn x mx) _ (I.creditIn y my) (e1.symm.trans e1')
theorem sound (ev : EnvOk o E) : LedgerRules.Sound E w :=
  have k' : clearC E w G N.sc ⊆ D := fun _ q => k (by simp [runB, q])
  ⟨leds c k I, creditSound c k I, nidInj c k', clsInj c k I, sameId c (linked c k I), planMatch c k' I (linked c k I),
    covered c k' I (linked c k I) (leds c k I) (keys_ok c k' ev.pub ev.seed)⟩
theorem graft_free (ev : EnvOk o E) (pc : plansC w G ⊆ D) (mde) : win mde E w .graft = false :=
  have k' : clearC E w G N.sc ⊆ D := fun _ q => k (by simp [runB, q])
  no_graft_K c k' I (linked c k I) (keys_ok c k' ev.pub ev.seed) pc
omit c k I
/-- GAMES. Any coalition, any moves: no integrity game is won, up to the finder on the clear calls and two witnesses. -/
theorem integrity_K (hP : P.Ok) (ev : EnvOk o E) (N : Slot o P Hs) {ms} (r : run E (World.start (coreR o P Hs low)) ms = some w) :
    OrBad o.H (zero o) (runB N.sc E w (ghost E ms)) (wits w) (witC N.sc) (∀ mde, ∀ g ∈ integrity, win mde E w g = false) :=
  orBad fun nc _ => run_no_win r fun I => sound ⟨nc, ev.num, hP⟩ (Subset.refl _) I ev

theorem graft_orBad (hP : P.Ok) (ev : EnvOk o E) (N : Slot o P Hs) {ms} (r : run E (World.start (coreR o P Hs low)) ms = some w) :
    OrBad o.H (zero o) (plansC w (ghost E ms) ++ runB N.sc E w (ghost E ms)) (wits w) (witC N.sc) (∀ mde, win mde E w .graft = false) :=
  orBad fun nc => graft_free (N := N) ⟨nc, ev.num, hP⟩ (by rw [append_assoc]; exact subset_append_right ..) (run_inv r) ev (by simp)
theorem ord_of {lt : W → W → Bool} (h : StrictTotal lt) : Gap.Ord lt := ⟨h.1, h.2.1, fun a b n => (h.2.2 a b).resolve_left n⟩
/-- the call lists of the gap-file slot, as a program -/
def hGapsc (o : Ops W) (P : Par) (two : Bool) (K : Nat) : SC o P (hGap P two K) where
  nfC mk j := [(DomainTagNumber.nf, [mk, zero o, (val o).n j])]
  chkC _ _ _ rows := gapC o rows
  fileC vs := (List.range (P.x vs.length + 1)).flatMap fun x => filesC o P (filesAt P two vs x)
/-- the finder's list for a run of designQ P two K -/
def callsK (P : Par) (two : Bool) (K : Nat) (W : Type) [DecidableEq W] (o : Ops W) (E : Env W) (ms : List (Move (designQ P two K W o))) :
    List (Call W) := match run E (World.start (designQ P two K W o)) ms with
  | none => []
  | some w => runB (hGapsc o P two K) E w (ghost E ms) ++ (wits w).flatMap (witC (hGapsc o P two K))
theorem meets_K (hP : P.Ok) (hv : P.vt.on = false) {two} (hl : two = true → P.lag = 0) (K mde) :
    ∀ g ∈ integrity, MeetsNC (designQ P two K) mde g (callsK P two K) :=
  meets_integrity (fun W _ o E ev ms w r I nc => by
    simp only [callsK, r] at nc
    exact sound (N := .plain (hGap_sound o two hP K (ord_of ev.ord) ev.num hl) hv) ⟨nc, ev.num, hP⟩ (Subset.refl _) I ev) mde
/-- the same with the calls of the honest plans -/
def callsG (P : Par) (two : Bool) (K : Nat) (W : Type) [DecidableEq W] (o : Ops W) (E : Env W) (ms : List (Move (designQ P two K W o))) :
    List (Call W) := ((run E (World.start (designQ P two K W o)) ms).map (plansC · (ghost E ms))).getD [] ++ callsK P two K W o E ms
theorem meets_graft (hP : P.Ok) (hv : P.vt.on = false) {two} (hl : two = true → P.lag = 0) (K mde) :
    MeetsNC (designQ P two K) mde .graft (callsG P two K) := fun W _ o E ev ms w r nc => by
  simp only [callsG, callsK, r] at nc
  exact graft_free (N := .plain (hGap_sound o two hP K (ord_of ev.ord) ev.num hl) hv) ⟨nc, ev.num, hP⟩ (subset_append_right ..) (run_inv r) ev
    (subset_append_left ..) mde
end DevicePrivacy.LedgerRules.Safe
#print axioms LedgerRules.Safe.meets_graft
#print axioms LedgerRules.Safe.integrity_K
#print axioms LedgerRules.Safe.meets_K
