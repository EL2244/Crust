import LedgerRules.KeptRowsOrderEnds
import LedgerRules.KeptGamesAnyOrder
import LedgerRules.KeptAnyHash
import LedgerRules.ServiceLostSyncList
/-! Either order on hashes at the 16 standard settings, two rows a cell. The B settings: recursive view, service, kept rows; the other settings: kept rows, tower view, no service.
    The kept words lie outside the body (no cc in the signed memo); bare is declared.
    B1 and T1 use hGap; Bb and TQuad use hQuad at 16,384 rows, read with ends. -/
namespace LedgerRules.ChainCircuits.StandardSetups
open Safe SortingForm
abbrev B1 (s : Sw) (full : Bool) : Design := nodeBE s.par (hGap s.par s.two s.rows) true 1 full
abbrev Bb (s : Sw) (full : Bool) : Design := @nodeBE endOrd s.par (hQuad s.par s.two false 13 8 16384).ended true 1 full
abbrev T1 (s : Sw) (full : Bool) : Design := nodeEK s.par (hGap s.par s.two s.rows) true none 1 full
abbrev TQuad (s : Sw) (full : Bool) : Design := nodeEK s.par (hQuad s.par s.two false 13 8 16384).ended true none 1 full
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
variable (s : Sw) (mde : Mode) (full : Bool)
theorem fit : DesignGames.Fit s.par 1 := by dials s <;> decide
theorem laws (W : Type) [DecidableEq W] (o : Ops W) : (Wire (B1 s full W o) ∧ PostLaw (B1 s full W o)) ∧ Wire (Bb s full W o) ∧ PostLaw (Bb s full W o) :=
  ⟨⟨DesignGames.wire, DesignGames.post⟩, DesignGames.wire_end, letI := endOrd; DesignGames.post⟩
theorem params : Params (B1 s full Term symOps) = true ∧ Params (Bb s full Term symOps) = true :=
  ⟨SortingForm.params s Term symOps, by dials s <;> cases full <;> decide +kernel⟩
/-- the B settings: every game but agg (delegAll with the full job), every order, both modes; order, sync and syncList among them -/
theorem games (g) (h : g ∉ [Game.agg]) (d : g = .delegAll → full = true) : Meets (B1 s full) mde g ∧ Meets (Bb s full) mde g :=
  ⟨(DesignGames.games s.ok.ok s.ok.toLive (fit s) s.ok.lag mde g h d).meets, (DesignGames.games_end (s.quadOk false _) (fit s) mde g h d).meets⟩
/-- in the form Met; stateless does not apply (no disk) -/
theorem met (g) (h : g ∉ [Game.agg, .stateless]) (d : g = .delegAll → full = true) : Met (B1 s full) mde g ∧ Met (Bb s full) mde g :=
  have k := games s mde full g (by revert h; cases g <;> decide) d; have l := games s mde full .syncList (by decide) nofun
  ⟨⟨(params s full).1, k.1, by cases g <;> first | trivial | exact l.1 | exact absurd (by decide) h⟩,
   (params s full).2, k.2, by cases g <;> first | trivial | exact l.2 | exact absurd (by decide) h⟩
theorem class_one (g : Game) (h : g.classI = true) : MeetsAll (B1 s full) mde g 0 (2 ^ 256) 1
    fun W _ o E ms => (DesignGames.calls _ _ true _ 1 full g W o E ms).map fun a => .h a.1 a.2 := DesignGames.class_one s.ok.ok s.ok.toLive (fit s) s.ok.lag mde g h
/-- kept rows in the tower view -/
theorem tower (g) : (g ∉ [Game.agg, .syncList] → (g = .delegAll → full = true) → Meets (T1 s full) mde g) ∧
    (g ∉ [Game.delegAll, .agg, .syncList, .sync] → Meets (TQuad s full) mde g) :=
  ⟨fun h d => (KeptProfile.games s.ok.ok s.ok.toLive (fit s) s.ok.lag mde g h d fun _ => .inr rfl).meets, fun h => (Decidable.em (g = .order)).elim
    (· ▸ (KeptProfile.order_end (s.quadOk false _) mde).meets) fun n => (KeptProfile.games_end (s.quadOk false _) (fit s) mde g (by revert h n; cases g <;> decide) fun _ => .inr rfl).meets⟩
/-- not idle: at the standard dials a fair run reaches a list session over a closed epoch -/
theorem listed : Boxed.Listed (B1 s full) mde Term.lt ∧ Boxed.Listed (Bb s full) mde Term.lt :=
  have c := games s mde full .syncList (by decide) nofun
  let ⟨law, dl, _⟩ := Nd.duties_end (s.quadOk false 16384) Boxed.ord
  ⟨Boxed.run_X (Y := DesignGames.kind _ _ true 1 full) Boxed.ord Variants.lvBE s.ok.ok s.ok.toLive (hGap_law _ _ s.ok.ok _ (ord_of Boxed.ord) (numInj_sym _) s.ok.lag)
      (fun _ => (decl_hGap s.ok.ok s.ok.lag).any _) (by dials s <;> decide) (by dials s <;> cases mde <;> cases full <;> decide +kernel) c.1,
    letI := endOrd
    Boxed.run_X (Y := DesignGames.kind _ _ true 1 full) Boxed.ord Variants.lvBE s.ok.ok s.ok.toLive law dl (by dials s <;> decide) (by dials s <;> cases mde <;> cases full <;> decide +kernel) c.2⟩
end LedgerRules.ChainCircuits.StandardSetups
#print axioms LedgerRules.ChainCircuits.StandardSetups.laws
#print axioms LedgerRules.ChainCircuits.StandardSetups.met
#print axioms LedgerRules.ChainCircuits.StandardSetups.class_one
#print axioms LedgerRules.ChainCircuits.StandardSetups.tower
#print axioms LedgerRules.ChainCircuits.StandardSetups.listed
