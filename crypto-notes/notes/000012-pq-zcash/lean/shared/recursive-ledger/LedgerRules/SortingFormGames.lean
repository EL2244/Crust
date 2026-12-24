import LedgerRules.GameCriterion
import LedgerRules.LikeProfileGames
import LedgerRules.WireAllGames
import LedgerRules.QuadSlotGames
/-! The games on the sorting form designS of the recursive design. `design` is a proof device here. -/
namespace LedgerRules.SortingForm
open LedgerRules.ChainCircuits
/-- all that the proofs ask of the dials -/
structure Dials (P : Par) (two : Bool) : Prop extends P.Live where
  ok : P.Ok
  lag : two = true → P.lag = 0
/-- Standard dials: the one-word window with lag 511, or the two-word window; change as its own output (own = false) or folded change; approvals for 2 epochs (win) or
    unlimited; 4 or 3 actions a cell. Main setting: ⟨false, false, true, true⟩. -/
structure Sw where (two own win four : Bool)
def Sw.par (s : Sw) : Par := { (if s.two then Par.stdTwo else Par.stdLag) with own := s.own, win := if s.win then 2 else 0, C := if s.four then 4 else 3 }
abbrev Sw.rows (s : Sw) : Nat := if s.four then 16400 else 12300
abbrev Sw.D (s : Sw) : Design := designS s.par s.two s.rows
local macro "dials" s:ident : tactic => `(tactic| obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := $s)
theorem Sw.ok (s : Sw) : Dials s.par s.two := by
  dials s <;> exact ⟨⟨rfl, by decide, by decide, by decide⟩, by constructor <;> first | (intro _; rfl) | decide, by decide⟩
theorem Sw.quadOk (s : Sw) (cv R) : s.par.QuadOk s.two cv 13 8 R := ⟨s.ok.ok, s.ok.toLive, by dials s <;> (simp only [hQuad]; decide), by dials s <;> decide⟩
theorem params (s : Sw) (W : Type) [DecidableEq W] (o : Ops W) : Params (s.D W o) = true := by
  obtain ⟨two, own, win, four⟩ := s
  cases two <;> cases win <;> cases own <;> cases four
  iterate 4 exact (params_at _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1 rfl rfl rfl rfl
  iterate 4 exact (params_win _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1 rfl rfl rfl rfl
  iterate 4 exact (params_at _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2 rfl rfl rfl rfl
  iterate 4 exact (params_win _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2 rfl rfl rfl rfl
instance Sw.flo (s : Sw) : Flo s.par (hGap s.par s.two s.rows) := .of (o := symOps) (low := fun _ => 0) (ar := arch symOps s.par _) (params s Term symOps)
instance Sw.floQuad (s : Sw) (cv) : Flo s.par (hQuad s.par s.two cv 13 8 16384) := by dials s <;> exact ⟨by decide, by decide, by simp only [hQuad]; decide⟩

variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) (mde : Mode)
/-- the finders of the class I games -/
def calls (P : Par) (two : Bool) (R : Nat) : Game → Finder (designS P two R)
  | .faithful | .prune | .canon => fun _ _ _ _ _ => []
  | _ => fun W _ o E ms => ((Safe.X.kindS P two R).calls W o E ms).map fun a => .h a.1 a.2
theorem cases30 : ∀ g, g ∈ .graft :: integrity ∨ g ∈ Variants.fifteen ∨ g = .key ∨ g = .refee ∨ g = .agg ∨ g ∈ [Game.delegAll, .order, .syncList] := fun g => by cases g <;> decide
include d
theorem nv : P.vt.on = false := by rw [d.vt]; rfl
/-- class I: any words, any hash, a coalition that writes any word -/
theorem class_one : ∀ g, g.classI = true → MeetsAll (designS P two R) mde g 0 (2 ^ 256) 1 (calls P two R g) := by
  have i := fun g h => (Safe.X.meets_S d.ok (nv d) d.lag R mde g h).all
  intro g h
  match g, h with
  | .balance, _ | .oneSpend, _ | .supply, _ | .phantom, _ | .authority, _ | .nm, _ => exact i _ (by decide)
  | .faithful, _ => exact MeetsNC.all (calls := fun _ _ _ _ _ => []) fun _ _ o _ e _ _ r _ =>
      Variants.no_faithful Variants.lvS d.ok (hGap_sound o two d.ok R (Safe.ord_of e.ord) e.num d.lag) (run_inv r)
  | .prune, _ => exact (Variants.meets_pruneS d.ok d.lag d.vt).all
  | .canon, _ => exact Variants.meets_canonS.all
/-- every game outside the listed three, in both modes -/
theorem games [Flo P (hGap P two R)] (g) (h : g ∉ [.delegAll, .order, .syncList]) : Meets (designS P two R) mde g := by
  refine LedgerRules.Solo.meets ?_
  rcases cases30 g with m | m | rfl | rfl | rfl | m
  · exact (Safe.X.meets_S d.ok (nv d) d.lag R mde g m).sym
  · exact Variants.meets_wire d.ok d.toLive d.lag mde g m
  · exact (Safe.X.key_all P two R (nv d) false none mde).2.2.2.1
  · exact (Safe.X.refee_all d.ok (nv d) d.lag R false mde).2.2.2
  · exact Variants.meets_aggS d.ok d.vt d.lag
  · exact absurd m h
/-- any words and hash, up to the listed calls: integrity and graft; 12 more games where account indices are told apart (IdxInj) -/
theorem any_hash [Flo P (hGap P two R)] : (∀ g ∈ .graft :: integrity, MeetsNC (designS P two R) mde g (Safe.X.kindS P two R).calls) ∧
    ∀ g ∈ Variants.fifteen, g ∉ [Game.reprove, .refork, .bump] → ∀ (W : Type) [DecidableEq W] (o : Ops W) (E : Env W) Q, EnvOk o E → Knows o E Q → IdxInj o E →
      ∀ ms w, run E (World.start (designS P two R W o)) ms = some w → Safe.NC o.H (o.num 0) (Variants.wireC E w (ghost E ms) (Safe.hGapsc o P two R) g) →
      win mde E w g = false :=
  ⟨Safe.X.meets_S d.ok (nv d) d.lag R mde, fun _ hg n _ _ _ _ _ ev kn ix _ _ r nc =>
    Variants.live_wire (N := .plain (hGap_sound _ two d.ok R (Safe.ord_of ev.ord) ev.num d.lag) (nv d)) _ (duties_hGap d.ok d.toLive d.lag (Safe.ord_of ev.ord) ev.num)
      ⟨d.vt ▸ empty_nat, d.n, d.win, d.dI⟩ ev kn ix ⟨nc, ev.num, d.ok⟩ r hg (absurd · n) (List.Subset.refl _)⟩
omit d
abbrev Sw.decl (s : Sw) : AllowedLeakage.Decl := { wait := (s.D Term symOps).wait, lag := (s.D Term symOps).lag, lax := laxK }
theorem stdSetting : (⟨false, false, true, true⟩ : Sw).par = .stdFour := rfl
end LedgerRules.SortingForm
