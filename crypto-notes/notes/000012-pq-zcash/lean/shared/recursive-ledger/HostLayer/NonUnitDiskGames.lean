import HostLayer.InvariantPreservation
import HostLayer.WinTransfer
import LedgerRules.LiveAny
/-! The games for a design whose disk is not unit. -/
namespace LedgerRules.HostCore
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders LedgerRules.ChainCircuits
abbrev Fam (D : Design) := (W : Type) → [DecidableEq W] → (o : Ops W) → Cached (D W o)
abbrev Fam.design {D : Design} (X : Fam D) : Design := fun W _ o => (X W o).core
def Fam.Law {D : Design} (X : Fam D) (priv : Bool) : Prop := ∀ W [DecidableEq W] o, ∃ I, (X W o).Law priv I
/-- plays admitted: all, or (priv) those with no stolen disk -/
def adm {W} {c : Core W} (priv : Bool) (ms : List (Move c)) : Prop := priv = true → ∀ m ∈ ms, theft m = false
/-- Meets, on the admitted plays -/
def MeetsOn (priv : Bool) (D : Design) (mde : Mode) (g : Game) : Prop :=
  ∀ lt accts roles (ms : List (Move (D Term (symOps lt)))) w, StrictTotal lt → adm priv ms →
    run (symEnv accts roles lt) (World.start _) ms = some w → win mde (symEnv accts roles lt) w g = false
theorem MeetsOn.all {D mde g} (h : MeetsOn false D mde g) : LedgerRules.Solo D mde g := fun lt a r ms w t => h lt a r ms w t nofun
section
variable {W : Type} [DecidableEq W] {c : Core W} {Y : Cached c} {priv I} {E : Env W} (L : Y.Law priv I)
include L
theorem sim : Sim Y priv I E := fun _ _ m h a => ⟨step_sim L h m a, fun _ e => step_ok L h e⟩
theorem play {ms w} (a : adm priv ms) (r : run E (World.start Y.core) ms = some w) :
    Ok priv I E w ∧ ∃ X, run E (World.start c) (ms.map reM) = some (put w X) :=
  let ⟨_, e, k, X, q⟩ := (run_sim L Ok.start ms a []).left r; ⟨k, X, q ▸ e⟩
/-- any words, any coalition: on an admitted play, a win of a game other than stateless on the cached core is a win on the diskless core, by the same moves -/
theorem win_down (cv : Cover c) {ms w mde g} (hg : g ≠ .stateless) (a : adm priv ms) (r : run E (World.start Y.core) ms = some w)
    (z : win mde E w g = true) : ∃ v, run E (World.start c) (ms.map reM) = some v ∧ win mde E v g = true :=
  let ⟨k, _, e⟩ := play L a r; ⟨_, e, win_to L (sim L) k cv (run_inv e) g hg z⟩
theorem stateless_no (cv : Cover c) {Q} (du : Duty c E Q) (sd : ∀ p, Q (E.seed p)) (mem : ∀ K x, x ∈ K → Q x → E.knows K x = true) {ms w mde}
    (a : adm priv ms) (r : run E (World.start Y.core) ms = some w) : win mde E w .stateless = false :=
  let ⟨k, _, e⟩ := play L a r
  win_false fun _ _ n => no_stateless L (sim L) k cv (run_inv e) n (run_clean du e fun p _ => sd p) mem
end
variable {D : Design} (X : Fam D) {priv} (L : X.Law priv) (cv : ∀ W [DecidableEq W] o, Cover (D W o)) {mde g}
include L cv
theorem meets_on (du : ∀ lt a r, StrictTotal lt → Duty (D Term (symOps lt)) (symEnv a r lt) word) (h : LedgerRules.Solo D mde g) :
    MeetsOn priv X.design mde g := fun lt a r ms w t ad e => by
  obtain ⟨I, L⟩ := L Term (symOps lt)
  by_cases q : g = .stateless
  · subst q; exact stateless_no L (cv _ _) (du lt a r t) knows_sym.atom.1 knows_sym.mem ad e
  · refine Bool.eq_false_iff.2 fun z => ?_
    obtain ⟨v, s, y⟩ := win_down L (cv _ _) q ad e z
    rw [h lt a r _ v t s] at y; cases y
omit L in
theorem meets_any (L : X.Law false) (jo : ∀ W [DecidableEq W] o, (D W o).joint = false) (hg : g ≠ .stateless) {u v z calls} (h : MeetsAll D mde g u v z calls) :
    MeetsAll X.design mde g u v z fun W _ o E ms => calls W o E (ms.map reM) := fun W _ o E a b d e f i j k ms w r y =>
  let ⟨_, L⟩ := L W o; let ⟨v, s, y⟩ := win_down L (cv _ _) hg nofun r ((winJ_solo (c := X.design W o) _ _ _ _ (jo W o) g).symm.trans y); h W o E a b d e f i j k _ v s ((winJ_solo _ _ _ _ (jo W o) g).trans y)
end LedgerRules.HostCore
