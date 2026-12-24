import Sylvanite.Spec.Nizk.Sys
import Sylvanite.Spec.Games
import Sylvanite.Spec.Lemmas.Math.Nizk.RomComplete
import Sylvanite.Spec.Math.Nizk.RomSound
import Sylvanite.Spec.Math.Nizk.RomZkSlots
/-!
The properties that the protocol games ask of a proof system, for `Iop.toSys`.
-/
open ENNReal
namespace Sylvanite.Nizk
variable {St St' Ctx Tab Coins Msg Part Leaf X Wit Mask : Type}

theorem Iop.Complete.comap {P : Iop St' Tab Coins Msg Part Leaf X} {Rel : St' → Tab → Prop}
    (h : P.Complete Rel) (f : St → St') : (P.comap f).Complete fun st => Rel (f st) :=
  fun st => h (f st)

variable [Fintype X] [Nonempty X]

def Rbr.comap {P : Iop St' Tab Coins Msg Part Leaf X} {Rel : St' → Tab → Prop} {ε a}
    (r : Rbr P Rel ε a) (f : St → St') : Rbr (P.comap f) (fun st => Rel (f st)) ε a where
  ext st := r.ext (f st)
  bad st := r.bad (f st)
  round st := r.round (f st)
  last st := r.last (f st)

def Hvzk.comap [Fintype Coins] [Nonempty Coins] [Inhabited X]
    {P : Iop St' Tab Coins Msg Part Leaf X} {Rel : St' → Tab → Prop} {Z : Type}
    {leak : St' → Tab → X → Z} {l δ p p₀} (h : Hvzk P Rel leak l δ p p₀) (f : St → St') :
    Hvzk (P.comap f) (fun st => Rel (f st)) (fun st => leak (f st)) l δ p p₀ where
  good st := h.good (f st)
  sim st := h.sim (f st)
  rare st := h.rare (f st)
  same st := h.same (f st)
  hidden st := h.hidden (f st)
  fresh st := h.fresh (f st)

variable {P : Iop (St × Ctx) Tab Coins Msg Part Leaf X} {D : Type} [Fintype D] [Inhabited D]
  [DecidableEq D] [Fintype Coins] [Nonempty Coins] {tab : St → Ctx → Wit → Mask → Tab}
  {Rel : St × Ctx → Tab → Prop} {l g : ℕ}

theorem Iop.toSys_costs (hp : PosOk P.grind P.pos P.logN l g) :
    (P.toSys D tab).Costs (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce + 1)
      (2 * P.n + l * (P.logN + 1) + 3) where
  prove st ctx w y := .sample _ _ _ fun c => qbound_prove (P.comap (·, ctx)) st _ c
  verify st ctx π :=
    qbound_verify_guard (P.comap (·, ctx)) (fun x S e => (hp.shape x S e).1.le) st π
  det st ctx π := by
    by_cases h : π.msgs.length = P.n
    · exact (congrArg Comp.Det (if_pos h)).mpr (det_verify (P.comap (·, ctx)) st π)
    · exact (congrArg Comp.Det (if_neg h)).mpr (.pure _)

theorem Iop.toSys_complete (hp : PosOk P.grind P.pos P.logN l g) (hl : 0 < l)
    (hc : P.Complete Rel) {Hon : St → Ctx → Wit → Prop}
    (hon : ∀ st ctx w y, Hon st ctx w → Rel (st, ctx) (tab st ctx w y)) :
    (P.toSys D tab).Complete Hon := by
  intro H st ctx w y π hw e
  obtain ⟨h1, h2⟩ := (P.comap (·, ctx)).eval_verify_prove (hc.comap _) (hp.opens hl) H _
    (hon st ctx w y hw) e
  exact (congrArg (Comp.eval H) (if_pos (show π.msgs.length = P.n from h1))).trans h2

/-- The extractor of the proof system: the table read from the log, turned into a witness. -/
noncomputable def Rbr.sysExt {ε a} (r : Rbr P Rel ε a) (tab : St → Ctx → Wit → Mask → Tab)
    (wit : St → Ctx → Tab → Wit) (L : (P.toSys D tab).L) (st : St) (ctx : Ctx)
    (π : (P.toSys D tab).Proof) : Wit :=
  wit st ctx (@extract _ _ _ _ _ _ _ _ (P.toSys D tab).decQ _ _ _ _ _ _ (r.comap (·, ctx)) L st π)

/-- The simulator of the proof system. -/
noncomputable def Hvzk.sysSim [Inhabited X] [Inhabited Msg] [Inhabited Leaf] {Z : Type}
    {leak : St × Ctx → Tab → X → Z} {δ p p₀} (h : Hvzk P Rel leak l δ p p₀) (D : Type)
    [Fintype D] [Inhabited D] [DecidableEq D] (tab : St → Ctx → Wit → Mask → Tab) :
    (P.toSys D tab).Sim where
  Chal := X
  Z := Z
  Dchal := U X
  proj st ctx w y x := leak (st, ctx) (tab st ctx w y) x
  sim st ctx x z L :=
    letI : DecidableEq (Q St Msg Leaf D) := (P.toSys D tab).decQ
    (h.comap (·, ctx)).simulate st x z L

end Sylvanite.Nizk
