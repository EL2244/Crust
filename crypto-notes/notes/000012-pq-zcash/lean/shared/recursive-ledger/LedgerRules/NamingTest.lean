import LedgerRules.LeakToRecursiveViews
/-! The naming premises of leak_to_K as one decidable test on the lowered events. w r: the actions of run r in wire order. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
deriving instance DecidableEq for AllowedLeakage.Act
deriving instance DecidableEq for PlanLayout.Src
variable (on : AllowedLeakage.On) (C : List LedgerRules.Role) (T : List LEv) (w : Nat → List AllowedLeakage.Act)
def pls : List Plan := (T.flatMap flat).flatMap plans
def runs : List Nat := ((pls T).flatMap fun p => p.acts.map (·.r)).eraseDups
/-- the order of the shuffle box, else the order of the request -/
def wire0 (r : Nat) : List AllowedLeakage.Act := match (pls T).find? fun p => p.me = r && p.ord != [] with
  | some p => mine p | none => (((pls T).find? fun p => p.acts.any (·.r = r)).map fun p => p.acts.filter (·.r = r)).getD []
def hfB (r : Nat) : Bool := (runs T).contains r && (pls T).all fun p => (!p.acts.any (·.r = r) || p.f = r) && (p.f != r || p.chg = atFee p p.cap)
def plS (r : Nat) : Plan := let p := ((pls T).find? fun p => p.acts.any (·.r = r)).getD default
  { p with acts := (w r).map fun a => { a with r := cp a.r a.i, i := 0 }, chg := if hfB T r then p.chg else mkNote none 0 (4 * r + 2) 0 1 }
def cfS (r f : Nat) : Note := atFee (plS T w r) ((plS T w r).cap - f)
def outs : List (Nat × Nat) := (runs T).flatMap fun r => ((List.range (w r).length).filter fun t => !((w r).getD t default).spend).map (r, ·)
def srcS (k : Nat) : PlanLayout.Src := if k % 4 = 2 ∧ k / 4 ∈ runs T then .fee (k / 4) else
  match (outs T w).find? fun x => ((w x.1).getD x.2 default).n.cls = k with | some x => .out x.1 x.2 | none => .adv
def scL : List Note := ((notes T).filter fun m => m.cls % 4 != 2 || hfB T (m.cls / 4)) ++
  ((runs T).filter (hfB T)).flatMap fun r => (List.range ((plS T w r).cap + 1)).map (cfS T w r)
def shL : List LEv := (T.filter (seen C)).flatMap flat
def fsL : List Form := (shL C T).flatMap fun | .job .. => [] | x => forms x
def opL : List Plan := (shL C T).flatMap fun | .job _ f _ => [f.p] | .plan k _ p _ => if k = .part then [] else [p] | _ => []
instance (p : Plan) : Decidable (Full p) := by unfold Full; infer_instance
def at0 (r t : Nat) : AllowedLeakage.Act := (w r).getD t default
def okO (m : Note) : PlanLayout.Src → Prop
  | .out r t => r ∈ runs T ∧ t < (w r).length ∧ (at0 w r t).spend = false ∧ m.cls = (at0 w r t).n.cls ∧ SymbolicName.pkn m = SymbolicName.pkn (at0 w r t).n ∧ m.grp = (at0 w r t).n.grp
  | .fee r => r ∈ runs T ∧ m.cls = (plS T w r).chg.cls ∧ SymbolicName.pkn m = SymbolicName.pkn (plS T w r).chg ∧ m.grp = (plS T w r).chg.grp ∧ hfB T r = true
  | .adv => ¬(m.cls % 4 = 0 ∧ 0 < m.cls)
instance (m s) : Decidable (okO T w m s) := by cases s <;> unfold okO <;> infer_instance
def okClosed : LEv → Prop
  | .plan k _ p _ => Full p ∧ (k = .press ∨ k = .plan ∨ k = .part)
  | .seed k => k % 4 = 0 ∧ 0 < k
  | .notes ns => ∀ n ∈ ns, n ∈ scL T w | _ => True
instance (x) : Decidable (okClosed T w x) := by cases x <;> unfold okClosed <;> infer_instance
def checks : List Bool := [
  decide (∀ r ∈ runs T, 0 < (w r).length ∧ srcS T w (plS T w r).chg.cls = .fee r ∧ ∀ t < (w r).length, (at0 w r t).r = r ∧ (at0 w r t).n ∈ scL T w ∧
    ((at0 w r t).spend = true → (at0 w r t).n.key.isSome)),
  decide (∀ r ∈ runs T, ∀ t < (w r).length, ∀ s ∈ runs T, ∀ u < (w s).length, cp r (at0 w r t).i = cp s (at0 w s u).i → r = s ∧ t = u),
  decide (∀ r ∈ runs T, ∀ t < (w r).length, (at0 w r t).spend = false → srcS T w (at0 w r t).n.cls = .out r t),
  decide (∀ m ∈ scL T w, okO T w m (srcS T w m.cls) ∧ m.v < 2 ^ 64 ∧ (m.key.getD (0, 0)).2 < 2 ^ 64 ∧ (m.cls % 4 = 0 → m.grp = m.cls)),
  decide (∀ m ∈ scL T w, (∀ d ∈ scL T w, SymbolicName.cm m = SymbolicName.cm d → m.id = d.id) ∧ ∀ d ∈ notes T ++ scL T w, d.id = m.id → SymbolicName.cm d = SymbolicName.cm m),
  decide (∀ r ∈ runs T, hfB T r = true → (plS T w r).chg = cfS T w r 0 ∧ ∀ q ∈ fees T, q.1 = r → q.2 = (plS T w r).chg),
  decide (∀ f ∈ fsL C T, f.e + 1 < 2 ^ 64 ∧ Full f.p ∧ (hfB T f.p.f = true → f.skip.contains f.p.f = false →
    f.chg = cfS T w f.p.f f.fee ∧ f.fee ≤ (plS T w f.p.f).cap)),
  decide (∀ p ∈ opL C T, Full p ∧ p.me ∈ runs T ∧ (p.ord ≠ [] → w p.me = mine p) ∧ (∀ a ∈ w p.me, a ∈ p.acts) ∧ (∀ a ∈ p.acts, a.r = p.me → a ∈ w p.me) ∧
    (hfB T p.me = true → p.f = p.me ∧ p.chg = (plS T w p.me).chg)),
  decide (∀ x ∈ shL C T, okClosed T w x),
  decide (∀ p ∈ pls T, ∀ a ∈ p.acts, a ∈ w a.r)]
/-- the world takes its names from the events -/
structure Cx.Skel (c : Cx) (w : Nat → List AllowedLeakage.Act) : Prop where
  pl : c.X.pl = plS c.T w
  cf : c.X.cf = cfS c.T w
  src : c.X.src = srcS c.T w
  hf : c.X.hf = hfB c.T
  run : ∀ r, c.X.run r ↔ r ∈ runs c.T
  sc : ∀ m, c.X.sc m ↔ m ∈ scL c.T w
  ix : ∀ r t, c.ix r t = (at0 w r t).i
  off : ∀ r, r ∉ runs c.T → w r = []
end LedgerRules.Priv.TallyMatch
