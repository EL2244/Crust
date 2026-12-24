import LedgerRules.TwinPassivePlays
import LedgerRules.PassiveMatching
import LedgerRules.VerdictNames
/-! The class of passive runs for the design's leak, and twins in that class. -/
namespace LedgerRules.Criterion
open TwoOrders LedgerRules.ChainCircuits List PaymentKeys LedgerRules.Priv.DeliverySim
variable (g : CoreLeakView.Dial)
def setOk : Ev → Ev | .agg a b d e f _ => .agg a b d e f true | .block a b d e f h _ => .block a b d e f h true | e => e
/-- the ledger's verdict on request e after the events y (oldest first) -/
def verdict (y : List Ev) (e : Ev) : Option (Option Bool) := (CoreLeakView.lowerEv g (CoreLeakView.run g y) e).ok.head?
/-- no object or key of the coalition, no twin blocks, and the ledger never reads the core's verdict (lifts stay in reach) -/
def inPas (x : List Ev) : Bool := pasv x && noHk x && noTwin (CoreLeakView.run g x) && x.zipIdx.all fun (e, i) =>
  noTwin (CoreLeakView.run g (x.take i)) && verdict g (x.take i) (setOk e.req) == verdict g (x.take i) e.req
variable (P : Par) (two : Bool) (R : Nat) (accts : List Acct) (roles : List Role)
/-- on aggregates and honest blocks the ledger's verdict is the design's (Vd) -/
def LV : Prop := ∀ lt ms u m v e, StrictTotal lt → run (symEnv accts roles lt) (World.start (design P two R Term (symOps lt))) ms = some u →
  step (symEnv accts roles lt) u m = some v → v.ev = e :: u.ev → fair .any u = true → pasv u.ev = true →
  (∀ y, y <:+ u.ev → noTwin (CoreLeakView.run g y.reverse) = true) → ((∃ a t op vs, m = .agg a t op vs) ∨ ∃ t vs, m = .mine t vs) → Vd g (CoreLeakView.run g u.ev.reverse) e
def clsA (y : List Ev) (r : Ev) : Prop := pasv y = true ∧ (∀ z, z <:+ y → noTwin (CoreLeakView.run g z.reverse) = true) ∧ calmE r = true ∧
  verdict g y.reverse (setOk r) = verdict g y.reverse r
variable {g P two R accts roles}
theorem verd_of (h : LV g P two R accts roles) : Verd (design P two R) accts roles (clsA g)
    fun y r => (kindE r == 8 || kindE r == 12) && verdict g y.reverse r == some (some true) := fun lt t ms u m v e r s a fr ⟨n1, n2, n3, n4⟩ => by
  obtain ⟨e', _, a', _, k⟩ := step_said s; cases a.symm.trans a'
  have h := h lt ms u m v e t r s a fr n1 n2; have k := k.kind
  cases e with
  | agg a0 b d e f c =>
    have : verdict g u.ev.reverse (.agg a0 b d e f c) = _ := h (by cases m <;> cases k; exact .inl ⟨_, _, _, _, rfl⟩) c rfl
    show c = (verdict g u.ev.reverse (.agg a0 b d e f false) == _)
    cases c; rw [this]; rfl; rw [← show _ = verdict g u.ev.reverse (.agg a0 b d e f false) from n4]; erw [this]; rfl
  | block a0 b d e f hon c =>
    cases hon; cases n3
    have z : verdict g u.ev.reverse (.block a0 b d e f true c) = verdict g u.ev.reverse (.block 0 b 0 e [] true c) := by
      simp only [verdict, CoreLeakView.lowerEv, CoreLeakView.put?, ite_true]; split <;> split <;> rfl
    have : verdict g u.ev.reverse (.block 0 b 0 e [] true c) = _ := z.symm.trans (h (by cases m <;> cases k; exact .inr ⟨_, _, rfl⟩) c rfl)
    show c = (verdict g u.ev.reverse (.block 0 b 0 e [] true false) == _)
    cases c; rw [this]; rfl; rw [← show _ = verdict g u.ev.reverse (.block 0 b 0 e [] true false) from n4]; erw [this]; rfl
  | absorb _ _ _ b => cases b <;> rfl
  | _ => rfl
theorem pasv_calm {x} (h : pasv x = true) : ∀ e ∈ x, calmE e = true := fun e m => by
  have := all_eq_true.1 h e m; unfold calmE; split <;> first | rfl | cases this
theorem inPas_cls {x} (h : inPas g x = true) : calm x = true ∧ noHk x = true := by
  simp only [inPas, Bool.and_eq_true] at h; exact ⟨all_eq_true.2 (pasv_calm h.1.1.1), h.1.1.2⟩
theorem inA_of {x : List Ev} (h : inPas g x.reverse = true) : InA (clsA g) x := by
  simp only [inPas, Bool.and_eq_true, all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, _⟩, h4⟩ := h
  have k : ∀ e y, e :: y <:+ x → noTwin (CoreLeakView.run g y.reverse) = true ∧ verdict g y.reverse (setOk e.req) = verdict g y.reverse e.req := fun e y ⟨z, q⟩ => by
    have := h4 (e, y.length) (mem_zipIdx_iff_getElem?.2 (by simp [← q]))
    rwa [show x.reverse.take y.length = y.reverse by simp [← q]] at this
  intro e y s
  have m := mem_reverse.2 (s.subset (.head _)); have c := pasv_calm h1 e m
  refine ⟨c, all_eq_true.1 h2 e m, all_eq_true.2 fun a n => all_eq_true.1 h1 a (mem_reverse.2 (s.subset (.tail _ n))), fun z ⟨t, q⟩ => ?_,
    (req_calm e).1.trans c, (k e y s).2⟩
  rcases eq_nil_or_concat t with rfl | ⟨t, a, rfl⟩
  · cases q; exact (k e _ s).1
  · exact (k a z (IsSuffix.trans ⟨e :: t, by simp [← q]⟩ s)).1
theorem fairAny {W} [DecidableEq W] {c : Core W} {w : World c} {mde} (h : fair mde w = true) : fair .any w = true := by
  simp only [fair, fair0, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.1, rfl⟩, h.2⟩
variable (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (h : LV g P two R accts roles) {mde} (p : KP P two R accts roles)
  (gd : p.good mde (inPas g) = true)
include hP hv hl h gd
theorem twin_eq (r : KP P two R accts roles) (a : r.act = p.act) : TwinEq p r ∧ (r.named = true → r.good mde (inPas g) = true) := by
  have b := gd; simp only [Play.good, Bool.and_eq_true] at b
  have t := (twin_K hP hv hl (verd_of h) p (inA_of b.2) (fairAny b.1.1.1)).1 r a
  exact ⟨t, good_nm gd t.1 (t.2.1 _)⟩
theorem twin_ex (k : PkO P two R) (lt) (t : StrictTotal lt) :
    ∃ r : KP P two R accts roles, r.lt = lt ∧ r.act = p.act ∧ r.ms.map Move.input = p.ms.map Move.input := by
  simp only [Play.good, Bool.and_eq_true] at gd
  exact (twin_K hP hv hl (verd_of h) p (inA_of gd.2) (fairAny gd.1.1.1)).2
    (fun j x m => (((k _ _ p (inPas_cls gd.2).1 (inPas_cls gd.2).2).2.2 j).2 x m).2) lt t
omit hP hv hl h gd in
theorem view_len : p.w.view.length = p.ms.length := (ev_len p.ms.reverse (by rw [reverse_reverse]; exact p.ok)).2.trans length_reverse
end LedgerRules.Criterion
#print axioms LedgerRules.Criterion.twin_eq
#print axioms LedgerRules.Criterion.twin_ex
