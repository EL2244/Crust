import LedgerRules.PassivePrivacy
/-! Passive runs with pending lifts and exact twins: inPas, and no body on two anchors in a pack that is lifted. -/
namespace LedgerRules.Criterion
open TwoOrders LedgerRules.ChainCircuits List PaymentKeys LedgerRules.Priv.DeliverySim LedgerRules.Priv.TallyMatch
variable (g : CoreLeakView.Dial)
def inPool (x : List Ev) : Bool := inPas g x && onces g x.reverse
def clsQ (y : List Ev) (r : Ev) : Prop := clsA g y r ∧ onces g (r :: y) = true
variable {g} {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role}
theorem once_req (s e) : onceLift s e.req = onceLift s e := by
  cases e with
  | agg _ _ _ op => cases op <;> rfl
  | _ => rfl
theorem verd_Q (d : DialOk g P) (dl : ∀ lt, StrictTotal lt → Dials g lt P two R) : Verd (design P two R) accts roles (clsQ g)
    fun y r => (kindE r == 8 || kindE r == 12) && verdict g y.reverse r == some (some true) := fun lt t ms u m v e r s a fr ⟨⟨n1, n2, n3, n4⟩, n5⟩ => by
  obtain ⟨e', _, a', _, k⟩ := step_said s; cases a.symm.trans a'
  have h := verdict_pub d (dl lt t) (.inr (by rw [a, onces, ← once_req]; exact n5)) r s a fr n1 (n2 _ (suffix_refl _)); have k := k.kind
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
theorem inQ_of {x : List Ev} (h : inPool g x.reverse = true) : InA (clsQ g) x := fun e y s => by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h; rw [reverse_reverse] at b
  have k := inA_of a e y s
  exact ⟨k.1, k.2.1, k.2.2, by rw [onces, once_req]; exact onces_suf s b⟩
variable (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (hw : P.win.toNat < 2 ^ 63) (R) (mde : Mode) [Lives P two R]
include hP hv hl hw
theorem twins_Q : Twins P two R (dialOf P two R) mde (inPool (dialOf P two R)) := by
  have d := dial_ok (two := two) hP hv R; have dl := dial_all hl hw R
  have c : ∀ {x}, inPool (dialOf P two R) x = true → calm x = true ∧ noHk x = true ∧ pasv x = true := fun h => by
    simp only [inPool, inPas, Bool.and_eq_true] at h; exact ⟨all_eq_true.2 (pasv_calm h.1.1.1.1), h.1.1.1.2, h.1.1.1.1⟩
  have T := fun accts roles (p : KP P two R accts roles) (gd : p.good mde (inPool (dialOf P two R)) = true) =>
    twin_K hP hv hl (verd_Q d dl) p (inQ_of (Bool.and_eq_true_iff.1 gd).2) (fairAny (good_fair gd).1)
  refine ⟨fun _ => c, fun _ _ p r gd a => ?_, fun _ _ p gd => (T _ _ p gd).2 fun j x m => ?_, fun _ _ p gd => ?_⟩
  · have t := (T _ _ p gd).1 r a
    exact ⟨t.1, good_nm gd t.1 (t.2.1 _), t.2.2.2.1, fun j e h => (t.2.2.2.2 j e h).2⟩
  · have k := c (Bool.and_eq_true_iff.1 gd).2
    exact (((pkO_K (by rw [hv]; rfl) _ _ p k.1 k.2.1).2.2 j).2 x m).2
  · obtain ⟨f, b⟩ := Bool.and_eq_true_iff.1 gd
    have k := c b; simp only [inPool, inPas, Bool.and_eq_true, Play.x, reverse_reverse] at b
    exact (tally_gives_verdict d (dl _ p.ord) (.inr b.2) p.ok (by simpa only [pasv, Play.x, all_reverse] using k.2.2) (good_fair gd).1 b.1.1.2).fol
theorem pool_K (dc) : let g := dialOf P two R
    let Law B L := (PrivOn (design P two R) mde B L ∧ Count (design P two R) mde B L) ∧ Whole (design P two R) mde B L
    Law (inPool g) (leakK g) ∧ Law (fun x => inPool g x && corBase g dc x) (leakC g dc) ∧
    Law (fun x => inPool g x && corBase g dc x && plain0 g dc x) (leakBaseAnd .ancBlock dc) :=
  (twins_Q R hP hv hl hw mde).three (dial_ok hP hv R) ⟨rfl, rfl, fun _ => rfl⟩ dc
end LedgerRules.Criterion
#print axioms LedgerRules.Criterion.pool_K
