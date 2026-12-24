import LedgerRules.SafeDevice
import LedgerRules.GameFreeEnd
import LedgerRules.EitherOrderShift
/-! Profile W refines the box: the L facts of a whole bundle give each cell's S, also where L cells and S cells are mixed. Strip. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) {Hs : Hist}
abbrev Lw (W : Type) := LW W U Bool

def oaC (au z rest : W) (blinds : List W) (lo hi : U) : List (Call W) := (DomainTagNumber.al, [z, (val o).n2 lo hi]) ::
  (DomainTagNumber.A, [rkOf (val o) P (alOf o P z lo hi) (blinds.map (owOf (val o) au)), rest]) :: rkC o (alOf o P z lo hi) au blinds
/-- the S witness read off an L witness -/
def dS (x : SPub W U) (w : Lw W) : SWit W U Bool := ⟨w.au, alOf o P w.z w.lo w.hi, w.rest, w.blinds, if w.hd then x.k else w.lo, w.hi, []⟩
/-- calls of L, the item, and the box's message (listed as a proof aid; W does not evaluate it) -/
def callsL (x : SPub W U) (w : Lw W) : List (Call W) := oaC o P w.au w.z w.rest w.blinds w.lo w.hi ++
  oaC o P w.au w.zP w.restP w.blindsP w.lo w.hi ++ factC o (.s x) ++ [(DomainTagNumber.msg, [x.m, (val o).n2 (dS o P x w).lo w.hi])]
def shC (key th : W) (x : SPub W U) : Call W := (DomainTagNumber.sh, [key, th, itemS (val o) x])
def lkW (look : FactW W → Option (WitW W)) : Look W
  | .s x => (look (.k (.s x))).bind fun | .l w _ => some (.s (dS o P x w)) | _ => none
  | f => (look (.k f)).bind fun | .k w => some w | _ => none
variable {o P}
def witW (N : SC o P Hs) : FactW W × WitW W → List (Call W)
  | (.k (.s x), .l w _) => callsL o P x w
  | (.k f, .k w) => witC N (f, w)
  | (.l x _, .l w t) => shC o w.au t x :: callsL o P x w
  | (.row x _, .row k t) => [shC o k t x]
  | _ => []
/-- a true fact of profile W, its signatures passed by Sw, its calls listed -/
def TW (N : SC o P Hs) (Sw : W × W → Prop) (D : List (Call W)) (y : FactW W × WitW W) : Prop :=
  ∃ s, RW o P Hs y.1 y.2 = some s ∧ (∀ z ∈ s, Sw z) ∧ witW N y ⊆ D
variable (o P) in
/-- Hon: honest words; Pr au q: the device of au ran on q and signed -/
structure Log (sc : SReq W → List (Call W)) (D : List (Call W)) (Pr : W → SReq W → Prop) : Prop where
  dev : ∀ au q, Pr au q → (∃ ks, Dev o P D au q ks) ∧ q.cells ≠ [] ∧ sc q ⊆ D
  tau : ∀ au q, Pr au q → q.tau = none
/-- the box: a pair under an honest word is the message of a run -/
def Box (msg : SReq W → W) (Hon : W → Prop) (Pr : W → SReq W → Prop) (y : W × W) : Prop := Hon y.1 → ∃ q, Pr y.1 q ∧ y.2 = msg q
variable (o P)
def msgW (q : SReq W) : W := itemS (val o) (q.hd.spub o P q.lo)
def sigW (q : SReq W) : List (Call W) := factC o (.s (q.hd.spub o P q.lo))
abbrev SwOf := Box (msgW o P)
abbrev SgOf := Box (SReq.msg o P)
/-- a run signs either message -/
def Mix (Hon : W → Prop) (Pr : W → SReq W → Prop) (y : W × W) : Prop := Hon y.1 → ∃ q, Pr y.1 q ∧ (y.2 = q.msg o P ∨ y.2 = msgW o P q)
def LOk (Sw : W × W → Prop) (D : List (Call W)) (x : SPub W U) (w : Lw W) : Prop :=
  okL o P x w = true ∧ (w.hd = true → Sw (w.au, itemS (val o) x)) ∧ callsL o P x w ⊆ D
def HOk (Sw : W × W → Prop) (D : List (Call W)) (x : SPub W U) (w : SWit W U Bool) : Prop :=
  SOk o P box x w ∧ Sw (w.au, w.msg (val o) P x) ∧ callsS o P x w ⊆ D
/-- a device ran on q and signed -/
def RunOk (D : List (Call W)) (q : SReq W) : Prop := (∃ au ks, Dev o P D au q ks) ∧ q.cells ≠ [] ∧ sigW o P q ⊆ D ∧ q.tau = none
/-- y is the S item of a cell of b, or a message of its txid -/
def Names (b : Hd W) (y : W) : Prop := (∃ k < b.As.length, y = itemS (val o) (b.spub o P k)) ∨ ∃ lo hi, y = msgOf (val o) P (b.m o P) lo hi
/-- a word y passed Sw under x.1, and every run that signs y, in either profile, is a run on the box's message x.2 -/
def ViaAt (Sw : W × W → Prop) (D : List (Call W)) (b : Hd W) (x : W × W) : Prop :=
  ∃ y, Names o P b y ∧ Sw (x.1, y) ∧ ∀ q, RunOk o P D q → y = q.msg o P ∨ y = msgW o P q → x.2 = q.msg o P
def Via (Sw : W × W → Prop) (D : List (Call W)) (x : W × W) : Prop :=
  ∃ (b : Hd W) (r : W), ((DomainTagNumber.msg, [b.m o P, r]) ∈ D ∧ mC o b ⊆ D ∧ b.short = true) ∧ x.2 = o.H DomainTagNumber.msg [b.m o P, r] ∧ ViaAt o P Sw D b x
/-- evidence for each S fact of b, in either profile -/
def EvS (Sw : W × W → Prop) (D : List (Call W)) (b : Hd W) : Prop := ∀ k < b.As.length,
  (∃ w, LOk o P Sw D (b.spub o P k) w) ∨ (mC o b ⊆ D ∧ b.short = true) ∧ ∃ w, HOk o P Sw D (b.spub o P k) w
variable (Hs) in
/-- evidence for f: a witness of the recursive design under Au that has Q, or an L witness -/
def Ev (Au : Auth) (Q : Fact W × Wit W → Prop) (Sw : W × W → Prop) (D : List (Call W)) (f : Fact W) : Prop :=
  (∃ w, True1 o P Hs Au Sw (f, w) ∧ Q (f, w)) ∨ ∃ x w, f = .s x ∧ LOk o P Sw D x w
variable {o P}

variable {N : Slot o P Hs} {D : List (Call W)} {Hon : W → Prop} {Pr : W → SReq W → Prop} {look : FactW W → Option (WitW W)} {Sw : W × W → Prop}
theorem ViaAt.mix {b x} (L : Log o P (sigW o P) D Pr) (h : ViaAt o P (Mix o P Hon Pr) D b x) : SgOf o P Hon Pr x := fun n =>
  let ⟨_, _, a, b⟩ := h; let ⟨q, p, e⟩ := a n; let ⟨⟨k, d⟩, g⟩ := L.dev _ q p; ⟨q, p, b q ⟨⟨_, k, d⟩, g.1, g.2, L.tau _ q p⟩ e⟩
theorem Via.mix {x} (L : Log o P (sigW o P) D Pr) (h : Via o P (Mix o P Hon Pr) D x) : SgOf o P Hon Pr x := let ⟨_, _, _, _, h⟩ := h; h.mix L
theorem Via.box {b x} (L : Log o P (sigW o P) D Pr) (h : ViaAt o P (SwOf o P Hon Pr) D b x) : SgOf o P Hon Pr x :=
  let ⟨y, t, a, g⟩ := h; ViaAt.mix (b := b) L ⟨y, t, fun n => let ⟨q, p, e⟩ := a n; ⟨q, p, .inr e⟩, g⟩
theorem Wd.weak {Au Sg' l f} (g : ∀ x, Sw x → Sg' x) (h : Wd Au N Sw D l f) : Wd Au N Sg' D l f :=
  let ⟨w, a, b, c, d⟩ := h; ⟨w, a, b, c, fun x s p q => g _ (d x s p q)⟩
theorem okL_ok (on : ∀ c, P.off c = false) {x : SPub W U} {w : Lw W} (h : okL o P x w = true) : w.blinds.length = P.C ∧ w.blindsP.length = P.C ∧
    x.A = openA (val o) P w.au w.z w.rest w.blinds w.lo w.hi ∧ x.k < w.hi ∧
    (w.hd = false → w.lo < x.k ∧ x.Ap = openA (val o) P w.au w.zP w.restP w.blindsP w.lo w.hi) := by
  simp only [okL, Par.ok, Lcore, all_cons, all_nil, on, Chk.ok, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨a, b⟩, d, e, f, g, _⟩ := h
  exact ⟨a, b, by simpa using d, by simpa using e, fun n => ⟨by simpa [n] using f, by simpa [n] using g⟩⟩
theorem TW.s {N : SC o P Hs} {x w} (on : ∀ c, P.off c = false) (h : TW N Sw D (.k (.s x), w)) : ∃ v t, w = .l v t ∧ LOk o P Sw D x v := by
  obtain ⟨s, r, g, cs⟩ := h
  cases w with
  | l w t =>
    simp only [RW, on, Option.ite_none_right_eq_some, Option.some.injEq] at r
    exact ⟨w, t, rfl, r.1, fun n => g _ (by simp [← r.2, n]), cs⟩
  | k => cases r
  | row => cases r
theorem sign_some (hP : P.Ok) {Au chk sd q r} (h : ChainCircuits.sign o P Au chk sd q = some r) : q.cells ≠ [] := by
  unfold ChainCircuits.sign at h; split at h
  · next t => intro e; simp [SReq.cks, hP.on, e] at t
  · cases h
theorem R_box {x} {w : SWit W U Bool} (l : w.blinds.length = P.C) (a : w.auth = []) (h : SOk o P box x w) : (R o P Hs box (.s x) (.s w)).isSome := by
  simp [R, S, Par.ok, Chk.ok, box, h.rng.1, h.rng.2, ← h.opn, l, a]
/-- STRIP. L and a row under one vk give the S fact, with no signature but the row's. -/
theorem strip_sound (nc : NC o.H (zero o) D) {x v w th key th' s0 s} (a : RW o P Hs (.l x v) (.l w th) = some s0)
    (b : RW o P Hs (.row x v) (.row key th') = some s) (c1 : shC o w.au th x ∈ D) (c2 : shC o key th' x ∈ D) :
    ∃ s', RW o P Hs (.k (.s x)) (.l w th) = some s' ∧ s' ⊆ s := by
  simp only [RW, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at a b ⊢
  refine ⟨_, ⟨a.1.1, rfl⟩, ?_⟩
  split
  · next h => rw [← b.2, (cons.inj (nc.args c1 c2 ((a.1.2.resolve_left (by simp [h.1])).symm.trans b.1)).2).1]
  · exact nil_subset _
theorem TW.strip {N : SC o P Hs} (nc : NC o.H (zero o) D) {x v w w'} (a : TW N Sw D (.l x v, w)) (b : TW N Sw D (.row x v, w')) :
    TW N Sw D (.k (.s x), w) := by
  obtain ⟨_, r1, _, c1⟩ := a; obtain ⟨_, r2, g, c2⟩ := b
  cases w with
  | k => cases r1
  | row => cases r1
  | l => cases w' with
    | k => cases r2
    | l => cases r2
    | row => exact let ⟨s, r, u⟩ := strip_sound nc r1 r2 (c1 (.head _)) (c2 (.head _)); ⟨s, r, fun z m => g z (u m), (cons_subset.1 c1).2⟩
variable (c : Cx o P D)
include c
theorem Cx.al {z z' lo lo' hi hi'} (a : (DomainTagNumber.al, [z, (val o).n2 lo hi]) ∈ D) (b : (DomainTagNumber.al, [z', (val o).n2 lo' hi']) ∈ D)
    (e : alOf o P z lo hi = alOf o P z' lo' hi') : lo = lo' ∧ hi = hi' := by
  simp only [alOf, u_on c.ok.on] at e; exact c.num.n2 (c.two a b e).2
/-- two openings of one cell word: one au, one al -/
theorem Cx.oa {au z r blinds lo hi au' al r' blinds'} (a : oaC o P au z r blinds lo hi ⊆ D) (b : rkC o al au' blinds' ⊆ D)
    (b' : (DomainTagNumber.A, [rkOf (val o) P al (blinds'.map (owOf (val o) au')), r']) ∈ D) (l : blinds.length = P.C)
    (e : openA (val o) P au z r blinds lo hi = cellOf (val o) (rkOf (val o) P al (blinds'.map (owOf (val o) au'))) r') : au = au' ∧ alOf o P z lo hi = al := by
  simp only [oaC, rkC, cons_subset] at a b
  obtain ⟨e1, e2⟩ := c.rk a.2.2.1 b.1 (c.two a.2.1 b' e).1
  refine ⟨?_, e1⟩
  match blinds, blinds', e2, a, b, l with
  | [], _, _, _, _, l => have := c.ok.C.1; simp at l; omega
  | x :: _, y :: _, e2, a, b, _ => exact (c.two (a.2.2.2 (.head _)) (b.2 (.head _)) (cons.inj e2).1).1
/-- a cell that the device opened names the device's range -/
theorem Cx.dev_open {au' q ks i au z r blinds lo hi} (d : Dev o P D au' q ks) (lt : i < q.cells.length) (a : oaC o P au z r blinds lo hi ⊆ D)
    (l : blinds.length = P.C) (e : q.hd.As.getD (q.lo + i) (zero o) = openA (val o) P au z r blinds lo hi) : lo = .ofNat q.lo ∧ hi = .ofNat q.hi := by
  obtain ⟨⟨lk, q1, q2, q3, _⟩, q4, q5⟩ := d.cell i _ (getElem?_eq_getElem lt)
  rw [getD_eq_getElem?_getD, q1] at e
  exact c.al (a (.head _)) q5 (c.oa a q4 (q3 ▸ q2.1 (.tail _ (.head _))) l (e.symm.trans (by rw [← q3]; rfl))).2
theorem HOk.msg {x w q} (h : HOk o P Sw D x w) (r : RunOk o P D q) (e : w.msg (val o) P x = q.msg o P ∨ w.msg (val o) P x = msgW o P q) :
    w.msg (val o) P x = q.msg o P := e.resolve_right fun e => by
  simp only [SWit.msg, msgOf, u_on c.ok.on] at e
  cases (c.nc.args (h.2.2 (.tail _ (.tail _ (.head _)))) (r.2.2.1 (.head _)) e).1
theorem Via.of {b : Hd W} {k} {w : SWit W U Bool} (mc : mC o b ⊆ D) (sh : b.short = true) (cs : callsS o P (b.spub o P k) w ⊆ D) :
    Via o P Sw D (w.au, w.msg (val o) P (b.spub o P k)) ↔ ViaAt o P Sw D b (w.au, w.msg (val o) P (b.spub o P k)) :=
  have e : w.msg (val o) P (b.spub o P k) = o.H DomainTagNumber.msg [b.m o P, (val o).n2 w.lo w.hi] := by simp only [SWit.msg, msgOf, u_on c.ok.on]; rfl
  have m := cs (.tail _ (.tail _ (.head _)))
  ⟨fun ⟨_, _, a, u, g⟩ => c.hd mc a.2.1 sh a.2.2 (c.two m a.1 (e.symm.trans u)).1 ▸ g, fun g => ⟨b, _, ⟨m, mc, sh⟩, e, g⟩⟩
theorem BOk.at {Au z} (h : BOk Au N (Via o P Sw D) D z) : BOk Au N (ViaAt o P Sw D z.b.toHd) D z :=
  { h with s := fun k l => let ⟨a, b, g⟩ := h.s k l; ⟨a, b, (Via.of c (mC_sub h.hd) h.short b).1 g⟩ }
/-- down the chain to a signed cell -/
theorem chainM {b : Hd W} (h : EvS o P Sw D b) : ∀ k < b.As.length, ∀ w, LOk o P Sw D (b.spub o P k) w →
    ∃ y, Names o P b y ∧ Sw (w.au, y) ∧ ∀ q, RunOk o P D q → y = q.msg o P ∨ y = msgW o P q → b.m o P = q.hd.m o P ∧
      w.lo = .ofNat q.lo ∧ w.hi = .ofNat q.hi ∧ (w.hd = true → (.ofNat k : U) = .ofNat q.lo) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l w ⟨ok, sg, cs⟩
    obtain ⟨l1, l2, a1, _, a2⟩ := okL_ok c.ok.on ok
    simp only [callsL, append_subset] at cs
    cases hd : w.hd with
    | true =>
      refine ⟨_, .inl ⟨_, l, rfl⟩, sg hd, fun q ⟨⟨_, _, d⟩, ne, fc, t⟩ e => ?_⟩
      rcases e with e | it
      · simp only [SReq.msg, msgOf, u_on c.ok.on] at e
        cases (c.nc.args (cs.1.2 (.head _)) (d.msg t) e).1
      have x := (itemS_bind c.num it).resolve_right fun g => g.1 (c.nc.args (cs.1.2 (.head _)) (fc (.head _)) g.2).2
      simp only [Hd.spub, SPub.mk.injEq] at x a1
      have := c.dev_open d (length_pos_iff.2 ne) cs.1.1.1 l1 (x.1.symm.trans a1)
      exact ⟨x.2.2.1, this.1, this.2, fun _ => x.2.1⟩
    | false =>
      obtain ⟨lt, ap⟩ := a2 hd
      cases k with
      | zero => exact absurd lt UInt64.not_lt_zero
      | succ j =>
        rcases h j (by omega) with ⟨v, ov⟩ | ⟨⟨mc, sh⟩, v, ov⟩
        · have cv := ov.2.2; simp only [callsL, oaC, append_subset, cons_subset] at cv
          obtain ⟨e1, e2⟩ := c.oa cs.1.1.2 cv.1.1.1.2.2 cv.1.1.1.2.1 l2 (ap.symm.trans (okL_ok c.ok.on ov.1).2.2.1)
          obtain ⟨e2, e3⟩ := c.al (cs.1.1.2 (.head _)) cv.1.1.1.1 e2
          obtain ⟨y, n, s, g⟩ := ih j (by omega) (by omega) v ov
          exact ⟨y, n, e1 ▸ s, fun q r e => let ⟨m, lo, hi, _⟩ := g q r e; ⟨m, e2.trans lo, e3.trans hi, nofun⟩⟩
        · have cv := ov.2.2; simp only [callsS, append_subset, cons_subset] at cv
          refine ⟨_, .inr ⟨_, _, rfl⟩, (c.oa cs.1.1.2 (cons_subset.2 ⟨cv.1.1, cv.2⟩) cv.1.2.1 l2 (ap.symm.trans ov.1.opn)).1 ▸ ov.2.1, fun q r e => ?_⟩
          have e := ov.msg c r e
          obtain ⟨⟨_, _, d⟩, ne, _, t⟩ := r
          simp only [SReq.msg, SWit.msg, msgOf, u_on c.ok.on] at e
          obtain ⟨m, r⟩ := c.two cv.1.2.2.1 (d.msg t) e
          cases c.hd mc d.hd.1 sh d.hd.2 m
          have g := ov.1.rng; have := d.hi ne
          rw [(c.num.n2 r).1, (c.num.n2 r).2, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at g
          simp only [Hd.spub, UInt64.toNat_ofNat', Hd.short, Bool.and_eq_true, decide_eq_true_eq, SReq.hi] at g sh this
          have := c.dev_open (i := j - q.lo) d (by omega) cs.1.1.2 l2 (by rw [show q.lo + (j - q.lo) = j by omega]; exact ap)
          exact ⟨rfl, this.1, this.2, nofun⟩
theorem LOk.box {b : Hd W} (h : EvS o P Sw D b) {k w} (lt : k < b.As.length) (g : LOk o P Sw D (b.spub o P k) w) :
    True1 o P Hs box (ViaAt o P Sw D b) (.s (b.spub o P k), .s (dS o P (b.spub o P k) w)) ∧ callsS o P (b.spub o P k) (dS o P (b.spub o P k) w) ⊆ D := by
  obtain ⟨l1, _, a1, a2, a3⟩ := okL_ok c.ok.on g.1
  have cs : callsS o P (b.spub o P k) (dS o P (b.spub o P k) w) ⊆ D := by
    have cs := g.2.2; simp only [callsL, oaC, rkC, append_subset, cons_subset] at cs
    exact append_subset.2 ⟨cons_subset.2 ⟨cs.1.1.1.2.2.1, cons_subset.2 ⟨cs.1.1.1.2.1, cons_subset.2 cs.2⟩⟩, cs.1.1.1.2.2.2⟩
  refine ⟨⟨R_box l1 rfl ⟨a1, ⟨?_, a2⟩, rfl⟩, ?_⟩, cs⟩
  · cases hd : w.hd <;> simp only [dS, hd]; exact UInt64.le_of_lt (a3 hd).1; exact UInt64.le_refl _
  · rintro _ _ ⟨⟩ ⟨⟩
    obtain ⟨y, n, s, u⟩ := chainM c h k lt w g
    refine ⟨y, n, s, fun q r e => ?_⟩
    obtain ⟨m, lo, hi, hd⟩ := u q r e
    show msgOf (val o) P (b.m o P) (if w.hd then .ofNat k else w.lo) w.hi = _
    rw [SReq.msg, m, hi]; congr 1; split; exact hd ‹_›; exact lo
/-- REFINEMENT. The evidence of a whole bundle under W gives the box's facts, cell by cell. -/
theorem refine_W {b : Body W} {a} (h : ∀ f ∈ b.facts o P a, ∃ w, look (.k f) = some w ∧ TW N.sc Sw D (.k f, w)) :
    ∀ f ∈ b.facts o P a, Wd box N (ViaAt o P Sw D b.toHd) D (lkW o P look) f := fun f mf => by
  obtain ⟨w, e, g⟩ := h f mf
  obtain ⟨k, mk, m⟩ := mem_flatMap.1 mf
  simp only [c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · obtain ⟨s, r, _, cs⟩ := g
    cases w with
    | k w => exact ⟨w, by simp only [lkW, e]; rfl, Option.isSome_iff_exists.2 ⟨s, r⟩, cs, nofun⟩
    | l => cases r
    | row => cases r
  · obtain ⟨w, t, rfl, u⟩ := g.s c.ok.on
    have := LOk.box (Hs := Hs) c (fun j l => let ⟨_, _, g⟩ := h _ (mem_facts c.ok l).2; let ⟨w, _, _, g⟩ := g.s c.ok.on; .inl ⟨w, g⟩) (mem_range.1 mk) u
    exact ⟨_, by simp only [lkW, e]; rfl, this.1.1, this.2, this.1.2⟩
theorem Wd.via {b : Body W} {a l f} (mc : mC o b.toHd ⊆ D) (sh : b.short = true) (mf : f ∈ b.facts o P a) (h : Wd box N (ViaAt o P Sw D b.toHd) D l f) :
    Wd box N (Via o P Sw D) D l f := by
  obtain ⟨w, e, r, cs, g⟩ := h
  refine ⟨w, e, r, cs, fun x s p q => ?_⟩
  obtain ⟨k, _, m⟩ := mem_flatMap.1 mf
  simp only [c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at m
  have t := g x s p q
  rcases m with rfl | rfl <;> cases p; cases q
  exact (Via.of c mc sh cs).2 t
/-- the same with evidence in either profile, cell by cell -/
theorem refine_M {Au Q} (hQ : ∀ x w, Q (.s x, .s w) ↔ callsS o P x w ⊆ D) {b : Body W} {a} (mc : mC o b.toHd ⊆ D) (sh : b.short = true)
    (h : ∀ f ∈ b.facts o P a, Ev o P Hs Au Q Sw D f) : ∀ f ∈ b.facts o P a, ∃ w, True1 o P Hs box (Via o P Sw D) (f, w) ∧ Q (f, w) := fun f mf => by
  have ev : ∀ {x}, Ev o P Hs Au Q Sw D (.s x) → (∃ w, LOk o P Sw D x w) ∨ ∃ w, HOk o P Sw D x w ∧ w.blinds.length = P.C ∧ w.auth = [] := by
    rintro x (⟨w, ⟨r, sg⟩, cs⟩ | ⟨_, w, ⟨⟩, g⟩)
    · cases w with
      | s w =>
        simp only [R, Option.isSome_iff_exists, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq] at r
        obtain ⟨_, ⟨⟨l, _⟩, r⟩, _⟩ := r
        have r := S_ok c.ok.on r
        exact .inr ⟨{ w with auth := [] }, ⟨⟨r.opn, r.rng, rfl⟩, sg x w rfl rfl, (hQ x w).1 cs⟩, l, rfl⟩
      | v => cases r
      | d => cases r
    · exact .inl ⟨w, g⟩
  have g := h f mf
  obtain ⟨k, mk, m⟩ := mem_flatMap.1 mf
  simp only [c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · obtain ⟨w, ⟨r, _⟩, cs⟩ | ⟨_, _, ⟨⟩, _⟩ := g
    exact ⟨w, ⟨by cases w <;> exact r, nofun⟩, cs⟩
  · rcases ev g with ⟨w, g⟩ | ⟨w, g, l, e⟩
    · have t := LOk.box (Hs := Hs) c (fun j l => (ev (h _ (mem_facts c.ok l).2)).imp_right fun ⟨w, g, _⟩ => ⟨⟨mc, sh⟩, w, g⟩) (mem_range.1 mk) g
      exact ⟨_, ⟨t.1.1, by rintro _ _ ⟨⟩ ⟨⟩; exact (Via.of c mc sh t.2).2 (t.1.2 _ _ rfl rfl)⟩, (hQ ..).2 t.2⟩
    · exact ⟨.s w, ⟨R_box l e g.1, by rintro _ _ ⟨⟩ ⟨⟩; exact (Via.of c mc sh g.2.2).2 ⟨_, .inr ⟨_, _, rfl⟩, g.2.1, fun _ => g.msg c⟩⟩, (hQ ..).2 g.2.2⟩
omit c
/-- Bare ledger, profile W: an S fact is in the table stripped, or as L and a row under one word. B: devices, keys, notes. -/
theorem bare_W (hP : P.Ok) (num : NumInj o) (B : List (Call W)) {ch s} {X : List (FactW W × WitW W)} (h : Chain o P Hs ch s) (u : OneUse ch)
    (t : ∀ y ∈ X, ∃ s, RW o P Hs y.1 y.2 = some s ∧ ∀ z ∈ s, Sw z) (cv : ∀ b ∈ ch, ∀ y ∈ b.flatten, ∀ f ∈ y.1.facts o P y.2.2,
      .k f ∈ X.map (·.1) ∨ ∃ x v, f = .s x ∧ .l x v ∈ X.map (·.1) ∧ .row x v ∈ X.map (·.1)) :
    let D := (chainC N.sc ch ++ B) ++ X.flatMap (witW N.sc)
    OrBad o.H (zero o) (chainC N.sc ch ++ B) X (witW N.sc) (WitChain box N (Via o P Sw D) D ch) := by
  classical
  intro D
  refine orBad fun nc => ?_
  have c : Cx o P D := ⟨nc, num, hP⟩
  have tw : ∀ {f}, f ∈ X.map (·.1) → ∃ w, TW N.sc Sw D (f, w) := fun m => by
    obtain ⟨y, my, rfl⟩ := mem_map.1 m
    exact let ⟨s, a, b⟩ := t y my; ⟨y.2, s, a, b, fun _ g => mem_append_right _ (mem_flatMap.2 ⟨y, my, g⟩)⟩
  let lk := fun f => if h : ∃ w, TW N.sc Sw D (f, w) then some h.choose else none
  have e : (ch.map fun b => ((b, lkW o P lk, 0) : WBlk W)).map (·.1) = ch := by simp [Function.comp_def]
  have sh : ∀ b ∈ ch, ∀ y ∈ b.flatten, y.1.short = true := fun b m y my => by
    obtain ⟨p, r, rfl⟩ := append_of_mem m
    obtain ⟨_, c1, _⟩ := Chain.suffix h
    cases c1 with
    | cons c0 a => exact (((c0.spec hP N.toSound).apply_inv hP N.toSound a).1 y my).short
  have H := link (Au := box) (Sg := Via o P Sw D) (N := N) c (e.symm ▸ h) (e.symm ▸ by simp [D]) (fun l m y my => by
      obtain ⟨b, mb, rfl⟩ := mem_map.1 m
      refine fun f mf => (refine_W c (fun f mf => ?_) f mf).via c (mC_sub fun _ q => mem_append_left _ (mem_append_left _ (mem_append_right _
        (mem_flatMap.2 ⟨b, mb, mem_flatMap.2 ⟨y, my, q⟩⟩)))) (sh b mb y my) mf
      have g : ∃ w, TW N.sc Sw D (.k f, w) := (cv b mb y my f mf).elim tw fun ⟨_, _, e, p, q⟩ =>
        let ⟨w, p⟩ := tw p; let ⟨_, q⟩ := tw q; ⟨w, e ▸ p.strip nc q⟩
      exact ⟨_, dite_eq_left g, g.choose_spec⟩)
    (by rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkZ_b, e]; exact u)
  rw [e] at H
  exact ⟨c, _, by rw [mkZ_b, e], H, H.ledger c⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.bare_W
#print axioms LedgerRules.Safe.strip_sound
#print axioms LedgerRules.Safe.refine_M
