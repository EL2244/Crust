import Model.PP.BatchGen
set_option linter.unusedSectionVars false
namespace E2E.PP.B
open Lean.Grind MM Fields Classical E2E.PE
open MM.Packed.Lay (nS nW baseW isrc iρb oS oU oX oE)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Par.task Par.lay

section
variable (R : Par) (t : RunSt)
def aX (ω : Om) (j : Id) (n : Nat) : FP := R.addShare (R.viewAt ω t j) j (R.xsP (R.viewAt ω t j) j (t.tr j)) n
def aR (ω : Om) (j : Id) (n : Nat) : Fq := R.rounded (R.viewAt ω t j) j (R.xsP (R.viewAt ω t j) j (t.tr j)) n
noncomputable def roundAmt {F : Type} [Field F] (u : Id → Nat → F) : Amt F := fun l a b n =>
  if l = .round ∧ n < 3840 * R.task.Kc then padAmt R.D (R.hon R.D) (fun j => if j ∈ R.hon R.D then u j n else 0) a b else 0
variable {R t} {c0 : List Common} (G : CoreSpec R t c0)
noncomputable def mkB (a' : Nat → Nat → FP) (b' : Nat → FP) (c' : Nat → Fq) (TX : Id → Nat → FP) (bk : Bx → Fin (2 ^ 128))
    (ω : Om) : Om :=
  tr ⟨roundAmt R fun j n => TX j n - aX R t ω j n - R.wt ptP j * ((b' (R.xAt n) - secW R ω t (R.xAt n)) * ell ptP R.cOld (ptP j)),
      roundAmt R fun j n => aR R t ω j n - roundQ n (TX j n) (ditherB R t bk j n) +
        R.wt ptQ j * ((c' n - secQ R ω t n) * ell ptQ R.cOld (ptQ j))⟩
    ((G.core a' b' c' ω).1, (G.core a' b' c' ω).2.1, bk)
structure Sums (b' : Nat → FP) (c' : Nat → Fq) (TX : Id → Nat → FP) (bk : Bx → Fin (2 ^ 128)) (ω : Om) : Prop where
  p : ∀ n, n < 3840 * R.task.Kc → lsum (R.hon R.D) (fun j => TX j n - aX R t ω j n) = b' (R.xAt n) - secW R ω t (R.xAt n)
  q : ∀ n, n < 3840 * R.task.Kc → lsum (R.hon R.D) (fun j => roundQ n (TX j n) (ditherB R t bk j n) - aR R t ω j n)
    = c' n - secQ R ω t n
end

section
variable {F : Type} [Field F] {R : Par}
theorem roundAmt_off (u : Id → Nat → F) {l : Lab} (hl : l ≠ .round) (a b : Id) (n : Nat) : roundAmt R u l a b n = 0 :=
  if_neg fun x => hl x.1
theorem roundAmt_congr {u u' : Id → Nat → F} (e : ∀ j ∈ R.hon R.D, ∀ n, n < 3840 * R.task.Kc → u j n = u' j n) :
    roundAmt R u = roundAmt R u' := by
  funext l a b n
  unfold roundAmt
  split
  · rename_i c
    congr 1; funext j
    split
    · exact e j ‹_› n c.2
    · rfl
  · rfl
theorem roundAmt_quiet (h : R.Ok) (hk : R.pk) (u : Id → Nat → F) : Quiet R.C (roundAmt R u) := fun l a b n x => by
  have := (task_eq h hk).2.2.2
  unfold roundAmt
  split
  · rename_i c
    refine padAmt_zero _ _ _ fun y => ?_
    have a1 := (mem_hon.1 y.1).2; have a2 := (mem_hon.1 y.2).2
    rcases x with x | x | x
    · rw [a1] at x; cases x
    · rw [a2] at x; cases x
    · omega
  · rfl
theorem roundAmt_pad (h : R.Ok) {u : Id → Nat → F} {n : Nat} (hn : n < 3840 * R.task.Kc)
    (hu : lsum (R.hon R.D) (fun j => u j n) = 0) {j : Id} (hj : j ∈ R.hon R.D) :
    pad Fin.val R.D (fun a b => roundAmt R u .round a b n) j = u j n := by
  have e : (fun a b => roundAmt R u .round a b n) =
      padAmt R.D (R.hon R.D) fun j => if j ∈ R.hon R.D then u j n else 0 := by
    funext a b; exact if_pos ⟨rfl, hn⟩
  rw [e, padAmt_spec (H := R.hon R.D) (D_nodup h) ((D_nodup h).filter _) (fun i hi => (mem_hon.1 hi).1)
    (by rw [← hu]; exact lsum_congr fun i hi => if_pos hi) j hj, if_pos hj]
end

theorem sendP_side (R : Par) (v : View) (i : Id) (tr : List Reply) :
    (R.sendP v i tr).tell = (if tr.length = 0 then .nil else if tr.length ≤ 9 then
      (if tr.length = 1 ∧ i ∈ R.D then ⟨[], tab (3840 * R.task.Kc) fun n =>
          R.rounded v i (R.xsP v i tr) n - R.wt ptQ i * R.onQ v i tr n + padAt v.s.q .round R.D i n⟩
        else if tr.length = 2 ∧ i ∈ R.S then
          ⟨tab 40 (R.rowP (tr.map (·.com)) fun n => ((rowL.lam (n % 3840) : Int) : FP) * R.onW v i tr (R.xAt n)),
            tab 40 (R.rowP (tr.map (·.com)) (R.onQ v i tr))⟩ else .nil) else .nil) ∧
    (R.sendP v i tr).seeds = (if tr.length = 0 then [] else if tr.length ≤ 9 then
      (if tr.length = 2 ∧ i ∈ R.D then (R.pDraw (tr.map (·.com))).1.map v.blk else []) else []) ∧
    (R.sendP v i tr).plain = (fun _ => .nil) ∧ (R.sendP v i tr).kept = fun _ => .nil := by
  unfold Par.sendP
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [apply_ite Msg.tell, ite_self]
  · simp only [apply_ite Msg.seeds, ite_self]
  · simp only [apply_ite Msg.plain, ite_self]
  · simp only [apply_ite Msg.kept, ite_self]

variable {R : Par} (h : R.Ok) (hk : R.pk) {t : RunSt} {c0 : List Common} (G : CoreSpec R t c0)
  {a' : Nat → Nat → FP} {b' : Nat → FP} {c' : Nat → Fq} {TX : Id → Nat → FP} {bk : Bx → Fin (2 ^ 128)} {ω : Om}

theorem aR_eq (ω : Om) (j : Id) (n : Nat) : aR R t ω j n = roundQ n (aX R t ω j n) (aE R t ω j n) := rfl
theorem mkB_blk : (mkB G a' b' c' TX bk ω).2.2 = bk := rfl
theorem mkB_near : Near (mkB G a' b' c' TX bk ω) (G.core a' b' c' ω) := fun x hx _ => by
  simp only [mkB, tr, trF, roundAmt_off _ hx]
  constructor <;> grind
theorem in_out {n : Nat} (hn : n < 3840 * R.task.Kc) : R.xAt n < baseW R.task ∧ R.xAt n < nW R.task + 12 ∧ n < R.task.n2 := by
  have := xAt_lt R hn; have := oS_le R.task; omega
include h hk
theorem mkB_pads (s : Sums b' c' TX bk ω (R := R) (t := t)) {j : Id} (hj : j ∈ R.hon R.D) {n : Nat} (hn : n < 3840 * R.task.Kc) :
    padAt (R.viewAt (mkB G a' b' c' TX bk ω) t j).s.p .round R.D j n = padAt (R.viewAt ω t j).s.p .round R.D j n +
      (TX j n - aX R t ω j n - R.wt ptP j * ((b' (R.xAt n) - secW R ω t (R.xAt n)) * ell ptP R.cOld (ptP j))) ∧
    padAt (R.viewAt (mkB G a' b' c' TX bk ω) t j).s.q .round R.D j n = padAt (R.viewAt ω t j).s.q .round R.D j n +
      (aR R t ω j n - roundQ n (TX j n) (ditherB R t bk j n) + R.wt ptQ j * ((c' n - secQ R ω t n) * ell ptQ R.cOld (ptQ j))) := by
  have far := (G.core_far a' b' c' ω).1
  have wP := wt_ellB (p := P) (by decide) h
  have wQ := wt_ellB (p := q) (by decide) h
  unfold Par.viewAt mkB
  generalize (t.join j).getD _ = J
  constructor
  · rw [padAt_sh (view_tr (roundAmt_quiet h hk _) (roundAmt_quiet h hk _) _ j J).1 trivial, roundAmt_pad h hn _ hj]
    · congr 1; exact padAt_mix _ (fun x hx => (far x (.inl hx)).1) _ _
    · rw [lsum_sub, s.p n hn, lsum_congr (g := fun j => (b' (R.xAt n) - secW R ω t (R.xAt n)) *
        (R.wt ptP j * ell ptP R.cOld (ptP j))) fun _ _ => by grind, lsum_mul_left, wP]; grind
  · rw [padAt_sh (view_tr (roundAmt_quiet h hk _) (roundAmt_quiet h hk _) _ j J).2.1 trivial, roundAmt_pad h hn _ hj]
    · congr 1; exact padAt_mix _ (fun x hx => (far x (.inl hx)).2) _ _
    · have := s.q n hn
      rw [lsum_sub] at this
      rw [lsum_add, lsum_sub, lsum_congr (f := fun j => R.wt ptQ j * ((c' n - secQ R ω t n) * ell ptQ R.cOld (ptQ j)))
        (g := fun j => (c' n - secQ R ω t n) * (R.wt ptQ j * ell ptQ R.cOld (ptQ j))) fun _ _ => by grind,
        lsum_mul_left, wQ]; grind
variable (g : Good R ω t c0) (tg : G.Tg (secS R ω t) (secW R ω t) (secQ R ω t) a' b' c')
include g tg
theorem mkB_X (s : Sums b' c' TX bk ω (R := R) (t := t)) {j : Id} (hj : j ∈ R.hon R.D) {n : Nat} (hn : n < 3840 * R.task.Kc) :
    aX R t (mkB G a' b' c' TX bk ω) j n = TX j n := by
  have e1 := (G.core_sh a' b' c' ω _ g tg (mkB_near G (TX := TX) (bk := bk))).1 _ (in_out hn).2.1 j (honD_honS h hj)
  have e2 := (mkB_pads h hk G (a' := a') s hj hn).1
  have e3 : aX R t ω j n = R.wt ptP j * atW R ω t j (R.xAt n) + padAt (R.viewAt ω t j).s.p .round R.D j n := rfl
  show R.wt ptP j * atW R _ t j (R.xAt n) + padAt _ .round R.D j n = _
  rw [e1, e2, e3]; grind
theorem mkB_rounding (s : Sums b' c' TX bk ω (R := R) (t := t)) {j : Id} (hj : j ∈ R.hon R.D) {n : Nat} (hn : n < 3840 * R.task.Kc) :
    aR R t (mkB G a' b' c' TX bk ω) j n - R.wt ptQ j * atQ R (mkB G a' b' c' TX bk ω) t j n +
        padAt (R.viewAt (mkB G a' b' c' TX bk ω) t j).s.q .round R.D j n
      = aR R t ω j n - R.wt ptQ j * atQ R ω t j n + padAt (R.viewAt ω t j).s.q .round R.D j n := by
  have e1 := (G.core_sh a' b' c' ω _ g tg (mkB_near G (TX := TX) (bk := bk))).2 _ (in_out hn).2.2 j (honD_honS h hj)
  have e2 := (mkB_pads h hk G (a' := a') s hj hn).2
  have e3 : aR R t (mkB G a' b' c' TX bk ω) j n = roundQ n (TX j n) (ditherB R t bk j n) := by
    rw [aR_eq, mkB_X h hk G g tg s hj hn]; rfl
  rw [e1, e2, e3]; grind
theorem mkB_send (hS : Struct R t c0) (ok : R.pDrawOk (R.pDraw c0).1 (R.pDraw c0).2) (s : Sums b' c' TX bk ω (R := R) (t := t))
    (au : ∀ c ∈ (R.pDraw c0).1, (∀ m, m < 3840 → b' (R.xAt (3840 * c + m)) = secW R ω t (R.xAt (3840 * c + m)) ∧
      c' (3840 * c + m) = secQ R ω t (3840 * c + m)) ∧ ∀ x : Bx, x.2.1.val = c → bk x = ω.2.2 x) :
    SameSend R ω t (mkB G a' b' c' TX bk ω) := fun j hj r hr => by
  have three := G.core_send a' b' c' ω _ g tg (mkB_near G (TX := TX) (bk := bk)) j hj r hr
  have sh := G.core_sh a' b' c' ω _ g tg (mkB_near G (TX := TX) (bk := bk))
  have jh := (mem_hon.1 hj).2
  have dr : ((t.tr j).take r).length = 2 → R.pDraw (((t.tr j).take r).map (·.com)) = R.pDraw c0 := fun e => by
    have e1 : 2 ≤ r := by rw [List.length_take] at e; omega
    unfold Par.pDraw
    rw [← hS.coms j hj, List.map_take]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show 1 < r by omega, show 1 < 16 by omega, if_true]
  obtain ⟨x1, x2, x3, x4⟩ := sendP_side R (R.viewAt (mkB G a' b' c' TX bk ω) t j) j ((t.tr j).take r)
  obtain ⟨y1, y2, y3, y4⟩ := sendP_side R (R.viewAt ω t j) j ((t.tr j).take r)
  have side : (R.sendP (R.viewAt (mkB G a' b' c' TX bk ω) t j) j ((t.tr j).take r)).tell =
      (R.sendP (R.viewAt ω t j) j ((t.tr j).take r)).tell ∧
      (R.sendP (R.viewAt (mkB G a' b' c' TX bk ω) t j) j ((t.tr j).take r)).seeds =
      (R.sendP (R.viewAt ω t j) j ((t.tr j).take r)).seeds := by
    rw [x1, x2, y1, y2]
    by_cases c0' : ((t.tr j).take r).length = 0
    · simp only [c0', if_true, and_self]
    have r0 : r ≠ 0 := fun e => c0' (by rw [e]; rfl)
    simp only [onQ_take R _ j (t.tr j) r0]
    constructor
    · by_cases c1 : ((t.tr j).take r).length = 1 ∧ j ∈ R.D
      · have key : ∀ v v' : View, (∀ n, n < 3840 * R.task.Kc →
            R.rounded v j (R.xsP v j (t.tr j)) n - R.wt ptQ j * R.onQ v j (t.tr j) n + padAt v.s.q .round R.D j n =
            R.rounded v' j (R.xsP v' j (t.tr j)) n - R.wt ptQ j * R.onQ v' j (t.tr j) n + padAt v'.s.q .round R.D j n) →
            (tab (3840 * R.task.Kc) fun n => R.rounded v j (R.xsP v j ((t.tr j).take r)) n - R.wt ptQ j * R.onQ v j (t.tr j) n +
              padAt v.s.q .round R.D j n) = tab (3840 * R.task.Kc) fun n =>
              R.rounded v' j (R.xsP v' j ((t.tr j).take r)) n - R.wt ptQ j * R.onQ v' j (t.tr j) n + padAt v'.s.q .round R.D j n :=
          fun v v' k => List.map_congr_left fun n hn => by
            have hn := List.mem_range.1 hn
            have e : ∀ v, R.rounded v j (R.xsP v j ((t.tr j).take r)) n = R.rounded v j (R.xsP v j (t.tr j)) n := fun v => by
              simp only [Par.rounded, Par.addShare, Par.xsP, onW_take R v j (t.tr j) r0 (in_out hn).1]
            rw [e, e]; exact k n hn
        rw [if_pos c1, if_pos c1, key _ (R.viewAt ω t j) fun n hn => mkB_rounding h hk G g tg s (mem_hon.2 ⟨c1.2, jh⟩) hn]
      · by_cases c2 : ((t.tr j).take r).length = 2 ∧ j ∈ R.S
        · have lt : ∀ c ∈ (R.pDraw c0).1, ∀ m, m < 3840 → 3840 * c + m < 3840 * R.task.Kc := fun c hc m hm => by
            have := ok.2.2.1 c hc; omega
          have hjS : j ∈ R.hon R.S := mem_hon.2 ⟨c2.2, jh⟩
          simp only [if_neg c1, if_pos c2]
          rw [rowP_congr (dr c2.1 ▸ ok) (y := fun n => ((rowL.lam (n % 3840) : Int) : FP) *
              R.onW (R.viewAt ω t j) j ((t.tr j).take r) (R.xAt n)) fun c hc m hm => by
                rw [dr c2.1] at hc
                have e := sh.1 _ (in_out (lt c hc m hm)).2.1 j hjS
                rw [((au c hc).1 m hm).1] at e
                simp only [onW_take R _ j (t.tr j) r0 (in_out (lt c hc m hm)).1]
                unfold atW at e; rw [e]; grind,
            rowP_congr (F := Fq) (dr c2.1 ▸ ok) (y := R.onQ (R.viewAt ω t j) j (t.tr j)) fun c hc m hm => by
                rw [dr c2.1] at hc
                have e := sh.2 _ (in_out (lt c hc m hm)).2.2 j hjS
                rw [((au c hc).1 m hm).2] at e
                unfold atQ at e; rw [e]; grind]
        · simp only [if_neg c1, if_neg c2]
    · by_cases c2 : ((t.tr j).take r).length = 2 ∧ j ∈ R.D
      · have : (R.pDraw c0).1.map (R.viewAt (mkB G a' b' c' TX bk ω) t j).blk = (R.pDraw c0).1.map (R.viewAt ω t j).blk :=
          List.map_congr_left fun c hc => by
            funext n k
            simp only [Par.viewAt, view, mkB_blk]
            split
            · rw [(au c hc).2 _ rfl]
            · rfl
        simp only [if_pos c2, dr c2.1, this]
      · simp only [if_neg c2]
  have e3 := x3.trans y3.symm; have e4 := x4.trans y4.symm
  clear x1 x2 x3 x4 y1 y2 y3 y4
  have lk : ∀ v tr, (R.sendP v j tr).encResps = [] := fun v tr => by unfold Par.sendP; simp only [apply_ite Msg.encResps, ite_self]
  have e5 := (lk (R.viewAt (mkB G a' b' c' TX bk ω) t j) ((t.tr j).take r)).trans (lk (R.viewAt ω t j) ((t.tr j).take r)).symm
  clear lk
  dsimp only at three
  generalize R.sendP (R.viewAt (mkB G a' b' c' TX bk ω) t j) j ((t.tr j).take r) = m' at *
  generalize R.sendP (R.viewAt ω t j) j ((t.tr j).take r) = m at *
  obtain ⟨_, _, _, _, _, _, _, _⟩ := m; obtain ⟨_, _, _, _, _, _, _, _⟩ := m'
  obtain ⟨rfl, rfl, rfl⟩ := three; obtain ⟨rfl, rfl⟩ := side
  cases e3; cases e4; cases e5; rfl
omit h hk in
theorem mkB_inj {TX' : Id → Nat → FP} {ω' : Om} (g' : Good R ω' t c0) (e : mkB G a' b' c' TX bk ω = mkB G a' b' c' TX' bk ω')
    (eS : secS R ω t = secS R ω' t) (eP : secW R ω t = secW R ω' t) (eQ : secQ R ω t = secQ R ω' t) (eb : ω.2.2 = ω'.2.2)
    (eX : ∀ j ∈ R.hon R.D, ∀ n, n < 3840 * R.task.Kc → aX R t ω j n = aX R t ω' j n ∧ TX j n = TX' j n) : ω = ω' := by
  unfold mkB at e
  rw [roundAmt_congr (F := FP) (u' := fun j n => TX' j n - aX R t ω' j n -
      R.wt ptP j * ((b' (R.xAt n) - secW R ω' t (R.xAt n)) * ell ptP R.cOld (ptP j))) fun j hj n hn => by
        simp only [(eX j hj n hn).1, (eX j hj n hn).2, eP],
    roundAmt_congr (F := Fq) (u' := fun j n => aR R t ω' j n - roundQ n (TX' j n) (ditherB R t bk j n) +
      R.wt ptQ j * ((c' n - secQ R ω' t n) * ell ptQ R.cOld (ptQ j))) fun j hj n hn => by
        simp only [aR_eq, aE_eq, (eX j hj n hn).1, (eX j hj n hn).2, eQ, eb]] at e
  have e' := tr_inj e
  have e1 : (G.core a' b' c' ω).1 = (G.core a' b' c' ω').1 := congrArg (·.1) e'
  have e2 : (G.core a' b' c' ω).2.1 = (G.core a' b' c' ω').2.1 := congrArg (·.2.1) e'
  have nr := G.core_inj a' b' c' ω ω' g g' eS eP eQ tg fun x _ _ => by rw [e1, e2]; exact ⟨rfl, rfl⟩
  have all : ∀ x : Ix, ω.1 x = ω'.1 x ∧ ω.2.1 x = ω'.2.1 x := fun x => by
    by_cases c : x.2.1 = .round ∨ x.2.1 = .late
    · have f1 := (G.core_far a' b' c' ω).1 x c; have f2 := (G.core_far a' b' c' ω').1 x c
      rw [← f1.1, ← f1.2, ← f2.1, ← f2.2, e1, e2]; exact ⟨rfl, rfl⟩
    · exact nr x (fun y => c (.inl y)) fun y => c (.inr y)
  exact Prod.ext (funext fun x => (all x).1) (Prod.ext (funext fun x => (all x).2) eb)

end E2E.PP.B
