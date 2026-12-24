import Extraction.Analysis
/-! The nodes that the extractor visits, and how one cell changes the visit. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
structure Nd (W Y K : Type) where
  ts : List (W × Finset Y)
  kids : List K
  seen : List W
  up : List (W × Finset Y)
def Tested (ts : List (W × Finset Y)) (w : W) : Prop := ∃ t ∈ ts, t.1 = w
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
variable (D : DB S.cl Y) (lg : Finset W) (q0 : Db W Y) (ts : List (W × Finset Y))
def Pass : Prop := ∀ t ∈ ts, S.Hit D t
def Rd (cl : W → Blk → Co) (p : Pre (Word Ty Sym) (Blk → Co)) (a : W) : Prop :=
  ¬ S.App a ∧ a ∉ lg ∧ Tested ts a ∧ S.tau D a = some p ∧ (∀ i, Tested ts (S.Z.blk i a)) ∧ S.cv D a = cl a ∧
    ∀ x, S.Z.hd x = a → x ∉ S.Z.Lc.R' (S.Z.O.J p)
inductive Rounds (cl : W → Blk → Co) : Pre (Word Ty Sym) (Blk → Co) → W → Prop
  | start {m a} : S.Rd D lg ts cl (.start m) a → Rounds cl (.start m) a
  | next {p a0 m a} : Rounds cl p a0 → S.Rd D lg ts cl (.next p (cl a0) m) a → Rounds cl (.next p (cl a0) m) a
def Fine (k : Kid St Cl W Blk Co) (p : Pre (Word Ty Sym) (Blk → Co)) : Prop :=
  S.Rounds D lg ts k.2.2.2 p k.2.2.1 ∧ ∃ p', S.Z.O.V k.1 k.2.1 p' (k.2.2.2 k.2.2.1) ∧ Pre.Rel Word.Sub p' p ∧
    ∀ pos s, S.Z.O.enc (S.ixs (S.Z.which k.1)) pos = some s → p.first (S.Z.O.pI ++ S.Z.O.aI :: pos) = some s
def HH : W → Y := fun w => tab D (S.bits w)
variable (nd : Nd W Y (Kid St Cl W Blk Co))
def Good (G : St → Wit → Prop) (k : Kid St Cl W Blk Co) : Prop :=
  Tested nd.ts k.2.2.1 ∧ (S.Simd D lg q0 k ∨ (k.2.2.1 ∉ nd.seen ∧ ∃ p, S.Fine D lg nd.ts k p ∧ G k.1 (S.Z.O.Ext p)))
def Ok : Prop := S.Pass D nd.ts ∧ ∀ k ∈ nd.kids, S.Good D lg q0 nd (S.Phi (S.HH D)) k
def child (k : Kid St Cl W Blk Co) (c : Wit) : Nd W Y (Kid St Cl W Blk Co) :=
  ⟨S.tests c, S.Z.kids k.1 c, k.2.2.1 :: nd.seen, nd.ts ++ nd.up⟩
inductive Reach (top : Nd W Y (Kid St Cl W Blk Co)) : Nd W Y (Kid St Cl W Blk Co) → Prop
  | top : Reach top top
  | step {nd k p} : Reach top nd → S.Ok D lg q0 nd → k ∈ nd.kids → k.2.2.1 ∉ nd.seen → S.Fine D lg nd.ts k p →
      S.Phi (S.HH D) k.1 (S.Z.O.Ext p) → Reach top (S.child nd k (S.Z.O.Ext p))
variable {S D lg q0 ts nd}
lemma Rounds.rd {cl p a} (h : S.Rounds D lg ts cl p a) : S.Rd D lg ts cl p a := by cases h <;> assumption
lemma Pass.ent (h : S.Pass D ts) {w} (t : Tested ts w) : S.q D w ≠ none := by
  obtain ⟨t, m, rfl⟩ := t
  obtain ⟨y, -, e⟩ := h t m
  simp [e]
/-- with no failing node, every claim unfolds -/
lemma dag [Fintype W] {top} (s0 : top.seen = []) (h : ∀ nd, S.Reach D lg q0 top nd → S.Ok D lg q0 nd) :
    ∀ k ∈ top.kids, S.Dag D lg q0 (S.HH D) k := by
  have nodup : ∀ nd, S.Reach D lg q0 top nd → nd.seen.Nodup := fun nd r => by
    induction r with
    | top => simp [s0]
    | step _ _ _ n _ _ ih => exact List.nodup_cons.2 ⟨n, ih⟩
  have : ∀ j nd, Fintype.card W - nd.seen.length = j → S.Reach D lg q0 top nd → ∀ k ∈ nd.kids, S.Dag D lg q0 (S.HH D) k := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro nd e r k m
    obtain ⟨t, s | ⟨n, p, a, b⟩⟩ := (h nd r).2 k m
    · exact .sim s
    · have r' := r.step (h nd r) m n a b
      have := (nodup _ r').length_le_card
      refine .node p ((h nd r).1.ent t) a.1.rd.2.2.2.1 (let ⟨_, v, s, _⟩ := a.2; S.H.bind _ _ _ _ _ v s) b (ih _ ?_ _ rfl r')
      simp only [child, List.length_cons] at this ⊢; omega
  exact this _ _ rfl .top

section put
variable [Fintype W] {a : W} {v : Val S.cl Y (some a)} (e : D (some a) = none) (h : S.Live a → ¬ Fills D a v)
include e in
lemma Pass.put (p : S.Pass D ts) (o) : S.Pass (Function.update D (some a) o) ts :=
  fun t m => let ⟨y, b, c⟩ := p t m; ⟨y, b, q_sub e o _ _ c⟩
omit [Fintype W] in
lemma phi_put (o x c) : S.Phi (S.HH (Function.update D (some a) o)) x c ↔ S.Phi (S.HH D) x c := by
  refine and_congr_right fun _ => forall₂_congr fun g _ => forall₂_congr fun w n => ?_
  rw [HH, HH, tab, tab, Function.update_of_ne (by simp [S.cl_app n])]
include e h
lemma rd_put (ps : S.Pass D ts) {cl p w} : S.Rd (Function.update D (some a) (some v)) lg ts cl p w ↔ S.Rd D lg ts cl p w := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun t => ?_
  unfold tau
  rw [under_keep e h (.inl (ps.ent t))]
  refine and_congr_right fun r => and_congr_right fun _ => ?_
  obtain ⟨y, i⟩ := Option.ne_none_iff_exists'.1 (ps.ent t)
  rw [cv_put (parse_round r) (S.Z.round_hd _ (parse_round r) ▸ q_ne e i)]
lemma fine_put (ps : S.Pass D ts) {k p} : S.Fine (Function.update D (some a) (some v)) lg ts k p ↔ S.Fine D lg ts k p := by
  refine and_congr_left' ?_
  generalize k.2.2.1 = ω
  constructor <;> intro r <;> induction r
  exacts [.start ((rd_put e h ps).1 ‹_›), .next ‹_› ((rd_put e h ps).1 ‹_›), .start ((rd_put e h ps).2 ‹_›),
    .next ‹_› ((rd_put e h ps).2 ‹_›)]
lemma good_put (ps : S.Pass D nd.ts) {G k} : S.Good (Function.update D (some a) (some v)) lg q0 nd G k ↔ S.Good D lg q0 nd G k := by
  refine and_congr_right fun t => or_congr ?_ (and_congr_right fun _ => exists_congr fun p => and_congr_left fun _ => fine_put e h ps)
  unfold Simd; rw [under_keep e h (.inl (ps.ent t))]
lemma ok_put (ps : S.Pass D nd.ts) : S.Ok (Function.update D (some a) (some v)) lg q0 nd ↔ S.Ok D lg q0 nd := by
  have : S.Phi (S.HH (Function.update D (some a) (some v))) = S.Phi (S.HH D) := funext₂ fun x c => propext (phi_put _ x c)
  unfold Ok
  simp only [this, good_put e h ps, ps, ps.put e, true_and]
lemma Reach.put {top} (r : S.Reach D lg q0 top nd) : S.Reach (Function.update D (some a) (some v)) lg q0 top nd := by
  induction r with
  | top => exact .top
  | step _ o m n f g ih => exact ih.step ((ok_put e h o.1).2 o) m n ((fine_put e h o.1).2 f) ((phi_put _ _ _).2 g)
lemma Reach.back {top} (r : S.Reach (Function.update D (some a) (some v)) lg q0 top nd)
    (lo : ∀ nd', nd'.seen.length < nd.seen.length → S.Reach D lg q0 top nd' → S.Ok D lg q0 nd') : S.Reach D lg q0 top nd := by
  induction r with
  | top => exact .top
  | step _ _ m n f g ih =>
    have r := ih fun nd' l => lo nd' (l.trans (Nat.lt_succ_self _))
    have o := lo _ (Nat.lt_succ_self _) r
    exact r.step o m n ((fine_put e h o.1).1 f) ((phi_put _ _ _).1 g)
end put

def Nd.lt {K : Type} (x y : Nd W Y K) : Prop := Prod.Lex (· < ·) WellOrderingRel (x.seen.length, x) (y.seen.length, y)
omit [AddCommGroup Y] [Fintype Y] in
lemma Nd.wf {K : Type} : WellFounded (Nd.lt (W := W) (Y := Y) (K := K)) :=
  InvImage.wf (fun x : Nd W Y K => (x.seen.length, x)) (WellFounded.prod_lex wellFounded_lt WellOrderingRel.isWellOrder.wf)
variable (S D lg q0) in
def IsStar (top nd : Nd W Y (Kid St Cl W Blk Co)) : Prop :=
  (S.Reach D lg q0 top nd ∧ ¬ S.Ok D lg q0 nd) ∧ ∀ nd', S.Reach D lg q0 top nd' ∧ ¬ S.Ok D lg q0 nd' → ¬ Nd.lt nd' nd
variable (S D lg q0) in
/-- the first node that fails -/
def star (top : Nd W Y (Kid St Cl W Blk Co)) := if h : ∃ nd, S.IsStar D lg q0 top nd then some h.choose else none
lemma star_some {top} (h : S.star D lg q0 top = some nd) : S.IsStar D lg q0 top nd := by
  unfold star at h; split_ifs at h with c; cases h; exact c.choose_spec
lemma star_eq {top} (h : S.IsStar D lg q0 top nd) : S.star D lg q0 top = some nd := by
  have c : ∃ nd, S.IsStar D lg q0 top nd := ⟨nd, h⟩
  rw [star, dif_pos c]
  have a := h.2 _ c.choose_spec.1
  have b := c.choose_spec.2 _ h.1
  generalize c.choose = x at a b
  simp only [Nd.lt, Prod.lex_def, not_or, not_and] at a b
  have l : x.seen.length = nd.seen.length := by omega
  rcases trichotomous_of WellOrderingRel x nd with r | r | r
  exacts [absurd r (a.2 l), congrArg _ r, absurd r (b.2 l.symm)]
lemma star_none {top} (h : S.star D lg q0 top = none) (r : S.Reach D lg q0 top nd) : S.Ok D lg q0 nd := by
  by_contra c
  obtain ⟨x, a, b⟩ := Nd.wf.has_min {nd | S.Reach D lg q0 top nd ∧ ¬ S.Ok D lg q0 nd} ⟨nd, r, c⟩
  rw [star_eq ⟨a, b⟩] at h; cases h
lemma star_put [Fintype W] {a : W} {v : Val S.cl Y (some a)} (e : D (some a) = none) (h : S.Live a → ¬ Fills D a v) {top}
    (k : ∀ nd, S.star D lg q0 top = some nd → ¬ S.Pass D nd.ts → ¬ S.Pass (Function.update D (some a) (some v)) nd.ts) :
    S.star (Function.update D (some a) (some v)) lg q0 top = S.star D lg q0 top := by
  cases c : S.star D lg q0 top with
  | none =>
    by_contra n
    obtain ⟨x, n⟩ := Option.ne_none_iff_exists'.1 n
    have o := star_none c ((star_some n).1.1.back e h fun _ _ => star_none c)
    exact (star_some n).1.2 ((ok_put e h o.1).2 o)
  | some nd =>
    have s := star_some c
    refine star_eq ⟨⟨s.1.1.put e h, fun o => ?_⟩, fun x ⟨r, n⟩ l => ?_⟩
    · by_cases ps : S.Pass D nd.ts
      · exact s.1.2 ((ok_put e h ps).1 o)
      · exact k nd c ps o.1
    · have le : x.seen.length ≤ nd.seen.length := by
        simp only [Nd.lt, Prod.lex_def] at l; omega
      have r0 := r.back e h fun y ly ry => by_contra fun ny => s.2 y ⟨ry, ny⟩ (Prod.Lex.left _ _ (ly.trans_le le))
      have o : S.Ok D lg q0 x := by_contra fun ny => s.2 x ⟨r0, ny⟩ l
      exact n ((ok_put e h o.1).2 o)
end Sys
end QueryPcd
