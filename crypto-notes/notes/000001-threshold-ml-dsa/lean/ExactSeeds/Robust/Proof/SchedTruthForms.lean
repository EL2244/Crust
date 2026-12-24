import ExactSeeds.Robust.Proof.Base
/-! What the forms and the claims of a test read of the public part of an attempt. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Lasting
open Classical Finset Function Common Engine
open Shares (Rg Seat Place Product Wire)
variable {Γ : Profile} {G : Engine Γ} {A : Mat} {s s' : G.Seen} {U : G.Hand} {h : G.Store} {c : Rg}

/-! ## One attempt -/

/-- The names, the label, the layout and the slot agree. -/
structure Named (s s' : G.Seen) : Prop where
  (name : s'.name = s.name) (kept : s'.kept = s.kept) (fresh : s'.fresh = s.fresh) (tag : s'.tag = s.tag) (lay : s'.lay = s.lay)
  slot : s'.slot = s.slot
theorem fetched_eq {x n} (g : s'.got (.plain .short (.fetch x n)) = s.got (.plain .short (.fetch x n))) :
    s'.fetched U x n = s.fetched U x n := by simp only [Seen.fetched, g]
theorem shifts_eq (e : s'.c = s.c) : s'.shifts U = s.shifts U := by
  funext P; cases P <;> simp only [Seen.shifts, e]

theorem known_eq : ∀ {c x}, (∀ k, (.plain c x : G.Spot) ≠ .plain .long (.low k)) → s'.known c x = s.known c x
  | .two, _, _ | .short, _, _ | .long, .band _, _ | .long, .release _, _ => by simp only [Seen.known]
  | .long, .low _, n => (n _ rfl).elim
theorem products_eq {cubic x} (n : Seen.count (Γ := Γ) c x = 0) : s'.products U cubic c x = s.products U cubic c x := by
  rw [Seen.products, Seen.products, n, sum_range_zero, sum_range_zero]
theorem line_fetch (x i) : s'.line A U .short (.fetch x i) = s.line A U .short (.fetch x i) := by simp only [Seen.line]

namespace Named
variable (n : Named s s')
include n
theorem owner : s'.owner = s.owner := by
  funext P; cases P
  exacts [n.name, n.kept, n.fresh]
theorem nonce : s'.nonce U = s.nonce U := by
  funext i; simp only [Seen.nonce, n.kept, n.fresh]
theorem markPair {x} (g : s'.got (.plain .short (.shift x)) = s.got (.plain .short (.shift x))) : s'.markPair U x = s.markPair U x := by
  funext i; simp only [Seen.markPair, n.owner, g]
theorem home : ∀ c x, s'.home c x = s.home c x
  | .two, .top .. | .two, .mark _ | .short, .fetch .. | .short, .shift _ => by simp only [Seen.home, n.lay]
  | .long, _ => n.slot
theorem apart : ∀ c w, s'.apart c w = s.apart c w
  | .two, w | .short, w => by cases w <;> simp only [Seen.apart, n.lay]
  | .long, _ => rfl
theorem hand (t) : h.hand s' t = h.hand s t := by simp only [Store.hand, n.tag]
theorem less {x} (l : ∀ U, s'.line A U c x = s.line A U c x) (k : s'.known c x = s.known c x) (e t) :
    s'.less A h c x e t = s.less A h c x e t := by
  simp only [Seen.less, Seen.only, n.home, n.apart, n.hand, l, k]
theorem part {x cubic} (p : ∀ U, s'.products U cubic c x = s.products U cubic c x) (l : ∀ U, s'.line A U c x = s.line A U c x)
    (k : s'.known c x = s.known c x) (t) : s'.part A h cubic c x t = s.part A h cubic c x t := by
  simp only [Seen.part, n.home, n.hand, p, n.less l k]
theorem cross_fetch (e : s'.c = s.c) (x i) : s'.cross U .short (.fetch x i) = s.cross U .short (.fetch x i) := by
  simp only [Seen.cross, Seen.pair, n.owner, shifts_eq e]

/-! ## The parts of each place -/

theorem top (cubic k i t) : s'.part A h cubic .two (.top k i) t = s.part A h cubic .two (.top k i) t :=
  n.part (fun _ => products_eq rfl) (fun U => by simp only [Seen.line, n.name]) (known_eq fun _ => by simp) t
theorem fetch (e : s'.c = s.c) (cubic x i t) : s'.part A h cubic .short (.fetch x i) t = s.part A h cubic .short (.fetch x i) t :=
  n.part (fun _ => n.cross_fetch e x i) (fun _ => line_fetch ..) (known_eq fun _ => by simp) t
theorem shift (e : s'.c = s.c) {cubic x}
    (g : cubic = false → ∀ i, s'.got (.plain .short (.fetch x i)) = s.got (.plain .short (.fetch x i))) (t) :
    s'.part A h cubic .short (.shift x) t = s.part A h cubic .short (.shift x) t := by
  refine n.part (fun U => sum_congr rfl fun i hi => ?_) (fun U => by simp only [Seen.line, n.owner]) (known_eq fun _ => by simp) t
  have l : i < x.1.height := mem_range.1 hi
  cases cubic
  · simp only [Seen.pair, Seen.inner, dif_pos l, n.owner, fetched_eq (g rfl _), Option.filter_some, Bool.false_eq_true, if_false,
      Option.map_none, Option.getD_none]
  · simp only [Seen.pair, Seen.inner, dif_pos l, n.owner, Option.filter_some, if_true, Option.map_some, Option.getD_some,
      n.cross_fetch e]
theorem mark {x} (g : s'.got (.plain .short (.shift x)) = s.got (.plain .short (.shift x))) (cubic t) :
    s'.part A h cubic .two (.mark x) t = s.part A h cubic .two (.mark x) t :=
  n.part (fun U => sum_congr rfl fun i _ => by
    show (s'.markPair U x i).1 * (s'.markPair U x i).2 = (s.markPair U x i).1 * (s.markPair U x i).2
    rw [n.markPair g]) (fun U => by simp only [Seen.line, n.owner, g]) (known_eq fun _ => by simp) t
theorem low (e : s'.c = s.c) (g : s'.gate = s.gate) (w : s'.tops = s.tops) (cubic k t) :
    s'.part A h cubic .long (.low k) t = s.part A h cubic .long (.low k) t :=
  n.part (fun _ => products_eq rfl) (fun U => by simp only [Seen.line, n.nonce, e, g]) (by simp only [Seen.known, w]) t
theorem band (g : s'.gate = s.gate) (d : s'.doubt = s.doubt) (cubic k t) :
    s'.part A h cubic .long (.band k) t = s.part A h cubic .long (.band k) t :=
  n.part (fun _ => products_eq rfl) (fun U => by simp only [Seen.line, g, d]) (known_eq fun _ => by simp) t
/-- On bits and modulo p the summands of degree at most one read the replies of their ring and of Shift. -/
theorem rest (l : c ≠ .long) (g : ∀ y, s'.got (.plain c y) = s.got (.plain c y))
    (g' : ∀ y, s'.got (.plain .short y) = s.got (.plain .short y)) (x t) : s'.rest A h c x t = s.rest A h c x t := by
  rw [Seen.rest, Seen.rest, g]
  match c, x, l with
  | .two, .top .., _ => exact n.less (fun U => by simp only [Seen.line, n.name]) (known_eq fun _ => by simp) _ t
  | .two, .mark x, _ => exact n.less (fun U => by simp only [Seen.line, n.owner, g']) (known_eq fun _ => by simp) _ t
  | .short, .fetch .., _ => exact n.less (fun _ => line_fetch ..) (known_eq fun _ => by simp) _ t
  | .short, .shift x, _ => exact n.less (fun U => by simp only [Seen.line, n.owner]) (known_eq fun _ => by simp) _ t
  | .long, _, l => exact (l rfl).elim
end Named

/-! ## Tests -/

variable {x x' : G.Test}
/-- Two tests agree on all that the claim of a ring reads before its levels. -/
structure Twin (x x' : G.Test) (c : Rg) : Prop where
  (T : x'.T = x.T) (mode : x'.mode = x.mode) (covers : x'.covers = x.covers) (ring : c ≠ .long)
  named : ∀ i, Named (x.seen i) (x'.seen i)
  chal : ∀ i, (x'.seen i).c = (x.seen i).c
  got : ∀ i y, (x'.seen i).got (.plain c y) = (x.seen i).got (.plain c y)
  short : ∀ i y, (x'.seen i).got (.plain .short y) = (x.seen i).got (.plain .short y)
  wt : (x'.seen 0).wt c = (x.seen 0).wt c

namespace Twin
variable (w : Twin x x' c)
include w
theorem au : x'.au = x.au := by simp only [Test.au, w.mode]
theorem blocks : x'.blocks c = x.blocks c := by simp only [Test.blocks, w.T, w.mode]
theorem has (i) : ∀ c p t, x'.Has i c p t = x.Has i c p t
  | .two, (_, _), _ | .short, .inl ⟨_, _⟩, _ | .short, .inr ⟨_, _⟩, _ => by simp only [Test.Has, w.covers, (w.named i).lay]
theorem stands (t) : ∀ p, x'.Stands c t p = x.Stands c t p
  | none => by simp only [Test.Stands, Test.Busy, w.has]
  | some _ => w.has ..
theorem factors (t i p) : x'.factors h t i c p = x.factors h t i c p := by
  have n := w.named i
  have e := w.wt
  match c, p, e with
  | .two, (y, _), e => simp only [Test.factors, e, n.hand, n.markPair (w.short i _)]
  | .short, .inl ⟨_, _⟩, e => simp only [Test.factors, e, n.hand, n.owner, shifts_eq (w.chal i), n.lay]
  | .short, .inr ⟨y, _⟩, e => simp only [Test.factors, e, n.hand, n.owner, fetched_eq (w.short i _)]
theorem batch : x'.batch A h c = x.batch A h c := by
  have l (i) : (x'.seen i).lay = (x.seen i).lay := (w.named i).lay
  have r (i) := (w.named i).rest (A := A) (h := h) w.ring (w.got i) (w.short i)
  simp only [Test.batch, w.stands, w.factors, w.T, w.mode, w.covers, w.wt, (w.named 0).tag, l, r]
  rw [w.au]
/-- The claim after some levels reads the replies and the coins of these levels. -/
theorem folded {n : ℕ} (g : ∀ (i : Fin G.deep) m, i.val < n → (x'.seen 0).got (.level x.au c i m) = (x.seen 0).got (.level x.au c i m))
    (t : ∀ i < n, (x'.seen 0).z c i = (x.seen 0).z c i) : x'.folded A h c n = x.folded A h c n := by
  induction n with
  | zero => exact w.batch
  | succ n ih =>
    have : x'.levelWire h c n = x.levelWire h c n := by
      funext m
      unfold Test.levelWire
      split
      · rw [w.au, (w.named 0).tag, g _ _ (Nat.lt_succ_self n)]
      · rfl
    simp only [Test.folded, ih (fun i m h => g i m (by omega)) (fun i h => t i (by omega)), this, t n (Nat.lt_succ_self n), w.blocks]
end Twin
end ExactSeeds.Robust.Proof.Lasting
