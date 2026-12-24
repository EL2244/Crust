import ExactSeeds.Robust.Proof.Join.RunForms
/-! # Forms, rows and tests read a store only on the wires of their places, each in its slot -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs.Forms
open Classical Finset Function Common Engine
open Shares (Rg Seat Place Product Wire)
open Shares.Engine (tableRow mixed)
open Robust.Proof.Setup.Congr (Gated masked_congr)

variable {Γ : Profile} {G : Engine Γ} {A : Mat} {s s' : G.Seen} {v v' : G.Hand} {h h' : G.Store} {c : Rg} {g : Prop} {φ : ℕ → ℕ}

/-! ## One hand -/

section Hand
variable (key : ∀ c w, Shares.Wire.batch c w = none → v.wire c w = v'.wire c w)
include key
theorem shifts_congr : s.shifts v = s.shifts v' := by
  funext pt
  cases pt <;> simp only [Seen.shifts, fun k => key .short (.key₁ k) rfl, fun k => key .short (.key₂ k) rfl]
omit key in
theorem markPair_congr {x} (w : ∀ w, Touches s .two (.mark x) w → s.apart .two w = none → v.wire .two w = v'.wire .two w) (i) :
    s.markPair v x i = s.markPair v' x i := by
  simp only [Seen.markPair]
  rcases e : (mixed (s.got (.plain .short (.shift x))))[i]? with _ | n
  · rfl
  · have l : n < 34 := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? e)).1
    simp only [Option.map_some, Option.getD_some, w _ (.inr (.inl ⟨n, l, rfl⟩)) rfl]
    exact congrArg _ (sum_congr rfl fun l hl => w _ (.inr (.inr ⟨l, mem_range.1 (mem_filter.1 hl).1, rfl⟩)) rfl)
omit key in
theorem nonce_congr (k : ∀ i, v.wire .long (.kept s.kept i) = v'.wire .long (.kept s.kept i))
    (f : ∀ i, v.wire .long (.fresh s.fresh i) = v'.wire .long (.fresh s.fresh i)) : s.nonce v = s.nonce v' := by
  funext i
  simp only [Seen.nonce, k, f]
theorem line_congr : ∀ c x, (∀ w, Touches s c x w → v.wire c w = v'.wire c w) → s.line A v c x = s.line A v' c x
  | .two, .top .., w => w _ rfl
  | .two, .mark x, w => congrArg₂ (· + ·) (w _ (.inl rfl))
      (sum_congr rfl fun n hn => w _ (.inr (.inl ⟨n, mem_range.1 (mem_filter.1 hn).1, rfl⟩)))
  | .short, .fetch .., _ => rfl
  | .short, .shift x, w => w _ (.inl rfl)
  | .long, .low k, w => by
    simp only [Seen.line, nonce_congr (fun i => w _ (.inl ⟨i, rfl⟩)) fun i => w _ (.inr (.inl ⟨i, rfl⟩)), fun k => key .long (.key₂ k) rfl,
      w _ (.inr (.inr rfl))]
  | .long, .band k, w => if_congr Iff.rfl (w _ rfl) rfl
  | .long, .release i, w => by
    simp only [Seen.line, nonce_congr (fun i => w _ (.inl ⟨i, rfl⟩)) fun i => w _ (.inr ⟨i, rfl⟩), fun k => key .long (.key₁ k) rfl]
variable (m : v.mask = v'.mask)
include m
theorem pair_congr : ∀ c x n, n < Seen.count c x → (∀ w, Touches s c x w → s.apart c w = none → v.wire c w = v'.wire c w) →
    s.pair v c x n = s.pair v' c x n
  | .two, .top .., _, _, _ => rfl
  | .two, .mark x, n, _, w => markPair_congr w n
  | .short, .fetch x i, n, l, w => by simp only [Seen.pair, shifts_congr key, w _ ⟨n, l, rfl⟩ rfl]
  | .short, .shift x, n, l, w => by simp only [Seen.pair, Seen.fetched, m, w _ (.inr (.inl ⟨n, l, rfl⟩)) rfl]
  | .long, _, _, _, _ => rfl
theorem cross_congr {x} (w : ∀ w, Touches s c x w → s.apart c w = none → v.wire c w = v'.wire c w) : s.cross v c x = s.cross v' c x :=
  sum_congr rfl fun n hn => by rw [pair_congr key m c x n (mem_range.1 hn) w]
omit key m in
theorem inner_touches : ∀ c (x : Place Γ.σ c) n y, Seen.inner c x n = some y → ∀ w, Touches s c y w → Touches s c x w
  | .two, _, _, _, e, _, _ => by cases e
  | .short, .fetch .., _, _, e, _, _ => by cases e
  | .short, .shift x, n, _, e, _, r => by
    simp only [Seen.inner] at e
    split_ifs at e
    cases e
    exact .inr (.inr r)
  | .long, _, _, _, e, _, _ => by cases e
theorem products_congr {x} (w : ∀ w, Touches s c x w → s.apart c w = none → v.wire c w = v'.wire c w) (e) :
    s.products v e c x = s.products v' e c x := by
  refine sum_congr rfl fun n hn => ?_
  rw [pair_congr key m c x n (mem_range.1 hn) w]
  rcases q : (Seen.inner c x n).filter fun _ => e with _ | y
  · rfl
  · have := cross_congr key m fun z r => w z (inner_touches c x n y (Option.filter_eq_some_iff.1 q).1 z r)
    simp only [Option.map_some, this]
end Hand

/-! ## One attempt on two stores -/

/-- The stores agree on the masks of the attempt, on the key, and on each wire of a place in the slot in which this place reads it. -/
structure Close (s : G.Seen) (g : Prop) (h h' : G.Store) : Prop where
  mask : h.mask s.tag = h'.mask s.tag
  key : ∀ c w, Shares.Wire.batch c w = none → h.wire c w = h'.wire c w
  wire : ∀ c x w, (Gated c x → g) → Touches s c x w →
    h.wire c w ((s.apart c w).getD (s.home c x)) = h'.wire c w ((s.apart c w).getD (s.home c x))

namespace Close
variable (n : Close s g h h')
include n
theorem handKey (t c w) (e : Shares.Wire.batch c w = none) : (h.hand s t).wire c w = (h'.hand s t).wire c w := congrFun (n.key c w e) t
theorem handMask (t) : (h.hand s t).mask = (h'.hand s t).mask := by simp only [Store.hand, n.mask]
variable {x : Place Γ.σ c} (o : Gated c x → g)
include o
theorem handWire (w) (r : Touches s c x w) (e : s.apart c w = none) :
    (h.hand s (s.home c x)).wire c w = (h'.hand s (s.home c x)).wire c w := by
  have := n.wire c x w o r
  rwa [e] at this
theorem less (e t) : s.less A h c x e t = s.less A h' c x e t := by
  rw [Seen.less, Seen.less, masked_congr (n.handMask t), line_congr (v' := s.only h' c x t) (fun c' w r => ?_) c x fun w r => ?_]
  · simp only [Seen.only, n.key c' w r]
  · simp only [Seen.only]
    split_ifs with q
    exacts [q ▸ n.wire c x w o r, rfl]
theorem part (e t) : s.part A h e c x t = s.part A h' e c x t := by
  rw [Seen.part, Seen.part, n.less o]
  split_ifs with q
  · subst q
    rw [products_congr (n.handKey _) (n.handMask _) (n.handWire o)]
  · rfl
theorem rest (t) : s.rest A h c x t = s.rest A h' c x t := n.less o ..
theorem row (t) : s.row A h c x t = s.row A h' c x t := by
  rw [Seen.row, Seen.row, n.rest o]
  split_ifs with q
  · subst q
    rw [cross_congr (n.handKey _) (n.handMask _) (n.handWire o)]
  · rfl
end Close
theorem factors_congr {x : G.Test} {t i} : ∀ c p, (∀ y, x.covers i c y → Close (x.seen i) (Gated c y) h h') → x.Has i c p t →
    x.factors h t i c p = x.factors h' t i c p
  | .two, (y, n), q, ⟨o, e⟩ => by
    subst e
    have := markPair_congr ((q _ o).handWire (c := .two) (x := .mark y) id) n
    simp only [Seen.home] at this
    simp only [Test.factors, this]
  | .short, .inl ⟨pt, n⟩, q, ⟨_, m, o, _⟩ => by
    simp only [Test.factors, shifts_congr ((q _ o).handKey t)]
    refine congrArg (·, _) (sum_congr rfl fun j hj => ?_)
    obtain rfl := (mem_filter.1 hj).2
    exact congrArg (_ * G.embP ·) ((q _ o).handWire (c := .short) (x := .fetch ⟨pt, j⟩ m) id _ ⟨n, n.2, rfl⟩ rfl)
  | .short, .inr ⟨y, n⟩, q, ⟨o, e⟩ => by
    subst e
    have := (q _ o).handWire (c := .short) (x := .shift y) id _ (.inr (.inl ⟨n, n.2, rfl⟩)) rfl
    simp only [Seen.home] at this
    simp only [Test.factors, Seen.fetched, (q _ o).handMask, this]

/-! ## One attempt under two names on two stores -/

variable (φ) in
/-- The second attempt is the first under other numbers, with its gate if this is read, and the stores agree on what it reads. -/
structure Twin (g : Prop) (s s' : G.Seen) (h h' : G.Store) : Prop where
  same : nameless s' = nameless s
  names : s'.name = onName φ s.name ∧ s'.kept = onName φ s.kept ∧ s'.fresh = onName φ s.fresh
  gate : g → s'.gate = onName φ s.gate
  close : Close s g (pulled φ h') h
  blind : ∀ e, h'.blind (s.tag, e) = h.blind (s.tag, e)
  words : h'.word = h.word ∧ h'.tally = h.tally

namespace Twin
variable (n : Twin φ g s s' h h')
include n
theorem eq : s' = renamed φ s s'.gate := eq_renamed n.same n.names.1 n.names.2.1 n.names.2.2
variable {x : Place Γ.σ c} (o : Gated c x → g)
include o
theorem part (e t) : s'.part A h' e c x t = s.part A h e c x t := by
  rw [n.eq, Renaming.part h' fun d => n.gate (o d), n.close.part o]
theorem rest (t) : s'.rest A h' c x t = s.rest A h c x t := by
  rw [n.eq, Renaming.rest h' fun d => n.gate (o d), n.close.rest o]
theorem row (t) : s'.row A h' c x t = s.row A h c x t := by
  rw [n.eq, Renaming.row h' fun d => n.gate (o d), n.close.row o]
end Twin

/-! ## A test -/

variable (φ) in
/-- The second test is the first under other numbers, and the stores agree on what its rows in the ring read. -/
structure Match (c : Rg) (x x' : G.Test) (h h' : G.Store) : Prop where
  size : x'.T = x.T ∧ x'.mode = x.mode ∧ x'.use = x.use ∧ x'.folds = x.folds ∧ x'.covers = x.covers ∧
    ∀ n, nameless (x'.seen n) = nameless (x.seen n)
  zero : Twin φ False (x.seen 0) (x'.seen 0) h h'
  row : ∀ i y, x.covers i c y → Twin φ (Gated c y) (x.seen i) (x'.seen i) h h'

namespace Match
variable {x x' : G.Test} (q : Match φ c x x' h h')
include q
theorem tag : (x'.seen 0).tag = (x.seen 0).tag := same_tag q.zero.same
theorem mask : h'.mask (x.seen 0).tag = h.mask (x.seen 0).tag := q.zero.close.mask
theorem au : x'.au = x.au := by simp only [Test.au, q.size.2.1]
theorem blocks : x'.blocks c = x.blocks c := by simp only [Test.blocks, q.size.1, q.size.2.1]
theorem uses : x'.Uses c = x.Uses c := by simp only [Test.Uses, q.size.2.2.2.2.1]
theorem folds : x'.Folds c = x.Folds c := by simp only [Test.Folds, q.uses, q.size.2.2.2.1]
theorem has (i p t) : x'.Has i c p t = x.Has i c p t := by
  unfold Test.Has
  split <;> simp only [q.size.2.2.2.2.1, same_lay (q.size.2.2.2.2.2 i)]
theorem stands (t p) : x'.Stands c t p = x.Stands c t p := by
  cases p <;> simp only [Test.Stands, Test.Busy, q.has]
theorem covered {i p t} (o : x.Has i c p t) : ∃ y, x.covers i c y := by
  unfold Test.Has at o
  split at o
  exacts [⟨_, o.1⟩, let ⟨_, _, o, _⟩ := o; ⟨_, o⟩, ⟨_, o.1⟩]
theorem factors {i p t} (o : x.Has i c p t) : x'.factors h' t i c p = x.factors h t i c p := by
  obtain ⟨y, k⟩ := q.covered o
  rw [Renaming.factors h' (q.row i y k).eq (same_wt q.zero.same), factors_congr c p (fun y k => (q.row i y k).close) o]
theorem batch : x'.batch A h' c = x.batch A h c := by
  simp only [Test.batch, SeedEngine.Triple.mk.injEq, q.stands, q.size.1, q.size.2.1, q.size.2.2.2.2.1, q.tag, q.mask,
    fun i => same_lay (q.size.2.2.2.2.2 i), same_wt q.zero.same]
  refine ⟨?_, ?_, ?_⟩
  · funext t n
    refine sum_congr rfl fun y hy => ?_
    rcases y with _ | y
    · rw [q.au]; rfl
    · exact congrArg Prod.fst (q.factors (mem_filter.1 hy).2.1)
  · funext t n
    refine sum_congr rfl fun y hy => ?_
    rcases y with _ | y
    · rfl
    · exact congrArg Prod.snd (q.factors (mem_filter.1 hy).2.1)
  · funext t
    exact congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun y hy => by rw [(q.row i y (mem_filter.1 hy).2).rest id])
theorem folded : ∀ t, x'.folded A h' c t = x.folded A h c t
  | 0 => q.batch
  | t + 1 => by
    have e : x'.levelWire h' c t = x.levelWire h c t := by
      funext i; simp only [Test.levelWire, q.tag, q.mask, same_got q.zero.same]; rw [q.au]
    simp only [Test.folded, folded t, e, q.blocks, same_z q.zero.same]
theorem atNode (t m) : x'.atNode A h' c t m = x.atNode A h c t m := by
  funext s k; simp only [Test.atNode, q.folded, q.blocks]
theorem tested (w) : x'.tested A h' w c = x.tested A h w c := by
  funext i s
  simp only [Test.tested, q.folded, q.folds, q.blocks, same_got q.zero.same, q.size.2.2.2.2.1]
  rw [q.au]
  exact if_congr Iff.rfl rfl (if_congr Iff.rfl
    (sum_congr rfl fun n _ => sum_congr rfl fun y hy => by rw [(q.row n y (mem_filter.1 hy).2).row id]) rfl)
end Match
end ExactSeeds.Robust.Join.Proof.Runs.Forms
