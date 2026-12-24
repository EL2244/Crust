import ExactSeeds.Robust.Proof.Base
/-! What the forms, rows and tests read of a store: the masks of an attempt, and the wires of its parts, its gate and the key. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Congr
open Classical Finset Function Common Engine
open Shares (Rg Seat Place Product Wire)
variable {Γ : Profile} {G : Engine Γ} {A : Mat} {s : G.Seen} {v v' : G.Hand} {h h' : G.Store} {c : Rg} {g : Prop}

/-- The wires that the forms of an attempt read. The gate counts only under `g`. -/
def Touch (s : G.Seen) (g : Prop) : (c : Rg) → Wire c → Prop
  | .two, .top x .. => x = s.name
  | .two, .rows x pt .. | .two, .columns x pt .. | .two, .lam x pt _ => x = s.owner pt
  | .short, .a x pt .. | .short, .b x pt .. | .short, .zeta x pt _ => x = s.owner pt
  | .long, .kept x _ => x = s.kept
  | .long, .fresh x _ => x = s.fresh
  | .long, .gate x _ => g ∧ x = s.gate
  | _, _ => True
/-- The form of the place reads the gate. -/
def Gated : (c : Rg) → Place Γ.σ c → Prop
  | .long, .low _ | .long, .band _ => True
  | _, _ => False
theorem not_gated (n : c ≠ .long) (x : Place Γ.σ c) : ¬ Gated c x := by
  cases c with
  | two => exact id
  | short => exact id
  | long => exact absurd rfl n

/-! ## One hand -/

section Hand
variable (w : ∀ c x, Touch s g c x → v.wire c x = v'.wire c x)
include w
theorem shifts_congr : s.shifts v = s.shifts v' := by
  funext pt
  cases pt <;> simp only [Seen.shifts, fun k => w .short (.key₁ k) trivial, fun k => w .short (.key₂ k) trivial]
theorem markPair_congr (x i) : s.markPair v x i = s.markPair v' x i := by
  simp only [Seen.markPair, fun n => w .two (.rows (s.owner x.1) x.1 x.2 n) rfl, fun n => w .two (.columns (s.owner x.1) x.1 x.2 n) rfl]
theorem nonce_congr : s.nonce v = s.nonce v' := by
  funext i
  simp only [Seen.nonce, fun n => w .long (.kept s.kept n) rfl, fun n => w .long (.fresh s.fresh n) rfl]
theorem line_congr : ∀ c x, (Gated c x → g) → s.line A v c x = s.line A v' c x
  | .two, .top .., _ => w .two _ rfl
  | .two, .mark x, _ => congrArg₂ (· + ·) (w .two _ rfl) (sum_congr rfl fun _ _ => w .two _ rfl)
  | .short, .fetch .., _ => rfl
  | .short, .shift x, _ => w .short _ rfl
  | .long, .low k, o => by
    simp only [Seen.line, nonce_congr w, fun k => w .long (.key₂ k) trivial, w .long (.gate s.gate k) ⟨o trivial, rfl⟩]
  | .long, .band k, o => if_congr Iff.rfl (w .long _ ⟨o trivial, rfl⟩) rfl
  | .long, .release i, _ => by simp only [Seen.line, nonce_congr w, fun k => w .long (.key₁ k) trivial]
variable (m : v.mask = v'.mask)
include m
theorem pair_congr : ∀ c x n, s.pair v c x n = s.pair v' c x n
  | .two, .top .., _ => rfl
  | .two, .mark x, n => markPair_congr w x n
  | .short, .fetch x i, n => by simp only [Seen.pair, shifts_congr w, w .short (.b (s.owner x.1) x.1 x.2 n) rfl]
  | .short, .shift x, n => by simp only [Seen.pair, Seen.fetched, m, w .short (.a (s.owner x.1) x.1 x.2 n) rfl]
  | .long, _, _ => rfl
theorem cross_congr (c) : s.cross v c = s.cross v' c := by
  funext x; simp only [Seen.cross, pair_congr w m]
theorem products_congr (e c x) : s.products v e c x = s.products v' e c x := by
  simp only [Seen.products, pair_congr w m, cross_congr w m]
end Hand
theorem masked_congr (m : v.mask = v'.mask) : ∀ c x, v.masked c x = v'.masked c x
  | .two, _ => rfl
  | .short, .fetch .. => by simp only [Hand.masked, m]
  | .short, .shift _ => rfl
  | .long, _ => rfl

/-! ## One attempt on two stores -/

/-- The stores agree on the masks of the attempt and on the wires that its forms read. -/
structure Near (s : G.Seen) (g : Prop) (h h' : G.Store) : Prop where
  mask : h.mask s.tag = h'.mask s.tag
  wire : ∀ c w, Touch s g c w → h.wire c w = h'.wire c w

namespace Near
variable (n : Near s g h h')
include n
theorem handWire (t) (c w) (r : Touch s g c w) : (h.hand s t).wire c w = (h'.hand s t).wire c w := congrFun (n.wire c w r) t
theorem handMask (t) : (h.hand s t).mask = (h'.hand s t).mask := by simp only [Store.hand, n.mask]
variable {x : Place Γ.σ c} (o : Gated c x → g)
include o
theorem less (e t) : s.less A h c x e t = s.less A h' c x e t := by
  rw [Seen.less, Seen.less, masked_congr (n.handMask t), line_congr (v' := s.only h' c x t) (fun c' w r => ?_) c x o]
  simp only [Seen.only, n.wire c' w r]
theorem part (e t) : s.part A h e c x t = s.part A h' e c x t := by
  rw [Seen.part, Seen.part, n.less o, products_congr (n.handWire t) (n.handMask t)]
theorem rest (t) : s.rest A h c x t = s.rest A h' c x t := n.less o ..
theorem row (t) : s.row A h c x t = s.row A h' c x t := by
  rw [Seen.row, Seen.row, n.rest o, cross_congr (n.handWire t) (n.handMask t)]
end Near

/-! ## A test on two stores -/

/-- The stores agree on the masks of the first attempt, and on what each covered row of the ring reads. -/
structure Sees (x : G.Test) (c : Rg) (h h' : G.Store) : Prop where
  mask : h.mask (x.seen 0).tag = h'.mask (x.seen 0).tag
  row : ∀ i y, x.covers i c y → Near (x.seen i) (Gated c y) h h'

theorem factors_congr {x : G.Test} {t i} : ∀ c p, Sees x c h h' → x.Has i c p t → x.factors h t i c p = x.factors h' t i c p
  | .two, (y, n), q, o => by simp only [Test.factors, markPair_congr ((q.row i _ o.1).handWire t)]
  | .short, .inl ⟨pt, n⟩, q, ⟨_, _, o, _⟩ => by
    have k := (q.row i _ o).handWire t
    simp only [Test.factors, shifts_congr k, fun j => k .short (.b ((x.seen i).owner pt) pt j n) rfl]
  | .short, .inr ⟨y, n⟩, q, o => by
    simp only [Test.factors, Seen.fetched, (q.row i _ o.1).handMask t,
      (q.row i _ o.1).handWire t .short (.a ((x.seen i).owner y.1) y.1 y.2 n) rfl]

namespace Sees
variable {x : G.Test} (q : Sees x c h h')
include q
theorem batch : x.batch A h c = x.batch A h' c := by
  simp only [Test.batch, SeedEngine.Triple.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext t n
    refine sum_congr rfl fun y hy => ?_
    rcases y with _ | y
    · exact congrFun (congrFun q.mask _) t
    · exact congrArg Prod.fst (factors_congr c y.2 q (mem_filter.1 hy).2.1)
  · funext t n
    refine sum_congr rfl fun y hy => ?_
    rcases y with _ | y
    · rfl
    · exact congrArg Prod.snd (factors_congr c y.2 q (mem_filter.1 hy).2.1)
  · funext t
    exact congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun y hy => by rw [(q.row i y (mem_filter.1 hy).2).rest id])
theorem folded : ∀ t, x.folded A h c t = x.folded A h' c t
  | 0 => q.batch
  | t + 1 => by
    have e : x.levelWire h c t = x.levelWire h' c t := by funext i; simp only [Test.levelWire, q.mask]
    simp only [Test.folded, folded t, e]
theorem atNode (t m) : x.atNode A h c t m = x.atNode A h' c t m := by
  funext s k; simp only [Test.atNode, q.folded]
theorem tested (w) : x.tested A h w c = x.tested A h' w c := by
  funext i s
  unfold Test.tested
  rw [q.folded]
  exact if_congr Iff.rfl rfl (if_congr Iff.rfl
    (sum_congr rfl fun n _ => sum_congr rfl fun y hy => by rw [(q.row n y (mem_filter.1 hy).2).row id]) rfl)
end Sees
end ExactSeeds.Robust.Proof.Setup.Congr
