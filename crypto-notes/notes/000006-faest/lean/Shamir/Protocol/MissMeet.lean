import Shamir.Protocol.MissDefs
import Shamir.Protocol.Basic
import Shamir.Protocol.MissGamma
/-! Two runs that differ by a fresh toss have the same past when the toss is first revealed. -/
namespace Faest.Shamir.Miss
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses)
open List (finRange range)
variable {n : Nat} {G : Committee n} {S S' : Site} {F F' : Full G} {C : Choice n} {P : Program} {D : Nat}

theorem Site.Rel.trans {path} {H : Members n} {w w' t i} {x y z : Local n G.ν} (h : S.Rel path H w t i x y) (h' : S.Rel path H w' t i y z) :
    S.Rel path H (fun k => w k + w' k) t i x z where
  share it a b c := (h'.share it a b c).trans (h.share it a b c)
  stock k l m p := by
    rw [h'.stock k l m p, h.stock k l m p]
    simp only [Table.scale, times]
    split <;> grind
  pub := h'.pub.trans h.pub
  tosses := h'.tosses.trans h.tosses
  gamma := h'.gamma.trans h.gamma
  published := h'.published.trans h.published

theorem Site.Link.trans {I : Inst n} {out τ τ' τ'' w w'} (h : S.Link I out τ τ' w) (h' : S.Link I out τ' τ'' w') :
    S.Link I out τ τ'' fun k => w k + w' k := fun sent g => by
  obtain ⟨g1, r1, s1, l1⟩ := h sent g
  obtain ⟨g2, r2, s2, l2⟩ := h' sent g1
  exact ⟨g2, fun a t i x => (r2 a t i x).trans (r1 a t i x), fun a t i x => (s2 a t i x).trans (s1 a t i x),
    fun t i x y => (l1 t i x y).trans (l2 t i x y)⟩

theorem reach_iff_seen {a r i} : F.reach a r i ↔ (F.seen a i r).isSome = true := by
  unfold Full.seen; split <;> simp [*]

theorem Chk.b_lt {path : List (Op n)} {Y : Pos} (c : Chk path Y) {s} (h : s ≤ Y.f + 1) : Y.b < Y.tk (2 * s) := by
  induction s with
  | zero => exact c.first
  | succ s ih =>
    have := ih (by omega)
    have := c.ord1 s (by omega)
    have := c.ord2 s (by omega)
    simp only [Pos.tf, Pos.rs] at *
    omega

theorem Chk.b_lt_last {path : List (Op n)} {Y : Pos} (c : Chk path Y) : Y.b < Y.last := by
  have := c.b_lt (Nat.le_refl _)
  have := c.ord3
  simp only [Pos.tf, Pos.last] at *
  omega

theorem Site.At.b_lt {path : List (Op n)} (s : S.At path) : S.Y.b + 1 < S.r := Nat.succ_lt_succ (s.1.b_lt s.2)

theorem Key.unique (hv : ValueStep) (hs : ShapeStep) (g : F.Good C P D) (h : Key C P F S) (h' : Key C P F S') (e : S.s = S'.s) : S = S' := by
  obtain ⟨Y, s, γ⟩ := S
  obtain ⟨Y', s', γ'⟩ := S'
  obtain ⟨-, ⟨a, ea, d, f⟩, -, i, hi, pi, gi⟩ := h
  obtain ⟨-, ⟨a', ea', d', f'⟩, -, j, hj, pj, gj⟩ := h'
  dsimp only at e ea ea' gi gj
  subst e
  obtain rfl : a' = a := (hs n G F C P D g).unique a a' d.1 d'.1
    (Nat.le_antisymm (Nat.le_of_not_lt (f' _ · d)) (Nat.le_of_not_lt (f _ · d')))
  obtain rfl : Y = Y' := ea.trans ea'.symm
  congr 1
  rw [gi, gj]
  funext t
  show (if t ≤ Y.tk (2 * s) + 1 then _ else _) = if t ≤ Y.tk (2 * s) + 1 then _ else _
  split
  · next l => exact gamma_eq hv g hi hj (fun u c m x => pi u c m (Nat.lt_of_lt_of_le x l)) fun u c m x => pj u c m (Nat.lt_of_lt_of_le x l)
  · rfl

/-- The operands and results of products, which read only wires and published values. -/
def Cell.OfProduct : Cell → Prop | .x _ | .y _ | .z _ => True | _ => False

theorem Site.Meet.memory (ho : OrderStep) (g : F.Good C P D) {a w} (s : S.At F.path) (h : S.Meet F F' a w) {t} (l : t ≤ S.Y.b)
    (q ps) {c : Cell} (hc : Cell.OfProduct c) : F'.memory t q ps c = F.memory t q ps c := by
  have O := ho n G F C P D a g
  obtain ⟨i, r⟩ := h.first
  have lt := s.b_lt
  have e : F'.worth = F.worth := by funext x; simp only [Full.worth, Full.H, h.corrupt]
  rw [Full.memory, Full.memory, e]
  refine g.worth_congr fun j hj => funext fun k => ?_
  have rj := O.mono _ _ _ l (O.barrier S.Y.b i j s.1.cmp (O.mono _ _ _ (by omega) r) hj)
  have rel := (h.past t j (by omega) rj).2
  have get : (F'.me t j).get = (F.me t j).get := by
    funext x p
    have : (fun w => (F'.state t j).share (.wire w) p) = fun w => (F.state t j).share (.wire w) p :=
      funext fun w => by rw [rel.share (.wire w) nofun nofun nofun]
    simp only [Me.get, Full.me, Full.source, this, rel.pub]
  cases c <;> first | exact hc.elim | simp only [Full.cells, Me.memory, get]

theorem Site.Meet.wrong (ho : OrderStep) (g : F.Good C P D) {a w} (s : S.At F.path) (h : S.Meet F F' a w) {Y : Pos} (l : Y.b ≤ S.Y.b) :
    Wrong F' Y ↔ Wrong F Y := by
  have m (q ps) {c} (hc) := h.memory ho g s l q ps (c := c) hc
  simp only [Wrong, m _ _ (c := .x _) trivial, m _ _ (c := .y _) trivial, m _ _ (c := .z _) trivial]

theorem Site.Meet.key (ho : OrderStep) (hv : ValueStep) (hs : ShapeStep) (g : F.Good C P D) (g' : F'.Good C P D) {a w}
    (h : S.Meet F F' a w) (k : Key C P F S) : Key C P F' S := by
  obtain ⟨s, ⟨x, ex, d, f⟩, -, j, hj, pj, gj⟩ := k
  obtain ⟨i, r⟩ := h.first
  have O := ho n G F C P D a g
  have sh := hs n G F C P D g
  have hi : F.Honest i := O.mono _ 0 _ (Nat.zero_le _) r
  refine ⟨h.path ▸ s, ⟨x, ex, ⟨h.out ▸ d.1, (h.wrong ho g s (by rw [ex]; exact Nat.le_refl _)).2 d.2⟩, fun x' l y => ?_⟩,
    ⟨i, (ho n G F' C P D a g').sub _ _ _ h.sub' (h.past _ i (Nat.le_refl _) r).1⟩, i, (congrFun h.corrupt i).trans hi,
    fun u c m l _ => (h.past (u + 1) i l (O.mono _ _ _ l r)).1.2.2.1, ?_⟩
  · have c : IsChk C F.out.opened x' := h.out ▸ y.1
    have o := sh.order x x' d.1 c l
    have := (sh.chk x' c).1.b_lt_last
    exact f x' l ⟨c, (h.wrong ho g s (by rw [ex]; omega)).1 y.2⟩
  · rw [gj]
    funext t
    split
    · next l =>
      rw [(h.past t i l (O.mono _ _ _ l r)).2.gamma]
      exact gamma_eq hv g hj hi (fun u c m y => pj u c m (Nat.lt_of_lt_of_le y l))
        fun u c m y _ => (O.mono _ (u + 1) _ (Nat.le_trans y l) r).2.2.1
    · rfl

theorem meetStep (hc : CausalStep) (ho : OrderStep) (hx : ExtractStep) (hv : ValueStep) (hs : ShapeStep) : MeetStep := by
  intro n I box final ad S τ τ' w k link
  suffices ∃ a, S.Meet (I.sim box τ (final τ)) (I.sim box τ' (final τ')) a w from
    ⟨this, this.elim fun _ h => h.key ho hv hs (I.good ..) (I.good ..) k⟩
  have outs {a b} (s : Sub a b) (x : I.supplied a) : box (I.extract b) = box (I.extract a) := by rw [(hx n I).2 a b s x]
  have refl (a : Sent n) : Sub a a := fun _ _ => List.prefix_rfl
  obtain ⟨-, re, se, rel⟩ := link (final τ) k.2.2.2
  have O (a) := ho n I.G (I.sim box τ (final τ)) _ _ _ a (I.good ..)
  have O' (a) := ho n I.G (I.full τ' (fun _ _ => []) (final τ) (box (I.extract (final τ)))) _ _ _ a (I.good ..)
  obtain ⟨a, s1, s2, i, ri⟩ : ∃ a, Sub a (final τ) ∧ Sub a (final τ') ∧ ∃ i, (I.sim box τ (final τ)).reach a S.r i := by
    rcases ad τ τ' with e | ⟨a, s1, s2, ne⟩
    · exact ⟨final τ, refl _, e ▸ refl _, k.2.2.1⟩
    refine ⟨a, s1, s2, Classical.not_not.1 fun no => ne ?_⟩
    refine (hc n I τ' _ a (final τ) a _ _ s1 (refl a) fun x => (outs s1 x).symm).1.trans
      (.trans ?_ (hc n I τ _ a (final τ) a _ _ s1 (refl a) fun x => (outs s1 x).symm).1.symm)
    funext i t
    by_cases l : t < S.r
    · exact se a t i l
    have l := Nat.le_of_not_lt l
    exact (ite_eq_right fun x => no ⟨i, (re a _ i (Nat.le_refl _)).1 ((O' a).mono _ _ _ l x)⟩).trans
      (ite_eq_right fun x => no ⟨i, (O a).mono _ _ _ l x⟩).symm
  have sup : I.supplied a := (O a).afterCompare S.Y.b i k.1.1.cmp ((O a).mono _ _ _ (Nat.le_of_lt k.1.b_lt) ri)
  have eo : box (I.extract (final τ')) = box (I.extract (final τ)) := (outs s2 sup).trans (outs s1 sup).symm
  obtain ⟨c1, c2⟩ := hc n I τ' (fun _ _ => []) a (final τ) (final τ') _ _ s1 s2 fun _ => eo
  refine ⟨a, rfl, congrArg I.path eo, eo, s1, s2, ⟨i, ri⟩, fun t j l rj => ?_⟩
  have r1 := (re a t j l).2 rj
  refine ⟨reach_iff_seen.2 ((congrArg (fun x : Full.Seen n => (x j t).isSome) c1).trans (reach_iff_seen.1 r1)), ?_⟩
  exact Eq.mp (congrArg (S.Rel _ _ w t j _) (c2 t j r1).1.symm) (rel t j l ((O a).mono _ 0 _ (Nat.zero_le _) rj))

end Faest.Shamir.Miss
