import RecursiveVerifier.NamedTableField
/-! A part of the trees names the same table as the whole: the uniqueness lemmas for two sets of opened columns. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds SeededPinCounts
variable {F K Q Q' Msg Cell S : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [CharP F 2] [CharP K 2] [Fintype Q] [Fintype Q'] [Fintype Cell] {ε : ℝ}
local notation "ι" => algebraMap F K
/-- what U opens, V opens alike -/
def Le (U V : List (Tab S)) : Prop := ∀ l x c, U.getD l (fun _ => none) x = some c → V.getD l (fun _ => none) x = some c
theorem agExtend {pt : ℕ → K} {n k N} (hp : Function.Injective fun x : Fin n => pt x) {u v : Tab S} (m : ∀ x c, u x = some c → v x = some c) {d f g a} (p : Cand pt n k a N (fun x => (u x).map d) f) (q : Cand pt n k a N (fun x => (v x).map d) g)
    {I : Finset (Fin n)} (l : k ≤ #I) (s : I ⊆ ag pt n k N (fun x => (u x).map d) f) (t : I ⊆ ag pt n k N (fun x => (v x).map d) g) : f = g := funext₂ fun ρ i => by
  by_cases z : N ≤ ρ ∨ k ≤ i; rw [p.1 _ _ z, q.1 _ _ z]
  refine same hp l (fun x y => ?_) i (by omega)
  obtain ⟨_, e, a⟩ := (mem_filter.1 (s y)).2; obtain ⟨_, e', b⟩ := (mem_filter.1 (t y)).2; obtain ⟨c, j, rfl⟩ := Option.map_eq_some_iff.1 e
  dsimp only at e'; rw [m _ _ j] at e'; cases e'; rw [a ρ (by omega), b ρ (by omega)]
namespace Pn
variable {P : Pn F K Q Msg Cell S} (h : P.OK ε) {U V : List (Tab S)}
include h
theorem Fit.two {u v : Tab S} (m : ∀ x c, u x = some c → v x = some c) {s g f f'} (a : Sup (2 ^ P.kk * P.k) f ∧ P.Fit u s g f) (b : Sup (2 ^ P.kk * P.k) f' ∧ P.Fit v s g f') : f = f' := funext fun i => by
  obtain ⟨s, l, t⟩ := a; obtain ⟨s', -, t'⟩ := b
  by_cases z : 2 ^ P.kk * P.k ≤ i; rw [s i z, s' i z]
  have := h.As
  rw [← Nat.mod_add_div i (2 ^ P.kk)]
  refine same (pt := fun x => ι (P.pt x)) ((ι).injective.comp h.pt) (f := fun j => f (_ + _ * j)) (g := fun j => f' (_ + _ * j)) (I := _ \ (_ ∪ _)) (le_trans (by omega) ((Nat.sub_le_sub_left ((card_union_le _ _).trans (add_le_add t t')) _).trans
    ((Nat.sub_le_sub_right l _).trans (le_card_sdiff _ _)))) (fun x y => ?_) _ (Nat.div_lt_of_lt_mul (not_le.1 z))
  simp only [mem_sdiff, mem_union, mem_filter, mem_univ, true_and, not_or, not_exists, not_and, not_not] at y
  obtain ⟨⟨c, e, a⟩, u, v⟩ := y; rw [u c e a _ (Nat.mod_lt _ (by positivity)), v c (m _ _ e) a _ (Nat.mod_lt _ (by positivity))]
omit h in
theorem On.two {L : Lw K Cell S} (h : P.Lv ε L) {u v : Tab S} (m : ∀ x c, u x = some c → v x = some c) {rs f G G'} (a : P.On L u rs f G) (b : P.On L v rs f G') : G = G' :=
  agExtend h.1 m a.1 b.1 (h.2.1.1.trans a.2.1) a.2.2 fun _ y => b.2.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 y).2.imp fun _ => .imp_left (m _ _)⟩)
variable (m : Le U V)
include m
theorem Ms.two {s g} : ∀ r (L : Lw K Cell S) l rs f f', P.Chain ε r L → P.Ms U s g r l rs f → P.Ms V s g r l rs f' → f = f'
  | [], _, _, _, _, _, _, a, b => Fit.two h (m _) a b
  | L' :: r, _, _, _, _, _, c, ⟨_, _, a, b, e⟩, ⟨_, _, a', b', e'⟩ => by have c := c.2.2.2.2.2; cases Ms.two r L' _ _ _ _ c a a'; rw [e, e', b.two c.hd (m _) b']
theorem DecW.two {L : Lw K Cell S} {r o G G'} (c : P.Chain ε r L) (a : P.DecW r L U o G) (b : P.DecW r L V o G') : G = G' := by
  obtain ⟨_, a, p⟩ := a; obtain ⟨_, b, q⟩ := b; cases Ms.two h m r L _ _ _ _ c a b; exact p.two c.hd (m _) q
end Pn
theorem NarrowIop.Dec.two {Z : NarrowIop F K Q Q' Msg Cell S} (h : Z.OK ε) {U V o f f'} (m : Le U V) (a : Z.Dec U o f) (b : Z.Dec V o f') : f = f' := by
  obtain ⟨c, g, s, t, p, q⟩ := a; obtain ⟨c', g', s', t', -, q'⟩ := b; cases Pn.Fit.two h.P (m 1) ⟨s, t⟩ ⟨s', t'⟩
  have m := m 0; simp only [← List.headD_eq_getD] at m
  exact agExtend h.pt m c c' (h.ka.trans p) q fun _ y => q' (mem_filter.2 ⟨mem_univ _, (mem_filter.1 y).2.imp fun _ => .imp_left (m _ _)⟩)
theorem Sx.Tb.two {x : Sx} {kl U V o v v'} (h : x.elim Shp.ok Shw.ok) (m : Le U V) (a : x.Tb kl U o v) (b : x.Tb kl V o v') : v = v' := by
  cases x <;> obtain ⟨_, a, p⟩ := a <;> obtain ⟨_, b, q⟩ := b
  · cases NarrowIop.Dec.two (Shp.builtIop_ok _ h) m a b; exact funext fun i => ek_inj ((p i).symm.trans (q i))
  · cases Pn.DecW.two (Shw.pn_ok h) m (Shw.ch _ _ (Shw.d0 _) h.2.1) a b; exact funext fun i => ek_inj ((p i).symm.trans (q i))
#print axioms Sx.Tb.two
end RecursiveVerifier
