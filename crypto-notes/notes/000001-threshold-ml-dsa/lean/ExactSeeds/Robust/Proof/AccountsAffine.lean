import ExactSeeds.Robust.Proof.AccountsDefs
import ExactSeeds.Robust.Proof.AccountsAffineForms
/-! Factors and rests of an account are of degree one, and read what the views read. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine Setup
open RobustTools (Quad Claim Checks Accounting Veiling Affine Lies veil)
open Shares (Rg Place Wire)
open RobustTools.Proof.Form (mem_mul mem_add mem_sub mem_neg mem_sum affine affine_at mem_all)

section Space
variable {X : Setup} {c : Rg} (M : Submodule (X.G.K c) (X.G.Store → X.G.K c))
/-- The factors of the products of an attempt lie in the space. -/
def Pairs (s : X.G.Seen) : Prop := ∀ x t n, (fun v : X.G.Store => X.G.emb c (s.pair (v.hand s t) c x n).1) ∈ M ∧
  (fun v : X.G.Store => X.G.emb c (s.pair (v.hand s t) c x n).2) ∈ M
/-- All that the rows of a view are made of lies in the space. -/
structure Atoms (u : X.G.Sight) : Prop where
  const : ∀ k, (fun _ => k) ∈ M
  pairs : ∀ a w, u.Holds X.t a (.plain c w) → Pairs M (u.seen a)
  less : ∀ a w, u.Holds X.t a (.plain c w) → ∀ t, (fun v => X.G.emb c ((u.seen a).less X.A v c w 0 t)) ∈ M
  node : ∀ n i, u.Sends X.t (.level n i : X.G.Elem c) → (∀ s k, (fun v => ((u.folding X.t).atNode X.A v c n i s k).1) ∈ M ∧
    (fun v => ((u.folding X.t).atNode X.A v c n i s k).2) ∈ M) ∧
      (fun v : X.G.Store => v.mask ((u.folding X.t).seen 0).tag (.level (u.folding X.t).au c n i) 0) ∈ M
  opened : ∀ s, u.Sends X.t (.opened s : X.G.Elem c) →
    (fun v => ((u.folding X.t).folded X.A v c ((u.folding X.t).blocks c).length).X s 0) ∈ M
  word : ∀ (e : X.G.Elem c) r g P σ j, (fun v : X.G.Store => e.emb (v.word r g c e P σ j)) ∈ M
  tally : ∀ g P j, (fun v : X.G.Store => v.tally g c P j) ∈ M
  blind : ∀ x, u.check X.t = some x → ∀ i s, (fun v : X.G.Store => v.blind ((x.seen 0).tag, x.use) c i s) ∈ M
  tested : ∀ x, u.check X.t = some x → ∀ i s, x.Folds c ∨ c = .long ∨ ¬ x.Uses c ∨ i ≠ none → (fun v => x.tested X.A v u.last c i s) ∈ M
  covered : ∀ x, u.check X.t = some x → ∀ i y, x.covers i c y →
    Pairs M (x.seen i) ∧ ∀ s, (fun v => X.G.emb c ((x.seen i).rest X.A v c y s)) ∈ M
variable {M} {u : X.G.Sight}
theorem lift {φ : X.G.Store → X.G.K c} (h : φ ∈ M) : (fun v : X.G.Store × (ℕ → X.G.K c) => φ v.1) ∈ affine M ℕ :=
  ⟨φ, h, 0, fun _ _ => (add_zero _).symm⟩
theorem prods_all {η : Type} {get : η → X.G.Store} {M' : Submodule (X.G.K c) (η → X.G.K c)} (up : ∀ φ ∈ M, (fun v => φ (get v)) ∈ M')
    {s : X.G.Seen} (h : Pairs M s) (x k) {wire} (hw : ∀ z φ, wire z = some φ → φ ∈ M') :
    ∀ y ∈ s.prods get c x k wire, y.1 ∈ M' ∧ y.2 ∈ M' := by
  intro y hy
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hy
  refine ⟨mem_mul k (up _ (h x _ n).1), ?_⟩
  dsimp only
  rcases e : (Seen.inner c x n).bind wire with _ | φ
  · exact up _ (h x _ n).2
  · obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact hw z φ e
theorem needs_holds {e y} (hz : .inl y ∈ u.needs X.t c e) : ∃ w, u.Holds X.t y.1 (.plain c w) := by
  unfold Sight.needs at hz
  split at hz <;> split_ifs at hz
  · obtain ⟨w, hw, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨n, -, hz⟩ := List.mem_filterMap.1 hz
    obtain ⟨x, -, hz⟩ := Option.map_eq_some_iff.1 hz
    cases hz
    exact ⟨w.2, Congr.places_holds (mem_toList.1 hw)⟩
  · cases hz
  · obtain ⟨_, -, hz⟩ := List.mem_map.1 hz
    cases hz
  · cases hz
theorem needs_all {x} (q : u.check X.t = some x) (n : ¬ (x.Folds c ∨ c = .long ∨ ¬ x.Uses c)) (s) : .inr s ∈ u.needs X.t c none := by
  have : c ≠ .long ∧ ∃ x ∈ u.check X.t, x.Uses c ∧ ¬ x.Folds c := ⟨fun e => n (.inr (.inl e)), x, q, by tauto⟩
  unfold Sight.needs
  exact (if_pos this).symm ▸ List.mem_map.2 ⟨s, mem_toList.2 (mem_univ s), rfl⟩

namespace Atoms
variable (h : Atoms M u)
include h
theorem inner {e z} (hz : z ∈ u.needs X.t c e) : (u.innerForm X.A X.t c z).All (· ∈ M) := by
  rcases z with y | s
  · obtain ⟨w, hw⟩ := needs_holds hz
    exact ⟨prods_all (fun _ => id) (h.pairs _ w hw) _ _ fun _ _ e => (by cases e), M.zero_mem⟩
  · show Quad.All (((u.check X.t).map fun x : X.G.Test => x.summed X.A u.last c s).getD (Quad.mk [] 0)) (· ∈ M)
    rcases q : u.check X.t with _ | x
    · exact ⟨nofun, M.zero_mem⟩
    show (x.summed X.A u.last c s).All (· ∈ M)
    unfold Test.summed
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨p, hp, hy⟩ := List.mem_flatMap.1 hy
      exact prods_all (fun _ => id) (h.covered x q _ _ (mem_filter.1 (mem_toList.1 hp)).2.1).1 _ _ (fun _ _ e => by cases e) y hy
    · dsimp only
      refine mem_sum _ fun n _ => mem_sum _ fun y hy => mem_mul _ ((h.covered x q n y ?_).2 s)
      simpa using hy
theorem cover (e : X.G.Elem c) (j k) : (fun v => e.emb (u.cover X.t j v e - k)) ∈ M := by
  unfold Sight.cover
  simp only [map_sub, map_mul]
  exact mem_sub (mem_mul _ (h.word _ _ _ _ _ _)) (h.const _)
theorem rests (e : X.G.Elem c) (ω : X.G.Sl → X.G.P c) :
    (fun v => X.G.emb c (∑ y ∈ u.places X.t e, u.factor X.t y e * ∑ s, ω s * (u.seen y.1).less X.A v c y.2 0 s)) ∈ M := by
  simp only [map_sum, map_mul]
  exact mem_sum _ fun y hy => mem_mul _ (mem_sum _ fun s _ => mem_mul _ (h.less _ _ (Congr.places_holds hy) s))
variable {wire : (Fin X.G.most × Place X.Γ.σ c) ⊕ X.G.Sl → X.G.Store × (ℕ → X.G.K c) → X.G.K c} (hw : ∀ z, wire z ∈ affine M ℕ)
include hw
theorem products (e : X.G.Elem c) (k : Fin X.G.most × Place X.Γ.σ c → X.G.K c) :
    ∀ p ∈ (u.places X.t e).toList.flatMap fun y => (u.seen y.1).prods Prod.fst c y.2 (k y)
      fun z => if u.full then some (wire (.inl (y.1, z))) else none, p.1 ∈ affine M ℕ ∧ p.2 ∈ affine M ℕ := by
  intro p hp
  obtain ⟨y, hy, hp⟩ := List.mem_flatMap.1 hp
  refine prods_all (fun _ => lift) (h.pairs _ _ (Congr.places_holds (mem_toList.1 hy))) _ _ (fun z φ e => ?_) p hp
  split_ifs at e
  cases e
  exact hw _
theorem row (j m) : ∀ e : X.G.Elem c, u.Sends X.t e → (u.row X.A X.t Prod.fst wire j m e).All (· ∈ affine M ℕ)
  | .packed n, _ => ⟨h.products hw (.packed n) _, mem_add (lift (h.rests (.packed n) _)) (lift (h.cover (.packed n) j _))⟩
  | .summed n, _ => ⟨h.products hw (.summed n) _, mem_add (lift (h.rests (.summed n) _)) (lift (h.cover (.summed n) j _))⟩
  | .bare n, _ => ⟨h.products hw (.bare n) _, mem_add (lift (h.rests (.bare n) _)) (lift (h.cover (.bare n) j _))⟩
  | .level n i, q => by
    refine ⟨fun p hp => ?_, mem_add (mem_mul _ (lift (h.node n i q).2)) (lift (h.cover (.level n i) j _))⟩
    obtain ⟨s, -, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨mem_mul _ (lift ((h.node n i q).1 s k).1), lift ((h.node n i q).1 s k).2⟩
  | .opened s, q => ⟨nofun, mem_add (mem_mul _ (lift (h.opened s q))) (lift (h.cover (.opened s) j _))⟩
theorem entryRow (j m) {x} (q : u.check X.t = some x) : (u.entryRow X.A X.t Prod.fst wire j x m).All (· ∈ affine M ℕ) := by
  refine ⟨fun p hp => ?_, mem_sub (mem_mul _ (lift (h.tally _ _ _))) (lift (h.const _))⟩
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hp
  refine ⟨mem_mul _ (lift (h.blind x q _ _)), ?_⟩
  dsimp only
  split_ifs with o
  · exact hw _
  · refine lift (h.tested x q _ _ ?_)
    by_contra n
    exact o ⟨by tauto, needs_all q (by tauto) _⟩
end Atoms

variable {m : X.Mem} {j : X.G.H} {l : X.G.Items ℕ}
theorem mem_listed {i : ℕ × X.G.Said × Option (X.G.Elem c)} (h : i ∈ (l c).filterMap fun y => (m.trail j)[y.1]?.map (y.1, ·, y.2)) :
    (i.1, i.2.2) ∈ l c ∧ (m.trail j)[i.1]? = some i.2.1 := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨hy, hw⟩
/-- The inner forms of the statement lie in the space, and its rows are affine over it. -/
theorem claim_all (s : ∀ z ∈ m.trail j, Atoms M z.u) (has : ∀ y ∈ l c, m.Has X.t j c y) :
    (∀ q ∈ (m.claim X.A X.t j l c).inner, q.All (· ∈ M)) ∧ ∀ q ∈ (m.claim X.A X.t j l c).rows, q.All (· ∈ affine M ℕ) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hq
    rcases List.mem_append.1 hy with hy | hy <;>
    · obtain ⟨i, hi, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact (s _ (List.mem_of_getElem? (mem_listed hi).2)).inner (List.mem_filter.1 hz).1
  · obtain ⟨⟨n, y, e⟩, hi, rfl⟩ := List.mem_map.1 hq
    obtain ⟨a, b⟩ := mem_listed hi
    have k := s _ (List.mem_of_getElem? b)
    rcases e with _ | e
    · dsimp only [Option.elim]
      rcases q : y.u.check X.t with _ | x
      · exact ⟨nofun, Submodule.zero_mem _⟩
      · simp only [Option.map_some, Option.getD_some]
        exact Atoms.entryRow (u := y.u) k (by exact fun _ => affine_at _ _) j _ q
    · obtain ⟨z, hz, o⟩ := has _ a
      obtain rfl : y = z := Option.some.inj (b.symm.trans hz)
      dsimp only [Option.elim]
      exact Atoms.row (u := y.u) k (by exact fun _ => affine_at _ _) j _ e o
end Space

variable {X : Setup} {m : X.Mem} {j : X.G.H} {l : X.G.Items ℕ} {h h' : X.G.Store}
theorem atoms_whole (u : X.G.Sight) (c : Rg) : Atoms (whole X.G c) u :=
  have pairs (s : X.G.Seen) : Pairs (whole X.G c) s := fun x t n => (lines_hand s t).pair s c x n
  { const := whole_const c
    pairs := fun _ _ _ => pairs _
    less := fun _ w _ t => less_small X.A _ c w 0 t
    node := fun n i _ => ⟨fun s k => atNode_whole X.A _ c n i s k, of_reads (.level _ _ n i 0 trivial)⟩
    opened := fun s _ => (folded_whole X.A _ c _).X s 0
    word := fun e r g P σ j => of_reads (.word r g e P σ j)
    tally := fun g P j => of_reads (.tally g P j)
    blind := fun _ _ i s => of_reads (.blind _ i s trivial)
    tested := fun x _ _ s e => tested_whole X.A x _ e s
    covered := fun _ _ _ y _ => ⟨pairs _, rest_whole X.A _ c y⟩ }
/-- The functions that give two stores one value. -/
def alike (h h' : X.G.Store) (c : Rg) : Submodule (X.G.K c) (X.G.Store → X.G.K c) where
  carrier := {φ | φ h = φ h'}
  zero_mem' := rfl
  add_mem' a b := congrArg₂ (· + ·) a b
  smul_mem' k _ a := congrArg (k * ·) a
theorem mem_alike {c : Rg} {φ : X.G.Store → X.G.K c} (e : φ h = φ h') : φ ∈ alike h h' c := e
theorem atoms_alike {u : X.G.Sight} (g : X.Grown u) (a : Agree u h h') (c : Rg) : Atoms (alike h h' c) u :=
  have s : Congr.Same u h h' := Congr.Agree.same a
  have pairs {s : X.G.Seen} {o : Prop} (n : Congr.Near s o h h') : Pairs (alike h h' c) s := fun x t k =>
    have e := Congr.pair_congr (n.handWire t) (n.handMask t) c x k
    ⟨mem_alike (by simp only [e]), mem_alike (by simp only [e])⟩
  { const := fun _ => rfl
    pairs := fun _ _ q => pairs (s.near (g.holds_lt q).1 (Congr.holds_noted g q))
    less := fun _ _ q t => mem_alike (congrArg (X.G.emb c) ((s.near (g.holds_lt q).1 (Congr.holds_noted g q)).less id 0 t))
    node := fun n i ⟨_, q⟩ => by
      obtain ⟨-, _, k⟩ := Congr.level_clock q.2.1
      have o := s.level g q.2.1
      rw [← Congr.clock_folding k] at o
      exact ⟨fun t k => ⟨mem_alike (by simp only [o.atNode]), mem_alike (by simp only [o.atNode])⟩, mem_alike (by simp only [o.mask])⟩
    opened := fun t ⟨_, q⟩ => by
      have o := s.clock g q.2.1 q.2.2.1.2.1
      rw [← Congr.clock_folding q.2.1] at o
      exact mem_alike (by simp only [o.folded])
    word := fun e r g P σ j => mem_alike (by simp only [a.2.1])
    tally := fun g P j => mem_alike (by simp only [a.2.2])
    blind := fun x q i t => by
      obtain ⟨k, b, rfl, lt, -⟩ := Congr.check_cases g q
      obtain ⟨b', lt', e⟩ := Congr.test_zero (k := k) lt
      rw [e]
      exact mem_alike (by simp only [(a.1 b' lt').2.2])
    tested := fun _ q i t _ => mem_alike (congrFun (congrFun ((s.check g q).tested _) i) t)
    covered := fun _ q i y o => ⟨pairs ((s.check g q).row i y o), fun t =>
      mem_alike (congrArg (X.G.emb c) (((s.check g q).row i y o).rest id t))⟩ }

set_option linter.unusedVariables false in
theorem claim_straight (s : ∀ z ∈ m.trail j, X.Grown z.u) (has : ∀ c, ∀ y ∈ l c, m.Has X.t j c y) :
    Checks.Straight (m.claim X.A X.t j l) := fun c y hy => by
  obtain ⟨inner, rows⟩ := claim_all (fun z _ => atoms_whole z.u c) (has c)
  rcases mem_all hy with ⟨q, hq, i, e⟩ | hr
  · rw [e]
    refine ⟨fun z hz => ?_, mem_sub (lift (inner q hq).2) (affine_at _ i)⟩
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    exact ⟨lift ((inner q hq).1 z' hz').1, lift ((inner q hq).1 z' hz').2⟩
  · exact rows _ hr
theorem claim_agree (s : ∀ z ∈ m.trail j, X.Grown z.u ∧ Agree z.u h h') (has : ∀ c, ∀ y ∈ l c, m.Has X.t j c y) (c : Rg) (v) :
    RobustTools.Proof.Form.Agree (G := X.G.accounts.toChecks) (c := c) (m.claim X.A X.t j l c) (h, v) (h', v) := by
  obtain ⟨inner, rows⟩ := claim_all (fun z hz => atoms_alike (s z hz).1 (s z hz).2 c) (has c)
  have k {φ} (a : φ ∈ affine (alike h h' c) ℕ) (w) : φ (h, w) = φ (h', w) := by
    obtain ⟨b, hb, f, e⟩ := a
    rw [e, e, show b h = b h' from hb]
  exact ⟨rfl, inner, fun q hq => ⟨fun y hy => ⟨k ((rows q hq).1 y hy).1, k ((rows q hq).1 y hy).2⟩, k (rows q hq).2⟩⟩
end ExactSeeds.Robust.Proof.Acc
