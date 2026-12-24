import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceFallStated
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceFallCover
/-! # The pads of rounds of four at a fall -/
open MoulinMajority Moulin
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.OnBytes.Fast.Link
variable {G : Setup} {W : Watch G} {z : Stand G} {s : HiddenStore G} {P : List (Party G)} {rounds : List (Link G)}

/-- What the vault states of the pads of rounds of four. -/
def roundTold (s : HiddenStore G) (F : Finset (Party G)) (rounds : List (Link G)) (Y : List (Party G × Held G)) : List (Place × Stated × ℕ) :=
  s.stated [] (rounds.flatMap (·.roundFixes F Y))
theorem stated_append (set : List (ℕ × Disclosure)) (A B : List Pad) : s.stated set (A ++ B) = s.stated set A ++ s.stated [] B := by
  simp only [HiddenStore.stated, List.filter_append, List.flatMap_append, List.flatMap_nil, List.nil_append, List.append_assoc]
theorem padsOf_lookup {T : Tabs G} {R : List (Link G)} {a : Party G} {d w} (e : (Linking.padsOf T R a).lookup d = some w) :
    ∃ l' ∈ R, (⟨l'.task, l'.past⟩ : Transcript G) = d ∧ w = fun i => (tab T (padKey l') a i, tab T (padKey l') i a) := by
  have m := mem_of_lookup e
  simp only [Linking.padsOf, List.mem_map, List.mem_filter, Prod.mk.injEq] at m
  obtain ⟨l', ⟨ml, -⟩, e1, e2⟩ := m
  exact ⟨l', ml, e1, e2.symm⟩
/-- The row of the pads that the fall shows for the pair of l and o. -/
theorem round_row {T : Tabs G} {l : Link G} {o : Party G} {X Y : PairStreams} (ti : Inv W z s) (er : rounds = W.pads.map (·.1)) (ml : l ∈ rounds)
    (e : ((((rowed T rounds (helds P z)).lookup l.party).bind fun y => (y.pads.lookup ⟨l.task, l.past⟩).map (· o)).or
      ((((rowed T rounds (helds P z)).lookup o).bind fun y => (y.pads.lookup ⟨l.task, l.past⟩).map (· l.party)).map .swap)) = some (X, Y)) :
    X = tab T (padKey l) l.party o ∧ Y = tab T (padKey l) o l.party := by
  have key {l'} (m' : l' ∈ rounds) (q : (⟨l'.task, l'.past⟩ : Transcript G) = ⟨l.task, l.past⟩) : padKey l' = padKey l := by
    rw [er] at ml m'
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 ml; obtain ⟨y', my', rfl⟩ := List.mem_map.1 m'
    obtain ⟨-, t1, -⟩ := ti.ties y my; obtain ⟨-, t2, t3⟩ := ti.ties y' my'
    exact t3 y my (t2.trans (q.trans t1.symm))
  rcases Option.or_eq_some_iff.1 e with q | ⟨-, q⟩
  · obtain ⟨y, hy, q⟩ := Option.bind_eq_some_iff.1 q
    obtain ⟨w, hw, hwo⟩ := Option.map_eq_some_iff.1 q
    rw [lookup_rowed] at hy
    obtain ⟨y₀, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨l', m', tq, rfl⟩ := padsOf_lookup hw
    simp only [Prod.mk.injEq] at hwo
    rw [← hwo.1, ← hwo.2, key m' tq]; exact ⟨rfl, rfl⟩
  · obtain ⟨⟨A, B⟩, q, e'⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨y, hy, q⟩ := Option.bind_eq_some_iff.1 q
    obtain ⟨w, hw, hwo⟩ := Option.map_eq_some_iff.1 q
    rw [lookup_rowed] at hy
    obtain ⟨y₀, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨l', m', tq, rfl⟩ := padsOf_lookup hw
    simp only [Prod.mk.injEq] at hwo
    simp only [← hwo.1, ← hwo.2, Prod.swap_prod_mk, Prod.mk.injEq] at e'
    rw [← e'.1, ← e'.2, key m' tq]; exact ⟨rfl, rfl⟩
theorem mem_roundTold {F Y p} : p ∈ roundTold s F rounds Y ↔ ∃ l ∈ rounds, ∃ o ∈ (l.task.signers.erase l.party).sort (· ≤ ·), (o ∉ F ∧ l.party ∉ F) ∧
    ∃ X Y', (((Y.lookup l.party).bind fun y => (y.pads.lookup ⟨l.task, l.past⟩).map (· o)).or
      (((Y.lookup o).bind fun y => (y.pads.lookup ⟨l.task, l.past⟩).map (· l.party)).map .swap)) = some (X, Y') ∧
    ∃ hh c, s.pairs[l.keys o]? = some (.inl c) ∧ p = (((1 : Fin 4), c, label "pad", encode ([l.digest, l.task.part (min l.party o), l.task.part (max l.party o)] ++
      [le 8 (modulus hh)])), .draws (modulus hh) (fun n => if hh then (((if l.party < o then X else Y') .online n).2.val) else
        (((if l.party < o then X else Y') .online n).1.val)), 0) := by
  simp only [roundTold, mem_statedAt, List.not_mem_nil, false_and, exists_false, false_or, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨x, ⟨⟨l, ml, mx⟩, fl⟩, c, hc, rfl⟩
    simp only [Link.roundFixes, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at mx
    obtain ⟨o, ⟨mo, fo⟩, mx⟩ := mx
    refine ⟨l, ml, o, mo, fo, ?_⟩
    cases hr : (((Y.lookup l.party).bind fun y => (y.pads.lookup ⟨l.task, l.past⟩).map (· o)).or
      (((Y.lookup o).bind fun y => (y.pads.lookup ⟨l.task, l.past⟩).map (· l.party)).map .swap)) with
    | none => rw [hr] at mx; cases mx
    | some XY =>
      obtain ⟨X, Y'⟩ := XY
      rw [hr] at mx
      simp only [Option.elim, Link.padsAt, List.mem_cons, List.not_mem_nil, or_false] at mx
      refine ⟨X, Y', rfl, ?_⟩
      rcases mx with rfl | rfl
      · exact ⟨false, c, hc, by simp⟩
      · exact ⟨true, c, hc, by simp⟩
  · rintro ⟨l, ml, o, mo, fo, X, Y', hr, hh, c, hc, rfl⟩
    have mem : (l.keys o, [l.digest, l.task.part (min l.party o), l.task.part (max l.party o)], hh,
        (fun n => if hh then (((if l.party < o then X else Y') .online n).2.val) else (((if l.party < o then X else Y') .online n).1.val)), false) ∈
        l.roundFixes F Y := by
      simp only [Link.roundFixes, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
      refine ⟨o, ⟨mo, fo⟩, ?_⟩
      rw [hr]
      simp only [Option.elim, Link.padsAt, List.mem_cons, List.not_mem_nil, or_false]
      cases hh <;> simp
    exact ⟨_, ⟨⟨l, ml, mem⟩, rfl⟩, c, hc, by cases hh <;> simp⟩
/-- Each stated pad of a round is the one that the left store holds. -/
theorem round_agrees {s' μ} (i : Inv W z s) (c : CoreAt W z.fallen s (s, s', μ)) (er : rounds = W.pads.map (·.1)) {T} (m : T ∈ μ.support) :
    ∀ p ∈ roundTold s z.fallen rounds (rowed T rounds (helds P z)), s.fixed.lookup p.1 = some p.2 := by
  intro p mp
  obtain ⟨l, ml, o, mo, ⟨o1, i1⟩, X, Y', hr, hh, cc, hc, rfl⟩ := mem_roundTold.1 mp
  obtain ⟨hX, hY⟩ := round_row i er ml hr
  have mo' : o ∈ l.task.signers.erase l.party := (mem_sort _).1 mo
  have mate : o ∈ mates z.fallen l := mem_erase.2 ⟨(mem_erase.1 mo').1, mem_sdiff.2 ⟨(mem_erase.1 mo').2, o1⟩⟩
  have ow : POwns z.fallen s (W.pads.map (·.1)) (ppt s l o hh) (pent l o hh) := ⟨l, er ▸ ml, i1, o, mate, hh, rfl, rfl⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (i.powned _ _ ow)
  obtain ⟨v, rfl, val⟩ := c.held _ _ _ (.inr ow) hy
  have pp : ppt s l o hh = ((1 : Fin 4), cc, label "pad", encode ([l.digest, l.task.part (min l.party o), l.task.part (max l.party o)] ++ [le 8 (modulus hh)])) := by
    simp only [ppt, pairOf, hc, Option.bind_some, Sum.getLeft?_inl, Option.getD_some]
  rw [← pp, hy, ← val T m]
  congr 3
  funext n
  simp only [valE, valT, pent, halfOf]
  by_cases lt : l.party < o
  · simp only [if_pos lt, hX, min_eq_left lt.le, max_eq_right lt.le, tab]
  · have le : o ≤ l.party := not_lt.1 lt
    simp only [if_neg lt, hY, min_eq_right le, max_eq_left le, tab]
theorem POwns.mono {F F' : Finset (Party G)} {Q : List (Link G)} {x e} (o : POwns F' s Q x e) (sub : F ⊆ F') : POwns F s Q x e := by
  obtain ⟨l, ml, i1, j, mj, hh, rfl, rfl⟩ := o
  exact ⟨l, ml, fun m => i1 (sub m), j, mem_erase.2 ⟨(mem_erase.1 mj).1, mem_sdiff.2 ⟨(mem_sdiff.1 (mem_erase.1 mj).2).1, fun m => (mem_sdiff.1 (mem_erase.1 mj).2).2 (sub m)⟩⟩, hh, rfl, rfl⟩
theorem padsOf_some {T : Tabs G} {R : List (Link G)} {a : Party G} {l : Link G} (ml : l ∈ R) (sg : a ∈ l.task.signers) :
    ((Linking.padsOf T R a).lookup ⟨l.task, l.past⟩).isSome := by
  rw [lookup_some]
  exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨l, List.mem_filter.2 ⟨ml, by simpa using sg⟩, rfl⟩, rfl⟩
/-- Each pad of a round whose pair loses a party is stated. -/
theorem round_covers (i : Inv W z s) (er : rounds = W.pads.map (·.1)) {T : Tabs G} {x e} (o : POwns z.fallen s (W.pads.map (·.1)) x e)
    (n : ¬ POwns (z.fallen ∪ P.toFinset) s (W.pads.map (·.1)) x e) (ky : ∀ j ∈ P, ((rowed T rounds (helds P z)).lookup j).isSome) :
    x ∈ (roundTold s z.fallen rounds (rowed T rounds (helds P z))).map (·.1) := by
  obtain ⟨l, ml, i1, j, mj, hh, rfl, rfl⟩ := o
  have ml' : l ∈ rounds := er ▸ ml
  obtain ⟨y, my, rfl⟩ := List.mem_map.1 ml
  have sg : y.1.party ∈ y.1.task.signers := (i.ties y my).1
  obtain ⟨j1, j2⟩ := mem_erase.1 mj
  obtain ⟨j3, j4⟩ := mem_sdiff.1 j2
  have inP {a} (a1 : a ∉ z.fallen) (a2 : a ∈ z.fallen ∪ P.toFinset) : a ∈ P := List.mem_toFinset.1 ((mem_union.1 a2).resolve_left a1)
  have row (a : Party G) (aP : a ∈ P) (sa : a ∈ y.1.task.signers) : ∃ w : Party G → PairStreams × PairStreams, ∀ b,
      (((rowed T rounds (helds P z)).lookup a).bind fun y₀ => (y₀.pads.lookup ⟨y.1.task, y.1.past⟩).map (· b)) = some (w b) := by
    obtain ⟨y₀, hy⟩ := Option.isSome_iff_exists.1 (ky a aP)
    rw [hy]
    rw [lookup_rowed] at hy
    obtain ⟨y₁, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (padsOf_some (T := T) ml' sa)
    exact ⟨w, fun b => by simp [hw]⟩
  have some : ∃ X Y', ((((rowed T rounds (helds P z)).lookup y.1.party).bind fun y₀ => (y₀.pads.lookup ⟨y.1.task, y.1.past⟩).map (· j)).or
      ((((rowed T rounds (helds P z)).lookup j).bind fun y₀ => (y₀.pads.lookup ⟨y.1.task, y.1.past⟩).map (· y.1.party)).map .swap)) = some (X, Y') := by
    by_cases a : y.1.party ∈ z.fallen ∪ P.toFinset
    · obtain ⟨w, hw⟩ := row _ (inP i1 a) sg
      exact ⟨(w j).1, (w j).2, by rw [hw j]; rfl⟩
    · have b : j ∈ z.fallen ∪ P.toFinset := by_contra fun b => n ⟨_, ml, a, j, mem_erase.2 ⟨j1, mem_sdiff.2 ⟨j3, b⟩⟩, hh, rfl, rfl⟩
      obtain ⟨w, hw⟩ := row _ (inP j4 b) j3
      cases q : (((rowed T rounds (helds P z)).lookup y.1.party).bind fun y₀ => (y₀.pads.lookup ⟨y.1.task, y.1.past⟩).map (· j)) with
      | some v => exact ⟨v.1, v.2, by rw [Option.some_or]⟩
      | none =>
        have this := hw y.1.party
        exact ⟨(w y.1.party).2, (w y.1.party).1, by rw [Option.none_or, this]; rfl⟩
  obtain ⟨X, Y', hr⟩ := some
  obtain ⟨⟨cc, pc, -⟩, -⟩ := i.pads.hid y.1 ml i1 j mj
  have pc' : s.pairs[y.1.keys j]? = some (.inl cc) := pc
  refine List.mem_map.2 ⟨_, mem_roundTold.2 ⟨y.1, ml', j, (mem_sort _).2 (mem_erase.2 ⟨j1, j3⟩), ⟨j4, i1⟩, X, Y', hr, hh, cc, pc', rfl⟩, ?_⟩
  simp only [ppt, pairOf, pc', Option.bind_some, Sum.getLeft?_inl, Option.getD_some]
theorem powns_eq {s₁ : HiddenStore G} (ps : s₁.pairs = s.pairs) (F : Finset (Party G)) (Q : List (Link G)) : POwns F s₁ Q = POwns F s Q := by
  have e : ∀ l j, pairOf s₁ l j = pairOf s l j := fun _ _ => by simp only [pairOf, ps]
  funext x y; simp only [POwns, ppt, e]
theorem seals_eq {s₁ : HiddenStore G} (ps : s₁.pairs = s.pairs) (F : Finset (Party G)) (Q : List (Link G)) : Seals F s₁ Q = Seals F s Q := by
  have e : ∀ l j, pairOf s₁ l j = pairOf s l j := fun _ _ => by simp only [pairOf, ps]
  funext x y; simp only [Seals, cpt, e]
/-- What the fall must give of the shifted pads. -/
structure ShiftFacts (s s' s₁ : HiddenStore G) (S S' : Place → Place → Prop) (Sh : List (Place × Stated × ℕ)) : Prop where
  agree : ∀ p ∈ Sh, s.fixed.lookup p.1 = some p.2
  apart : ∀ p q, S' p q → p ∉ Sh.map (·.1) ∧ ¬ Shown s₁ p
  cover : ∀ p q, S p q → (∀ q', ¬ S' p q') → p ∈ Sh.map (·.1) ∨ s'.fixed.lookup p = none
end MoulinHelped.Adaptive.OnBytes.Linking.Place
