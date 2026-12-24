import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceFallTold
/-! # The values that are stated at a fall -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup} {W : Watch G} {z : Stand G} {s : HiddenStore G} {P : List (Party G)} {links rounds : List (Link G)} {h : Party G}

theorem real_of {I : SessionId G} (h : I.2.1 ≠ fun _ => none) : Real I := by
  by_contra q
  exact h (funext fun j => by by_contra w; exact q ⟨j, w⟩)
theorem rows_at (T : Tabs G) {I : SessionId G} {i : Party G} (m : Real I ∧ In I.1 i) (o : Party G) :
    ((rowsOf T i).lookup I).getD 0 o = (tab T I i o, tab T I o i) := by
  induction T with
  | nil => rfl
  | cons y T ih =>
    obtain ⟨J, a⟩ := y
    by_cases e : I = J
    · subst e; rw [rowsOf, List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using m)]; simp [tab]
    · have ne : (I == J) = false := by simpa using e
      simp only [rowsOf, tab, List.filter_cons, List.lookup_cons, ne] at ih ⊢
      split_ifs
      · simpa only [List.map_cons, List.lookup_cons, ne] using ih
      · exact ih
theorem lookup_rowed (T : Tabs G) (R : List (Link G)) (Y : List (Party G × Held G)) (j : Party G) :
    (rowed T R Y).lookup j = (Y.lookup j).map fun y => { y with rows := rowsOf T j, pads := Linking.padsOf T R j } := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    obtain ⟨i, y⟩ := y
    by_cases e : j = i
    · subst e; simp [rowed]
    · have ne : (j == i) = false := by simpa using e
      simpa only [rowed, List.map_cons, List.lookup_cons, ne] using ih
theorem Later.back {y : First G} {l : Link G} (h : W.Later y l) : let l₀ := back l y.2.1
    others l₀ = others y.2.2 ∧ (∀ F, Placed F l₀ = Placed F y.2.2) ∧ pt s l₀ = pt s y.2.2 ∧ l₀.task = y.2.2.task := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, -, h9, -⟩ := h
  refine ⟨?_, fun F => ?_, ?_, h3⟩
  · simp only [others, Link.others, Place.back, h3, h4]
  · funext j; simp only [Placed, Place.back, h4, h9]
  · funext j a b u f; simp only [pt, ptOf, pairOf, runOf, Link.streamId, Place.back, h3, h4, h5, h6, h7]
/-- Each stated value is the one that the left store holds. -/
theorem told_agrees {s' μ} (i : Inv W z s) (c : CoreAt W z.fallen s (s, s', μ)) {y} (pl : W.Places z s (.fall h P z.fallen links rounds) y)
    (st : W.Steps z (.fall h P z.fallen links rounds)) {T} (m : T ∈ μ.support) :
    ∀ p ∈ told s z.fallen links (rowed T rounds (helds P z)), s.fixed.lookup p.1 = some p.2 := by
  intro p mp
  obtain ⟨l, ml, I, hI, q⟩ := mem_told.1 mp
  obtain ⟨y, hy, lt⟩ := pl.2.2.2.1 l ml (by rw [hI]; rfl)
  obtain rfl : I = y.2.1 := Option.some.inj (hI.symm.trans lt.2.1)
  obtain ⟨b1, b2, b3, b4⟩ := Later.back (s := s) lt
  obtain ⟨run, hr, seat, -, -⟩ := st.2.2.2.2.2 l ml _ hI
  obtain ⟨l1, -, l3, l4, l5, -, -, l8, -, l10, l11, l12⟩ := lt
  have fit := i.pairs.1 y hy
  rcases q with ⟨o, A, mo, a, b, B, u, f, x, d, w, rfl⟩ | ⟨v, hv, ⟨ne, n, x, c₀, hx, hc, mp⟩ | ⟨x, e, c₀, hx, he, hc, mp⟩⟩
  · obtain ⟨m₁, p₁, row⟩ := mem_rows.1 mo
    rw [b1] at m₁; rw [b2] at p₁; rw [b3] at w
    have io : In y.2.1.1 o := fit.1 ▸ ((mem_others fit.2.1).1 m₁).2
    have ii : In y.2.1.1 l.party := fit.1 ▸ l4 ▸ fit.2.2.2
    have hA : A = (tab T y.2.1 l.party o, tab T y.2.1 o l.party) := by
      simp only [lookup_rowed, Option.map_map, show (back l y.2.1).party = l.party from rfl] at row
      rcases Option.or_eq_some_iff.1 row with q | ⟨-, q⟩ <;> obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 q
      · exact rows_at T ⟨real_of (i.pads.real y hy), ii⟩ o
      · exact congrArg Prod.swap (rows_at T ⟨real_of (i.pads.real y hy), io⟩ l.party)
    have hB : B = tab T y.2.1 a b := by rcases d with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rw [hA]
    have ow : Owns z.fallen s W.firsts x (y.2.1, a, b, u, f) :=
      ⟨y, hy, o, m₁, p₁, d.imp (fun q => ⟨l4 ▸ q.1, q.2.1⟩) fun q => ⟨q.1, l4 ▸ q.2.1⟩, rfl, w⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (i.owned _ _ ow)
    obtain ⟨v', rfl, val⟩ := c.held _ _ _ (.inl ow) hv
    rw [hB]; exact hv.trans (by rw [← val T m]; rfl)
  · rw [lookup_rowed] at hv
    obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.1 hv
    cases w : W.seconds.lookup y.1 with
    | none => rw [w] at l10; exact (ne l10).elim
    | some l₂ =>
      obtain ⟨⟨y', hy', e', c1, c2, c3, c4⟩, -, a, ha, -, all⟩ := i.dith _ _ w
      obtain rfl := (i.pairs.2 y' hy' y hy).1 e'
      rw [w] at l10; rw [l1] at hr mp
      obtain rfl := Option.some.inj (ha.symm.trans hr)
      have hx' : y'.2.2.seeds[n]? = some x := l8 ▸ hx
      obtain rfl : x = c₀ := by have := i.seeded x ((i.seeds y' hy).2.1 (List.mem_of_getElem? hx')); rw [this] at hc; cases hc; rfl
      have dd : (back l y'.2.1).dither n = l₂.dither n := by
        simp only [Link.dither, back, l3, l4, l5, c1, c2, c3]; rw [l10]; rfl
      rw [dd, l3, c2, show v₀.dither y'.1 = a.own.2 from (helds_at hv₀).1 _ a ha seat] at mp
      exact all n x (c4 ▸ hx') p mp
  · rw [lookup_rowed] at hv
    obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.1 hv
    rw [hx] at l11
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 l11.symm
    obtain ⟨-, sd, -, -, y', hy', e', all⟩ := i.wides (y.1, w) (mem_of_lookup hw)
    obtain rfl := (i.pairs.2 y' hy' y hy).1 e'
    obtain ⟨a, ha, pa, all⟩ := all e ((l12.1 w hw).symm.trans he)
    obtain rfl : w.1 = c₀ := by have := i.seeded _ sd; simp only at this; rw [this] at hc; cases hc; rfl
    rw [show v₀.wide e = a.own.2 .wideMask from (helds_at hv₀).2 _ a ha (pa.trans l4.symm)] at mp
    exact all p mp
end MoulinHelped.Adaptive.OnBytes.Linking.Place
