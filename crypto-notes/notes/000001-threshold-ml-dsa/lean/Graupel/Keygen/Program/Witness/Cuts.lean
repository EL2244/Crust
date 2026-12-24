import Graupel.Keygen.Program.Witness.Played
import Graupel.Keygen.Program.Proof.Gives
/-! # The two controls -/
noncomputable section
namespace Graupel.Keygen.Program.Witness
open Classical Finset Common Whole Layout
open Moulin (Fp)
open Moulin.Engine (Setup Rounds Results Form Heard Account share prior)
open MoulinUnaided.Engine (Consistent honestPart)
open MoulinUnaided.Box (root)
namespace Cuts
variable {G : Setup}

/-! ## One more opening -/
/-- The output that the last round opens. -/
def opened (out : Results) : Form := out.held.getD (Fintype.equivFin Out (.inl (.inr (.inl 122880)))) 0

theorem leak_lists : ∀ {r : Rounds G (Option Results)} {say}, r.Lists say → (leak r).Lists say
  | .done none, _, h => h
  | .done (some _), _, h => ⟨rfl, (h rfl).symm, fun _ _ => rfl⟩
  | .step .., _, h => ⟨h.1, h.2.1, fun x => leak_lists (h.2.2 x)⟩
theorem leak_within {ok : Form → Prop} (h : ∀ f, ok (form f)) : ∀ f n say y N, total ((List.range' n f).flatMap rounds) < N →
    (leak (steps (G := G) f n say y)).Within ok N
  | 0, _, _, _, _, hN => by
    refine ⟨Nat.one_le_of_lt hN, List.forall_mem_singleton.2 ?_, fun _ => trivial⟩
    rw [listed, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact Fin.is_lt _), List.getElem_ofFn]
    exact h _
  | f + 1, n, say, y, N, hN => by
    rw [List.range'_succ, List.flatMap_cons, total, List.map_append, List.sum_append] at hN
    rw [steps, leak]
    refine ⟨?_, List.forall_mem_map.2 fun g _ => h g, fun _ => ?_⟩
    · rw [List.length_map, forms_length, total]; omega
    · dsimp only
      split_ifs
      exacts [leak_within h f _ _ _ _ (by rw [List.length_map, forms_length, total, total]; omega), trivial]
theorem leaky_fits (t : Moulin.Engine.Task G) : (leaky t).Fits t := by
  have F := fits G t
  refine ⟨F.pairs, F.norm, F.base, F.shown, fun cells g => ?_, fun cells g => leak_lists (F.lists cells g)⟩
  simp only [leaky, layout, List.length_map, pairs_len]
  split_ifs
  refine leak_within (fun f v hv => ?_) _ _ _ _ _ (by decide +kernel)
  · rcases v with x | x <;> exact not_not.1 fun c => hv (if_neg c)
  · trivial
theorem leak_ran {out : Results} {h : Heard G} (v : Fp) : ∀ {r : Rounds G (Option Results)} {h₀ seen}, r.Ran h₀ seen (some out) h →
    (leak r).Ran h₀ (seen ++ [(opened out, v)]) (some out) ⟨h.g, h.y, [v]⟩
  | .done _, _, _, ⟨rfl, rfl, rfl⟩ => ⟨0, 0, [v], [], le_rfl, rfl, rfl, rfl, rfl⟩
  | .step .., _, _, ⟨g, y, vals, rest, a, b, c⟩ => ⟨g, y, vals, _, a, by rw [b, List.append_assoc], leak_ran v c⟩
/-- A consistent account, with the one more opening at its true value. -/
theorem leaky_account {coins} {a : Account G} {u out} (h : Consistent layout coins a u out) :
    ∃ a', Consistent (G := G) leaky coins a' u out ∧ ∃ v, (opened out, v) ∈ a'.seen := by
  obtain ⟨t, L, h, cells, g, seen, last, σ, lo, off⟩ := a
  obtain ⟨(rfl : L = layout t), ⟨a, b, -, c, d, e⟩, f, z, ⟨s, o, w⟩, x⟩ := h
  refine ⟨⟨t, _, h, cells, g, seen ++ [(opened out, (opened out).on ((layout t).exact u.1) + (opened out).2)], _, σ, lo, off⟩,
    ⟨rfl, ⟨a, b, leaky_fits _, c, d, leak_ran _ e⟩, f, z, ⟨s, fun y hy => ?_, w⟩, x⟩, _, List.mem_append_right _ (List.mem_singleton_self _)⟩
  rcases List.mem_append.1 hy with m | m
  exacts [o y m, by rw [List.mem_singleton.1 m]; rfl]
theorem ok_free (b : Bool) : ∃ d ∈ Drawn.law.support, d.made.ok 0 = b.toNat := by
  obtain ⟨k, hk⟩ := (partsOf sparseTernary).support_nonempty
  obtain ⟨g, hg⟩ := (each 5 fun _ => lockSecret).support_nonempty
  obtain ⟨s, hs⟩ := Stock.key.support_nonempty
  have t : (fun _ => (b.toNat : ℤ)) ∈ (coefficientsOf ternary).support := by
    rw [PMF.mem_support_iff, coefficientsOf, each_apply]
    exact prod_ne_zero_iff.2 fun _ _ => (PMF.mem_support_map_iff ..).2 ⟨(b, false), PMF.mem_support_uniformOfFintype _, sub_zero _⟩
  refine ⟨⟨⟨k, fun _ => b.toNat, g, s⟩, 0, 0, 0, 0⟩, ?_, rfl⟩
  simp only [Drawn.law, Made.law, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨_, ⟨k, hk, _, t, g, hg, s, hs, rfl⟩, 0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _,
    0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, rfl⟩
/-- The share of the first honest party in the opened output is the same on all secrets that fit the view. -/
theorem opened_fixed {a : Account G} {u x y out v} (hh : a.h ∈ a.t.old \ G.C) (m : (opened out, v) ∈ a.seen)
    (hx : a.Agrees u x) (hy : a.Agrees u y) :
    (held (unlisted ((honestPart (a.entry x out)).shares a.h))).1 (.secret (.ok 0)) =
      (held (unlisted ((honestPart (a.entry y out)).shares a.h))).1 (.secret (.ok 0)) := by
  have pick {l : List Form} {i : ℕ} {g g' : Form → Fp} (h : g (l.getD i 0) = g' (l.getD i 0)) :
      (l.map g).getD i 0 = (l.map g').getD i 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at h ⊢
    revert h; cases l[i]?
    exacts [fun _ => rfl, id]
  have e : (opened out).on (a.L.exact x.1) = (opened out).on (a.L.exact y.1) :=
    add_right_cancel ((hx.2.1 _ m).symm.trans (hy.2.1 _ m))
  have shares (z) : (honestPart (a.entry z out)).shares a.h = out.held.map fun f => share a.t.old a.h (a.name z f) := if_pos hh
  rw [shares, shares]
  refine pick (show share a.t.old a.h (a.name x (opened out)) = share a.t.old a.h (a.name y (opened out)) from ?_)
  simp only [share_eq, if_true, on_sub, e]

/-! ## True openings -/
/-- True products and the list of true openings give each opening by its line. -/
theorem truly_of {τ V : ℕ → Fp} (one : τ one = 1)
    (products : ∀ a b, (a / 16384, b / 16384) ∈ pairs → a % 16384 = b % 16384 → τ (prod a b) = τ a * τ b) (h : Openings τ V) :
    Truly τ V := by
  have meets {a b} (m : Meets a b) : τ (prod a b) = τ a * τ b := by
    obtain ⟨j, hj, j1, -, e⟩ := m
    have : pairs.idxOf (a / 16384, b / 16384) = j := by unfold prod at e; omega
    exact products a b (List.idxOf_lt_length_iff.1 (by rw [this, pairs_len]; exact hj)) j1.1
  have line {l i} (hl : l ∈ order) (hi : i < l.len) : told V l i = value V l i τ - (l.mask i).elim 0 cell τ :=
    h _ _ (forms_at V hl hi)
  have bare {l i} (hl : l ∈ order) (hi : i < l.len) (e : l.mask i = none) : told V l i = value V l i τ := by
    rw [line hl hi, e]; exact sub_zero _
  refine ⟨⟨one, products, fun a s => ?_, fun hl hi e => by rw [line hl hi, e]; rfl, fun i hi => ?_⟩,
    fun c hc => bare (by decide) hc rfl, fun x hx => bare (by decide) hx rfl⟩
  · have := source_shown s
    rw [← meets (meets_source s).1]
    refine h _ (cell (prod a a)) ?_
    rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 this).1), List.getElem?_map, this]; rfl
  · rw [bare (by decide) hi rfl]
    simp only [value, cube, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cell, meets (meets_twin (t := 153728 + i) (by omega)),
      line (l := .trits) (by decide) hi, Line.mask, Option.elim_some, meets (meets_trit (t := 153728 + i) (by omega) (by omega))]
    ring
theorem root_one : root 1 = 1 := by
  have ex : ∃ s : Fp, 2 * s.val < Moulin.P ∧ s * s = 1 := ⟨1, by decide +kernel, one_mul 1⟩
  obtain ⟨lt, e⟩ : 2 * (root 1).val < Moulin.P ∧ root 1 * root 1 = 1 := epsilon_spec ex
  refine (mul_self_eq_one_iff.1 e).resolve_right fun n => ?_
  rw [n] at lt
  revert lt; decide +kernel
end Cuts
open Cuts

/-- On two honest parties, the opened coefficient of ok is fixed by the view, while a fresh draw gives both 0 and 1. -/
theorem leaks : Leaks := ⟨fun _ => leaky_fits, fun gives => by
  obtain ⟨coins, a, u, out, -, h⟩ := accounts (setup 2 2 ∅ 1) ⟨.batch univ 0 0 4⟩
    ⟨by decide, fun ρ => ⟨fun _ _ _ _ => Nat.succ_lt_succ, le_rfl, show 2 ≤ 128 by decide, by simp, by
      by_cases e : ρ = 0
      exacts [.inr (by rw [e]; decide), .inl (filter_eq_empty_iff.2 fun _ _ => Ne.symm e)]⟩⟩
    ⟨nofun, by decide, by decide, by decide, by decide, by decide⟩ (empty_subset _)
  obtain ⟨a, h, v, m⟩ := leaky_account h
  have hh := h.2.1.2.2.2.1
  have some : ∃ z, a.Agrees u z ∧ z ∈ prior.support := ⟨u, h.2.2.2.2.1, Moulin.Engine.Redraw.mem_support_prior u⟩
  have all (b : Bool) : ∃ z, a.Agrees u z ∧
      (held (unlisted ((honestPart (a.entry z out)).shares a.h))).1 (.secret (.ok 0)) =
        b.toNat - (named a out none + ∑ i ∈ a.t.old.erase a.h, named a out (.some i)).1 (.secret (.ok 0)) := by
    obtain ⟨d, hd, e⟩ := ok_free b
    obtain ⟨z, hz, q⟩ := (PMF.mem_support_map_iff ..).1 (gives _ coins a u out h ▸ (PMF.mem_support_map_iff ..).2 ⟨d, hd, rfl⟩)
    refine ⟨z, given_passes (event_ne_zero_iff.2 some) hz, ?_⟩
    rw [congrFun q a.h, if_pos hh, if_pos rfl, sub_sub, Prod.fst_sub, Pi.sub_apply]
    exact congrArg (· - _) ((congrArg Int.cast e).trans (Int.cast_natCast _))
  obtain ⟨x, hx, e0⟩ := all false
  obtain ⟨y, hy, e1⟩ := all true
  exact absurd (sub_left_injective (e0.symm.trans ((opened_fixed hh m hx hy).trans e1))) (by decide +kernel)⟩
/-- The cells hold 1 from the sources of the candidates on, and -1 below them. So each twin holds -1, which makes sk 0, and
each candidate is 2 ^ 44 - 1, which is above P. -/
theorem untested : Untested := by
  let τ := places fun s => if free 163200 ≤ 16384 * s.1.val + s.2.val then 1 else -1
  obtain ⟨V, hV⟩ := exists_openings τ
  have T : Truly τ V := truly_of (places_one _) (places_prod _) hV
  have low {a} (ha : a < 16384 * 95) : τ a = if free 163200 ≤ a then 1 else -1 := by
    simp only [τ, places_low _ ha, spot, Fin.val_ofNat, show 16384 * (a / 16384 % 176) + a % 16384 = a by omega]
  clear_value τ
  have h := T.toOpened
  have tw {t s} (ht : t < 343680) (hs : s < 2) : τ (twin t s) = -1 := by
    have := twin_lt ht hs
    rw [low (by omega), if_neg (by rw [show free 163200 = 1364604 from rfl]; omega)]
  have sq1 {a} (s : Source a) : sq V a = 1 := by rw [h.sq a s, low (meets_source s).2]; split_ifs <;> ring
  have S : Squares V := fun a s => by rw [sq1 s]; exact ⟨IsSquare.one, one_ne_zero⟩
  have key (k) (hk : k < 61440) : sk V 3 k τ = 0 := by
    rw [sk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cell, h.meets (meets_twin (t := 159360 + 61440 * 2 + k) (by omega)),
      h.masked (l := .thin 2) (by decide) hk rfl, value, sq1 (.inl ⟨159360 + 61440 * 2 + k, by omega, by omega, rfl⟩), root_one,
      tw (t := 159360 + 61440 * 2 + k) (s := 0) (by omega) (by omega)]
    ring
  have square (i) : skSquare V i τ = 0 := by
    rw [h.skSquare, fromMain_at (y := 0) fun n _ => ?_]
    · simp [fromMain, intt]
    · refine (Pi.mul_apply (mainPoints _ n) _ τ).trans (mul_eq_zero_of_left ?_ _)
      simp only [mainPoints, ntt, Finset.sum_apply, Pi.smul_apply]
      refine sum_eq_zero fun j hj => smul_eq_zero_of_right _ (sum_eq_zero fun a ha => smul_eq_zero_of_right _
        (sum_eq_zero fun b hb => smul_eq_zero_of_right _ (key _ ?_)))
      have := mem_range.1 hj; have := mem_range.1 ha; have := mem_range.1 hb; omega
  have big (c) (hc : c < 6) : numeral (bitsOf τ V c) 22 = 2 ^ 44 - 1 := by
    rw [numeral, sum_congr rfl fun j hj => ?_]
    · exact (by decide +kernel : ∑ j ∈ range (2 * 22), 2 ^ j = 2 ^ 44 - 1)
    have := mem_range.1 hj
    have s : Source (free (163200 + 44 * c + j)) := .inr ⟨_, by omega, rfl⟩
    rw [bitsOf, if_pos, mul_one]
    simp only [bitOf, bit, Pi.smul_apply, Pi.add_apply, smul_eq_mul, unit, cell, h.one, sq1 s, root_one, low (meets_source s).2]
    rw [if_pos (by unfold free; split_ifs <;> omega)]
    linear_combination half_two
  have o : told V .masked 0 = ((2 ^ 44 - 1 : ℕ) : Fp) := by
    rw [T.sums 0 (by decide), ← big _ (chosen_lt V 0), ← h.number S (chosen_lt V 0), value, Pi.add_apply, h.tested0,
      sum_eq_zero fun i _ => by rw [square, zero_pow two_ne_zero], zero_add]
  refine ⟨τ, V, h.one, h.products, hV, S, fun n hn => ⟨fun _ i hi => ?_, fun e => absurd e hn⟩, fun i _ => square i, ?_⟩
  · rw [h.cubes i hi, tw (by omega) (by decide)]
    exact ⟨⟨_, rfl⟩, by decide +kernel⟩
  · have a := h.ends S (e := 0) (by decide) (chosen_lt V _)
    have b := h.ends S (e := 1) (by decide) (chosen_lt V _)
    simp only [big _ (chosen_lt V _), Nat.reduceDiv, o] at a b
    rw [if_neg (by decide +kernel)] at a b
    rw [show secret V 222784 = passes V 0 from rfl, passes, o, if_neg (by decide +kernel), Pi.add_apply, Pi.sub_apply, a, b]
    simp
end Graupel.Keygen.Program.Witness
