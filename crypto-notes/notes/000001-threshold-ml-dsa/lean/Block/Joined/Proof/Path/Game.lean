import Block.Joined.Proof.Path.Ruled
import Block.Joined.Proof.Path.Values
/-! # The sessions of the path in the real joined game -/
noncomputable section
namespace Block.Joined.Path
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinBlock.Engine (Crs World Tossed Outputs honest honestPart After Face Rules)
open Moulin.Engine (distM)
open MoulinBlock.Engine.Witness (roundsAt Used toldBy)
open MoulinBlock.Engine.Witness.Enter (seats)
open MoulinBlock.Engine.Witness.Enter.At (entersAt seats_length)
open Block.Joined.Layout (kindOf opened coinOf)
open IdealSigner (Oracle)
open MoulinUnaided.Joined (rowOf)
open Block.Witness (caps Relay table mem_pure mem_then mem_lazy mem_unif)
attribute [local irreducible] Prog.Same handed MoulinBlock.Engine.crs roundsAt
variable [p : Params] {α β : Type}

abbrev Player := Plays caps pair ∅ 2
/-- Rounds after the engine, in which the relay stops at the first refused move or missing sum. -/
def later (p : Relay α) : OptionT Player α := OptionT.mk ((Witness.Stops.stopping p).via move)
abbrev str : Crs (pair.setup ∅ 2) := pathString (box pair ∅ 2)
theorem stopping_calls {p : Relay α} (h : p.Calls isCoin 0) : (Witness.Stops.stopping p).Calls isCoin 0 := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => .ite trivial (by simpa using ih r (by simpa using h.2 r))⟩
theorem Can.leads {p : Relay α} {live g P} (h : Can live p g P) (hp : p.Calls isCoin 0) (m w coins) :
    Leads str 4 (later p).run (m, w, (g, live), coins) fun r t => ∃ a, r = some a ∧ ∃ c, P a c ∧ t = (m, w, (c, live), coins) := by
  obtain ⟨a, c, hr, h⟩ := h
  refine ⟨(some a, m, w, (c, live), coins), ?_, a, rfl, c, h, rfl⟩
  erw [serve_move (stopping_calls hp), fixed_map']
  exact (PMF.mem_support_map_iff ..).2 ⟨_, hr, rfl⟩
theorem seats_pair {t : Job pair ∅ 2} (h : t.old = univ) : seats t = [0, 1] := by
  rw [seats, h, sdiff_eq_empty_iff_subset.2 (subset_univ _), sort_empty, List.append_nil, Fin.sort_univ]; rfl
/-- A session of the path passes, and enters its outputs with any draw that `handed` allows. After a block, the value of toss 1 and the
replies tell the coin and the public part of each nonce. -/
theorem leads_passed {t : Job pair ∅ 2} (ht : t.Ok) (hk : kindOf t ≠ .reshare) (old : t.old = univ) {w₀ ts κ} (u : Used w₀ ts κ) (new : t ∉ ts)
    (hR : t.to.isSome → κ < 2) (hn : w₀.runs.length + 2 ≤ 4) : ∃ (e : Outputs (pair.setup ∅ 2)) (l : Tossed _) (w : World _), e.t = t ∧
      (t = made → MadeZero (G := box pair ∅ 2) e 0) ∧ (t = loaded → TriedZero (G := box pair ∅ 2) e univ (rowOf p.size)) ∧
      l.length ≤ (if t.to.isSome then 1 else 0) ∧ Used w (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧
      w.runs.length = w₀.runs.length + 2 ∧ ∀ (v : Entry) live coins m J g f, let k := taskOf v.key (coinOf e.told) t
        List.length coins < 2 → (kindOf t = .block → v.sid = w₀.runs.length ∧ m < 1) → Joins w₀.runs.length t live J → J 0 g →
        (∀ g, J 2 g → Takes caps false ∅ g.shared.1.1 v.sid k) → f ∈ (handed v (honestPart e)).support →
        let End (z : ℕ × Under caps pair ∅ 2) := ∃ m' g', J 2 g' ∧ (kindOf t ≠ .block → m' = m) ∧
          z = (m', w, entered caps false ∅ (g', live) v.sid k (Live t (opened e.told)) f, l ++ coins)
        (Leads str 4 (session w₀.runs.length t v) (m, w₀, (g, live), coins) fun r z => r = some () ∧ End z) ∧
        (t.to = none → ∀ a, Leads str 4 (batched w₀.runs.length t v a).run (m, w₀, (g, live), coins) fun r z =>
          r = some (coinOf e.told, (f 0).pub a) ∧ End z) := by
  obtain ⟨hF, hP, k, a, out, h1, h2, h3, h4⟩ := path_run (G := box pair ∅ 2) (box_ok pair_ok) (setup_ok pair_ok) ht hk
    (ρ := (rules 4 : Rules (pair.setup ∅ 2))) rfl
  have two : #(t.old ∪ t.new) = 2 := by rw [old, union_eq_left.2 (subset_univ _)]; rfl
  obtain ⟨e, l, w, y, b, he, hl, u', hw, tr, hb, bt, told, go⟩ := entersAt _ _ 0 _ _ _ (rules 4) str t _ 0 k a out w₀ ts κ (setup_ok pair_ok) ht u new hR
    (by rw [two]; exact hn) (by rw [show (pair.setup ∅ 2).C = ∅ from filter_false_of_mem fun _ _ => notMem_empty _]; exact disjoint_empty_right _)
    (tosses (Q := caps)) hF hP h1 h2 h3
  obtain rfl : e.t = t := he.1
  rw [two] at hw
  refine ⟨e, l, _, rfl, fun h => (h4 e he).1 0 h (by rw [h]; rfl), fun h => ?_, hl, u', hw, fun v live coins m J g f => ?_⟩
  · have := (h4 e he).2 _ _ _ _ h
    rw [h] at this; exact this
  intro k hc hv hJ h0 tk hf End
  have enter (g) (h : J 2 g) (c) : (some (), entered caps false ∅ (g, live) v.sid k (Live e.t (opened e.told)) f, c) ∈
      (distM 0 ((still (after caps pair ∅ 2) table).enter v e ((g, live), c))).support := by
    rw [show distM 0 ((still (after caps pair ∅ 2) table).enter v e ((g, live), c)) = _ from Engine.Bridge.lawM_ofLaw ..,
      show (after caps pair ∅ 2).enter v e ((g, live), c) = _ from (if_pos trivial).trans (congrArg _ (if_pos (tk g h)))]
    exact (PMF.mem_support_bind_iff ..).2 ⟨f, hf, mem_pure _⟩
  have one : Leads str 4 (session w₀.runs.length e.t v) (m, w₀, (g, live), coins) fun r z => r = some () ∧ End z := by
    have hh : (honest e.t.old).head? = some 0 := by
      rw [Engine.honest, old, show (pair.setup ∅ 2).C = ∅ from filter_false_of_mem fun _ _ => notMem_empty _, sdiff_empty, Fin.sort_univ]; rfl
    rw [show (kindOf e.t).last - 3 + 7 = (kindOf e.t).last + 4 by cases kindOf e.t <;> rfl] at tr
    refine (leads_trace hJ (fun q => (hv q).2) hh (by rw [seats_pair old]; rfl) hc tr m g (by rw [Nat.sub_self]; exact h0) (.inl rfl)).then ?_
    rintro _ _ ⟨rfl, m', g', rfl, j, cn⟩
    rw [hw, Nat.add_sub_cancel_left] at j
    exact (leads_pass hb (fun q => (hv (bt ▸ q)).1) (go v _ () _ (enter g' j _))).mono fun _ _ h =>
      ⟨h.1, m', g', j, fun q => cn.resolve_right fun c => q c.1, h.2⟩
  refine ⟨one, fun hto a => Leads.goes (P := fun _ z => End z) (one.mono fun _ _ h => ⟨(), h⟩) ?_⟩
  rintro _ _ ⟨m', g', j, q, rfl⟩
  obtain ⟨tg, told⟩ := told hto
  refine Leads.goes (P := fun x z => x.2.1 = b.dg ∧ z = _) (.map (.call (mem_tag (·, m') (by rw [look_real]; exact mem_pure _))
    ⟨_, by rw [List.getElem?_map, hb]; rfl, rfl, rfl⟩)) ?_
  rintro x _ ⟨e1, rfl⟩
  refine Leads.goes (P := fun c z => c.1 = w.coin .one b.dg.rid ∧ z = _) (.call (mem_tag (·, m') (mem_real (by
    rw [e1, MoulinBlock.Engine.answer, if_pos ⟨⟨0, by
      rw [show b.dg.rid.1 = e.t from bt]; exact mem_sdiff.2 ⟨show _ ∈ e.t.old from old ▸ mem_univ _, by simp⟩⟩, fun j hj => tg j
        (sdiff_subset_sdiff subset_union_left subset_rfl hj), nofun⟩, if_neg nofun]; exact MoulinBlock.Engine.Witness.Enter.mid_pure _))) ⟨_, rfl, rfl, rfl⟩) ?_
  rintro c _ ⟨e2, rfl⟩
  refine Leads.goes (P := fun x z => x = e.told ∧ z = _) (.pure ⟨_, by rw [e1, e2]; exact told, rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine .pure ⟨?_, m', g', j, q, rfl⟩
  rw [handed_pub hf (notMem_empty 0) (by rw [task_S, show (honestPart e).t.old = univ from old, cards]; exact mem_insert_self ..)]; rfl
theorem fixed_draws {γ : Type} (q : Engine.M γ) : fixed table (Engine.draws q : Prog Oracle Oracle.Answer γ) = distM 0 q := by
  induction q with
  | ret => rfl
  | coin n k ih => exact congrArg (PMF.bind _) (funext ih)
  | ask x k ih => cases x <;> first | exact ih _ | exact congrArg (PMF.bind _) (funext ih)
theorem chance_pos {win : Goal (scheme caps) α} {p : Player α}
    (h : Leads str 4 p (0, start caps pair ∅ 2) fun a t => True ∈ (fixed table (win a t.2.2.1.1)).support) :
    0 < played caps pair ∅ 2 win 4 fun _ => p := by
  obtain ⟨r, hr, w⟩ := h
  rw [played, chance_judged 4 win _ _ (play_real 4 win _)]
  refine ENNReal.toReal_pos (mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _)
    (mem_then str ?_ (mem_then (r.1, r.2.2) ?_ ?_)) _ nofun) (PMF.apply_ne_top _ _)
  · erw [fixed_draws]; exact pathString_mem (G := box pair ∅ 2)
  · refine mem_tag (s := str) (n := 4) (y := (r.1, r.2.1)) Prod.fst ?_
    erw [serve_serve_pair, fixed_map']
    exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  · exact (congrArg (_ ∈ PMF.support ·) ((fixed_map' ..).trans (congrArg _ (fixed_map' ..)))).mpr
      ((PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨True, w, rfl⟩, by simp⟩)
end Block.Joined.Path
