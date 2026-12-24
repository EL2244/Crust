import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeQueryShape
/-! # Reading what a digest hashes -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c}
theorem query_unwind {seen : List (Inp × Dig)} (h : ∀ y ∈ seen, y.2 = D.u (.dig y.1)) {f d parts bs} (e : unwind seen f d = some (parts, bs)) :
    (label "batch", parts) ∈ seen.map (·.1) ∧
      d = bs.foldl (fun d b => ofFn (D.O.digest (label "common") [d, b])) (ofFn (D.O.digest (label "batch") parts)) := by
  induction f generalizing d parts bs with
  | zero => cases e
  | succ f ih =>
    obtain ⟨⟨⟨l, p⟩, v⟩, h1, e⟩ := Option.bind_eq_some_iff.1 e
    have m := List.mem_of_find?_eq_some h1
    have hv : v = D.u (.dig (l, p)) := h _ m
    have hd : ofFn v = d := by simpa only [decide_eq_true_eq] using List.find?_some h1
    dsimp only at e
    by_cases h2 : l = label "batch"
    · rw [if_pos h2] at e; cases e; subst h2
      exact ⟨List.mem_map.2 ⟨_, m, rfl⟩, by rw [← hd, hv]; rfl⟩
    rw [if_neg h2] at e
    split at e
    · split_ifs at e with h3
      obtain ⟨⟨p', bs'⟩, e', e⟩ := Option.map_eq_some_iff.1 e
      cases e; subst h3
      obtain ⟨i1, i2⟩ := ih e'
      exact ⟨i1, by rw [List.foldl_append, ← i2, ← hd, hv]; rfl⟩
    · cases e
theorem helperPt_inj' (c : Scene) : Injective (helperPt : Fin c.M → Fq) :=
  helperPt_injective (c.valid.2.2.1.2.trans_lt (by decide))
theorem query_lanes {n b o} (h : readLanes c.k n b = some o) : broadcast (c := c) (.shown o) = some b := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  exact congrArg some (read_some hx :)
theorem query_lists {n b L} (h : readLists c.M n b = some L) : broadcast (c := c) (.listed (polysOf c.M n L)) = some b := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have inj : Injective (helperPt : Fin c.M → Fq) := helperPt_inj' c
  refine congrArg some (Eq.trans ?_ (read_some hx :))
  congr 4
  funext a
  congr 1
  refine List.ext_getElem (by simp [polysOf, x.2 a]) fun i h1 h2 => ?_
  simp only [polysOf, List.getElem_map, List.getElem_range, throughPts_eval inj]
  exact List.getD_eq_getElem _ _ h2
variable {α : Type} {K : Plan c.k Fq α}
theorem query_trail {last f V bs W t} (e : trail (g := c.g) K last f V bs = some (W, t)) :
    (∃ k, K.run W = .coin t k) ∧ W.filterMap broadcast = V.filterMap broadcast ++ bs ∧ (t = .degree ↔ last) ∧ V <+: W := by
  induction f generalizing V bs with
  | zero => cases e
  | succ f ih =>
    have next {i bs'} (e : trail (g := c.g) K last f (V ++ [i]) bs' = some (W, t)) (hb : (broadcast i).toList ++ bs' = bs) :
        (∃ k, K.run W = .coin t k) ∧ W.filterMap broadcast = V.filterMap broadcast ++ bs ∧ (t = .degree ↔ last) ∧ V <+: W := by
      obtain ⟨a, b, d, p⟩ := ih e
      refine ⟨a, ?_, d, (List.prefix_append _ _).trans p⟩
      rw [b, List.filterMap_append, List.append_assoc, ← hb]
      cases h : broadcast i <;> simp [h]
    unfold trail at e
    split at e
    · split_ifs at e with h
      · cases e; exact ⟨⟨_, by assumption⟩, by simp [h.1], h.2, List.prefix_rfl⟩
      · exact next e rfl
    · exact next e rfl
    · exact next e rfl
    · exact next e rfl
    · obtain ⟨o, h, e⟩ := Option.bind_eq_some_iff.1 e
      exact next e (by rw [query_lanes h]; rfl)
    · obtain ⟨o, h, e⟩ := Option.bind_eq_some_iff.1 e
      exact next e (by rw [query_lists h]; rfl)
    · cases e
theorem query_both {f V bs y y'} (e : trail (g := c.g) K false f V bs = some y) (e' : trail (g := c.g) K true f V bs = some y') :
    y.1 <+: y'.1 ∨ y'.1 <+: y.1 := by
  induction f generalizing V bs with
  | zero => cases e
  | succ f ih =>
    have p := (query_trail (W := y.1) (t := y.2) e).2.2.2
    have p' := (query_trail (W := y'.1) (t := y'.2) e').2.2.2
    unfold trail at e e'
    generalize K.run V = N at e e'
    cases N <;> cases bs <;> dsimp only at e e' <;> first
      | exact ih e e'
      | (cases e; done)
      | (obtain ⟨o, h, e⟩ := Option.bind_eq_some_iff.1 e; rw [h] at e'; exact ih e e')
      | (split_ifs at e e' <;> first | (cases e; exact .inl p') | (cases e'; exact .inr p) | exact ih e e')
/-- The degree test's view is that of the coin before it, with this coin and an echo. -/
theorem query_last (h : QOnto [] K) {f bs y y'} (e : trail (g := c.g) K false f [] bs = some y) (e' : trail (g := c.g) K true f [] bs = some y') :
    y'.2 = .degree ∧ (Input.hashed y'.1).dropLast = Input.hashed y.1 ∧ y.2 = .coin (listsIn (Input.hashed y'.1) - 1) := by
  obtain ⟨⟨k, n⟩, b, d, -⟩ := query_trail (W := y.1) (t := y.2) e
  obtain ⟨⟨k', n'⟩, b', d', -⟩ := query_trail (W := y'.1) (t := y'.2) e'
  have t' : y'.2 = .degree := d'.2 rfl
  obtain ⟨t, U₀, ps₀, v⟩ := (query_shape h n).resolve_right fun x => by simp [x.1] at d
  obtain ⟨-, U, ps, r, f', v', n''⟩ := (query_shape h n').resolve_left fun x => by rw [t'] at x; cases x.1
  have none {A R : List (Input c.k)} (x : (A ++ R).filterMap broadcast = A.filterMap broadcast) (ps) : .listed ps ∉ R := fun m => by
    rw [List.filterMap_append, List.append_right_eq_self, List.filterMap_eq_nil_iff] at x
    cases x _ m
  have key : y.1 = U ++ [.listed ps] := by
    rcases query_both e e' with ⟨R, p⟩ | ⟨R, p⟩
    · have no := none (A := y.1) (R := R) (by rw [p, b, b'])
      rw [v'] at p
      have q := congrArg List.reverse p
      rw [v] at q
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at q
      have no' (ps) : .listed ps ∉ R.reverse := fun m => no ps (List.mem_reverse.1 m)
      generalize R.reverse = R' at q no'
      rcases R' with _ | ⟨a, _ | ⟨a', _ | ⟨a'', R'⟩⟩⟩ <;> simp only [List.nil_append, List.cons_append, List.cons.injEq] at q
      · cases q.1
      · cases q.2.1
      · rw [v, List.reverse_injective q.2.2.2, q.2.2.1]
      · exact absurd (by rw [← q.2.2.1]; simp) (no' ps)
    · have no := none (A := y'.1) (R := R) (by rw [p, b, b'])
      rcases List.eq_nil_or_concat R with rfl | ⟨R', a, rfl⟩
      · rw [List.append_nil] at p; rw [p, n, t, t'] at n'; cases n'
      · rw [v, List.concat_eq_append, ← List.append_assoc] at p
        exact absurd (by rw [← (List.append_inj' p rfl).2.trans rfl |> fun z => (List.cons.inj z).1]; simp) (no ps₀)
  refine ⟨t', ?_, ?_⟩
  · rw [v', key, hashed_append, hashed_append,
      show Input.hashed [Input.listed ps, .coin r, .echoed] = Input.hashed [.listed ps] ++ [.echoed] from rfl, ← List.append_assoc, List.dropLast_concat]
  · rw [listsIn_hashed]
    rw [key, n''] at n
    exact (Plan.coin.inj n).1.symm
end Refine.GyreHelpedBatch.Play.Hashed
