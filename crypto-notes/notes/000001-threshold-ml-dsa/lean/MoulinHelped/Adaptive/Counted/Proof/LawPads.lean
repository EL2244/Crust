import MoulinHelped.Adaptive.Counted.Proof.LawClose
/-! # Notes against the book: the patches of rounds of four at a fall -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} {T : List (SessionId G × Table G)} {C : List (SessionId G × (Party G → OutputShares))} {n : Notes G} {b : Book G} {y : Side G}
  {z : Stand G} {j : Party G} {k : ℕ} {d : Transcript G} {π : Table G}

theorem set_link {l : Links G} (h : (l.map (·.1)).Nodup) (e : l[k]? = some (d, π)) :
    l.lookup d = some π ∧ ∀ π', l.set k (d, π') = l.map fun y => if y.1 = d then (d, π') else y := by
  induction l generalizing k with
  | nil => cases e
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    cases k with
    | zero =>
      cases e
      refine ⟨List.lookup_cons_self, fun π' => ?_⟩
      rw [List.set_cons_zero, List.map_cons, if_pos rfl, List.map_congr_left (g := id) fun y hy => if_neg fun q : y.1 = d =>
        h.1 (q ▸ List.mem_map_of_mem (f := (·.1)) hy), List.map_id]
    | succ k =>
      have ne : x.1 ≠ d := fun q => h.1 (q ▸ List.mem_map_of_mem (f := (·.1)) (List.mem_of_getElem? (l := l) e))
      refine ⟨?_, fun π' => by rw [List.set_cons_succ, (ih h.2 e).2, List.map_cons, if_neg ne]⟩
      rw [← (ih h.2 e).1, List.lookup_cons, beq_false_of_ne ne.symm]
theorem round_skip {D} (e : z.links[k]? = some (d, π)) (m : j ∉ d.task.signers) : Stand.patchRound D j z k = pure z := by
  simp only [Stand.patchRound, e, Option.elim_some, if_neg m]
  rfl
theorem par_round (h : Fits y T C n b) (u : Lined z y.spoke) (e : z.links[k]? = some (d, π)) (m : j ∈ d.task.signers) :
    Par (fun r r' => r.1 = r'.1.1 ∧ Fits r'.1.2 T C r.2 r'.2 ∧ r'.1.2.spoke = y.spoke ∧ ∃ l, r.1 = { z with links := l } ∧ l.map (·.1) = z.links.map (·.1))
      (Stand.patchRound z.fallen j z k n) ((patchRound j (z, y) d).serve Book.answer b) := by
  obtain ⟨look, set⟩ := set_link u.2 e
  have said (i) : (z.sender d i).isSome = (y.spoke d i).isSome := by
    rcases u.sender d i with ⟨p, q, -⟩ | ⟨c, f, a, l, p, -, q⟩ <;> rw [p, q] <;> rfl
  have fits {y n b} (h : Fits y T C n b) (v) : Fits { y with sent := v } T C { n with sent := v } b :=
    ⟨h.nodup, h.count, h.coins, h.marks, h.passed, h.moved, h.once, h.clean, h.masks, h.sums, rfl, h.extra⟩
  have keys (π') : (z.links.map fun y => if y.1 = d then (d, π') else y).map (·.1) = z.links.map (·.1) := by
    rw [List.map_map]
    exact List.map_congr_left fun y _ => by dsimp only [comp]; split <;> simp_all
  simp only [Stand.patchRound, patchRound, e, Option.elim_some, if_pos m, look, Option.getD_some, set, said]
  rcases (d.task.signers \ insert j z.fallen).min with _ | x
  · exact .ret ⟨rfl, h, rfl, _, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _⟩ := n
  obtain rfl := h.sent
  simp only [Option.elim, sender]
  rcases u.sender d j with ⟨p, q, no⟩ | ⟨c, f, a, l, p, v, q⟩
  · rcases u.sender d x with ⟨p', q', -⟩ | ⟨c, f, a, l, p', v, q'⟩
    · simp only [p, q, p', q', Option.bind_none]
      exact .ret ⟨rfl, fits h _, rfl, _, rfl, keys _⟩
    simp only [p, q, p', q', v, no, Option.bind_none, Option.bind_some, Option.map_some, not_false_eq_true, true_and]
    split_ifs
    · rw [bind_map_left, serve_seq, LawfulMonad.bind_assoc]
      refine (@par_close G T C _ b y (Bad.of (insert j z.fallen)) h { a with transcript := d } l f z.s).bind ?_
      rintro ⟨_, _, _, _, _, _, _⟩ ⟨⟨_, _, _, _, _, _, _⟩, b⟩ ⟨rfl, h, rfl⟩
      obtain rfl := h.sent
      exact .ret ⟨rfl, fits h _, rfl, _, rfl, keys _⟩
    · exact .ret ⟨rfl, fits h _, rfl, _, rfl, keys _⟩
  · simp only [p, q, v, Option.bind_some, Option.map_some]
    exact .ret ⟨rfl, fits h _, rfl, _, rfl, keys _⟩
theorem par_rounds (h : Fits y T C n b) (u : Lined z y.spoke) (j : Party G) :
    Par (fun r r' => r.1 = r'.1.1 ∧ Fits r'.1.2 T C r.2 r'.2 ∧ Lined r.1 r'.1.2.spoke ∧ r.1.w = z.w)
      (((List.range z.links.length).foldlM (Stand.patchRound z.fallen j) z).run n)
      (((linked z.links j).foldlM (patchRound j) (z, y)).serve Book.answer b) := by
  have all (L : List (Transcript G × ℕ)) (z' : Stand G) (y n b) (h : Fits y T C n b) (u : Lined z' y.spoke) (f : z'.falls = z.falls) (w : z'.w = z.w)
      (c : ∀ x ∈ L, (z'.links.map (·.1))[x.2]? = some x.1) :
      Par (fun r r' => r.1 = r'.1.1 ∧ Fits r'.1.2 T C r.2 r'.2 ∧ Lined r.1 r'.1.2.spoke ∧ r.1.w = z.w)
        (((L.map (·.2)).foldlM (Stand.patchRound z.fallen j) z').run n)
        ((((L.map (·.1)).filter (j ∈ ·.task.signers)).foldlM (patchRound j) (z', y)).serve Book.answer b) := by
    induction L generalizing z' y n b with
    | nil => exact .ret ⟨rfl, h, u, w⟩
    | cons x L ih =>
      obtain ⟨⟨d, π⟩, e, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans (c x List.mem_cons_self))
      have c' := fun v hv => c v (List.mem_cons_of_mem _ hv)
      simp only [List.map_cons, List.foldlM_cons, List.filter_cons, decide_eq_true_eq]
      split_ifs with m
      · rw [List.foldlM_cons, serve_seq, ← show z'.fallen = z.fallen from congrArg List.toFinset f]
        refine (par_round h u e m).bind ?_
        rintro ⟨_, n⟩ ⟨⟨_, y'⟩, b⟩ ⟨rfl, h, s, l, rfl, q⟩
        rw [show z'.fallen = z.fallen from congrArg List.toFinset f]
        exact ih _ y' n b h ⟨s ▸ u.1, q ▸ u.2⟩ f w (q ▸ c')
      · rw [round_skip e m, pure_bind]
        exact ih z' y n b h u f w c'
  have := all (z.links.map (·.1)).zipIdx z y n b h u rfl rfl fun x hx => List.mem_zipIdx_iff_getElem?.1 hx
  rwa [List.zipIdx_map_snd, ← List.range_eq_range', List.zipIdx_map_fst, List.length_map, List.filter_map] at this
end MoulinHelped.Adaptive.Stored
