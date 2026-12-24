import MoulinMajority.Adaptive.Counted.Proof.LawBase
/-! # The patches at a fall, on the notes and over the book -/
noncomputable section
namespace MoulinMajority.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common
open Light (rid_task)
variable {G : Setup} {β : Type} {k : ℕ} {I : SessionId G}

theorem lookup_change (f : β → β) (l : List (SessionId G × β)) (J : SessionId G) :
    (l.map fun y => if y.1 = I then (I, f y.2) else y).lookup J = if J = I then (l.lookup J).map f else l.lookup J := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨K, x⟩ := y
    by_cases h : K = I <;> by_cases h' : J = K <;> simp_all [List.lookup_cons, beq_false_of_ne]
theorem names_change (T : List (SessionId G × Table G)) (U : Table G) : names (T.map fun y => if y.1 = I then (I, U) else y) = names T := by
  simp only [names, List.map_reverse, List.map_map]
  refine congrArg _ (List.map_congr_left fun y _ => ?_)
  dsimp only [comp]
  split <;> simp_all
theorem same_place {l : List β} (h : l.Nodup) {k' : ℕ} {x : β} (e : l[k]? = some x) (e' : l[k']? = some x) : k' = k := by
  obtain ⟨_, a⟩ := List.getElem?_eq_some_iff.1 e; obtain ⟨_, a'⟩ := List.getElem?_eq_some_iff.1 e'
  exact h.getElem_inj_iff.1 (a'.trans a.symm)
theorem rewrite_replace {w : World G} (h : (names w.tables).Nodup) (e : (names w.tables)[k]? = some I) (T : Table G) (d) :
    w.rewrite k (T, d) = replace w I T d := by
  obtain ⟨lt, at'⟩ := List.getElem?_eq_some_iff.1 e
  have one : (names w.tables).idxOf? I = some k :=
    List.idxOf?_eq_some_iff.2 ⟨lt, at', fun i hi x => hi.ne (same_place h e (x ▸ List.getElem?_eq_getElem _))⟩
  unfold names at *
  simp only [World.rewrite, replace, e, Option.filter, one, decide_true, if_true, Option.isSome_some, true_and]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi : i < w.tables.length := by simpa using hi
  have lt : k < w.tables.length := by simpa using lt
  have back : (w.tables.reverse.map (·.1))[w.tables.length - 1 - i]? = some w.tables[i].1 := by
    rw [List.getElem?_map, List.getElem?_reverse (by omega), show w.tables.length - 1 - (w.tables.length - 1 - i) = i by omega,
      List.getElem?_eq_getElem hi]
    rfl
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
  by_cases c : i + k + 1 = w.tables.length
  · have : w.tables[i].1 = I := Option.some.inj (back.symm.trans (by rw [← e]; congr 1; omega))
    simp only [c, this, if_true]
  · rw [if_neg c, if_neg fun x => c (by have := same_place h e (x ▸ back); omega)]
theorem Fits.change {T C n} {b : Book G} (h : Fits T C n b) (e : (names T)[k]? = some I) {ω ω' : Coins G} (hω : n.coins[k]? = some ω)
    (rest : ({ ω' with T := 0 } : Coins G) = { ω with T := 0, dith := ω'.dith, wide := ω'.wide }) :
    Fits (T.map fun y => if y.1 = I then (I, ω'.T) else y) C { n with coins := n.coins.set k ω' }
      { b with coins := b.coins.map fun y => if y.1 = I then (I, { y.2 with dith := ω'.dith, wide := ω'.wide }) else y } := by
  refine ⟨names_change T _ ▸ h.nodup, by simp [h.count], fun k' J hJ => ?_, h.marks, h.passed, names_change T _ ▸ h.moved⟩
  rw [names_change] at hJ
  obtain ⟨v, c, l, t⟩ := h.coins k' J hJ
  rw [lookup_change (fun x : Coins G => { x with dith := ω'.dith, wide := ω'.wide }), lookup_change fun _ => ω'.T, l, t]
  by_cases x : J = I
  · obtain rfl := same_place h.nodup e (x ▸ hJ)
    cases c.symm.trans hω
    exact ⟨ω', List.getElem?_set_self (List.getElem?_eq_some_iff.1 c).1, by rw [if_pos x, rest]; rfl, if_pos x⟩
  · exact ⟨v, (List.getElem?_set_ne fun y : k = k' => x (Option.some.inj (hJ.symm.trans (y ▸ e)))).trans c, if_neg x, if_neg x⟩

variable {z : Stand G} {n : Notes G} {b : Book G} {j : Party G} {no : ℕ} {x : SessionId G × (Party G → OutputShares)}
theorem patch_skip {D} (e : z.w.committed[no]? = some x) (h : ¬ (x.1.1.committee = G.committee j ∧ x.1.1.receivers = ∅)) :
    Stand.patchAt D j (z, n) no = (z, n) := by
  simp only [Stand.patchAt, e, Option.bind_eq_bind, Option.bind_some]
  rcases f : z.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some x.1 ∧ a.result.isSome) with _ | a
  · simp only [Option.bind_none, Option.bind_fun_none, Option.getD_none]
  have ha := List.find?_some f
  rw [rid_task (of_decide_eq_true ha).1, eq_comm] at h
  simp only [Option.bind_some, guard, h, if_false, Option.failure_eq_none, Option.bind_none, Option.bind_fun_none, Option.getD_none]
theorem patch_due (mends : Mends) (hG : G.Fit) (g : Good z n b) (e : z.w.committed[no]? = some x)
    (h : x.1.1.committee = G.committee j ∧ x.1.1.receivers = ∅) : let y := Stand.patchAt z.fallen j (z, n) no
    ∃ b', (patch j z (no, x.1)).serve Book.answer b = pure (y.1, b') ∧ Good y.1 y.2 b' ∧ begun y.1 = begun z ∧
      y.1.falls = z.falls ∧ y.1.w.committed = z.w.committed := by
  obtain ⟨y, hy⟩ : ∃ y, n.moved[no]? = some y := ⟨_, List.getElem?_eq_getElem (g.1.passed ▸ (List.getElem?_eq_some_iff.1 e).1)⟩
  have key := (g.1.moved no x y e hy).1
  obtain ⟨ω, c, l, t⟩ := g.1.coins _ _ key
  simp only [Stand.patchAt, patch, e, hy, c, Option.bind_eq_bind, Option.bind_some]
  rcases f : z.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some x.1 ∧ a.result.isSome) with _ | a
  · exact ⟨b, rfl, g, rfl, rfl, rfl⟩
  have ha := List.find?_some f
  replace ha := of_decide_eq_true ha
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 ha.2
  have ok := g.2 _ (List.mem_map_of_mem (List.mem_of_find?_eq_some f))
  have task := rid_task ha.1
  rw [task, eq_comm] at h
  simp only [Option.bind_some, hκ, guard, h, and_self, if_true, Option.pure_def, Option.getD_some, mends G _ _ _ _ _ _ _ hG ok,
    rewrite_replace g.1.nodup key, serve_seq, serve_call, Book.answer, pure_bind, g.1.marks, hy, Option.map_some, l, t, task, serve_pure]
  generalize e' : mended z.fallen j (World.sessionView Task.plan z.w a.transcript) a.transcript _ _ ω.T = ω'
  have rest : ({ ω' with T := 0 } : Coins G) = { ω with T := 0, dith := ω'.dith, wide := ω'.wide } := by
    rw [← e', mended]; cases (a.transcript.task.parties \ insert j z.fallen).min <;> rfl
  have same (T d) : begun { z with w := replace z.w x.1 T d } = begun z := by
    simp only [begun, replace, List.map_map]
    exact List.map_congr_left fun a _ => by dsimp only [comp]; split <;> rfl
  exact ⟨_, rfl, ⟨g.1.change key c rest, (same _ _).symm ▸ g.2⟩, same _ _, trivial, rfl⟩
theorem patched : Mends → Patched := fun mends G z n b j hG g => by
  have all (l : List ((SessionId G × (Party G → OutputShares)) × ℕ)) (z' : Stand G) (n b) (g : Good z' n b) (f : z'.falls = z.falls)
      (c : ∀ y ∈ l, z'.w.committed[y.2]? = some y.1) : let y := (l.map (·.2)).foldl (Stand.patchAt z.fallen j) (z', n)
      ∃ b', (((l.filter fun y => y.1.1.1.committee = G.committee j ∧ y.1.1.1.receivers = ∅).map fun y => (y.2, y.1.1)).foldlM (patch j) z').serve
        Book.answer b = pure (y.1, b') ∧ Good y.1 y.2 b' ∧ begun y.1 = begun z' := by
    induction l generalizing z' n b with
    | nil => exact ⟨b, rfl, g, rfl⟩
    | cons y l ih =>
      have e := c y List.mem_cons_self
      simp only [List.map_cons, List.foldl_cons, List.filter_cons, decide_eq_true_eq]
      split_ifs with h
      · obtain ⟨b', s, g', r, f', c'⟩ := patch_due mends hG g e h
        rw [show z'.fallen = z.fallen from congrArg List.toFinset f] at s g' r f' c'
        obtain ⟨b'', s', g'', r'⟩ := ih _ _ b' g' (f'.trans f) fun y hy => c' ▸ c y (List.mem_cons_of_mem _ hy)
        exact ⟨b'', by rw [List.map_cons, List.foldlM_cons, serve_seq, s, pure_bind, s'], g'', r'.trans r⟩
      · rw [patch_skip e h]
        exact ih z' n b g f fun y hy => c y (List.mem_cons_of_mem _ hy)
  have := all z.w.committed.zipIdx z n b g rfl fun y hy => List.mem_zipIdx_iff_getElem?.1 hy
  rwa [List.zipIdx_map_snd, ← List.range_eq_range'] at this
end MoulinMajority.Adaptive.Stored
