import MoulinHelped.Adaptive.Counted.Proof.LawMend
import MoulinHelped.Adaptive.Counted.Proof.LawLined
/-! # The patches at a fall, on the notes and over the book -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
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
theorem Fits.change {y T C n} {b : Book G} (h : Fits y T C n b) (e : (names T)[k]? = some I) {ω : Coins G} (hω : b.coins.lookup I = some ω) (π e' v) :
    Fits y (T.map fun x => if x.1 = I then (I, π) else x) C { n with coins := n.coins.set k { ω with
        T := π, dith := e', wide := v, round := spent (fun p => y.used ((C.map (·.1)).idxOf I, p)) ω.round } }
      { b with coins := b.coins.map fun x => if x.1 = I then (I, { x.2 with dith := e', wide := v }) else x } := by
  refine { h with nodup := names_change T _ ▸ h.nodup, count := by simp [h.count], coins := fun k' J hJ => ?_, moved := names_change T _ ▸ h.moved }
  rw [names_change] at hJ
  obtain ⟨u, π', l, t, c⟩ := h.coins k' J hJ
  rw [lookup_change (fun x : Coins G => { x with dith := e', wide := v }), lookup_change fun _ => π, l, t]
  by_cases x : J = I
  · subst x
    obtain rfl := same_place h.nodup e hJ
    cases l.symm.trans hω
    exact ⟨_, _, if_pos rfl, if_pos rfl, List.getElem?_set_self (List.getElem?_eq_some_iff.1 c).1⟩
  · exact ⟨u, π', if_neg x, if_neg x, (List.getElem?_set_ne fun y : k = k' => x (Option.some.inj (hJ.symm.trans (y ▸ e)))).trans c⟩

variable {y : Side G} {z : Stand G} {n : Notes G} {b : Book G} {j : Party G} {no : ℕ} {x : SessionId G × (Party G → OutputShares)}
theorem patch_skip {D} (e : z.w.committed[no]? = some x) (h : ¬ (x.1.1.committee = G.committee j ∧ x.1.1.receivers = ∅)) :
    Stand.patchAt D j (z, n) no = (z, n) := by
  simp only [Stand.patchAt, e, Option.bind_eq_bind, Option.bind_some]
  rcases f : z.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some x.1 ∧ a.result.isSome) with _ | a
  · simp only [Option.bind_none, Option.bind_fun_none, Option.getD_none]
  have ha := List.find?_some f
  rw [rid_task (of_decide_eq_true ha).1, eq_comm] at h
  simp only [Option.bind_some, guard, h, if_false, Option.failure_eq_none, Option.bind_none, Option.bind_fun_none, Option.getD_none]
theorem findSome_congr {α : Type} {l : List α} {f g : α → Option β} (h : ∀ a ∈ l, f a = g a) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.findSome?_cons, List.findSome?_cons, h a List.mem_cons_self, ih fun b m => h b (List.mem_cons_of_mem _ m)]
/-- The move of the pads that keeps the deposit reads the parties that stand alone. -/
theorem deposit_frozen (w : World G) (D : Finset (Party G)) (d : Transcript G) (κ : PrepResult G) (share : Party G → Vals) (v : Moved G) (x e T)
    (o : Option ReadyBatch) (m : Option (Party G)) :
    (m.elim 0 fun h => @movePads (Bad.of D) G d.task.holders .online h (o.elim 0 fun p => Patch.deposit D j d.task.afterCommit p
      (fun i => update (κ.out i (Patch.holds D ((w.frozen D D).sessionView Task.plan d) d T e i) + zeroOn D d.task.committee i • v.first) .key
        (cut (2944, 1280) (share i))) (v.total - v.first + x))) =
    o.elim 0 fun p => m.elim 0 fun h => redeposit D j (w.sessionView Task.plan d) d h κ share { v with k := 0 } x p e T := by
  cases m <;> cases o <;> simp only [Option.elim, LinearMap.map_zero]
  exact pads_congr fun a m => by simp only [Patch.deposit, holds_frozen w m]
theorem patch_due (hG : G.Fit) (g : Good y z n b) (u : Lined z y.spoke) (e : z.w.committed[no]? = some x)
    (h : x.1.1.committee = G.committee j ∧ x.1.1.receivers = ∅) : let r := Stand.patchAt z.fallen j (z, n) no
    ∃ b', (patch j y.extra z (no, x.1)).serve Book.answer b = pure (r.1, b') ∧ Good y r.1 r.2 b' ∧ begun r.1 = begun z ∧
      r.1.falls = z.falls ∧ r.1.w.committed = z.w.committed := by
  obtain ⟨v, hv⟩ : ∃ v, n.moved[no]? = some v := ⟨_, List.getElem?_eq_getElem (g.1.passed ▸ (List.getElem?_eq_some_iff.1 e).1)⟩
  have key := (g.1.moved no x v e hv).1
  obtain ⟨ω, π, l, t, c⟩ := g.1.coins _ _ key
  have inside (a) (m : a ∈ z.s.runs) : (a.own.1 = no ∧ G.committee a.party = G.committee j) ↔ a.own.1 = no :=
    and_iff_left_of_imp fun q => (u.inside m (q ▸ e) h.2).trans h.1
  simp only [Stand.patchAt, patch, e, hv, c, Option.bind_eq_bind, Option.bind_some]
  rcases f : z.w.runs.find? (fun a : PrepRun G => a.transcript.sid = some x.1 ∧ a.result.isSome) with _ | a
  · exact ⟨b, rfl, g, rfl, rfl, rfl⟩
  have ha := List.find?_some f
  replace ha := of_decide_eq_true ha
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 ha.2
  have ok := g.2 _ (List.mem_map_of_mem (List.mem_of_find?_eq_some f))
  have task := rid_task ha.1
  rw [task, eq_comm] at h
  simp only [Option.bind_some, hκ, guard, h, and_self, if_true, Option.pure_def, Option.getD_some, mends _ _ _ _ _ hG ok, ← g.1.extra,
    rewrite_replace g.1.nodup key, serve_seq, serve_call, Book.answer, pure_bind, g.1.marks, hv, Option.map_some, l, t, task, serve_pure]
  rw [h.1] at inside
  rw [findSome_congr fun a m => if_congr (inside a m) rfl rfl, List.map_congr_left fun a m => if_congr (inside a m) rfl rfl,
    deposit_frozen z.w _ _ _ (fun i => (z.s.share a.transcript.task.afterCommit i).getD 0) v _ _ _ _ (a.transcript.task.holders \ insert j z.fallen).min]
  generalize e' : mended z.fallen j (World.sessionView Task.plan z.w a.transcript) a.transcript _ _ π = ω'
  have rest : ω' = { ω with T := ω'.T, dith := ω'.dith, wide := ω'.wide } := by
    rw [← e', mended]; cases (a.transcript.task.holders \ insert j z.fallen).min <;> rfl
  have same (T d) : begun { z with w := replace z.w x.1 T d } = begun z := by
    simp only [begun, replace, List.map_map]
    exact List.map_congr_left fun a _ => by dsimp only [comp]; split <;> rfl
  rw [rest]
  exact ⟨_, rfl, ⟨g.1.change key l .., (same _ _).symm ▸ g.2⟩, same _ _, trivial, rfl⟩
/-- The patches at a fall. -/
theorem patched (hG : G.Fit) (g : Good y z n b) (u : Lined z y.spoke) (j : Party G) :
    let r := (List.range z.w.committed.length).foldl (Stand.patchAt z.fallen j) (z, n)
    ∃ b', ((due z.w.committed (G.committee j)).foldlM (patch j y.extra) z).serve Book.answer b = pure (r.1, b') ∧ Good y r.1 r.2 b' ∧
      Lined r.1 y.spoke ∧ begun r.1 = begun z ∧ r.1.falls = z.falls := by
  have all (l : List ((SessionId G × (Party G → OutputShares)) × ℕ)) (z' : Stand G) (n b) (g : Good y z' n b) (u : Lined z' y.spoke) (f : z'.falls = z.falls)
      (c : ∀ x ∈ l, z'.w.committed[x.2]? = some x.1) : let r := (l.map (·.2)).foldl (Stand.patchAt z.fallen j) (z', n)
      ∃ b', (((l.filter fun x => x.1.1.1.committee = G.committee j ∧ x.1.1.1.receivers = ∅).map fun x => (x.2, x.1.1)).foldlM (patch j y.extra) z').serve
        Book.answer b = pure (r.1, b') ∧ Good y r.1 r.2 b' ∧ Lined r.1 y.spoke ∧ begun r.1 = begun z' ∧ r.1.falls = z.falls := by
    induction l generalizing z' n b with
    | nil => exact ⟨b, rfl, g, u, rfl, f⟩
    | cons x l ih =>
      have e := c x List.mem_cons_self
      simp only [List.map_cons, List.foldl_cons, List.filter_cons, decide_eq_true_eq]
      split_ifs with h
      · obtain ⟨b', s, g', r, f', c'⟩ := patch_due hG g u e h
        rw [show z'.fallen = z.fallen from congrArg List.toFinset f] at s g' r f' c'
        obtain ⟨b'', s', g'', u', r', f''⟩ := ih _ _ b' g' (Lined.patchAt (z := (z', n)) u ..) (f'.trans f)
          fun x hx => c' ▸ c x (List.mem_cons_of_mem _ hx)
        exact ⟨b'', by rw [List.map_cons, List.foldlM_cons, serve_seq, s, pure_bind, s'], g'', u', r'.trans r, f''⟩
      · rw [patch_skip e h]
        exact ih z' n b g u f fun x hx => c x (List.mem_cons_of_mem _ hx)
  have := all z.w.committed.zipIdx z n b g u rfl fun x hx => List.mem_zipIdx_iff_getElem?.1 hx
  rwa [List.zipIdx_map_snd, ← List.range_eq_range'] at this
end MoulinHelped.Adaptive.Stored
