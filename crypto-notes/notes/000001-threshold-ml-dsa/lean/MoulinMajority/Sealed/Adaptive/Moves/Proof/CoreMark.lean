import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMarkA
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (mem_others mem_honest lookup_mem lookup_ne lookup_at)
variable {w w' : Both W} {g : Fix G} {K : Lens G} {i : Party G} {κ : Ring G} {l : Label} {v : Dig} {S : Finset (Party G)} {x : Formed G} {m : Bytes} {b : Books W}

/-- Standing parties read their tags from private cells. -/
def Hides (w : Both W) : Prop := ∀ i ∉ G.corrupt, ∀ j ∉ G.corrupt, ∀ o, Entered w.s.toChest i j o → ∀ R, ∀ u : Keyed G, u.pair = pairOf i j → ¬ u matches .run .. →
  w.K.tag i j o R u = eval w.g (w.s.toChest.own look peek true o R u)
theorem Both.Static.hides {n} (h : w.Static n) (nm : w.Names) : Hides w := fun i hi j hj o e R u eu nr => by
  rw [h.fits.tag i j o R u e eu fun rid p c => (nr (by rw [c])).elim, Mid.usingAt, Mid.using, Chest.under_eq]
  rcases f : w.s.toChest.found W i j o with _ | z
  · rfl
  obtain ⟨x, rfl, f⟩ := Option.bind_eq_some_iff.1 f
  rw [Chest.enter_known W _ (e x rfl)] at f
  have c : (z.i, z.j, z.h) = (i, j, x) := by simpa using List.find?_some f
  have : z.hidden := by_contra fun n => by
    have := OnBytes.Core.opened_pair.1 ((nm.named z (List.mem_of_find?_eq_some f)).1 (Bool.eq_false_iff.2 n))
    cases c; exact this.elim (fun u => hi ((h.fallen _).1 u)) fun u => hj ((h.fallen _).1 u)
  simp only [Option.elim, if_pos this]
/-- Both ends of a standing pair that hold one name read one tag. -/
theorem mark_flip (hd : Hides w) {j κ'} (hi : i ∉ G.corrupt) (hj : j ∉ G.corrupt) (u : Entered w.s.toChest i j (κ j)) (u' : Entered w.s.toChest j i (κ' i)) (e : κ' i = κ j) (n : κ'.new = κ.new) :
    mark w.g w.K j κ' l i false v = mark w.g w.K i κ l j true v :=
  (hd j hj i hi _ u' _ (.mark l i j v) (pair_swap ..) (by simp)).trans (n ▸ e ▸ (hd i hi j hj _ u _ (.mark l i j v) rfl (by simp)).symm)
theorem echo_flip (hd : Hides w) {j κ' y} (hi : i ∉ G.corrupt) (hj : j ∉ G.corrupt) (u : Entered w.s.toChest i j (κ j)) (u' : Entered w.s.toChest j i (κ' i)) (e : κ' i = κ j) (n : κ'.new = κ.new) :
    echo w.g w.K j κ' i false v y = echo w.g w.K i κ j true v y :=
  (hd j hj i hi _ u' _ (.echo i j v y) (pair_swap ..) (by simp)).trans (n ▸ e ▸ (hd i hi j hj _ u _ (.echo i j v y) rfl (by simp)).symm)
theorem closed_eta (s : Mid G) : s.closed W g true i κ l v S m = { s with
    formed := (s.closed W g true i κ l v S m).formed, fresh := (s.closed W g true i κ l v S m).fresh, held := (s.closed W g true i κ l v S m).held } := by
  unfold Mid.closed; split_ifs <;> rfl
theorem marks_eta : marks b g K i l v S x = { b with
    formed := (marks b g K i l v S x).formed, fresh := (marks b g K i l v S x).fresh, left := (marks b g K i l v S x).left } := by
  unfold marks; split_ifs <;> rfl
theorem marks_left (c : ¬ b.Gave l v i) : (marks b g K i l v S x).left = ((others S i).filter fun j => j ∉ G.corrupt ∧ (v, i, j) ∈ b.fresh ∧ b.Met l v j i (x.seat.ring j)).map
    (fun j => (v, i, j, mark g K i x.seat.ring l j true v)) ++ b.left := by
  have zip (f : Party G → Mark) (o : List (Party G)) :
      ((o.zip (o.map f)).filter fun y => y.1 ∉ G.corrupt ∧ (v, i, y.1) ∈ b.fresh ∧ b.Met l v y.1 i (x.seat.ring y.1)).map (fun y => (v, i, y.1, y.2)) =
      (o.filter fun j => j ∉ G.corrupt ∧ (v, i, j) ∈ b.fresh ∧ b.Met l v j i (x.seat.ring j)).map fun j => (v, i, j, f j) := by
    induction o with
    | nil => rfl
    | cons a o ih =>
      rw [List.map_cons, List.zip_cons_cons, List.filter_cons, List.filter_cons]
      split_ifs
      exacts [congrArg _ ih, ih]
  rw [marks, if_neg c, ← zip]
theorem closed_first {s : Mid G} (c : ¬ s.Gave l v i) : (s.closed W g true i κ l v S m).formed.lookup (l, v, i) = some (S, κ) := by
  rw [Mid.closed, if_neg c]; exact lookup_at
theorem closed_met {s : Mid G} {l' v' j k h} : (s.closed W g true i κ l v S m).Met l' v' j k h ↔
    ((l', v', j) = (l, v, i) ∧ ¬ s.Gave l v i ∧ κ k = h) ∨ s.Met l' v' j k h := by
  by_cases c : (l', v', j) ≠ (l, v, i) ∨ s.Gave l v i
  · rw [Mid.Met, closed_formed c]
    exact ⟨.inr, fun u => u.resolve_left fun ⟨e, n, _⟩ => c.elim (· e) n⟩
  · obtain ⟨e, n⟩ := not_or.1 c
    cases not_not.1 e
    rw [Mid.Met, closed_first n]
    exact ⟨fun ⟨_, e, u⟩ => .inl ⟨rfl, n, by cases e; exact u⟩, fun u => u.elim (fun u => ⟨_, rfl, u.2.2⟩) fun ⟨y, e, _⟩ => (n (by rw [Mid.Gave, e]; rfl)).elim⟩
theorem marks_met {l' v' j k h} : (marks b g K i l v S x).Met l' v' j k h ↔
    ((l', v', j) = (l, v, i) ∧ ¬ b.Gave l v i ∧ x.seat.ring k = h) ∨ b.Met l' v' j k h := by
  by_cases c : (l', v', j) ≠ (l, v, i) ∨ b.Gave l v i
  · rw [Books.Met, marks_formed c]
    exact ⟨.inr, fun u => u.resolve_left fun ⟨e, n, _⟩ => c.elim (· e) n⟩
  · obtain ⟨e, n⟩ := not_or.1 c
    cases not_not.1 e
    rw [Books.Met, marks_new n]
    exact ⟨fun ⟨_, e, u⟩ => .inl ⟨rfl, n, by cases e; exact u⟩, fun u => u.elim (fun u => ⟨_, rfl, u.2.2⟩) fun ⟨y, e, _⟩ => (n (by rw [Books.Gave, e]; rfl)).elim⟩
theorem closed_up {s : Mid G} {l' v' S' j κ'} (u : s.Out l' v' S' j κ') : (s.closed W g true i κ l v S m).Out l' v' S' j κ' :=
  fun k mk => closed_met.2 (.inr (u k mk))
theorem marks_up {l' v' S' j κ'} (u : b.Out l' v' S' j κ') : (marks b g K i l v S x).Out l' v' S' j κ' := fun k mk => marks_met.2 (.inr (u k mk))
/-- The key of a party is out after the step as before it, on another hash, at a repeat, and for the sender itself. -/
theorem closed_same {s : Mid G} {l' v' S' j κ'} (n : (l', v') ≠ (l, v) ∨ s.Gave l v i ∨ j = i) :
    (s.closed W g true i κ l v S m).Out l' v' S' j κ' ↔ s.Out l' v' S' j κ' :=
  ⟨fun u k mk => (closed_met.1 (u k mk)).resolve_left fun ⟨e, c, _⟩ => by
    cases e; exact n.elim (· rfl) fun n => n.elim c fun n => by simp [n] at mk, closed_up⟩
theorem marks_same {l' v' S' j κ'} (n : (l', v') ≠ (l, v) ∨ b.Gave l v i ∨ j = i) : (marks b g K i l v S x).Out l' v' S' j κ' ↔ b.Out l' v' S' j κ' :=
  ⟨fun u k mk => (marks_met.1 (u k mk)).resolve_left fun ⟨e, c, _⟩ => by
    cases e; exact n.elim (· rfl) fun n => n.elim c fun n => by simp [n] at mk, marks_up⟩
theorem Both.Seals.met (h : w.Seals) {l v j k y} : w.s.Met l v j k y ↔ w.B.Met l v j k y := by
  refine ⟨fun ⟨a, e, u⟩ => let ⟨f, e', u'⟩ := h.ring _ _ e; ⟨f, e', u' ▸ u⟩, fun ⟨f, e, u⟩ => ?_⟩
  obtain ⟨a, e'⟩ := Option.isSome_iff_exists.1 ((h.gave l v j).2 (by rw [Books.Gave, e]; rfl))
  obtain ⟨f', e₁, u'⟩ := h.ring _ _ e'
  cases Option.mem_unique e e₁
  exact ⟨a, e', u' ▸ u⟩
theorem Both.Seals.out (h : w.Seals) {l v S j κ} : w.s.Out l v S j κ ↔ w.B.Out l v S j κ := forall₂_congr fun _ _ => h.met
theorem Both.Seals.new (h : w.Seals) (f : Fits W w.g w.s w.K) (us : Uses w.s.toChest i κ) (c : ¬ w.s.Gave l v i) : let s := w.s.closed W w.g true i κ l v S m
    s.formed.lookup (l, v, i) = some (S, κ) ∧ (¬ w.s.Out l v S i κ ∧ s.held.lookup (l, v, i) =
      some (sum w.g w.K i κ l v S, shifted (cellAt w.g (.cover l v i)) (List.replicate 48 0 ++ m)) ∨ w.s.Out l v S i κ ∧ s.held.lookup (l, v, i) = none) :=
  closed_new f us (Option.not_isSome_iff_eq_none.1 fun u => c (h.held _ _ _ u)) c
theorem closed_fresh (h : w.Seals) (e : x.seat.ring = κ) : (w.s.closed W w.g true i κ l v S m).fresh = (marks w.B w.g w.K i l v S x).fresh := by
  unfold Mid.closed marks; simp only [h.gave, h.met, e]; split_ifs
  exacts [h.fresh, congrArg _ h.fresh, congrArg _ h.fresh]
/-- The seals after party i has sent on v, for any state that holds these tables, with the streams set as the last premise says. -/
theorem Both.Seals.marked (h : w.Seals) (hd : Hides w) (us : Uses w.s.toChest i κ) (ag : w.s.Agrees l v S i κ) (mi : i ∈ S) (hi : i ∉ G.corrupt) (er : x.seat.ring = κ)
    (am : Moves.among x l = S) (eg : w'.g = w.g) (ek : w'.K = w.K) (ec : w'.s.named = w.s.named)
    (e₁ : w'.s.formed = (w.s.closed W w.g true i κ l v S m).formed) (e₂ : w'.s.fresh = (w.s.closed W w.g true i κ l v S m).fresh)
    (e₃ : w'.s.held = (w.s.closed W w.g true i κ l v S m).held) (e₄ : w'.B.formed = (marks w.B w.g w.K i l v S x).formed)
    (e₅ : w'.B.fresh = (marks w.B w.g w.K i l v S x).fresh) (e₆ : w'.B.left = (marks w.B w.g w.K i l v S x).left)
    (pads : ∀ l y v i P, w'.B.pads.lookup (l, y, v, i) = some P ↔
      ∃ x, w'.s.formed.lookup (l, v, i) = some x ∧ w'.s.held.lookup (l, v, i) = some (y, P) ∧ (i ∈ G.corrupt ∨ w'.s.Out l v x.1 i x.2)) : w'.Seals := by
  have en {a c o} (u : Entered w.s.toChest a c o) : Entered w'.s.toChest a c o := fun y m => by rw [show w'.s.toChest.named = _ from ec]; exact u y m
  have gv (l' v' j) : w'.s.Gave l' v' j ↔ (l', v', j) = (l, v, i) ∨ w.s.Gave l' v' j := by rw [Mid.Gave, e₁]; exact closed_gave
  have mt (l' v' j k y) : w'.s.Met l' v' j k y ↔ ((l', v', j) = (l, v, i) ∧ ¬ w.s.Gave l v i ∧ κ k = y) ∨ w.s.Met l' v' j k y := by
    rw [Mid.Met, e₁]; exact closed_met
  have gb (l' v' j) : w'.s.Gave l' v' j ↔ w'.B.Gave l' v' j :=
    (gv ..).trans ((or_congr_right (h.gave ..)).trans (marks_gave.symm.trans (by rw [Books.Gave, Books.Gave, e₄])))
  have fr : w'.s.fresh = w'.B.fresh := by rw [e₂, e₅, closed_fresh h er]
  by_cases c : w.s.Gave l v i
  · have c' := (h.gave ..).1 c
    rw [show w.s.closed W w.g true i κ l v S m = w.s from if_pos c] at e₁ e₂ e₃
    rw [show marks w.B w.g w.K i l v S x = w.B from if_pos c'] at e₄ e₅ e₆
    have gv' (l' v' j) : w'.s.Gave l' v' j ↔ w.s.Gave l' v' j := by rw [Mid.Gave, e₁]; rfl
    exact ⟨gb, fr, by rw [e₁, e₄]; exact h.ring, fun v' j k y => by
        simp only [e₆, e₂, e₁, eg, ek, Mid.Met]; exact h.left .., pads, fun l' v' j u => (gv' ..).2 (h.held _ _ _ (e₃ ▸ u)), e₁ ▸ h.formed,
      fun y my => ⟨(h.inside y (e₁ ▸ my)).1, fun k => en ((h.inside y (e₁ ▸ my)).2 k)⟩,
      fun v' j k u => by simp only [gv']; exact h.born _ _ _ (e₂ ▸ u), e₄ ▸ h.once, by rw [e₁, e₄]; exact h.among⟩
  have c' : ¬ w.B.Gave l v i := fun u => c ((h.gave ..).2 u)
  have f₂ : w'.s.fresh = ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ w.s.Met l v j i (κ j)).map (v, ·, i) ++ w.s.fresh := by rw [e₂, Mid.closed, if_neg c]
  have f₁ : w'.s.formed = ((l, v, i), S, κ) :: w.s.formed := by rw [e₁, Mid.closed, if_neg c]
  have old {k y} (e : w.s.formed.lookup k = some y) : w'.s.formed.lookup k = some y := by
    rw [f₁, lookup_ne fun u => c (by rw [Mid.Gave, ← u, e]; rfl)]; exact e
  refine ⟨gb, fr, fun k y e => ?_, fun v' j k y => ?_, pads, fun l' v' j u => (gv ..).2 ?_, fun y my => ?_, fun y my => ?_, fun v' j k u => ?_, ?_, fun k f y e e' => ?_⟩
  · by_cases n : k = (l, v, i)
    · subst n; rw [f₁, lookup_at] at e; cases e
      exact ⟨x, by rw [e₄]; exact marks_new c', er⟩
    · rw [f₁, lookup_ne n] at e; rw [e₄, marks_formed (.inl n)]; exact h.ring k y e
  · rw [e₆, marks_left c', f₂, eg, ek, er]
    simp only [List.mem_append, List.mem_map, List.mem_filter, mem_others, decide_eq_true_eq, h.left, ← h.fresh, ← h.met, Prod.mk.injEq]
    constructor
    · rintro (⟨k', ⟨-, hk, u, y', e, u'⟩, rfl, rfl, rfl, rfl⟩ | ⟨u, l', y', e, u', rfl⟩)
      · exact ⟨.inr u, l, y', old e, .inl ((mt ..).2 (.inl ⟨rfl, c, u'.symm⟩)), (mark_flip hd hi hk (us _) ((h.inside _ (lookup_mem e)).2 _) u' (ag.1 _ (lookup_mem e) rfl).2.2.2).symm⟩
      · exact ⟨.inr u, l', y', old e, u'.imp_left fun u' => (mt ..).2 (.inr u'), rfl⟩
    · rintro ⟨u | u, l', y', e, u', rfl⟩
      · obtain ⟨j', ⟨⟨-, n⟩, hj, n'⟩, rfl, rfl, rfl⟩ := u
        rcases (mt ..).1 ((u'.resolve_right fun u => u.elim hj hi)) with ⟨e', -⟩ | ⟨z, ez, uz⟩
        · cases e'; exact (n rfl).elim
        · cases (ag.1 _ (lookup_mem ez) rfl).1
          rw [f₁, lookup_at] at e; cases e
          exact (n' ⟨z, ez, uz⟩).elim
      · obtain ⟨n, l₁, u₁⟩ := h.born _ _ _ u
        have e₀ : w.s.formed.lookup (l', v', k) = some y' := by
          by_cases q : (l', v', k) = (l, v, i)
          · cases q
            obtain ⟨S', e'⟩ := Option.isSome_iff_exists.1 u₁
            cases (ag.1 _ (lookup_mem e') rfl).1
            exact (c u₁).elim
          · rwa [f₁, lookup_ne q] at e
        by_cases hk : k ∈ G.corrupt
        · exact .inr ⟨u, l', y', e₀, .inr (.inr hk), rfl⟩
        rcases u' with u' | u' | u'
        · rcases (mt ..).1 u' with ⟨e', -, q⟩ | q
          · cases e'
            exact .inl ⟨k, ⟨⟨(ag.1 _ (lookup_mem e₀) rfl).2.1 ▸ (h.inside _ (lookup_mem e₀)).1, n.symm⟩, hk, u, y', e₀, q.symm⟩, rfl, rfl, rfl,
              (mark_flip hd hi hk (us _) ((h.inside _ (lookup_mem e₀)).2 _) q.symm (ag.1 _ (lookup_mem e₀) rfl).2.2.2).symm⟩
          · exact .inr ⟨u, l', y', e₀, .inl q, rfl⟩
        exacts [.inr ⟨u, l', y', e₀, .inr (.inl u'), rfl⟩, (hk u').elim]
  · by_cases e : (l', v', j) = (l, v, i)
    exacts [.inl e, .inr (h.held _ _ _ (by rwa [e₃, closed_held (.inl e)] at u))]
  · rw [f₁] at my
    rcases List.mem_cons.1 my with rfl | my
    · rw [f₁]; exact lookup_at
    · exact old (h.formed y my)
  · rw [f₁] at my
    rcases List.mem_cons.1 my with rfl | my
    exacts [⟨mi, fun k => en (us k)⟩, ⟨(h.inside y my).1, fun k => en ((h.inside y my).2 k)⟩]
  · rw [f₂] at u
    rcases List.mem_append.1 u with u | u
    · obtain ⟨j', u', e⟩ := List.mem_map.1 u
      cases e
      exact ⟨(mem_others.1 (List.mem_filter.1 u').1).2, l, (gv ..).2 (.inl rfl)⟩
    · exact (h.born _ _ _ u).imp_right fun ⟨l', u⟩ => ⟨l', (gv ..).2 (.inr u)⟩
  · rw [e₄, marks, if_neg c']
    refine List.nodup_cons.2 ⟨fun u => c' ?_, h.once⟩
    obtain ⟨y, my, e⟩ := List.mem_map.1 u
    exact List.lookup_isSome_iff.2 ⟨y, my, by simpa using e.symm⟩
  · by_cases n : k = (l, v, i)
    · subst n; rw [f₁, lookup_at] at e'; rw [e₄, marks_new c'] at e; cases e; cases e'; exact am
    · rw [f₁, lookup_ne n] at e'; rw [e₄, marks_formed (.inl n)] at e; exact h.among k f y e e'
/-- The streams after the step: the old ones, and those of the parties whose keys have just come out. The sender sets none. -/
theorem pads_after (h : w.Seals) (f : Fits W w.g w.s w.K) (us : Uses w.s.toChest i κ) (hi : i ∉ G.corrupt) {l' y v' j P} : let s := w.s.closed W w.g true i κ l v S m
    (∃ x, s.formed.lookup (l', v', j) = some x ∧ s.held.lookup (l', v', j) = some (y, P) ∧ (j ∈ G.corrupt ∨ s.Out l' v' x.1 j x.2)) ↔
      w.B.pads.lookup (l', y, v', j) = some P ∨ (l', v') = (l, v) ∧ ¬ w.s.Gave l v i ∧ j ≠ i ∧ j ∉ G.corrupt ∧ ∃ x, w.s.formed.lookup (l, v, j) = some x ∧
        w.s.held.lookup (l, v, j) = some (y, P) ∧ ¬ w.s.Out l v x.1 j x.2 ∧ s.Out l v x.1 j x.2 := by
  intro s
  by_cases c : (l', v') ≠ (l, v) ∨ w.s.Gave l v i
  · have k : (l', v', j) ≠ (l, v, i) ∨ w.s.Gave l v i := c.imp_left fun u e => u (by cases e; rfl)
    simp only [s, closed_formed k, closed_held k, closed_same (c.imp_right .inl), ← h.pads]
    exact ⟨.inl, fun u => u.resolve_right fun u => c.elim (· u.1) u.2.1⟩
  obtain ⟨e, c'⟩ := not_or.1 c
  cases not_not.1 e
  replace c := c'
  by_cases e : j = i
  · subst e
    refine ⟨fun ⟨x, u₁, u₂, u₃⟩ => ?_, fun u => (u.elim (fun u => ?_) fun u => u.2.2.1 rfl).elim⟩
    · cases (closed_first c).symm.trans u₁
      cases u₂.symm.trans ((h.new f us c).2.resolve_left fun u => u.1 ((closed_same (.inr (.inr rfl))).1 (u₃.resolve_left hi))).2
    · obtain ⟨x, u₁, -⟩ := (h.pads ..).1 u
      exact c (by rw [Mid.Gave, u₁]; rfl)
  · have k : (l, v, j) ≠ (l, v, i) ∨ w.s.Gave l v i := .inl fun u => e (by cases u; rfl)
    simp only [s, closed_formed k, closed_held k, h.pads]
    refine ⟨fun ⟨x, u₁, u₂, u₃⟩ => ?_, fun u => u.elim (fun ⟨x, u₁, u₂, u₃⟩ => ⟨x, u₁, u₂, u₃.imp_right closed_up⟩) fun ⟨_, _, _, _, x, u₁, u₂, _, u₃⟩ => ⟨x, u₁, u₂, .inr u₃⟩⟩
    by_cases o : j ∈ G.corrupt ∨ w.s.Out l v x.1 j x.2
    exacts [.inl ⟨x, u₁, u₂, o⟩, .inr ⟨trivial, c, e, (not_or.1 o).1, x, u₁, u₂, (not_or.1 o).2, u₃.resolve_left (not_or.1 o).1⟩]
/-- The tags and hashes that the service sends are those of the books. -/
theorem sealed_eq (h : w.Seals) (f : Fits W w.g w.s w.K) (us : Uses w.s.toChest i κ) (er : x.seat.ring = κ) (last m') : (w.s.closed W w.g true i κ l v S m).sealedAt W w.g true i κ l v S last m' =
    ((others S i).map fun j => mark w.g w.K i κ l j true v, hashesOf w.g w.K (marks w.B w.g w.K i l v S x).fresh i κ l v S last,
      under (((w.s.closed W w.g true i κ l v S m).held.lookup (l, v, i)).elim (base w.g (.cover l (sum w.g w.K i κ l v S) v (number κ.new i))) (·.2)) (List.replicate 48 0 ++ m')) := by
  rw [sealed_at (closed_fits.2 f) (closed_chest (W := W) w.s ▸ us), closed_fresh h er]
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
