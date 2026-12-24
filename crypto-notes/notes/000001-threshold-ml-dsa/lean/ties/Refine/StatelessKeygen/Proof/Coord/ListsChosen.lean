import Refine.StatelessKeygen.Proof.Coord.ListsItems
import Refine.StatelessKeygen.Proof.Coord.StoredDefaults
import Refine.StatelessKeygen.Proof.Tags
/-! # The list, marks, commits and final states at the coordinator -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP
open Refine.Stateless (Words64)

variable [Outside] {C : Calls} (law : Laws C) (w : Words64) {B : ℕ} {S : keygen.seeds.Certificate → Prop} {c : Coordinator}
/-- The waiting replies, the named parties, the identities, π and the key are the same. -/
def Alike (x c : Coordinator) : Prop := x.replies = c.replies ∧ x.named = c.named ∧ x.ids = c.ids ∧
  (x.pi, x.key, x.stamps) = (c.pi, c.key, c.stamps) ∧ x.asked = c.asked
omit [Outside] in
theorem Alike.named {x c : Coordinator} (h : Alike x c) : Named c x := .of_eq h.2.1 h.2.2.1 h.2.2.2.1
include law w

theorem drop_list_spec (h : Shape B c) : lists.Coordinator.drop_list c ⦃ c' => Shape B c' ∧ Alike c' c ∧
    c'.chosen.certificate = none ∧ c'.chosen.bound = false ⦄ := by
  obtain ⟨x, ex, gx, x1, x2, -⟩ := spec_imp_exists chosen_default
  obtain ⟨y, ey, gy⟩ := spec_imp_exists circuit_default
  unfold lists.Coordinator.drop_list
  simp only [ex, ey, bind_tc_ok]
  refine spec_mono (cap_levels_spec _ _) fun c' e => ?_
  rw [e]
  exact ⟨{ h with
    fails := all_repeat (all_repeat (Nat.zero_le B)), circuit := gy,
    chosen := ⟨gx.list, gx.signed, gx.certificate, gx.endings, fun v hv => ⟨(gx.forwards v hv).1.trans (Nat.zero_le B), (gx.forwards v hv).2⟩⟩ },
    ⟨rfl, rfl, rfl, rfl, rfl⟩, x1, x2⟩
theorem set_list_spec (h : Shape B c) (hB : B + 1 < 2 ^ 32) (L) (hL : (toList L).Fits) :
    lists.Coordinator.set_list c L ⦃ c' => Shape (B + 1) c' ∧ Alike c' c ∧
      (c' = c ∨ c'.chosen.certificate = none ∧ c'.chosen.bound = false ∧ c'.chosen.list = L) ⦄ := by
  have big := usize_big
  unfold lists.Coordinator.set_list lists.Coordinator.set_list_loop0
  refine spec_bind (list_digest_spec (E := ⟨C, [], _⟩) law _ L rfl (by simpa [toList] using hL.1)) fun a _ => ?_
  simp only [arrays_eq, bind_tc_ok]
  split
  · exact (spec_ok _).2 ⟨h.mono (by omega), ⟨rfl, rfl, rfl, rfl, rfl⟩, .inl rfl⟩
  refine spec_bind (drop_list_spec law w h) ?_
  rintro x ⟨hx, rx, c1, c2⟩
  have := hx.counts.2.1
  have h' := hx.mono (Nat.le_succ B)
  step as ⟨n, en⟩
  let I (y : Coordinator) := Shape (B + 1) y ∧ Alike y c ∧
    y.chosen.certificate = none ∧ y.chosen.bound = false ∧ y.chosen.list = L
  refine spec_mono (index_loop _ (fun _ y => I y) I _ _ _ (by simp [parties]) ?_ ?_ ?_) fun y hy => ⟨hy.1, hy.2.1, .inr hy.2.2⟩
  · exact ⟨{ h' with
      chosen := { h'.chosen with list := hL }, counts := ⟨h'.counts.1, by dsimp only; omega, h'.counts.2.2⟩ }, rx, c1, c2, rfl⟩
  · intro i it it' y hi e hy
    rw [parties] at hi
    simp only [lists.Coordinator.set_list_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, lists.Coordinator.set_list_loop0_loop0]
    refine spec_bind (index_loop _ (fun _ y => I y) I _ _ _ (by simp [parties]) hy ?_ ?_) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
    · intro j it it' z hj e hz
      rw [parties] at hj
      simp only [lists.Coordinator.set_list_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (thin_items_spec law w hz.1 hB i j hi hj) ?_
      rintro u ⟨hu, eu⟩
      exact (spec_ok _).2 ⟨_, rfl, hu, by rw [eu]; exact hz.2⟩
    · intro it it' z e hz
      simp only [lists.Coordinator.set_list_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hz⟩
  · intro it it' y e hy
    simp only [lists.Coordinator.set_list_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
/-- After set_list and note_holders: the shape, and either the old list with its certificate or the new list with none. -/
def Relisted (B : ℕ) (c : Coordinator) (L : alloc.vec.Vec keygen.seeds.Header) (x : Coordinator) : Prop :=
  Shape B x ∧ Alike x c ∧
    (x.chosen.certificate = c.chosen.certificate ∧ x.chosen.bound = c.chosen.bound ∧ x.chosen.list = c.chosen.list ∨
      x.chosen.certificate = none ∧ x.chosen.bound = false ∧ x.chosen.list = L)
theorem set_and_note {β : Type} (h : Shape B c) (hB : B + 1 < 2 ^ 32) (L) (hL : (toList L).Fits) (j : Usize) (hj : j.val < 4) (s)
    (f : Coordinator → Result β) {post : β → Prop} (hf : ∀ x, Relisted (B + 1) c L x → f x ⦃ post ⦄) :
    (do let x ← lists.Coordinator.set_list c L; let y ← lists.Coordinator.note_holders x j s; f y) ⦃ post ⦄ := by
  refine spec_bind (set_list_spec law w h hB L hL) ?_
  rintro x ⟨hx, rx, ex⟩
  step as ⟨y, ey⟩
  refine hf y ?_
  rw [ey]
  exact ⟨{ hx with chosen := { hx.chosen with } }, rx, ex.imp (fun e => by rw [e]; exact ⟨rfl, rfl, rfl⟩) id⟩
theorem take_commits_spec (h : Shape B c) (hB : B + 1 < 2 ^ 32) (j : Usize) (L s) (hj : j.val < 4) (hL : (toList L).Fits)
    (hs : (toSigs s).Fits) (ne : L.val ≠ []) :
    lists.Coordinator.take_commits c j L s ⦃ c' => Shape (B + 1) c' ∧ Once S c c' ⦄ := by
  unfold lists.Coordinator.take_commits
  step as ⟨k, ek⟩
  refine spec_bind (shown_signatures_spec law c L s k hL hs (by simp [ek])) ?_
  rintro good ⟨gg, -⟩
  have fin (x) (hx : Relisted (B + 1) c L x) : (ok { x with chosen := { x.chosen with commits := good, bound := true } } :
      Result Coordinator) ⦃ c' => Shape (B + 1) c' ∧ Once S c c' ⦄ := by
    obtain ⟨h1, r1, e1⟩ := hx
    refine (spec_ok _).2 ⟨{ h1 with chosen := { h1.chosen with signed := ⟨h1.chosen.signed.1, gg⟩ } },
      ⟨fun v y hy => v y (by simpa [ShownTo, r1.1] using hy), r1.named⟩, fun kept => ⟨.inr rfl, ?_⟩, fun y hy => .inl ?_⟩
    · rcases e1 with e | e
      · exact e.2.2 ▸ kept.2
      · exact e.2.2 ▸ ne
    · rcases e1 with e | e
      · exact e.1 ▸ hy
      · rw [show y ∈ _ ↔ y ∈ x.chosen.certificate from Iff.rfl, e.1] at hy; cases hy
  split
  · refine spec_bind (list_digest_spec (E := ⟨C, [], _⟩) law _ L rfl (by simpa [toList] using hL.1)) fun a _ => ?_
    simp only [arrays_ne, bind_tc_ok]
    split
    · exact (spec_ok _).2 ⟨h.mono (by omega), Once.refl _ _⟩
    · exact set_and_note law w h hB L hL j hj good _ fin
  · exact set_and_note law w h hB L hL j hj good _ fin
theorem take_mark_spec (h : Shape B c) (hB : B + 1 < 2 ^ 32) (j : Usize) (L x) (hj : j.val < 4) (hL : (toList L).Fits)
    (hx : (toCertificate x).Fits) (ne : L.val ≠ []) (sx : S x) :
    lists.Coordinator.take_mark c j L x ⦃ c' => Shape (B + 1) c' ∧ Once S c c' ⦄ := by
  have same : Shape (B + 1) c ∧ Once S c c := ⟨h.mono (by omega), Once.refl _ _⟩
  have moved (a sh) : Shape B { c with marks := a, chosen := { c.chosen with shown := sh } } := { h with chosen := { h.chosen with } }
  have stay (a sh) : (ok { c with marks := a, chosen := { c.chosen with shown := sh } } : Result Coordinator) ⦃ c' =>
      Shape (B + 1) c' ∧ Once S c c' ⦄ := (spec_ok _).2 ⟨(moved a sh).mono (by omega), Once.of_eq rfl rfl rfl rfl rfl⟩
  have fin (a sh y) (hy : Relisted (B + 1) { c with marks := a, chosen := { c.chosen with shown := sh } } L y) :
      (if core.option.Option.is_none y.chosen.certificate = true then ok { y with chosen := { y.chosen with certificate := some x } }
        else ok y : Result Coordinator) ⦃ c' => Shape (B + 1) c' ∧ Once S c c' ⦄ := by
    obtain ⟨h1, r1, e1⟩ := hy
    have nonempty (k : Kept c) : y.chosen.list.val ≠ [] := by
      rcases e1 with e | e
      · exact e.2.2 ▸ k.2
      · exact e.2.2 ▸ ne
    refine either (fun _ => (spec_ok _).2 ⟨{ h1 with chosen := { h1.chosen with certificate := by rintro _ ⟨⟩; exact hx } },
      ⟨fun v z hz => v z (by simpa [ShownTo, r1.1] using hz), r1.named⟩, fun k => ⟨.inl rfl, nonempty k⟩, ?_⟩) fun some => (spec_ok _).2
      ⟨h1, ⟨fun v z hz => v z (by simpa [ShownTo, r1.1] using hz), r1.named⟩, fun k => ⟨.inl ?_, nonempty k⟩, fun z hz => .inl ?_⟩
    · rintro _ ⟨⟩; exact .inr (.inl sx)
    · cases e : y.chosen.certificate
      · simp [e] at some
      · rfl
    · rcases e1 with e | e
      · exact e.1 ▸ hz
      · rw [e.1] at hz; cases hz
  unfold lists.Coordinator.take_mark
  step as ⟨k, ek⟩
  refine spec_bind (shown_signatures_spec law c L _ k hL hx.1 (by simp [ek])) ?_
  rintro good -
  refine spec_bind (list_digest_spec (E := ⟨C, [], _⟩) law _ L rfl (by simpa [toList] using hL.1)) fun lam _ => ?_
  split
  swap
  · exact (spec_ok _).2 same
  step as ⟨o, eo⟩
  refine either (fun _ => ?_) fun _ => ?_
  on_goal 1 =>
    step as ⟨o1, eo1⟩
    simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, options_eq, bind_tc_ok]
    refine either (fun _ => (spec_ok _).2 same) fun _ => ?_
  all_goals
    step as ⟨a, ea⟩
    step as ⟨n1, _⟩
    step as ⟨n2, _⟩
    refine spec_bind (Pₘ := fun y => ∃ sh, y.1 = { c.chosen with shown := sh }) ?_ ?_
    · refine either (fun _ => ?_) fun _ => (spec_ok _).2 ⟨_, rfl⟩
      simp only [commits, parties_eq, bind_tc_ok]
      split <;> step*
    rintro ⟨ch, wins⟩ ⟨sh, rfl⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun y => y.1 = c.chosen.bound) ?_ ?_
    · simp only [commits, bind_tc_ok]
      split <;> step*
    rintro ⟨b2, kept⟩ (rfl : b2 = _)
    simp only [Std.uncurry_apply_pair, arrays_ne, bind_tc_ok]
    refine either (fun _ => either (fun _ => stay a sh) fun no => either (fun _ => ?_) fun _ => stay a sh) fun _ => ?_ <;>
      exact set_and_note law w (moved a sh) hB L hL j hj good _ (fin a sh)
theorem take_marks_spec (h : Shape B c) (hB : B + 2 < 2 ^ 32) (j : Usize) (m s l) (hj : j.val < 4)
    (hr : GoodReply (.Marks m s l)) (hs : WithinReply S (some (.Marks m s l))) :
    lists.Coordinator.take_marks c j m s ⦃ _ c' => Shape (B + 2) c' ∧ Once S c c' ⦄ := by
  obtain ⟨hm, hc, -⟩ := hr
  unfold lists.Coordinator.take_marks
  step as ⟨k, ek⟩
  simp only [commits, bind_tc_ok]
  refine spec_bind (shows_spec law c s k _ hc (by simp [ek])) fun b hb => ?_
  split
  swap
  · exact (spec_ok _).2 ⟨h.mono (by omega), Once.refl _ _⟩
  rename_i yes
  step as ⟨due, _⟩
  step as ⟨_, back, _, eb⟩
  refine spec_bind (Pₘ := fun y => Shape (B + 1) y ∧ Once S c y) ?_ ?_
  · rcases s with _ | ⟨L, s⟩
    · exact (spec_ok _).2 ⟨{ h.mono (Nat.le_succ B) with }, Once.of_eq rfl rfl rfl rfl rfl⟩
    · simp only [Std.uncurry_apply_pair]
      refine spec_mono (take_commits_spec (S := S) (B := B) law w ?_ (by omega) j L s hj (hc _ rfl).1 (hc _ rfl).2
        (hb yes (by simp) _ rfl)) fun y hy => ⟨hy.1, (Once.of_eq rfl rfl rfl rfl rfl).trans hy.2⟩
      exact { h with }
  rintro y ⟨hy, oy⟩
  refine spec_bind (Pₘ := fun z => Shape (B + 2) z ∧ Once S c z) ?_ ?_
  · rcases m with _ | ⟨L, x⟩
    · exact (spec_ok _).2 ⟨hy.mono (by omega), oy⟩
    · simp only [Std.uncurry_apply_pair]
      refine spec_bind (certified_spec law y L x (hm _ rfl).1 (hm _ rfl).2) fun b1 hb1 => ?_
      split
      · exact spec_mono (take_mark_spec law w hy (by omega) j L x hj (hm _ rfl).1 (hm _ rfl).2 (hb1 ‹_›) (hs _ _ _ _ rfl))
          fun z hz => ⟨hz.1, oy.trans hz.2⟩
      · exact (spec_ok _).2 ⟨hy.mono (by omega), oy⟩
  intro z hz
  simp only [arrays_ne, bind_tc_ok]
  split <;> exact (spec_ok _).2 hz
theorem take_last_spec (h : Shape B c) (hB : B < 2 ^ 32) (j : Usize) (m s l) (hj : j.val < 4) (hr : GoodReply (.Marks m s l)) :
    lists.Coordinator.take_last c j l ⦃ _ c' => Shape B c' ∧ Once S c c' ⦄ := by
  have same : (ok (true, c) : Result (Bool × Coordinator)) ⦃ _ c' => Shape B c' ∧ Once S c c' ⦄ := (spec_ok _).2 ⟨h, Once.refl _ _⟩
  unfold lists.Coordinator.take_last lists.Coordinator.take_last_loop0 lists.Coordinator.take_last_loop1
  rcases l with _ | ⟨L, r, sigs⟩
  · exact same
  obtain ⟨hL, gr, gs⟩ := hr.2.2 _ rfl
  simp only [Std.uncurry_apply_pair]
  refine either (fun _ => ?_) fun _ => same
  refine spec_bind (list_digest_spec (E := ⟨C, [], _⟩) law _ L rfl (by simpa [toList] using hL.1)) fun a _ => ?_
  simp only [arrays_ne, bind_tc_ok]
  refine either (fun _ => same) fun _ => ?_
  refine spec_bind (Pₘ := fun o => ∀ y ∈ o, y.2.val.length = 128)
    (spec_mono (ending_spec (E := ⟨C, [], _⟩) law _ _ r.deref rfl fun v hv => (gr.2 v (by simpa using hv)).1) fun o ho => ?_) ?_
  · dsimp only at ho
    split at ho
    · obtain ⟨a, b, rfl, -, -, hb⟩ := ho
      rintro _ ⟨⟩; exact hb
    · subst ho; nofun
  rintro (_ | ⟨kd, body⟩) hb
  · exact (spec_ok _).2 ⟨h, Once.refl _ _⟩
  have lb : body.val.length = 128 := hb _ rfl
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun _ g => GoodSigned g) GoodSigned _ sigs.len _ (by simp) (by simp [GoodSigned]) ?_ ?_)
    fun good gg => ?_
  · intro k it it' g hk e hg
    obtain ⟨⟨i, s⟩, ms, es⟩ := vec_eq sigs k hk
    have fs := gs.2 (i.val, bytes s.val) (List.mem_map.2 ⟨_, ms, rfl⟩)
    have hi : i.val < 4 := fs.1
    simp only [lists.Coordinator.take_last_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, es, vec_copy]
    step as ⟨t, et⟩
    refine spec_bind (signed_spec (E := ⟨C, _, _⟩) law _ _ _ _ _ _ rfl rfl (by simp [et]) (by simp [lb])) fun b0 _ => ?_
    refine either (fun _ => ?_) fun _ => (spec_ok _).2 ⟨_, rfl, hg⟩
    step as ⟨_⟩
    step as ⟨o1, back, eo, eb⟩
    step as ⟨a2, ea⟩
    have g2 : GoodSigned a2 := by
      rw [ea, eb]; exact all_set (all_set hg (all_at hg eo) i) (by rintro _ ⟨⟩; simpa using fs.2) i
    exact ⟨_, rfl, g2⟩
  · intro it it' g e hg
    simp only [lists.Coordinator.take_last_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hg⟩
  step as ⟨_⟩
  step as ⟨o1, back, eo, eb⟩
  step as ⟨a2, ea⟩
  have g2 : GoodChosen B { c.chosen with endings := a2 } := by
    refine { h.chosen with endings := ?_ }
    rw [ea, eb]
    exact all_set (all_set h.chosen.endings (all_at h.chosen.endings eo) j) (by rintro _ ⟨⟩; exact gg) j
  refine spec_bind (finals_shown_spec (B := B) _ _ (by exact g2)) fun finals gf => ?_
  step as ⟨n, _⟩
  refine either (fun _ => ?_) fun _ => (spec_ok _).2 ⟨{ h with chosen := g2 }, Once.of_eq rfl rfl rfl rfl rfl⟩
  have l4 : r.val.length = 4 := gr.1
  simp only [bind_tc_ok, vec_copy, quorum]
  step as ⟨v0, e0⟩
  step as ⟨v1, e1⟩
  step as ⟨v2, e2⟩
  step as ⟨v3, e3⟩
  step as ⟨x, ex⟩
  have hx : Shape B x := by
    rw [ex]
    exact { h with
      chosen := { g2 with },
      circuit := { h.circuit with opened := ⟨by simp [all_at gr.2 e0, all_at gr.2 e1], all_at gr.2 e2, all_at gr.2 e3⟩ } }
  have ox : Once S c x := by rw [ex]; exact Once.of_eq rfl rfl rfl rfl rfl
  step as ⟨n2, _⟩
  refine spec_bind (index_loop _ (fun _ (s : Bool × Circuit) => GoodCircuit s.2) (fun (s : Bool × Circuit) => GoodCircuit s.2)
    _ _ _ (by simp [parties]) (by exact hx.circuit) ?_ ?_) ?_
  · rintro i it it' ⟨b, y⟩ hi e (hy : GoodCircuit y)
    rw [parties] at hi
    simp only [lists.Coordinator.take_last_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, option_copy]
    step as ⟨o1, eo1⟩
    refine either (fun _ => ?_) fun _ => (spec_ok _).2 ⟨_, rfl, hy⟩
    refine spec_bind (Pₘ := fun z => z.1 = y) (by split <;> step*) ?_
    rintro ⟨y1, b2⟩ (rfl : y1 = y)
    simp only [Std.uncurry_apply_pair]
    step as ⟨o2, eo2⟩
    step as ⟨_⟩
    step as ⟨o4, back4, eo4, eb4⟩
    step as ⟨a1, ea1⟩
    refine ⟨_, rfl, { hy with finals := ?_ }⟩
    rw [ea1, eb4]
    exact all_set (all_set hy.finals (all_at hy.finals eo4) i) (all_at gf eo2) i
  · rintro it it' ⟨b, y⟩ e hy
    simp only [lists.Coordinator.take_last_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
  rintro ⟨b1, y⟩ (hy : GoodCircuit y)
  simp only [Std.uncurry_apply_pair]
  exact (spec_ok _).2 ⟨{ hx with chosen := { hx.chosen with }, circuit := hy }, ox.trans (Once.of_eq rfl rfl rfl rfl rfl)⟩
theorem list_if_due_spec (h : Shape B c) (hB : B + 1 < 2 ^ 32) :
    lists.Coordinator.list_if_due c ⦃ c' => Shape (B + 1) c' ∧ Once S c c' ⦄ := by
  unfold lists.Coordinator.list_if_due lists.Coordinator.list_if_due_loop0
  refine spec_bind (Pₘ := fun y => y.1 = c.chosen.bound ∧ (Kept c → y.2 = true)) ?_ ?_
  · split
    · exact (spec_ok _).2 ⟨by simp [*], fun _ => rfl⟩
    · exact (spec_ok _).2 ⟨by simp [*], fun k => k.1.resolve_right ‹_›⟩
  rintro ⟨b, kept⟩ ⟨rfl : b = _, hk⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun y => Shape B y ∧ Alike y c ∧ (Kept c → y = c) ∧ ∀ z ∈ y.chosen.certificate, z ∈ c.chosen.certificate) ?_ ?_
  · have same : (ok c : Result Coordinator) ⦃ y => Shape B y ∧ Alike y c ∧ (Kept c → y = c) ∧
        ∀ z ∈ y.chosen.certificate, z ∈ c.chosen.certificate ⦄ := (spec_ok _).2 ⟨h, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ => id⟩
    refine either (fun _ => either (fun _ => same) fun no => ?_) fun _ => same
    step as ⟨n, _⟩
    simp only [quorum, bind_tc_ok]
    exact either (fun _ => spec_mono (drop_list_spec law w h) fun y hy =>
      ⟨hy.1, hy.2.1, fun k => absurd (hk k) no, by rw [hy.2.2.1]; nofun⟩) fun _ => same
  rintro x ⟨hx, rx, ex, cx⟩
  have stay : Shape (B + 1) x ∧ Once S c x := ⟨hx.mono (by omega),
    ⟨fun v z hz => v z (by simpa [ShownTo, rx.1] using hz), rx.named⟩,
    fun k => by rw [ex k]; exact k, fun z hz => .inl (cx z hz)⟩
  step as ⟨b1, hb1⟩
  split
  swap
  · exact (spec_ok _).2 stay
  rename_i yes
  let I (f : Option (alloc.vec.Vec keygen.seeds.Header)) := ∀ L ∈ f, (toList L).Fits
  refine spec_bind (index_loop _ (fun _ f => I f) I _ _ _ (by simp [parties]) nofun ?_ ?_) ?_
  · intro i it it' f hi e hf
    rw [parties] at hi
    simp only [lists.Coordinator.list_if_due_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, lists.Coordinator.list_if_due_loop0_loop0]
    step as ⟨i1, e1⟩
    refine spec_bind (index_loop _ (fun _ f => I f) I _ _ _ (by rw [parties]; omega) hf ?_ ?_) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
    · intro j it it' z hj e hz
      rw [parties] at hj
      simp only [lists.Coordinator.list_if_due_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine either (fun _ => ?_) fun _ => (spec_ok _).2 ⟨_, rfl, hz⟩
      exact spec_bind (pair_list_spec x i j hi hj hx.dealt) fun u hu => (spec_ok _).2 ⟨_, rfl, fun L hL => (hu L hL).1⟩
    · intro it it' z e hz
      simp only [lists.Coordinator.list_if_due_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hz⟩
  · intro it it' y e hy
    simp only [lists.Coordinator.list_if_due_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
  rintro (_ | L) hL
  · exact (spec_ok _).2 stay
  · refine spec_mono (set_list_spec law w hx hB L (hL L rfl)) fun y hy =>
      ⟨hy.1, ⟨fun v z hz => v z (by simpa [ShownTo, hy.2.1.1, rx.1] using hz), rx.named.trans hy.2.1.named⟩, fun k => ?_,
        fun z hz => .inl (cx z ?_)⟩
    · exact absurd (by rw [← ex k]; simpa [hb1] using yes) k.2
    · rcases hy.2.2 with e | e
      · exact e ▸ hz
      · rw [e.1] at hz; cases hz

end Refine.StatelessKeygen.Coord
