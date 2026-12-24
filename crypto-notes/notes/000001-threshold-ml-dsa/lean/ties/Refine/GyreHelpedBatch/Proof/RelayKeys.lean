import Refine.GyreHelpedBatch.Proof.RelayEngine
import Refine.GyreHelpedBatch.Proof.RelayLinks
/-! # The coordinator of key generation: reading and the short steps -/
noncomputable section
namespace Refine.GyreHelpedBatch.Relay
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

variable [Wide] {replies : Slice (alloc.vec.Vec U8)} (hs : ∀ r ∈ replies.val, r.val.length < 2 ^ 40) {c : keygen.Committee} {w : Member}
  (hc : Committee.of c = w.c)
omit [Wide] in
theorem head_val {v : alloc.vec.Vec U8} (h : 0 < v.val.length) : (bytes v.val).head?.map (·.val) = some (v.val[0]!).val := by
  obtain ⟨a, l, e⟩ := List.exists_cons_of_length_pos h
  rw [e]; simp [bytes]
omit [Wide] in
theorem same_tag_spec (count : Usize) (tag : U8) (h : (replyOf replies.val 0).head?.map (·.val) = some tag.val) :
    keygen.same_tag replies count tag ⦃ r => r = if Tagged (replyOf replies.val) replies.val.length count.val then .Ok () else .Err .Malformed ⦄ := by
  unfold keygen.same_tag keygen.same_tag_loop
  refine WP.spec_bind (test_loop _ (fun p => if p < count.val then (replyOf replies.val p).head? = (replyOf replies.val 0).head?
    else replyOf replies.val p = []) _ ?_ ?_) fun k g => ?_
  · intro p it it' k hp e
    have hp : p.val < replies.val.length := by simpa using hp
    simp only [keygen.same_tag_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine WP.spec_bind (?_ : _ ⦃ (x : Span × Bool) => x.1 = it' ∧ (x.2 = true ↔ if p.val < count.val then
      (replyOf replies.val p.val).head? = (replyOf replies.val 0).head? else replyOf replies.val p.val = []) ⦄) ?_
    · split
      · rw [if_pos (by scalar_tac), head_iff h]
        refine WP.spec_bind (reply_at replies p hp) fun v ⟨_, v2⟩ => ?_
        simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
        split
        · have : v.val = [] := List.isEmpty_iff.1 ‹_›
          simp [← v2, this, bytes]
        · have ne : v.val ≠ [] := fun t => ‹¬ _› (List.isEmpty_iff.2 t)
          step with reply_at replies p hp as ⟨u, _, u2⟩
          have l : 0 < u.val.length := by rw [← bytes_length, u2, ← v2, bytes_length]; exact List.length_pos_iff.2 ne
          step with vec_get u 0#usize l as ⟨i, hi⟩
          rw [← u2, head_val l, hi]
          simp [UScalar.eq_equiv]
      · rw [if_neg (by scalar_tac)]
        refine WP.spec_bind (reply_at replies p hp) fun v ⟨_, v2⟩ => ?_
        simp [alloc.vec.Vec.is_empty, ← v2, bytes]
    · rintro ⟨i2, b⟩ ⟨rfl, hb⟩
      simp only [Std.uncurry_apply_pair] at hb ⊢
      split <;> exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' k e
    simp [keygen.same_tag_loop.body, e]
  · have g : k = true ↔ Tagged (replyOf replies.val) replies.val.length count.val := by simpa [Tagged] using g
    split
    · rw [if_pos (g.1 ‹_›)]; exact (spec_ok _).2 rfl
    · rw [if_neg fun t => ‹¬ _› (g.2 t)]; exact (spec_ok _).2 rfl
omit [Wide] in
theorem Tagged.ne {B n k t} (h : Tagged B n k) (h0 : (B 0).head?.map (·.val) = some t) (hk : k ≤ n) (i) (hi : i < k) : B i ≠ [] := fun e => by
  have := h i (by omega)
  rw [if_pos hi, e, head_iff h0] at this
  simp at this
omit [Wide] in
theorem range_getD {α : Type} (l : List α) (d : α) : (List.range' 0 l.length).map (l.getD · d) = l :=
  List.ext_getElem (by simp) fun i h _ => by simp at h; simp [List.getD_eq_getElem?_getD, h]
omit [Wide] in
theorem to_all_spec (v : alloc.vec.Vec (alloc.vec.Vec U8)) (h : v.val.length ≤ 4096) :
    keygen.to_all v ⦃ r => NextIs r ((owned v.val).map some) ⦄ := by
  unfold keygen.to_all keygen.to_all_loop
  refine spec_mono (map_loop _ (Option.map (bytes ·.val)) (fun i => ((owned v.val).map some).getD i none) 0#usize v.len _ (by simp) (by simpa using h)
    (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' o hi e ho
    have hi : i.val < v.val.length := by simpa using hi
    simp only [keygen.to_all_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_get v i hi as ⟨u, hu⟩
    simp only [vec_clone, bind_tc_ok]
    step as ⟨o1, h1⟩
    exact ⟨_, o1, rfl, h1, by simp [hu, owned, List.getD_eq_getElem?_getD, hi]⟩
  · intro it it' o e
    simp [keygen.to_all_loop.body, e]
  · have := range_getD ((owned v.val).map some) none
    simp only [List.length_map, owned] at this
    simpa [NextIs, owned] using hr.trans (by simpa [owned] using this)
include hc in
theorem to_helpers_spec (v : alloc.vec.Vec (alloc.vec.Vec U8)) {l} (h : owned v.val = l) (hl : l.length = w.c.M) :
    keygen.to_helpers c v ⦃ r => NextIs r (l.map some ++ List.replicate (w.c.parties - l.length) none) ⦄ := by
  have b := w.bounds
  obtain ⟨-, -, a3, -⟩ := Committee.fields hc
  have lv : v.val.length = w.c.M := by rw [← hl, ← h, owned, List.length_map]
  unfold keygen.to_helpers keygen.to_helpers_loop
  step with to_all_spec v (by omega) as ⟨o, ho⟩
  have lo : o.val.length = w.c.M := by simpa [owned, lv] using congrArg List.length ho
  step with parties_spec hc as ⟨n, hn⟩
  refine spec_mono (map_loop _ (Option.map (bytes ·.val)) (fun _ => none) c.helpers n o (by omega) (by omega) (by omega) ?_ ?_) fun r hr => ?_
  · intro i it it' o hi e ho
    simp only [keygen.to_helpers_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨o1, h1⟩
    exact ⟨_, o1, rfl, h1, rfl⟩
  · intro it it' o e
    simp [keygen.to_helpers_loop.body, e]
  · rw [NextIs, hr, ho, h, hl, a3, hn]; simp
omit [Wide] in
theorem copies_loop (v : alloc.vec.Vec U8) (m : Usize) (hm : m.val ≤ 4096) (o : alloc.vec.Vec (alloc.vec.Vec U8)) (ho : o.val = []) :
    keygen.open_lists_loop1 ⟨0#usize, m⟩ v o ⦃ r => owned r.val = List.replicate m.val (bytes v.val) ⦄ := by
  unfold keygen.open_lists_loop1
  refine spec_mono (map_loop _ (bytes ·.val) (fun _ => bytes v.val) 0#usize m o (by simp) hm (by simp [ho]) ?_ ?_) fun r hr => ?_
  · intro i it it' o hi e ho
    simp only [keygen.open_lists_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_clone]
    step as ⟨o1, h1⟩
    exact ⟨_, o1, rfl, h1, rfl⟩
  · intro it it' o e
    simp [keygen.open_lists_loop1.body, e]
  · rw [owned, hr, ho]; simp
include hc in
theorem first_message_spec (task) : keygen.first_message c task ⦃ r => NextIs r (List.replicate w.c.parties (some (bytes task.val))) ⦄ := by
  have b := w.bounds
  unfold keygen.first_message keygen.first_message_loop
  step with valid_spec c as ⟨v, hv⟩
  rw [if_pos (hv.1 (hc ▸ w.valid))]
  step with parties_spec hc as ⟨n, _⟩
  step with parties_spec hc as ⟨n', hn⟩
  refine spec_mono (map_loop _ (Option.map (bytes ·.val)) (fun _ => some (bytes task.val)) 0#usize n' _ (by simp) (by omega) (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' o hi e ho
    simp only [keygen.first_message_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨u, hu⟩
    step as ⟨o1, h1⟩
    exact ⟨_, o1, rfl, h1, by simp [hu]⟩
  · intro it it' o e
    simp [keygen.first_message_loop.body, e]
  · rw [NextIs, hr, hn]; simp
theorem read_list_spec (b : Slice U8) (limit : Usize) (hb : b.val.length < 2 ^ 40) (hl : limit.val < 2 ^ 32) : keygen.read_list b limit ⦃ z =>
    Gives IsList z (orMalformed (readAs wire (·.length ≤ limit.val) (bytes b.val))) ⦄ := by
  unfold keygen.read_list
  step with new_long b hb as ⟨r, hr⟩
  step with list_spec r limit hr hl as ⟨x, r2, hx⟩
  cases x with
  | Err e => simp only [branch_Err, bind_tc_ok, residual_Err]; rw [(refused hx).2]; exact (spec_ok _).2 hx.1
  | Ok v =>
    simp only [branch_Ok, bind_tc_ok]
    step with whole (wire_apart fun x h => lt_of_le_of_lt h hl) hx as ⟨z, hz⟩
    cases z with
    | Err e => simp only [branch_Err, bind_tc_ok, residual_Err]; rw [hz.2]; exact (spec_ok _).2 hz.1
    | Ok _ =>
      obtain ⟨x, e1, e2⟩ := hz
      simp only [branch_Ok, bind_tc_ok]; rw [e1]; exact (spec_ok _).2 e2
/-- The messages of a step that the helpers take. -/
def toHelpers (c : Committee) (B : ℕ → Bytes) (k : ℕ) (r : Option (List Bytes)) : Option (List (Option Bytes)) :=
  if Tagged B c.parties k then r.map fun l => l.map some ++ List.replicate (c.parties - l.length) none else none
include hs hc
theorem open_lists_spec (hn : replies.val.length = w.c.parties) (h : (replyOf replies.val 0).head?.map (·.val) = some 19) :
    keygen.open_lists c replies ⦃ r => Gives NextIs r (orMalformed (toHelpers w.c (replyOf replies.val) w.c.M
      ((sameLists w.c.M 32 fun i => (replyOf replies.val i).tail).map fun L =>
        List.replicate w.c.M (le 4 w.c.M ++ (List.range w.c.M).flatMap fun a => wire (L a))))) ⦄ := by
  have := Wide.max
  have b := w.bounds
  obtain ⟨-, -, a3, -⟩ := Committee.fields hc
  obtain ⟨f, hf⟩ : ∃ f, f = fun i => readAs wire (·.length ≤ 32) (replyOf replies.val i).tail := ⟨_, rfl⟩
  unfold keygen.open_lists toHelpers sameLists
  rw [← hf]
  step with same_tag_spec c.helpers keygen.OPEN (by rw [h]; unfold keygen.OPEN; rfl) as ⟨r, hr⟩
  rw [hr, hn, a3]
  split
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 rfl
  have ne := Tagged.ne ‹_› h (by omega)
  simp only [branch_Ok, bind_tc_ok]
  step as ⟨w0, hw⟩
  step with put_number_spec w0 c.helpers (by simp [hw]) as ⟨w1, h1⟩
  have l1 : w1.out.val.length = 4 := by simpa [hw] using congrArg List.length h1
  unfold keygen.open_lists_loop0
  refine WP.spec_bind (flag_loop _ (·.2.2) (fun i => (f i).isSome ∧ ((f i).getD default).length = ((f 0).getD default).length)
    (fun k s => bytes s.1.out.val = le 4 w.c.M ++ (List.range k).flatMap (fun a => wire ((f a).getD default)) ∧
      (0 < k → s.2.1.val = ((f 0).getD default).length)) (fun k s => s.1.out.val.length ≤ 4 + k * 2 ^ 36) (fun s => (s.1, s.2.2)) _ _ rfl
    ⟨by simp [h1, hw, a3], by simp⟩ (by simp [l1]) ?_ ?_) ?_
  · rintro i it it' ⟨w2, len, k⟩ hi e g1 g2
    simp only [keygen.open_lists_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair] at g1 g2 ⊢
    step with reply_at replies i (by omega) as ⟨v, v1, v2⟩
    step with after_tag v (v2 ▸ ne _ (by omega)) as ⟨s, s1, s2⟩
    have bl : levels.BLIND.val = 16 := by unfold levels.BLIND; rfl
    step as ⟨j, hj⟩
    step with read_list_spec s j (small_tail (hs v v1) s2) (by omega) as ⟨x, hx⟩
    rw [s1, v2, show j.val = 32 by omega, show readAs wire (·.length ≤ 32) (replyOf replies.val i.val).tail = f i.val by rw [hf]] at hx
    cases q : f i.val <;> rw [q] at hx <;> cases x <;> try exact hx.elim
    · exact (spec_ok _).2 ⟨_, rfl, g1.trans (by gcongr; omega), by simp, by simp⟩
    rename_i y u
    replace hx : Holds u.val y := hx
    have q' : readAs wire (·.length ≤ 32) (replyOf replies.val i.val).tail = some y := by rw [← q, hf]
    have ly : y.length ≤ 32 := (readAs_some q').1
    have lu := hx.length
    have e1 : (if i = 0#usize then ok u.len else ok len : Result Usize) = ok (if i = 0#usize then u.len else len) := by split <;> rfl
    have e2 (n : Usize) : (if k = true then ok (decide (u.len = n)) else ok false : Result Bool) = ok (k && decide (u.len = n)) := by cases k <;> rfl
    simp only [e1, e2, bind_tc_ok]
    have sm : Small y := lt_of_le_of_lt ly (by norm_num)
    step with put_values_spec w2 u.deref (by omega) (by rwa [deref_val]) sm as ⟨w3, h3⟩
    have iff : (k && decide (u.len = if i = 0#usize then u.len else len)) = true ↔ k = true ∧ y.length = ((f 0).getD default).length := by
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine and_congr_right fun t => ?_
      split
      · have : i.val = 0 := by scalar_tac
        rw [this] at q; simp [q]
      · rw [← (g2 t).2 (by scalar_tac), UScalar.eq_equiv, ← lu]; simp
    refine ⟨_, rfl, ?_, by rw [iff]; simp, fun t => ⟨?_, fun _ => ?_⟩⟩
    · have := congrArg List.length h3
      have := wire_le sm
      simp only [bytes_length, List.length_append] at *
      omega
    · simp only [h3, (g2 (iff.1 t).1).1, List.range_succ, List.flatMap_append, List.flatMap_singleton, q, Option.getD_some, List.append_assoc]
    · show (if i = 0#usize then u.len else len).val = _
      split
      · rw [← (iff.1 t).2, ← lu]; simp
      · exact (g2 (iff.1 t).1).2 (by scalar_tac)
  · rintro it it' ⟨w2, len, k⟩ e
    simp [keygen.open_lists_loop0.body, e]
  rintro _ ⟨⟨w2, len, k⟩, rfl, g1, g2⟩
  simp only [Std.uncurry_apply_pair, a3] at g1 g2 ⊢
  split
  swap
  · have : (every w.c.M f).filter (fun L => ∀ i < w.c.M, (L i).length = (L 0).length) = none := by
      by_cases t : ∀ i < w.c.M, (f i).isSome
      · rw [every_some t, Option.filter_some, if_neg]
        exact fun u => ‹¬ _› (g1.2 fun i hi => ⟨t i hi, of_decide_eq_true u i hi⟩)
      · rw [every_none t]; rfl
    rw [this]; exact (spec_ok _).2 rfl
  have P := g1.1 ‹_›
  rw [every_some fun i hi => (P i hi).1, Option.filter_some, if_pos (by simpa using fun i hi => (P i hi).2)]
  step as ⟨v, hv⟩
  step with copies_loop v c.helpers (by omega) (alloc.vec.Vec.with_capacity _ c.helpers) rfl as ⟨o, ho⟩
  step with to_helpers_spec hc o ho (by simp [a3]) as ⟨u, hu⟩
  rw [hv, (g2 ‹_›).1, a3] at hu
  exact hu
omit hs hc [Wide] in
theorem relayBatch_congr {B B' : ℕ → Bytes} {g : Geometry} (h0 : 0 < g.M) (h : ∀ i < g.M, B i = B' i) : relayBatch B g = relayBatch B' g := by
  have ev {α : Type} [Inhabited α] (F : Bytes → Option α) {β : Type} (G : (ℕ → α) → Option β) (hG : ∀ x y, (∀ i < g.M, x i = y i) → G x = G y) :
      (every g.M fun i => F (B i)).bind G = (every g.M fun i => F (B' i)).bind G := by
    by_cases t : ∀ i < g.M, (F (B i)).isSome
    · rw [every_some t, every_some fun i hi => h i hi ▸ t i hi]
      exact hG _ _ fun i hi => by rw [h i hi]
    · rw [every_none t, every_none fun u => t fun i hi => h i hi ▸ u i hi]
  have fm {α : Type} (F G : ℕ → List α) (e : ∀ i < g.M, F i = G i) : (List.range g.M).flatMap F = (List.range g.M).flatMap G :=
    List.flatMap_congr fun i hi => e i (List.mem_range.1 hi)
  have sl {β : Type} (n) (G : (ℕ → List Fq) → β) (hG : ∀ x y, (∀ i < g.M, x i = y i) → G x = G y) :
      (sameLists g.M n fun i => (B i).tail).map G = (sameLists g.M n fun i => (B' i).tail).map G := by
    unfold sameLists
    have fb {α : Type} (p : α → Bool) (o : Option α) (G : α → β) : (o.filter p).map G = o.bind fun x => if p x then some (G x) else none := by
      cases o <;> simp [Option.filter]
    simp only [fb]
    refine ev (fun b => readAs wire (·.length ≤ n) b.tail) _ fun x y e => ?_
    have : (∀ i < g.M, (x i).length = (x 0).length) ↔ ∀ i < g.M, (y i).length = (y 0).length :=
      forall₂_congr fun i hi => by rw [e i hi, e 0 h0]
    simp only [decide_eq_true_eq, this, hG x y e]
  unfold relayBatch
  dsimp only
  have e1 : (∀ i < g.M, (B i).head? = (B' 0).head?) ↔ ∀ i < g.M, (B' i).head? = (B' 0).head? := forall₂_congr fun i hi => by rw [h i hi]
  have e2 : (∀ i < g.M, (B i).length = 65) ↔ ∀ i < g.M, (B' i).length = 65 := forall₂_congr fun i hi => by rw [h i hi]
  simp only [h 0 h0, e1, e2]
  split
  · rfl
  split
  · rw [fm _ (fun i => (B' i).tail) fun i hi => by rw [h i hi]]
  · simp only [Option.map_eq_bind]
    refine ev (fun b => readAs _ _ b.tail) _ fun x y e => congrArg some ?_
    exact List.map_congr_left fun j _ => congrArg cells (List.map_congr_left fun i hi => by rw [e i (List.mem_range.1 hi)])
  · refine sl _ _ fun x y e => ?_
    rw [e 0 h0]
    simp only [fun a : Fin g.M => e a a.2]
  · exact sl _ _ fun x y e => by rw [fm _ (fun a => wire (y a)) fun i hi => by rw [e i hi]]
  · rfl
omit hs hc [Wide] in
theorem relayBatch_length {B g l} (h : relayBatch B g = some l) : l.length = g.M := by
  unfold relayBatch at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · split at h <;> cases h; simp
  all_goals first | cases h | (obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp [crossed])
theorem engine_relay_spec (hP : Packs) (hn : replies.val.length = w.c.parties) {t} (h : (replyOf replies.val 0).head?.map (·.val) = some t) :
    keygen.engine_relay c replies ⦃ r => Gives NextIs r (orMalformed (toHelpers w.c (replyOf replies.val) w.c.M
      (relayBatch (replyOf replies.val) w.c.geo))) ⦄ := by
  have b := w.bounds
  obtain ⟨-, -, a3, a4, -⟩ := Committee.fields hc
  unfold keygen.engine_relay toHelpers
  step with reply_at replies 0#usize (by simp; omega) as ⟨v, _, v2⟩
  replace v2 : bytes v.val = replyOf replies.val 0 := v2
  have l : 0 < v.val.length := by rw [← bytes_length, v2, List.length_pos_iff]; intro e; simp [e] at h
  step with vec_get v 0#usize l as ⟨i, hi⟩
  step with same_tag_spec c.helpers i (by rw [← v2, head_val l, hi]) as ⟨r, hr⟩
  rw [hr, hn, a3]
  split
  swap
  · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 rfl
  simp only [branch_Ok, bind_tc_ok]
  unfold keygen.Committee.geometry
  refine WP.spec_bind ((hP ‹_›).1 c.helpers c.corrupt 1#usize) fun g hg => ?_
  cases g with
  | none =>
    obtain ⟨_, ⟨_, _, a, _⟩, _⟩ := w.valid
    refine absurd ⟨⟨le_rfl, by simp, ?_, ?_⟩, by simp; omega, by simp; omega⟩ hg
    · show 2 * (c.corrupt.val + 1 - 1) < c.helpers.val
      omega
    · show c.helpers.val ≤ 1024
      omega
  | some geo =>
    have hg : IsGeometry geo w.c.geo := by have : IsGeometry geo ⟨c.helpers, c.corrupt, 1⟩ := hg
                                           rwa [a3, a4] at this
    simp only [show core.option.Option.ok_or (some geo) Abort.Rule = ok (.Ok geo) from rfl, branch_Ok, bind_tc_ok]
    step as ⟨s, s1, s2⟩
    have e : relayBatch (replyOf s.val) w.c.geo = relayBatch (replyOf replies.val) w.c.geo :=
      relayBatch_congr (show 0 < w.c.M by omega) fun i (hi : i < w.c.M) => by
        simp [replyOf, owned, s1, List.slice, List.getD_eq_getElem?_getD, List.getElem?_take, a3, hi]
    step with relay_spec (replies := s) (fun r hr => hs r (by rw [s1] at hr; exact List.mem_of_mem_take (by simpa [List.slice] using hr)))
      (hP ‹_›).2.1 hg as ⟨x, hx⟩
    rw [if_pos (show s.val.length = w.c.M by rw [s1]; simp [List.slice]; omega), e] at hx
    cases q : relayBatch (replyOf replies.val) w.c.geo <;> rw [q] at hx <;> cases x <;> try exact hx.elim
    · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (spec_ok _).2 hx
    rename_i l x
    have ll : l.length = w.c.M := relayBatch_length q
    simp only [branch_Ok, bind_tc_ok]
    cases x with
    | All u =>
      simp only
      rw [show keygen.engine_relay_loop = keygen.open_lists_loop1 from rfl]
      step with copies_loop u c.helpers (by omega) (alloc.vec.Vec.with_capacity _ c.helpers) rfl as ⟨o, ho⟩
      step with to_helpers_spec hc o (l := l) (by rw [ho, a3]; exact hx.symm) ll as ⟨u, hu⟩
      exact hu
    | Each o =>
      simp only
      step with to_helpers_spec hc o (l := l) hx ll as ⟨u, hu⟩
      exact hu
end Refine.GyreHelpedBatch.Relay
