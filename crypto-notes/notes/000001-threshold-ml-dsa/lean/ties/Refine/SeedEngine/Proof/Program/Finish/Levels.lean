import Refine.SeedEngine.Proof.Program.Finish.Small
import Refine.SeedEngine.Proof.Program.Finish.Lines
/-! # The loops of the check -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c d e : Program} {n : ℕ}
namespace Rows

theorem mapM_snoc {α β : Type} (f : α → Makes β) (l : List α) (x : α) (c : Program) :
    (l ++ [x]).mapM f c = ((l.mapM f c).1 ++ [(f x (l.mapM f c).2).1], (f x (l.mapM f c).2).2) := by
  rw [List.mapM_append]; simp only [List.mapM_cons, List.mapM_nil]; rfl
/-- A loop that runs f on the items of l and lists the results. -/
theorem mapM_loop {α β : Type} (f : α → Makes β) (l : List α)
    (body : Span × Program × alloc.vec.Vec β → Result (ControlFlow (Span × Program × alloc.vec.Vec β) (Program × alloc.vec.Vec β)))
    (I : ℕ → Program → Prop) (a b : Usize) (c : Program) (hb : b.val = a.val + l.length) (hl : l.length < 2 ^ 32 - 1) (h0 : I 0 c)
    (hI : ∀ k (hk : k < l.length) d, I k d → I (k + 1) (f l[k] d).2)
    (hs : ∀ k (hk : k < l.length) (i : Usize) it it' d (v : alloc.vec.Vec β), i.val = a.val + k → nextOf it = ok (some i, it') → I k d →
      v.val.length + 1 < 2 ^ 32 → body (it, d, v) = ok (.cont (it', (f l[k] d).2, snoc v (f l[k] d).1)))
    (hd : ∀ it it' d v, nextOf it = ok (none, it') → body (it, d, v) = ok (.done (d, v))) :
    loop body (⟨a, b⟩, c, alloc.vec.Vec.new β) = ok ((l.mapM f c).2, vec (l.mapM f c).1) ∧ I l.length (l.mapM f c).2 := by
  suffices loop body (⟨a, b⟩, c, alloc.vec.Vec.new β) ⦃ r => r = ((l.mapM f c).2, vec (l.mapM f c).1) ∧ I l.length (l.mapM f c).2 ⦄ by
    obtain ⟨r, e, rfl, h⟩ := spec_imp_exists this
    exact ⟨e, h⟩
  refine index_loop body (fun j x => ∃ k, j = a.val + k ∧ x.1 = ((l.take k).mapM f c).2 ∧ x.2.val = ((l.take k).mapM f c).1 ∧
    x.2.val.length = k ∧ I k x.1) _ a b _ (by omega) ⟨0, rfl, rfl, by simp; rfl, by simp, h0⟩ ?_ ?_
  · rintro i it it' ⟨d, v⟩ hi e ⟨k, h1, h2, h3, h4, h5⟩
    dsimp only at h2 h3 h4 h5
    have hk : k < l.length := by omega
    have hv : v.val.length + 1 < 2 ^ 32 := by omega
    rw [hs k hk i it it' d v h1 e h5 hv]
    refine (spec_ok _).2 ⟨_, rfl, k + 1, by omega, ?_, ?_, ?_, hI k hk d h5⟩ <;> dsimp only
    · rw [List.take_succ_eq_append_getElem hk, mapM_snoc, ← h2]
    · rw [List.take_succ_eq_append_getElem hk, mapM_snoc, ← h2, ← h3, snoc_val _ hv]
    · rw [snoc_val _ hv]; simp [h4]
  · rintro it it' ⟨d, v⟩ e ⟨k, h1, h2, h3, h4, h5⟩
    dsimp only at h2 h3 h4 h5
    obtain rfl : k = l.length := by omega
    rw [List.take_length] at h2 h3
    rw [hd it it' d v e]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, vec_eq h3], h2 ▸ h5⟩

/-- What the steps of the check leave as it was. -/
structure Kept (c d : Program) : Prop where
  weighed : d.plan.weighed = c.plan.weighed
  parties : d.plan.parties = c.plan.parties
  terms : d.plan.terms = c.plan.terms
  ties : d.plan.ties = c.plan.ties
  nodes : c.plan.nodes.val <+: d.plan.nodes.val
  late : Late c → Late d
  lines : d.plan.lines = c.plan.lines
  refused : d.refused = false → c.refused = false
  steps : c.plan.steps.val <+: d.plan.steps.val
theorem Kept.refl (c : Program) : Kept c c := ⟨rfl, rfl, rfl, rfl, List.prefix_rfl, id, rfl, id, List.prefix_rfl⟩
theorem Kept.trans (h : Kept c d) (h' : Kept d e) : Kept c e :=
  ⟨h'.weighed.trans h.weighed, h'.parties.trans h.parties, h'.terms.trans h.terms, h'.ties.trans h.ties, h.nodes.trans h'.nodes,
    h'.late ∘ h.late, h'.lines.trans h.lines, h.refused ∘ h'.refused, h.steps.trans h'.steps⟩
theorem snoc_prefix {α : Type} {v : alloc.vec.Vec α} (x : α) (h : v.val.length + 1 < 2 ^ 32) : v.val <+: (snoc v x).val := by
  rw [snoc_val _ h]; exact List.prefix_append ..
theorem late_snoc (h : Sound c n) {s : Step} (hs : 0 < s.round.val) (hd : d.plan.steps = snoc c.plan.steps s) (hl : Late c) : Late d := by
  have := h.steps_le
  have := h.small
  intro t ht
  rw [hd, snoc_val _ (by omega), List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact hl t ht
  · exact hs
theorem kept_drawn (h : Sound c n) (u family ring count) : Kept c (drawn u family ring count false c).2 :=
  ⟨rfl, rfl, rfl, rfl, snoc_prefix _ (by have := h.lengths.1; have := h.small; omega), id, rfl, fun e => ((drawn_refused ..).1 e).1, List.prefix_rfl⟩
theorem kept_apart (h : Sound c n) (u ring count slot copy) : Kept c (apart u ring count slot copy c).2 :=
  ⟨rfl, rfl, rfl, rfl, snoc_prefix _ (by have := h.lengths.1; have := h.small; omega), id, rfl, fun e => ((apart_refused ..).1 e).1, List.prefix_rfl⟩
theorem kept_told (h : Sound c n) (s : Step) (hs : 0 < s.round.val) : Kept c (told s c).2 :=
  ⟨rfl, rfl, rfl, rfl, List.prefix_rfl, late_snoc h (by exact hs) (told_steps ..), rfl, fun e => ((told_refused ..).1 e).1, by
    rw [told_steps]; exact snoc_prefix _ (by have := h.steps_le; have := h.small; omega)⟩
theorem kept_masked (h : Sound c n) (s : Step) (family known) (hs : 0 < s.round.val) : Kept c (masked s family known c).2 := by
  have := h.lengths.1
  have := h.small
  refine ⟨rfl, rfl, rfl, rfl, ?_, late_snoc h (by exact hs) (masked_steps ..), masked_lines .., fun e => ((masked_refused ..).1 e).1, by
    rw [masked_steps]; exact snoc_prefix _ (by have := h.steps_le; omega)⟩
  rw [masked_nodes]
  exact (snoc_prefix _ (by omega)).trans (snoc_prefix _ (by rw [snoc_val _ (by omega)]; simp; omega))

variable {whole : Ring}
theorem plain_whole (hw : CheckRing whole) : RingOk whole := by
  rcases hw with rfl | rfl | ⟨n, rfl, b⟩ | rfl | rfl
  exacts [ok_k, ok_f, ok_l b, ok_six, ok_large6]
theorem room_whole (hw : CheckRing whole) (k : ℕ) : room whole k ≤ 256 * k := by
  rcases hw with rfl | rfl | ⟨n, rfl, b⟩ | rfl | rfl <;> simp only [room] <;> omega

theorem level_keeps (hw : CheckRing whole) (h : Sound c n) (hn : n + 3700 < 2 ^ 32 - 2 ^ 20) {b l : ℕ} (hb : b ≤ 8)
    (hl : c.plan.weighed.val + 1 + l ≤ n + 3700) : Sound (level whole b l c).2 (n + 3700) ∧ Kept c (level whole b l c).2 := by
  have e1 : (word (c.plan.weighed.val + 1 + l)).val = c.plan.weighed.val + 1 + l := word_val (by omega)
  have e2 : (word (2 * b - 2)).val = 2 * b - 2 := word_val (by omega)
  have := room_whole hw (2 * b - 2)
  refine ⟨h.masked hn _ _ _ (plain_whole hw) ?_ ⟨?_, rfl, by simp [bare], by simp [bare]⟩, kept_masked h _ _ _ ?_⟩
  · show n + (word (2 * b - 2)).val + room whole (word (2 * b - 2)).val + 4 ≤ _
    rw [e2]; omega
  · show (word _).val ≤ _
    rw [e1]; omega
  · show 0 < (word _).val
    rw [e1]; omega

theorem levels_eq (W : Words64) (hw : CheckRing whole) (h : Sound c n) (hn : n ≤ 2 ^ 31 + 2 ^ 23) (h1 : c.plan.weighed.val ≤ n)
    (B : List ℕ) (hB : ∀ b ∈ B, 2 ≤ b ∧ b ≤ 8) (hl : B.length ≤ 66) : let r := B.zipIdx.mapM (fun b => level whole b.1 b.2) c
    Program.add_check_loop0 ⟨0#usize, (vec (B.map word)).len⟩ c whole (vec (B.map word)) c.plan.parties.wide c.plan.weighed
      (alloc.vec.Vec.new Place) = ok (r.2, vec r.1) ∧ Sound r.2 (n + 244200) ∧ Kept c r.2 := by
  have hv : (vec (B.map word)).val = B.map word := vec_val (by simp; omega)
  unfold Program.add_check_loop0
  refine (fun (x : _ ∧ Sound _ (n + 3700 * B.zipIdx.length) ∧ _) => ⟨x.1, x.2.1.mono (by simp; omega) (by omega), x.2.2⟩)
    (mapM_loop (fun b : ℕ × ℕ => level whole b.1 b.2) B.zipIdx _ (fun k d => Sound d (n + 3700 * k) ∧ Kept c d) _ _ c (by simp [hv])
      (by simp; omega) ⟨h, .refl c⟩ ?_ ?_ ?_)
  · rintro k hk d ⟨a, b⟩
    rw [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx]
    have := level_keeps hw a (by omega) (hB _ (List.getElem_mem hk)).2 (l := 0 + k) (by rw [b.weighed]; omega)
    exact ⟨this.1.mono (by omega) (by omega), b.trans this.2⟩
  · rintro k hk i it it' d v hi e ⟨a, b⟩ hp
    rw [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx]
    have hi : i.val = k := by simpa using hi
    obtain ⟨b1, b2⟩ := hB _ (List.getElem_mem hk)
    have x1 : c.plan.weighed + 1#usize = ok (word (c.plan.weighed.val + 1)) := add_eq _ _ (by scalar_tac)
    have x2 : word (c.plan.weighed.val + 1) + i = ok (word (c.plan.weighed.val + 1 + k)) := by
      rw [add_eq _ _ (by rw [word_val (by omega)]; omega), word_val (by omega), hi]
    have x3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) (vec (B.map word)) i = ok (word B[k]) := by
      rw [idx _ _ (by simp [hv, hi, hk]), hv, hi]; simp [hk]
    have x4 : 2#usize * word B[k] = ok (word (2 * B[k])) := by
      rw [mul_wide W _ _ (by rw [word_val (by omega)]; scalar_tac), word_val (by omega)]; rfl
    have x5 : word (2 * B[k]) - 2#usize = ok (word (2 * B[k] - 2)) := by
      rw [sub_eq _ _ (by rw [word_val (by omega)]; scalar_tac), word_val (by omega)]; rfl
    have := room_whole hw (2 * B[k] - 2)
    have x6 := masked_any W a (word (c.plan.weighed.val + 1 + k)) .Kept (plain_whole hw) (word (2 * B[k] - 2)) c.plan.parties.wide .All 0#u32
      (by rw [word_val (by omega)]; omega)
    show Program.add_check_loop0.body _ _ _ _ it d v = _
    simp only [Program.add_check_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, x1, x2, x3, x4, x5,
      step_eq' (c := d) (by have := a.steps_le; omega) a.kind.2, uncurry_eq, addStep_fst, x6, push_eq _ _ hp, level, b.weighed, b.parties, Nat.zero_add]
  · intro it it' d v e
    show Program.add_check_loop0.body _ _ _ _ it d v = _
    simp only [Program.add_check_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]

theorem further_eq (W : Words64) (hw : CheckRing whole) (h : Sound c n) (hn : n ≤ 2 ^ 31 + 2 ^ 24) (targets tested top first : Usize)
    (slots : ℕ) (hc : tested.val * targets.val ≤ 96) (hs : slots < c.plan.terms.slots.val) (ht : top.val = 1 + slots)
    (hf : first.val < c.plan.regions.val.length) :
    let r := (List.range' 1 slots).mapM (fun s => apart .Blind whole (word (tested.val * targets.val)) (word s) (some first)) c
    Program.add_check_loop1 ⟨1#usize, top⟩ c whole targets tested first (alloc.vec.Vec.new Wire) = ok (r.2, vec r.1) ∧
      Sound r.2 (n + 395200) ∧ Kept c r.2 := by
  have hv := h.terms
  have s1 : c.plan.terms.slots.val ≤ 16 := by unfold Valid at hv; omega
  have ec : (word (tested.val * targets.val)).val = tested.val * targets.val := word_val (by omega)
  have := room_whole hw (tested.val * targets.val)
  unfold Program.add_check_loop1
  refine (fun (x : _ ∧ Sound _ (n + 24700 * (List.range' 1 slots).length) ∧ _ ∧ _) => ⟨x.1, x.2.1.mono (by simp; omega) (by omega), x.2.2.1⟩)
    (mapM_loop (fun s => apart .Blind whole (word (tested.val * targets.val)) (word s) (some first)) (List.range' 1 slots) _
      (fun k d => Sound d (n + 24700 * k) ∧ Kept c d ∧ first.val < d.plan.regions.val.length) _ _ c (by simp [ht])
      (by simp; omega) ⟨h, .refl c, hf⟩ ?_ ?_ ?_)
  · rintro k hk d ⟨a, b, g⟩
    rw [List.length_range'] at hk
    have := a.regions_le
    refine ⟨a.apart (by omega) _ (plain_whole hw) (by rw [ec]; omega) (by rw [ec]; omega) ?_ (by simpa using g),
      b.trans (kept_apart a ..), ?_⟩
    · rw [b.terms, word_val (by simp; omega)]; simp; omega
    · rw [apart_regions, snoc_val _ (by omega)]; simp; omega
  · rintro k hk i it it' d v hi e ⟨a, b, g⟩ hp
    have hi : i = word (List.range' 1 slots)[k] := word_eq (by simpa using hi)
    show Program.add_check_loop1.body _ _ _ _ it d v = _
    simp only [Program.add_check_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, mul_wide W tested targets (by omega),
      apart_eq W a .Blind (plain_whole hw) _ _ _ (show (word (tested.val * targets.val)).val < 2 ^ 32 by omega), uncurry_eq, push_eq _ _ hp, ← hi]
  · intro it it' d v e
    show Program.add_check_loop1.body _ _ _ _ it d v = _
    simp only [Program.add_check_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]

end Rows

end Refine.SeedEngine.Batch.Build.Code
