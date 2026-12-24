import LargeTables.Proof.Honest.Check
import LargeTables.Proof.Honest.Places

/-! # An honest batch: each reply is taken -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
namespace Setting.Fixed
variable {G : Setting} (F : G.Fixed)
def levels : ℕ := F.P.depth + 1 + F.P.height
def reply (M : G.Moving) (j : G.H) : G.Reply := F.P.answer F.B F.c (F.msgs M) j
def take (M : G.Moving) (j : G.H) : G.Code (Option G.Live) := (F.live M j).take F.t j (F.reply M j)
structure Inv (M : G.Moving) : Prop where
  alg : F.Alg (min M.taken F.P.depth) M.slices
  len : M.seen.length = if M.taken ≤ F.P.depth then 0 else if M.taken ≤ F.levels then M.taken - F.P.depth else M.taken - F.P.depth - 1
  err : M.seen ≠ [] → ∀ ρ ∈ F.P.rings, F.P.error (through univ (F.pts M.slices)) M.seen ρ (min (M.seen.length - 1) (F.P.blocks ρ).length) = 0
  opened : F.levels + 2 ≤ M.taken → ∀ j, ∀ ρ ∈ F.P.rings, ∀ s, (F.live M j).opened ρ s = F.P.trueOpen (through univ (F.pts M.slices)) M.seen ρ s
  blinded : F.levels + 3 ≤ M.taken → ∀ j, ∀ ρ ∈ F.P.rings, (F.live M j).blinded ρ = -(G.kind ρ).glue (through univ (F.pts M.slices) G.base ρ <| .last ·)
/-- The state after a call of the chain. -/
def chained (M : G.Moving) (e : G.Pub) (a : G.Dg × G.Coins) : G.Moving := { M with taken := M.taken + 1, seen := M.seen ++ [(e, a.2)], now := a.1 }
variable {F} {M : G.Moving}
theorem chain_live (M : G.Moving) (e : G.Pub) (j : G.H) : (F.live M j).chain e =
    (fun a => F.live (chained M e a) j) <$> call (Hash.chain M.seen.length M.now e) := rfl
theorem sum_toward (m : G.H → G.H → G.Mac) (j : G.H) : ∑ l ∈ univ.erase j, (if j = l then 0 else m l j) = ∑ l ∈ univ.erase j, m l j :=
  sum_congr rfl fun l hl => if_neg (ne_of_mem_erase hl).symm
theorem Inv.full (h : F.Inv M) (hd : F.P.depth ≤ M.taken) : F.Alg F.P.depth M.slices := min_eq_right hd ▸ h.alg

/-- The rounds of the program. -/
theorem take_slices (ok : F.Ok) (hr : M.taken < F.P.depth) (j : G.H) : F.take M j =
    (fun n => some (F.live { M with taken := M.taken + 1, slices := F.next M, note := fun _ => n } j)) <$>
      if M.taken + 1 = F.P.depth then sample (unif G.Mac) else pure 0 := by
  have d := ok.good.depth
  have e : F.reply M j = .slices (∑ l ∈ univ.erase j, (F.msgs M l).macs j) (F.P.slices F.B F.c (F.msgs M) j) := by
    simp only [reply, Program.answer, msgs, Live.message, live]
    by_cases c : M.taken + 1 = 1
    · simp only [c, if_true]
    · simp only [c, if_false, show M.taken + 1 ≤ F.P.depth from hr, if_true]
  have s (u : Fin 3) (hu : M.taken + 1 = u.val + 1) (h2 : M.taken + 1 ≤ 2) :
      ∑ l ∈ univ.erase j, (F.msgs M l).macs j = ∑ l ∈ univ.erase j, F.t.mac u F.rid l j := by
    rw [← sum_toward (F.t.mac u F.rid)]
    refine sum_congr rfl fun l _ => ?_
    simp only [msgs, Live.message, live]
    by_cases c : M.taken + 1 = 1
    · obtain rfl : u = 0 := Fin.ext (by simp; omega)
      simp only [c, if_true, Sent.macs]
    · obtain rfl : u = 1 := Fin.ext (by simp; omega)
      simp only [c, if_false, show M.taken + 1 ≤ F.P.depth from hr, show M.taken + 1 = 2 by omega, d, if_true, Sent.macs]; simp
  rw [take, e, Live.take, if_pos ⟨hr, s⟩]
  show (if M.taken + 1 = F.P.depth then _ else _) = _
  split_ifs <;> rfl
theorem Inv.slices (ok : F.Ok) (h : F.Inv M) (hr : M.taken < F.P.depth) (n : G.H → G.Mac) :
    F.Inv { M with taken := M.taken + 1, slices := F.next M, note := n } := by
  have l := h.len; rw [if_pos hr.le] at l
  have a := h.alg; rw [min_eq_left hr.le] at a
  refine ⟨by simpa only [min_eq_left (show M.taken + 1 ≤ F.P.depth from hr)] using alg_next ok a hr, by simp only [l, show M.taken + 1 ≤ F.P.depth from hr, if_true],
    fun c => absurd (List.length_eq_zero_iff.1 l) c, fun c => ?_, fun c => ?_⟩ <;> (simp only [levels] at c; omega)

theorem msgs_note (ok : F.Ok) (hr : M.taken = F.P.depth) (j : G.H) : F.msgs M j = .note (M.note j) := by
  have d := ok.good.depth
  simp only [msgs, Live.message, live, hr, show F.P.depth + 1 ≠ 1 by omega, show ¬ F.P.depth + 1 ≤ F.P.depth by omega, if_false, if_true]
/-- The notes. -/
theorem take_notes (ok : F.Ok) (hr : M.taken = F.P.depth) (j : G.H) : F.take M j =
    (fun a => some (F.live (chained M (.notes M.note) a) j)) <$> call (Hash.chain M.seen.length M.now (.notes M.note)) := by
  simp only [take, reply, Program.answer, msgs_note ok hr, Live.take]
  rw [if_pos ⟨hr, rfl⟩]; rfl
theorem Inv.notes (ok : F.Ok) (h : F.Inv M) (hr : M.taken = F.P.depth) (e a) : F.Inv (chained M e a) := by
  have l := h.len; rw [if_pos hr.le] at l
  refine ⟨by simpa only [chained, hr, min_eq_right (Nat.le_succ _)] using h.full hr.ge, ?_, fun _ ρ hρ => ?_, fun c => ?_, fun c => ?_⟩
  · simp only [chained, List.length_append, l, hr, levels]; rw [if_neg (by omega), if_pos (by omega)]; simp
  · simp only [chained, List.length_append, l, List.length_singleton, zero_add, Nat.sub_self, Nat.zero_min]; exact (h.full hr.ge).error_zero ok hρ _
  all_goals simp only [levels, chained] at c; omega

/-- The sums of a level. -/
def levelSum (F : G.Fixed) (M : G.Moving) : (ρ : G.Rg) → Fin 14 → G.Λ ρ := ∑ l, match F.msgs M l with | .level a => a | _ => 0
theorem msgs_level (ok : F.Ok) (h1 : F.P.depth < M.taken) (h2 : M.taken < F.levels) (j : G.H) : F.msgs M j = .level fun ρ m =>
    if h : M.taken - F.P.depth - 1 < G.top then ((F.P.levelTerm j (F.pts M.slices j) M.seen (M.taken - F.P.depth - 1) ρ m).map
      (· + padded j (F.t.level M.now · ⟨_, h⟩ ρ m))).getD 0 else 0 := by
  have d := ok.good.depth
  simp only [msgs, Live.message]
  rw [if_neg (by simp only [live]; omega), if_neg (by simp only [live]; omega), if_neg (by simp only [live]; omega),
    if_pos (show (F.live M j).taken < (F.live M j).levels from h2)]; rfl
theorem take_level (ok : F.Ok) (h1 : F.P.depth < M.taken) (h2 : M.taken < F.levels) (j : G.H) : F.take M j =
    (fun a => if ∃ ρ ∈ F.P.rings, M.seen.length ≤ (F.P.blocks ρ).length ∧ Meets (G.kind ρ).node (a.2 ρ).2 then none else
      some (F.live (chained M (.level (levelSum F M)) a) j)) <$> call (Hash.chain M.seen.length M.now (.level (levelSum F M))) := by
  have e : F.reply M j = .level (levelSum F M) := by simp only [reply, Program.answer, levelSum]; rw [msgs_level ok h1 h2 j]; rfl
  rw [take, e, Live.take, if_pos ⟨h1, h2⟩, chain_live, Functor.map_map]
  congr 1; funext a
  simp [live, chained, Seen.coins]
theorem Inv.level (ok : F.Ok) (h : F.Inv M) (h1 : F.P.depth < M.taken) (h2 : M.taken < F.levels) (a) : F.Inv (chained M (.level (levelSum F M)) a) := by
  have l := h.len; rw [if_neg (by omega), if_pos h2.le] at l
  have full := h.full h1.le
  have top := ok.good.height_le
  refine ⟨by simpa only [chained, min_eq_right (show F.P.depth ≤ M.taken + 1 by omega)] using full, ?_, fun _ ρ hρ => ?_, fun c => ?_, fun c => ?_⟩
  · show (M.seen ++ [_]).length = if M.taken + 1 ≤ _ then _ else if M.taken + 1 ≤ _ then M.taken + 1 - _ else _
    rw [if_neg (by omega), if_pos (by omega), List.length_append, l]; simp; omega
  · have err := h.err (by intro c; simp [c] at l; omega) ρ hρ
    simp only [chained, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    obtain ⟨i, hi⟩ : ∃ i, M.seen.length = i + 1 := ⟨M.seen.length - 1, by omega⟩
    by_cases c : i < (F.P.blocks ρ).length
    · rw [hi, Nat.add_sub_cancel, min_eq_left c.le] at err
      rw [hi, min_eq_left c, Program.error_succ c (ok.good.checks ρ hρ).2.2.1, Program.error_append _ _ (by omega), err, mul_zero, zero_add]
      refine sum_eq_zero fun m hm => mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
      have hm := (mem_filter.1 hm).2
      have it : i < G.top := by simp only [levels] at h2; omega
      rw [Program.trueLevel_append _ _ (by omega), ← Program.level_sum ok.ok ok.good hρ (full.checked ok) _ hm]
      simp only [Seen.level, ← hi, List.getElem?_concat_length, levelSum, msgs_level ok h1 h2, Finset.sum_apply, show M.taken - F.P.depth - 1 = i by omega, it, dif_pos,
        Program.levelTerm, hρ, hm, and_self, if_true, Option.map_some, Option.getD_some, sum_add_distrib, sum_pads, add_zero]
    · rw [hi, Nat.add_sub_cancel, min_eq_right (by omega)] at err
      rw [hi, min_eq_right (by omega), Program.error_append _ _ (by omega), err]
  all_goals simp only [chained] at c; omega

theorem msgs_late (ok : F.Ok) (h : F.levels ≤ M.taken) (j : G.H) : F.msgs M j = let L := F.live M j
    let toward (m : G.H → G.Mac) : G.H → G.Mac := fun l => if l = j then 0 else m l
    if M.taken = F.levels then .echo (toward (F.t.mac 2 M.now j))
    else if M.taken = F.levels + 1 then .form (toward (F.t.list false M.now j · (L.listed F.t j false))) (L.listed F.t j false)
      (F.P.openTerm (F.pts M.slices j) M.seen (F.drafts j))
    else if M.taken = F.levels + 2 then .blind fun ρ => if ρ ∈ F.P.rings then
      F.P.blindTerm j (F.pts M.slices j) M.seen L.opened ρ + padded j (F.t.blind M.now · ρ) else 0
    else .last (toward (F.t.list true M.now j · (L.listed F.t j true))) (L.listed F.t j true) := by
  have d := ok.good.depth; have h' := h; simp only [levels] at h'
  simp only [msgs, Live.message]
  rw [if_neg (by simp only [live]; omega), if_neg (by simp only [live]; omega), if_neg (by simp only [live]; omega),
    if_neg (show ¬ (F.live M j).taken < (F.live M j).levels from not_lt.2 h)]; rfl
/-- The second echo. -/
theorem take_echo (ok : F.Ok) (hr : M.taken = F.levels) (j : G.H) : F.take M j =
    (fun c => some (F.live { M with taken := M.taken + 1, formCoins := c } j)) <$> call (Hash.form M.now) := by
  simp only [take, reply, Program.answer, msgs_late ok hr.ge, hr, if_true, Live.take, Sent.macs, sum_toward]
  rw [if_pos ⟨hr, rfl⟩]; simp only [live, hr]
theorem Inv.echo (h : F.Inv M) (hr : M.taken = F.levels) (c) : F.Inv { M with taken := M.taken + 1, formCoins := c } := by
  have l := h.len; have e : F.levels = F.P.depth + 1 + F.P.height := rfl
  rw [if_neg (by omega), if_pos hr.le] at l
  refine ⟨by simpa only [min_eq_right (show F.P.depth ≤ M.taken + 1 by omega)] using h.full (by omega), ?_, h.err, fun c => ?_, fun c => ?_⟩
  · show M.seen.length = if M.taken + 1 ≤ _ then _ else if M.taken + 1 ≤ _ then _ else M.taken + 1 - _ - 1
    rw [if_neg (by omega), if_neg (by omega), l]; omega
  all_goals simp only at c; omega
theorem Inv.late (h : F.Inv M) (hr : F.levels < M.taken) (e a) : F.Alg (min (M.taken + 1) F.P.depth) M.slices ∧
    (M.seen ++ [(e, a)]).length = (if M.taken + 1 ≤ F.P.depth then 0 else if M.taken + 1 ≤ F.levels then M.taken + 1 - F.P.depth else
      M.taken + 1 - F.P.depth - 1) ∧ M.seen.length = M.taken - F.levels + F.P.height ∧ ∀ ρ ∈ F.P.rings,
    F.P.error (through univ (F.pts M.slices)) M.seen ρ (F.P.blocks ρ).length = 0 ∧ F.P.error (through univ (F.pts M.slices)) (M.seen ++ [(e, a)]) ρ
      (min ((M.seen ++ [(e, a)]).length - 1) (F.P.blocks ρ).length) = 0 := by
  have l := h.len; have e : F.levels = F.P.depth + 1 + F.P.height := rfl
  rw [if_neg (by omega), if_neg (by omega)] at l
  refine ⟨by simpa only [min_eq_right (show F.P.depth ≤ M.taken + 1 by omega)] using h.full (by omega), ?_, by omega, fun ρ hρ => ?_⟩
  · rw [if_neg (by omega), if_neg (by omega), List.length_append, l]; simp; omega
  · have b := Program.length_le_height hρ
    have err := h.err (by intro c; simp [c] at l; omega) ρ hρ
    rw [min_eq_right (by omega)] at err
    exact ⟨err, by rw [min_eq_right (by simp; omega), Program.error_append _ _ (by omega), err]⟩
/-- The list of the test of form, and Open. -/
def formReply (F : G.Fixed) (M : G.Moving) : G.Pub := .opened (fun l => (F.live M l).listed F.t l false) fun ρ s => ∑ l, (G.kind ρ).right (weight ρ l s) *
  (F.P.openTerm (F.pts M.slices l) M.seen (F.drafts l) ρ + (G.kind ρ).join ((F.c l).2.1 ρ <| .opened ·))
theorem take_form (ok : F.Ok) (h : F.Inv M) (hr : M.taken = F.levels + 1) (j : G.H) : F.take M j =
    (fun a => some (F.live (chained M (formReply F M) a) j)) <$> call (Hash.chain M.seen.length M.now (formReply F M)) := by
  have e : F.levels = F.P.depth + 1 + F.P.height := rfl
  have c : (F.live M j).computed G.f' (fun l => (F.live M l).listed F.t l false) = fun l => (F.live M l).listed F.t l false := by
    funext l ρ
    simp only [Live.computed, Live.listed, Bool.false_eq_true, if_false, points_live]
    split_ifs with hρ
    exacts [(h.full (by omega)).form ok _ l hρ, (if_neg hρ).symm]
  simp only [take, reply, Program.answer, msgs_late ok (show F.levels ≤ M.taken by omega), hr, show F.levels + 1 ≠ F.levels by omega, if_true, if_false,
    Live.take, Sent.macs, sum_toward fun l j => F.t.list false M.now l j ((F.live M l).listed F.t l false), Live.Holds, c]
  rw [if_pos ⟨hr, trivial, rfl⟩]; rfl
theorem Inv.form (ok : F.Ok) (h : F.Inv M) (hr : M.taken = F.levels + 1) (a) : F.Inv (chained M (formReply F M) a) := by
  have e : F.levels = F.P.depth + 1 + F.P.height := rfl
  obtain ⟨a1, a2, a3, a4⟩ := h.late (by omega) (formReply F M) a.2
  refine ⟨a1, a2, fun _ ρ hρ => (a4 ρ hρ).2, fun _ j ρ hρ s => ?_, fun c => by simp only [chained] at c; omega⟩
  have b := Program.length_le_height hρ
  simp only [chained, Live.opened, live, show F.P.height + 1 = M.seen.length by omega, List.getElem?_concat_length, formReply]
  rw [Program.trueOpen_append _ _ (by omega)]
  exact (h.full (by omega)).opened ok hρ _ s
/-- Blind. -/
def blindReply (F : G.Fixed) (M : G.Moving) : G.Ver := ∑ l, fun ρ => if ρ ∈ F.P.rings then
  F.P.blindTerm l (F.pts M.slices l) M.seen (F.live M l).opened ρ + padded l (F.t.blind M.now · ρ) else 0
theorem take_blind (ok : F.Ok) (hr : M.taken = F.levels + 2) (j : G.H) : F.take M j =
    (fun a => some (F.live (chained M (.blind (blindReply F M)) a) j)) <$> call (Hash.chain M.seen.length M.now (.blind (blindReply F M))) := by
  simp only [take, reply, Program.answer, msgs_late ok (show F.levels ≤ M.taken by omega), hr, show F.levels + 2 ≠ F.levels by omega,
    show F.levels + 2 ≠ F.levels + 1 by omega, if_true, if_false, Live.take]
  rw [if_pos (show (F.live M j).taken = (F.live M j).levels + 2 from hr)]; rfl
theorem Inv.blind (ok : F.Ok) (h : F.Inv M) (hr : M.taken = F.levels + 2) (a) : F.Inv (chained M (.blind (blindReply F M)) a) := by
  have e : F.levels = F.P.depth + 1 + F.P.height := rfl
  obtain ⟨a1, a2, a3, a4⟩ := h.late (by omega) (.blind (blindReply F M)) a.2
  have full := h.full (by omega)
  refine ⟨a1, a2, fun _ ρ hρ => (a4 ρ hρ).2, fun _ j ρ hρ s => ?_, fun _ j ρ hρ => ?_⟩
  · have b := Program.length_le_height hρ
    simp only [chained]
    rw [Program.trueOpen_append _ _ (by omega), ← h.opened hr.ge j ρ hρ s]
    simp only [Live.opened, live, List.getElem?_append_left (show F.P.height + 1 < M.seen.length by omega)]
  · obtain ⟨b, hb⟩ := full.blind ok hρ
    have o (l) : (F.live M l).opened = (F.live M j).opened := rfl
    simp only [chained, Live.blinded, live, show F.P.height + 2 = M.seen.length by omega, List.getElem?_concat_length]
    simp only [blindReply, Finset.sum_apply, hρ, if_true, sum_add_distrib, sum_pads, add_zero, o]
    rw [Program.blind_sum ok.ok ok.good hρ (full.checked ok), Program.blindSum_true b hb (h.opened hr.ge j ρ hρ), (a4 ρ hρ).1, mul_zero, zero_sub]
/-- The last list. -/
theorem take_last (ok : F.Ok) (h : F.Inv M) (hr : M.taken = F.levels + 3) (j : G.H) : F.take M j = pure (some (F.live { M with taken := M.taken + 1 } j)) := by
  have e : F.levels = F.P.depth + 1 + F.P.height := rfl
  have full := h.full (by omega)
  have c : (F.live M j).computed G.f (fun l => (F.live M l).listed F.t l true) = fun l => (F.live M l).listed F.t l true := by
    funext l ρ
    simp only [Live.computed, Live.listed, if_true, points_live]
    split_ifs with hρ
    · obtain ⟨m, hm, -⟩ := full.last ok hρ
      simp only [listAt, Algebra.smul_def]
      exact hm.point (subset_univ _) (by rw [ok.ok.shown.1]; omega) (mem_univ l)
    · exact (if_neg hρ).symm
  have z : ∀ ρ ∈ F.P.rings, listAt ρ G.f (fun l => (F.live M l).listed F.t l true) ((G.kind ρ).slots.a G.base) + (F.live M j).blinded ρ = 0 := fun ρ hρ => by
    obtain ⟨m, hm, e⟩ := full.last ok hρ
    rw [h.blinded hr.ge j ρ hρ, ← e, add_neg_eq_zero]
    simp only [listAt, Algebra.smul_def]
    exact hm.slot (subset_univ _) (by rw [ok.ok.shown.1]; omega) _
  simp only [take, reply, Program.answer, msgs_late ok (show F.levels ≤ M.taken by omega), hr, show F.levels + 3 ≠ F.levels by omega,
    show F.levels + 3 ≠ F.levels + 1 by omega, show F.levels + 3 ≠ F.levels + 2 by omega, if_false,
    Live.take, Sent.macs, sum_toward fun l j => F.t.list true M.now l j ((F.live M l).listed F.t l true), Live.Holds, c]
  rw [if_pos ⟨hr, ⟨trivial, rfl⟩, z⟩]
  simp only [live, hr]
end Setting.Fixed
end LargeTables
