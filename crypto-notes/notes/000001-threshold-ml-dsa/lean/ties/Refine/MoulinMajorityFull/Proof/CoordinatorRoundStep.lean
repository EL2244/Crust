import Refine.MoulinMajorityFull.Proof.CoordinatorRoundLand
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Batch wordsOf)
open MoulinMajority.Linking MoulinMajority.Linking.Keep
namespace Lifted
variable {G : Setup} {α β O : Type} {X : Tables} {log : List Point} {t : MoulinMajority.Task G} {b : Board G} {i j : Party G} {l : Link G}
  {Q : List Point → α → β → Prop} {k : Kit G} {w : Party G → Option Bytes}

theorem apart (h : Sited k t i) : Apart t := (point_injOn h.ok.1 t.committee).mono h.batch.1.1
def wordList (t : MoulinMajority.Task G) (w : Party G → Option Bytes) : List (ℕ × Bytes) := t.partyList.filterMap fun j => (w j).map (G.point j, ·)
theorem trk_words {f : List (ℕ × Bytes) × (Party G → ℕ) → Host G α} {g : _ → ByteBlame.Coordinator G β} {v o x} (e : l.task = t)
    (u : ∀ w at' log', log <:+ log' → Trk X log' (f (wordList t w, at')) (g (w, at')) Q) :
    Trk X log (words t i v o x >>= f) (ByteBlame.gather l v o x >>= g) Q := by
  rw [words, LawfulMonad.bind_assoc, Road.gather_congr (l' := bareLink t 0 i) (l := l) e.symm]
  refine (trk_game _).bind ?_
  rintro log' ⟨w, at'⟩ _ hl rfl
  dsimp only
  split_ifs
  · exact trk_off
  · exact u w at' log' hl
theorem words_filter (p : ℕ × Bytes → Bool) : (wordList t w).filter p =
    (t.partyList.filter fun j => (w j).isSome ∧ p (G.point j, (w j).getD [])).map fun j => (G.point j, (w j).getD []) := by
  unfold wordList
  induction t.partyList with
  | nil => rfl
  | cons j L ih =>
    rw [List.filterMap_cons, List.filter_cons]
    rcases e : w j with _ | d
    · simpa using ih
    · by_cases c : p (G.point j, d) <;> simp [c, ih, e]
theorem parts_length {d p} (h : parts l j d = some p) :
    d.length = ((l.fields.flatMap (sentForm l j)).map fun x => x.1.size + x.2).sum := by
  rw [Road.parts_eq, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, -⟩ := h
  obtain ⟨rfl, u⟩ := Byte.cut_sound _ _ _ hq
  clear hq
  generalize l.fields.flatMap (sentForm l j) = F at u
  induction u with
  | nil => rfl
  | cons a _ ih => simp [a.1, ih]
theorem parts_ne_one {d p} (h : parts l j d = some p) : d.length ≠ 1 := by
  have f := Road.formed_of_parts h
  rw [parts_length h, ← parts_length (Road.parts_of_formed f)]
  exact f.length
theorem olds_nodup : t.partyList.Nodup := Finset.sort_nodup ..
theorem quiet_onward {S : Type} {C : Calls Mo S O} {next ys s c past} (h : Quiet ys) :
    onward ofModel t i C next ys s c past = (fun y => (.inl y, c, past)) <$> ended ofModel (stage t past.length) i C s c := by
  rw [onward, List.findSome?_eq_none_iff.2 fun r u => by rcases h r u with rfl | rfl <;> rfl]
theorem told_is {U : MoulinMajority.Task G} (hs : Sited k l.task i) (hU : Sited k U i) (sub : l.task.parties ⊆ U.parties) (h : b.On l) (L₁ L₂ : List (Party G))
    (h₁ : L₁ = l.task.partyList.filter fun j => (w j).isSome ∧ ((w j).getD []).length = 1)
    (h₂ : ∀ j, j ∈ L₂ ↔ j ∈ l.task.parties ∧ (w j).isSome ∧ ((w j).getD []).length ≠ 1) (nd₂ : L₂.Nodup) (silent : List (Party G))
    (h₃ : silent = l.task.partyList.filter fun j => ¬ ((False ∨ j ∈ L₁) ∨ j ∈ L₂)) :
    let bl (y : Told) (j : Party G) := blame U j ((w j).getD []) y
    let y := (L₂.filter fun j => b.parts l.task j ((w j).getD []) = none).foldl bl (L₁.foldl bl {})
    Told.As { y with silent := y.silent ++ silent.map G.point } l.task.f U.partyList (ByteBlame.sortMessages l w (Road.Fits l) U.partyList) := by
  have ht := apart hU
  have up : l.task.partyList ⊆ U.partyList := fun _ u => mem_olds.2 (sub (mem_olds.1 u))
  have m₁ (j) : j ∈ L₁ ↔ j ∈ l.task.parties ∧ (w j).isSome ∧ ((w j).getD []).length = 1 := by
    simp [h₁, mem_olds]
  intro bl y
  have ey : y = _ := (fold_blame _ _ _).trans (by rw [fold_blame])
  have none₂ : ((L₂.filter fun j => b.parts l.task j ((w j).getD []) = none).filterMap fun j =>
      (blames U j ((w j).getD [])).map (paired j)) = [] := List.filterMap_eq_nil_iff.2 fun j u => by
    rcases e : blames U j ((w j).getD []) with _ | a
    · rfl
    · exact (((h₂ j).1 (List.mem_filter.1 u).1).2.2 (blames_one e).1).elim
  rw [ey]
  have few := hs.few
  refine ⟨⟨fun x => ?_, ?_, ?_, ⟨List.Subset.trans (List.filter_subset_self _) up, fun e u => ?_, List.Subset.trans (List.filter_subset_self _) up⟩, trivial⟩, ?_,
    (List.length_filterMap_le ..).trans (by omega), olds_nodup.filter _, nofun⟩
  rotate_right
  · have a : L₁.length ≤ 128 := h₁ ▸ (List.length_filter_le ..).trans few
    have b : L₂.length ≤ 128 := (nd₂.subperm fun j u => mem_olds.2 ((h₂ j).1 u).1).length_le.trans few
    simp only [List.nil_append, List.length_append, List.length_map]
    exact (add_le_add ((List.length_filter_le ..).trans a) ((List.length_filter_le ..).trans ((List.length_filter_le ..).trans b))).trans (by omega)
  · simp only [List.nil_append, ← List.map_append, List.mem_map, ByteBlame.sortMessages, List.mem_append, List.mem_filter, m₁, h₂, mem_olds,
      decide_eq_true_eq, blamed_eq hs.batch, h.parts]
    refine exists_congr fun j => and_congr_left fun _ => ?_
    rcases e : w j with _ | d
    · simp
    · simp only [Option.isSome_some, true_and, Option.getD_some, Option.mem_def, Option.some.injEq, exists_eq_left', Road.Fits]
      constructor
      · rintro (⟨⟨a, c⟩, c'⟩ | ⟨⟨⟨a, -⟩, c⟩, c'⟩)
        · exact ⟨a, c', fun u => by obtain ⟨p, u⟩ := Option.isSome_iff_exists.1 u; exact parts_ne_one u c⟩
        · exact ⟨a, c', by simp [c]⟩
      · rintro ⟨a, c, c'⟩
        by_cases one : d.length = 1
        · exact .inl ⟨⟨a, one⟩, c⟩
        · exact .inr ⟨⟨⟨a, one⟩, by simpa using c'⟩, c⟩
  · simp only [none₂, List.nil_append, List.append_nil, ByteBlame.sortMessages, h₁, List.filterMap_filter]
    refine rel_filterMap _ fun j u => ?_
    rcases e : w j with _ | d
    · simp
    · simp only [Option.bind_some, blamed_eq hs.batch, Option.getD_some]
      rcases e' : blames U j d with _ | a
      · simp
      · simp only [Option.isSome_some, (blames_one e').1, and_self, decide_true, if_true, Option.map_some]
        exact .some (paired_is ht (sub (mem_olds.1 u)) e')
  · simp only [List.nil_append, h₃, ByteBlame.sortMessages]
    refine congrArg _ (List.filter_congr fun j u => ?_)
    rcases e : w j with _ | d <;> simp [m₁, h₂, e, mem_olds.1 u]
  · obtain ⟨j, a, c⟩ := List.mem_filterMap.1 u
    obtain ⟨i', c', rfl⟩ := Option.map_eq_some_iff.1 c
    obtain ⟨d, -, c⟩ := Option.bind_eq_some_iff.1 c'
    rw [blamed_eq hs.batch] at c
    exact insert_subset (List.mem_toFinset.2 (up a)) (singleton_subset_iff.2 (List.mem_toFinset.2 (mem_olds.2 (blames_one c).2.1)))
theorem ended_mid {K : Kem} {out : Turn → Session G → Option O} {U s T N y c} {f : Told → Host G α} {q : ByteBlame.Coordinator G β}
    (h : Mid t U b s T N y) (u : Trk X log (f { y with silent := y.silent ++ (t.partyList.filter fun j => ¬ T j).map G.point }) q Q) :
    Trk X log (ended ofModel t i (Session.calls K out) s c >>= f) q Q := by
  have ow : s.owing = t.partyList.filter fun j => ¬ T j := by
    have fl := h.round
    rw [Session.owing, h.inquiry]
    rcases e : s.round with _ | F <;> rw [e] at fl <;> dsimp only
    · exact (List.filter_eq_nil_iff.2 fun j a => by simpa using fl j (mem_olds.1 a)).symm
    · rw [h.t']; exact List.filter_congr fun j _ => by simp [fl.2]
  simp only [ended, Session.calls, LawfulMonad.bind_assoc, h.inquiry]
  refine call_pure ?_
  simp only [Option.isSome_none, Bool.false_eq_true, if_false, pure_bind, Session.finding, h.inquiry, Option.elim_none, map_eq_pure_bind,
    LawfulMonad.bind_assoc, h.found, ow]
  exact call_pure u
end Lifted
open Refine.MoulinMajorityFull.Coordinator.Lifted

theorem step : Step := by
  intro G k X O α β out s b κ l T U i n v x opens c past log f g Q hs hU sub e wh st hw on ⟨j₀, a₀, _⟩ C y found whole
  have ht := Lifted.apart hs
  have ow : s.owing = l.task.partyList := by rw [Session.owing, hw.inquiry, hw.round, e]; simp [Round.owing, Round.new]
  rw [rounds, LawfulMonad.bind_assoc, st]
  refine call_pure ?_
  rw [LawfulMonad.bind_assoc, ow]
  refine trk_words rfl fun w at' log' hl => ?_
  dsimp only
  rw [if_neg (not_not.2 rfl), words_filter, words_filter]
  generalize h₁ : (l.task.partyList.filter _) = L₁
  generalize h₂ : (l.task.partyList.filter _) = L₂
  have nd₁ : L₁.Nodup := h₁ ▸ olds_nodup.filter _
  have nd₂ : L₂.Nodup := h₂ ▸ olds_nodup.filter _
  replace h₁ : L₁ = l.task.partyList.filter fun j => (w j).isSome ∧ ((w j).getD []).length = 1 :=
    h₁.symm.trans (List.filter_congr fun j _ => by simp)
  replace h₂ (j) : j ∈ L₂ ↔ j ∈ l.task.parties ∧ (w j).isSome ∧ ((w j).getD []).length ≠ 1 := by
    rw [← h₂, List.mem_filter, mem_olds]
    exact and_congr_right fun _ => by simp
  have m₁ (j) : j ∈ L₁ ↔ j ∈ l.task.parties ∧ (w j).isSome ∧ ((w j).getD []).length = 1 := by
    simp [h₁, mem_olds]
  simp only [LawfulMonad.bind_assoc]
  by_cases hy : (ByteBlame.sortMessages l w (Road.Fits l) U.partyList).Nonempty
  · have mid : Mid l.task U b s (fun _ => False) [] {} := ⟨e, hw.inquiry, by simp [hw.opened], hw.noted, hw.found, fun n => (n rfl).elim,
      by rw [hw.round, e]; exact ⟨rfl, fun j => by simp [Round.new]⟩, wh⟩
    refine feed_complaints k.K out (fun j => (w j).getD []) ht L₁ nd₁ (fun j u => ⟨((m₁ j).1 u).1, List.not_mem_nil⟩)
      (fun j _ => .inr (.inl id)) mid (.inl (by rw [hw.round]; rfl)) fun _ s₁ mid₁ => ?_
    refine feed_failing k.K out (fun j => (w j).getD []) ht L₂ nd₂ (fun j u => ?_) mid₁ ?_ fun log'' ys s₂ N hl' quiet mid₂ => ?_
    · obtain ⟨a, -, len⟩ := (h₂ j).1 u
      have : j ∉ L₁ := fun m => len ((m₁ j).1 m).2.2
      exact ⟨a, by simp [this], by simpa using this⟩
    · refine or_iff_not_imp_left.2 fun n => by_contra fun n' => ?_
      obtain rfl : L₁ = [] := by simpa using n
      have all (j) (a : j ∈ l.task.parties) : ∃ d, w j = some d ∧ complainedOf l j d U.partyList = none ∧ Road.Fits l j d := by
        have : j ∈ L₂ ∧ b.parts l.task j ((w j).getD []) ≠ none := by_contra fun z => n' ⟨j, a, by simp, fun m => by_contra fun u => z ⟨m, u⟩⟩
        obtain ⟨-, sm, len⟩ := (h₂ j).1 this.1
        obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 sm
        rw [e, Option.getD_some] at len this
        refine ⟨d, e, ?_, by rw [Road.Fits, ← on.parts]; exact Option.isSome_iff_ne_none.2 this.2⟩
        rw [blamed_eq hs.batch]
        exact Option.eq_none_iff_forall_ne_some.2 fun _ z => len (blames_one z).1
      revert hy
      simp only [Finding.Nonempty, ByteBlame.sortMessages, ne_eq, List.filter_eq_nil_iff, List.filterMap_eq_nil_iff, mem_olds]
      rintro (z | z | z | z)
      · exact z fun j a => by obtain ⟨d, e, -, u⟩ := all j a; intro z; simp only [decide_eq_true_eq] at z; obtain ⟨_, z, -, z'⟩ := z; rw [e] at z; cases z; exact z' u
      · exact z fun j a => by obtain ⟨d, e, u, -⟩ := all j a; simp [e, u]
      · exact z fun j a => by obtain ⟨d, e, -⟩ := all j a; simp [e]
      · cases z
    · dsimp only
      rw [quiet_onward quiet, st, map_eq_pure_bind, LawfulMonad.bind_assoc]
      simp only [pure_bind]
      exact ended_mid mid₂ (found w at' log'' _ (hl.trans hl') hy (told_is hs hU sub on L₁ L₂ h₁ h₂ nd₂ _ (List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl)))
  · have all (j) (a : j ∈ l.task.parties) := Road.taken_none hy a
    have fit (j) (a : j ∈ l.task.parties) : (w j).isSome ∧ parts l j ((w j).getD []) = some (wordsOf l w j) := by
      obtain ⟨d, e, -, u⟩ := all j a
      obtain ⟨p, u⟩ := Option.isSome_iff_exists.1 u
      simp [wordsOf, e, u]
    obtain rfl : L₁ = [] := List.eq_nil_iff_forall_not_mem.2 fun j u => by
      obtain ⟨a, -, z⟩ := (m₁ j).1 u
      exact parts_ne_one (fit j a).2 z
    replace h₂ (j) : j ∈ L₂ ↔ j ∈ l.task.parties :=
      (h₂ j).trans ⟨fun z => z.1, fun z => ⟨z, (fit j z).1, parts_ne_one (fit j z).2⟩⟩
    rw [List.map_nil, feed, pure_bind]
    dsimp only
    have es : s = { s with log := s.log, round := some (.new l.task b) } := by rw [← e, ← hw.round]
    rw [es]
    refine feed_landing k.K out (fun j => (w j).getD []) ht (b := b) (m := wordsOf l w) (fun _ _ => rfl) s e
      (fun j => j ∈ l.task.parties ∧ b.Awaits l.task j) L₂ (List.ne_nil_of_mem ((h₂ j₀).2 a₀)) nd₂ (fun j u => ?_) rfl
      (fun j a u => (u ((h₂ j).2 a)).elim) ?_ fun log'' F lg hl' hb hm hn => ?_
    · have a := (h₂ j).1 u
      exact ⟨a, and_iff_right a, rfl, (on.parts _ _).trans (fit j a).2⟩
    · cases s.log with
      | none => exact .none
      | some L => exact .some (part_none (fun j z => z.2 ((h₂ j).2 z.1.1)) L)
    · let F' : Round G := { F with got := fun j => some (wordsOf l w j) }
      rw [← land_congr hs.batch (s := { s with log := lg, round := none }) e (F := F) (F' := F') rfl (hb ▸ on.fields)
        fun j a => (hm j a).symm]
      refine whole w at' log'' F' lg (hl.trans hl') hy hb rfl ?_
      generalize s.log = o at hn
      cases hn with
      | none => exact .none
      | some z => obtain ⟨d, z, z'⟩ := z; exact .some ⟨d, fun j a aw => z j ⟨a, aw⟩, by convert z'⟩
end Refine.MoulinMajorityFull.Coordinator
