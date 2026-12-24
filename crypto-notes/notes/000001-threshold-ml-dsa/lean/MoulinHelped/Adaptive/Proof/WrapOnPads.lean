import MoulinHelped.Adaptive.Proof.WrapOnSign
/-! # Pads and marks in a round of four -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {s s' x y : State G} {l : Pads G} {u : FastState G} {a a' b : OnlineRun G} {c c' : ℕ} {d : Transcript G} {π π' : Table G} {j : Party G}
  {f : Outgoing G OutputShares} {k : Broadcast G → (Party G → Vals) → PostCommit G Unit} {v m : Vals}

/-! ## Pads -/
theorem pad_congr {H : Finset (Party G)} (e : j ∈ H → ∀ i ∈ H.erase j, π' j i = π j i ∧ π' i j = π i j) : padAmong π' H j = padAmong π H j := by
  unfold padAmong padOver
  split_ifs with h
  · exact sum_congr rfl fun i hi => by simp only [(e h i hi).1, (e h i hi).2]
  · rfl
theorem outer_merge : outer C F d (merge C π π') j = outer C F d π j := pad_congr fun _ i hi => by
  have : i ∈ C := (mem_inter.1 (mem_sdiff.1 ((mem_insert.1 (mem_of_mem_erase hi)).resolve_left (ne_of_mem_erase hi))).1).2
  simp only [merge, this, or_true, true_or, if_true, and_self]
theorem inner_merge : inner C d (merge C π π') = inner C d π' := funext fun j => pad_congr fun hj i hi => by
  simp only [merge, (mem_sdiff.1 hj).2, (mem_sdiff.1 (mem_of_mem_erase hi)).2, or_self, if_false, and_self]
theorem pad_mine {H : Finset (Party G)} (hj : j ∈ C) : padAmong (merge C π π') H j = padAmong π H j := pad_congr fun _ i _ => by
  simp only [merge, hj, or_true, true_or, if_true, and_self]
theorem pad_split (sub : F ⊆ C) (hj : j ∈ d.task.signers) (out : j ∉ C) : padAmong π (d.task.signers \ F) j - outer C F d π j = inner C d π j := by
  have hF : j ∉ F := fun h => out (sub h)
  unfold outer inner padAmong padOver
  rw [if_pos (mem_sdiff.2 ⟨hj, hF⟩), if_pos (mem_insert_self _ _), if_pos (mem_sdiff.2 ⟨hj, out⟩), sub_eq_iff_eq_add, ← sum_union]
  · congr 1
    ext i
    simp only [mem_erase, mem_sdiff, mem_union, mem_insert, mem_inter]
    have := @sub i
    tauto
  · refine disjoint_left.2 fun i h1 h2 => (mem_sdiff.1 (mem_of_mem_erase h1)).2 ?_
    exact (mem_inter.1 (mem_sdiff.1 ((mem_insert.1 (mem_of_mem_erase h2)).resolve_left (ne_of_mem_erase h2))).1).2
theorem merge_merge : merge C (merge C π π') 0 = merge C π 0 := funext₂ fun a b => by simp only [merge]; split_ifs <;> rfl
theorem veilL_relink : veilL C (relink C l d π) = veilL C l := by
  simp only [veilL, relink, List.map_map]
  refine List.map_congr_left fun y _ => ?_
  simp only [comp]
  split_ifs
  · exact congrArg _ merge_merge
  · rfl
theorem lookup_map {β γ : Type} (φ : Transcript G → β → γ) (l : List (Transcript G × β)) :
    (l.map fun y => (y.1, φ y.1 y.2)).lookup d = (l.lookup d).map (φ d) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨J, T⟩ := y
    by_cases e : d = J
    · subst e; simp only [List.map_cons, List.lookup_cons_self, Option.map_some]
    · simp only [List.map_cons, List.lookup_cons, beq_false_of_ne e, ih]
theorem lookup_veilL : (veilL C l).lookup d = (l.lookup d).map (veilT C) := lookup_map (fun _ => veilT C) l
theorem lookup_relink (d' : Transcript G) : (relink C l d π).lookup d' = (l.lookup d').map fun T => if d' = d then merge C T π else T := by
  rw [← lookup_map (fun J T => if J = d then merge C T π else T) l, relink]
  congr 1
  exact List.map_congr_left fun y _ => by split_ifs <;> rfl

/-! ## Numbers of runs -/
theorem num_lt (hc : s.runs[c]? = some a) (ha : a.party ∉ C) (h : c < c') : num C s c < num C s c' := by
  have : (s.runs.take (c + 1)).countP (·.party ∉ C) = num C s c + 1 := by
    rw [List.take_add_one, hc, List.countP_append]; simp [num, ha]
  have le : (s.runs.take (c + 1)).countP (·.party ∉ C) ≤ num C s c' := (List.take_prefix_take_left h).sublist.countP_le
  omega
theorem num_inj (hc : s.runs[c]? = some a) (ha : a.party ∉ C) (hc' : s.runs[c']? = some b) (hb : b.party ∉ C) (e : num C s c = num C s c') : c = c' := by
  rcases lt_trichotomy c c' with h | h | h
  exacts [absurd e (num_lt hc ha h).ne, h, absurd e (num_lt hc' hb h).ne']
theorem num_bound (hc : s.runs[c]? = some a) (ha : a.party ∉ C) : num C s c < s.runs.countP (·.party ∉ C) := by
  have := num_lt hc ha (List.getElem?_eq_some_iff.1 hc).1
  rwa [num.eq_1 C s s.runs.length, List.take_length] at this
theorem lookup_drop {β : Type} (w : List (ℕ × β)) : (w.filter (·.1 ≠ c)).lookup c' = if c' = c then none else w.lookup c' := by
  induction w with
  | nil => simp
  | cons y w ih =>
    obtain ⟨n, b⟩ := y
    by_cases e : n = c
    · subst e
      rw [List.filter_cons_of_neg (by simp), ih]
      split_ifs with e'
      · rfl
      · simp only [List.lookup_cons, beq_false_of_ne e']
    · by_cases e' : c' = n
      · subst e'; simp [e]
      · simp_all [List.lookup_cons, beq_false_of_ne]

/-! ## The state of sessions of four rounds -/
/-- The wait of run c is taken. -/
theorem Sides.onward (h : Sides K C s l u) (hc : s.runs[c]? = some a) (r : Broadcast G) :
    Sides K C (s.onward c a r) l { u with waits := if a.party ∈ C then u.waits else u.waits.filter (·.1 ≠ num C s c) } := by
  have ps : (s.onward c a r).runs.map (·.party) = s.runs.map (·.party) := parties_set (b := a.on r) hc rfl
  refine ⟨h.marks, fun n b hb o => ?_, fun y hy => ?_, fun y hy => ?_, h.linked, h.pads⟩
  · rw [num_parties ps]
    show List.lookup _ (if _ then _ else _) = List.lookup n (List.filter _ _)
    rw [lookup_drop]
    by_cases e : n = c
    · subst e
      obtain rfl : a.on r = b := Option.some.inj ((get_put hc _).symm.trans hb)
      rw [if_neg (show a.party ∉ C from o), lookup_drop, if_pos rfl, if_pos rfl]
    · have hb' : s.runs[n]? = some b := (List.getElem?_set_ne (Ne.symm e)).symm.trans hb
      rw [if_neg e, ← h.waits n b hb' o]
      split_ifs with ha
      · rfl
      · rw [lookup_drop, if_neg fun q => e (num_inj hb' o hc ha q)]
  · have := congrArg (List.countP (· ∉ C)) ps
    rw [List.countP_map, List.countP_map] at this
    refine lt_of_lt_of_eq (h.bound y ?_) this.symm
    dsimp only at hy
    split_ifs at hy
    exacts [hy, List.mem_of_mem_filter hy]
  · obtain ⟨hy, e⟩ := List.mem_filter.1 hy
    obtain ⟨x, hx, q⟩ := h.idle y hy
    exact ⟨x, (List.getElem?_set_ne (Ne.symm (of_decide_eq_true e))).trans hx, q⟩
/-- Run c sends and waits. -/
theorem Sides.flew (h : Sides K C s l u) (hc : s.runs[c]? = some a) (idle : a.wait = none ∧ a.result = none ∧ a.party ∈ a.transcript.task.signers) :
    Sides K C (s.flew c a f k v).2 l { u with waits := if a.party ∈ C then u.waits else (num C s c, k) :: u.waits } := by
  have ps : (s.flew c a f k v).2.runs.map (·.party) = s.runs.map (·.party) := parties_set (b := { a with log := (f, { sum := v }) :: a.log }) hc rfl
  refine ⟨h.marks, fun n b hb o => ?_, fun y hy => ?_, fun y hy => ?_, h.linked, h.pads⟩
  · rw [num_parties ps]
    show List.lookup _ (if _ then _ else _) = List.lookup n (_ :: _)
    by_cases e : n = c
    · subst e
      obtain rfl := Option.some.inj ((get_put hc _).symm.trans hb)
      rw [if_neg (show a.party ∉ C from o), List.lookup_cons_self, List.lookup_cons_self]
    · have hb' : s.runs[n]? = some b := (List.getElem?_set_ne (Ne.symm e)).symm.trans hb
      simp only [List.lookup_cons, beq_false_of_ne e, ← h.waits n b hb' o]
      split_ifs with ha
      · rfl
      · simp only [List.lookup_cons, beq_false_of_ne fun q => e (num_inj hb' o hc ha q)]
  · have := congrArg (List.countP (· ∉ C)) ps
    rw [List.countP_map, List.countP_map] at this
    refine lt_of_lt_of_eq ?_ this.symm
    dsimp only at hy
    split_ifs at hy with ha
    · exact h.bound y hy
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [num_bound hc ha, h.bound y hy]
  · by_cases e : y.1 = c
    · exact ⟨{ a with log := (f, { sum := v }) :: a.log }, by rw [e]; exact get_put hc _, idle⟩
    · obtain ⟨x, hx, q⟩ := h.idle y ((List.mem_cons.1 hy).resolve_left fun q => e (by rw [q]))
      exact ⟨x, (List.getElem?_set_ne (Ne.symm e)).trans hx, q⟩
/-- Other streams on transcripts that are not used. -/
theorem Sides.links {l' : Pads G} (h : Sides K C s l u) (e : ∀ d, Used C s d → l'.lookup d = l.lookup d) : Sides K C s l' u :=
  ⟨h.marks, h.waits, h.bound, h.idle, fun d hd => e d hd ▸ h.linked d hd, fun k d => (h.pads k d).trans (if_ctx_congr Iff.rfl (fun hd => by rw [e d hd]) fun _ => rfl)⟩
theorem Sides.formed_in (h : Sides K C s l u) (ha : a.party ∈ C) : Sides K C (s.formed a f m).2 l u := by
  have us (d) : Used C (s.formed a f m).2 d ↔ Used C s d := by simp [Used, State.formed, ha]
  exact ⟨by simpa [State.formed, ha] using h.marks, h.waits, h.bound, h.idle, fun d hd => h.linked d ((us d).1 hd),
    fun k d => (h.pads k d).trans (if_congr (us d).symm rfl rfl)⟩
theorem Sides.formed_out (h : Sides K C s l u) (ha : a.party ∉ C) (hl : l.lookup a.transcript = some π) {V : Party G → Vals}
    (hV : K.keeps → V = inner C a.transcript π) : Sides K C (s.formed a f m).2 l
      { u with pads := if K.keeps then (a.transcript, V) :: u.pads else u.pads, marks := ((a.party, a.transcript), m) :: u.marks } := by
  have us (d) : Used C (s.formed a f m).2 d ↔ a.transcript = d ∨ Used C s d := by simp [Used, State.formed, ha]
  refine ⟨by simpa [State.formed, ha] using h.marks, h.waits, h.bound, h.idle, fun d hd => ?_, fun k d => ?_⟩
  · rcases (us d).1 hd with rfl | hd
    exacts [by rw [hl]; rfl, h.linked d hd]
  · dsimp only
    rw [if_pos k]
    by_cases e : d = a.transcript
    · subst e
      rw [List.lookup_cons_self, if_pos ((us _).2 (.inl rfl)), hl, hV k]; rfl
    · simp only [List.lookup_cons, beq_false_of_ne e]
      exact (h.pads k d).trans (if_congr ((us d).trans (or_iff_right (Ne.symm e))).symm rfl rfl)
theorem lookup_mark {β : Type} (q : Party G → Bool) (hj : q j) (w : List ((Party G × Transcript G) × β)) :
    (w.filter fun y => q y.1.1).lookup (j, d) = w.lookup (j, d) := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    obtain ⟨n, b⟩ := y
    by_cases e : (j, d) = n
    · subst e; simp [hj]
    · rw [List.filter_cons]
      split_ifs <;> simp only [List.lookup_cons, beq_false_of_ne e, ih]
theorem last_out (h : s'.fast.marks = s.fast.marks.filter (·.1.1 ∉ C)) (ha : a.party ∉ C) : s'.last a = s.last a := by
  rw [State.last, h, lookup_mark (fun j => decide (j ∉ C)) (by simpa using ha)]; rfl

/-! ## The blank state -/
theorem last_veil (e : veilS C x = veilS C y) (ha : a.party ∈ C) : x.last a = y.last a := by
  have one (s : State G) : (veilS C s).last a = s.last a := by
    rw [State.last, veilS, lookup_mark (fun j => decide (j ∈ C)) (by simpa using ha)]; rfl
  rw [← one, e, one]
theorem veil_flew : veilS C (s.flew c a f k v).2 = ((veilS C s).flew c (veilO C a) f k v).2 := by
  simp only [veilS, State.flew, List.map_set]
  congr 2
  unfold veilO; split_ifs <;> rfl
theorem flew_veil (e : veilS C x = veilS C y) (ea : veilO C a' = veilO C a) : veilS C (x.flew c a' f k v).2 = veilS C (y.flew c a f k v).2 := by
  rw [veil_flew, veil_flew, e, ea]
theorem formed_out (ha : a.party ∉ C) : veilS C (s.formed a f m).2 = veilS C s := by simp [veilS, State.formed, ha]
theorem formed_in (ha : a.party ∈ C) : veilS C (s.formed a f m).2 = ((veilS C s).formed a f m).2 := by simp [veilS, State.formed, ha]
theorem called_veil {β : Type} {p : PostCommit G β} : veilS C ((veilS C s).called g (veilO C a) p) = veilS C (s.called g a p) := by
  obtain ⟨o, ho⟩ := veilO_form (C := C) (b := a)
  have own := called_own (g := g) (a := a) (p := p) o
  rw [← ho] at own
  have idem := veilS_idem (C := C) (s := s)
  rw [called_form (veilS C s), called_form s]
  simp only [veilS, State.mk.injEq, List.map_append, own.1, own.2.1] at idem ⊢
  simp only [idem, and_true, true_and]
  congr 1
  by_cases hC : a.party ∈ C
  · rw [veilO, if_pos hC]
  · have f (b : OnlineRun G) (hb : b.party = a.party) : (none'.called g b p).stored.map (fun y => (y.1, y.2.1, if y.1 ∈ C then y.2.2 else 0)) =
        ((none'.called g b p).stored.map fun y => (y.1, y.2.1)).map fun y => (y.1, y.2, (0 : Vals)) := by
      rw [List.map_map]
      exact List.map_congr_left fun y hy => by simp [called_party y hy, hb, hC]
    rw [f _ veilO_who, f a rfl, own.2.2]
end MoulinHelped.Adaptive.Wrap
