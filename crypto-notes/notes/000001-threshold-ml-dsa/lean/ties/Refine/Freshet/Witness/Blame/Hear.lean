import Refine.Freshet.Statement.Prepare.Blame
import Refine.Freshet.Witness.Honest.Shows
import Refine.Freshet.Witness.Honest.Checks
import Refine.Freshet.Proof.Prepare.Checks.Take
/-! # The hearing of complaints -/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Common Rust Spec Classical Honest
open Refine.RangeKeys.Spec (cut)
variable {O : Oracles} {g : Group} {c x z : Checking} {i l : ℕ}

theorem set_nil {α : Type} (L : List (List α)) (i k : ℕ) : (L.set i [])[k]! = if k = i then [] else L[k]! := by
  by_cases h : i < L.length
  · exact Check.set_get L k [] h
  · rw [List.set_eq_of_length_le (by omega)]
    split
    · exact getElem!_neg L k (by omega)
    · rfl
theorem mem_note {L : List ℕ} {p : ℕ} : p ∈ note L l ↔ p ∈ L ∨ p = l := by
  unfold note
  split
  · exact ⟨.inl, fun h => h.elim id (· ▸ ‹_›)⟩
  · simp
theorem note_nodup {L : List ℕ} (h : L.Nodup) : (note L l).Nodup := by
  unfold note
  split
  · exact h
  · exact List.nodup_append.2 ⟨h, List.nodup_singleton _, fun a ha b hb e => ‹l ∉ L› (List.mem_singleton.1 hb ▸ e ▸ ha)⟩
theorem mem_notes {S L : List ℕ} {p : ℕ} : p ∈ S.foldl note L ↔ p ∈ L ∨ p ∈ S := by
  induction S generalizing L with
  | nil => simp
  | cons a S ih => rw [List.foldl_cons, ih, mem_note, List.mem_cons, or_assoc]

/-- z is c with some dealings dropped. -/
structure Thins (c z : Checking) : Prop where
  (shape : z.shape = c.shape) (sid : z.sid = c.sid) (lives : z.lives = c.lives) (keys : z.keys = c.keys)
  fronts : ∀ k : ℕ, z.fronts[k]! ≠ [] → z.fronts[k]! = c.fronts[k]! ∧ z.backs[k]! = c.backs[k]!
theorem Thins.refl (c : Checking) : Thins c c := ⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
theorem Thins.trans (a : Thins c x) (b : Thins x z) : Thins c z :=
  ⟨b.shape.trans a.shape, b.sid.trans a.sid, b.lives.trans a.lives, b.keys.trans a.keys, fun k h =>
    have e := b.fronts k h; have e' := a.fronts k (e.1 ▸ h); ⟨e.1.trans e'.1, e.2.trans e'.2⟩⟩
theorem out_front (c : Checking) (i k : ℕ) : (c.leaveOut i).fronts[k]! = if k = i - 1 then [] else c.fronts[k]! := set_nil ..
theorem thins_out (c : Checking) (N : List ℕ) (i : ℕ) : Thins c ({ c with named := N }.leaveOut i) := ⟨rfl, rfl, rfl, rfl, fun k h => by
  have n : k ≠ i - 1 := fun e => h ((out_front ..).trans (if_pos e))
  exact ⟨(out_front ..).trans (if_neg n), (set_nil ..).trans (if_neg n)⟩⟩
theorem Thins.empty (h : Thins c z) {k : ℕ} (e : c.fronts[k]! = []) : z.fronts[k]! = [] :=
  by_contra fun n => n ((h.fronts k n).1.trans e)
theorem Thins.convicts (h : Thins c z) (e : z.fronts[i - 1]! = c.fronts[i - 1]!) {seed pc : Bytes} :
    z.Convicts O g i l seed pc ↔ c.Convicts O g i l seed pc := by
  simp only [Checking.Convicts, Checking.Fits, Checking.Joined, h.shape, h.sid, h.keys, e]
theorem out_ok (h : c.Ok g) {N : List ℕ} (hN : N.Nodup) (i : ℕ) : ({ c with named := N }.leaveOut i).Ok g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := h
  refine ⟨h1, h2, h3, h4, by simpa [Checking.leaveOut] using h5, by simpa [Checking.leaveOut] using h6, hN, fun k hk => ?_⟩
  obtain ⟨a, b⟩ := (thins_out c N i).fronts k hk
  rw [a, b]
  exact h8 k (a ▸ hk)

theorem hear_thins (C : List ℕ) (rest : Bytes) (x : Checking) : Thins x (hear O g l C rest x) ∧
    (x.Ok g → (hear O g l C rest x).Ok g) ∧ x.named ⊆ (hear O g l C rest x).named := by
  induction C generalizing rest x with
  | nil => exact ⟨.refl x, id, fun _ h => h⟩
  | cons j C ih =>
    rw [hear]
    split_ifs
    · exact ih ..
    · exact ⟨(thins_out x _ j).trans (ih ..).1, fun h => (ih ..).2.1 (out_ok h (note_nodup h.2.2.2.2.2.2.1) j),
        fun p h => (ih ..).2.2 (mem_note.2 (.inl h))⟩
    · exact ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
        ⟨h1, h2, h3, h4, h5, h6, note_nodup h7, h8⟩, fun p h => mem_note.2 (.inl h)⟩
/-- No dealing is taken at place k any more: one is held, or the dealer was left out. -/
def Shut (c : Checking) (k : ℕ) : Prop := c.fronts[k]! ≠ [] ∨ c.out[k]! = true
theorem out_marks (h : c.Ok g) (N : List ℕ) {k : ℕ} (hk : k < g.s.n) :
    ({ c with named := N }.leaveOut i).out[k]! = if k = i - 1 then true else c.out[k]! := by
  by_cases a : i - 1 < c.out.length
  · exact Check.set_get _ k true a
  · rw [if_neg (by have := h.2.2.2.2.2.1.2; omega)]
    exact congrArg (·[k]!) (List.set_eq_of_length_le (Nat.le_of_not_lt a))
theorem out_shut (h : c.Ok g) (N : List ℕ) (i : ℕ) {k : ℕ} (hk : k < g.s.n) (s : Shut c k) : Shut ({ c with named := N }.leaveOut i) k := by
  rw [Shut, out_front, out_marks h N hk]
  split
  exacts [.inr rfl, s]
theorem hear_shut (C : List ℕ) (rest : Bytes) {x : Checking} (h : x.Ok g) {k : ℕ} (hk : k < g.s.n) (s : Shut x k) :
    Shut (hear O g l C rest x) k := by
  induction C generalizing rest x with
  | nil => exact s
  | cons j C ih =>
    rw [hear]
    split_ifs
    exacts [ih _ h s, ih _ (out_ok h (note_nodup h.2.2.2.2.2.2.1) j) (out_shut h _ j hk s), s]
/-- The dealer i keeps its front, and only l may be named in its place. -/
def Kept (i l : ℕ) (x z : Checking) : Prop := z.fronts[i - 1]! = x.fronts[i - 1]! ∧ (i ∈ z.named → i ∈ x.named ∨ i = l)
theorem out_other {j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (n : j ≠ i) (N : List ℕ) :
    ({ x with named := N }.leaveOut j).fronts[i - 1]! = x.fronts[i - 1]! := (out_front ..).trans (if_neg (by omega))
theorem hear_keeps {C : List ℕ} (hC : ∀ j ∈ C, 1 ≤ j) (hi : 1 ≤ i) {rest : Bytes}
    (h : ∀ seed pc, seed ++ pc <:+: rest → ¬ x.Convicts O g i l seed pc) : Kept i l x (hear O g l C rest x) := by
  induction C generalizing rest x with
  | nil => exact ⟨rfl, .inl⟩
  | cons j C ih =>
    have hC' := fun k hk => hC k (List.mem_cons_of_mem _ hk)
    have later {y : Checking} (t : Thins x y) (e : y.fronts[i - 1]! = x.fronts[i - 1]!) (m : ℕ) := ih (x := y) (rest := rest.drop m) hC'
      fun seed pc s => (t.convicts e).not.2 (h seed pc (s.trans (List.drop_suffix ..).isInfix))
    rw [hear]
    split_ifs with c1 c2
    · exact later (.refl x) rfl _
    · have n : j ≠ i := fun e => h _ _ (by rw [cut, ← List.take_add]; exact (List.take_prefix ..).isInfix) (e ▸ c2)
      have e := out_other (x := x) hi (hC j List.mem_cons_self) n (note x.named j)
      have := later (thins_out x _ j) e (64 + x.shape.parcelLen g j l)
      exact ⟨this.1.trans e, fun m => (this.2 m).imp_left fun m => (mem_note.1 m).resolve_right n.symm⟩
    · exact ⟨rfl, mem_note.1⟩

section
variable {seed pc : ℕ → Bytes} {C : List ℕ}
theorem hear_cons {j : ℕ} (h : (seed j).length = 64 ∧ (pc j).length = x.shape.parcelLen g j l) :
    hear O g l (j :: C) ((j :: C).flatMap fun i => seed i ++ pc i) x =
      if x.fronts[j - 1]! = [] then hear O g l C (C.flatMap fun i => seed i ++ pc i) x
      else if x.Convicts O g j l (seed j) (pc j) then
        hear O g l C (C.flatMap fun i => seed i ++ pc i) ({ x with named := note x.named j }.leaveOut j)
      else { x with named := note x.named l } := by
  rw [hear, List.flatMap_cons, List.drop_left' (by rw [List.length_append, h.1, h.2]),
    Refine.RangeKeys.Bridge.cut_append _ _ _ h.1 h.2, List.append_assoc, List.take_left' h.1]
theorem hear_lie (hC : ∀ j ∈ C, 1 ≤ j) (len : ∀ j ∈ C, (seed j).length = 64 ∧ (pc j).length = x.shape.parcelLen g j l)
    (hi : i ∈ C) (ne : x.fronts[i - 1]! ≠ []) (h : ¬ x.Convicts O g i l (seed i) (pc i)) :
    let z := hear O g l C (C.flatMap fun i => seed i ++ pc i) x; l ∈ z.named ∧ Kept i l x z := by
  induction C generalizing x with
  | nil => cases hi
  | cons j C ih =>
    have stop : l ∈ note x.named l ∧ Kept i l x { x with named := note x.named l } := ⟨mem_note.2 (.inr rfl), rfl, mem_note.1⟩
    rw [hear_cons (len j List.mem_cons_self)]
    by_cases n : j = i
    · rw [n, if_neg ne, if_neg h]; exact stop
    have later (N : List ℕ) := out_other (x := x) (hC i hi) (hC j List.mem_cons_self) n N
    have next (N : List ℕ) := ih (x := { x with named := N }.leaveOut j) (fun k hk => hC k (List.mem_cons_of_mem _ hk))
      (fun k hk => by rw [(thins_out x N j).shape]; exact len k (List.mem_cons_of_mem _ hk))
      ((List.mem_cons.1 hi).resolve_left (Ne.symm n)) ((later N).trans_ne ne)
      (((thins_out x N j).convicts (later N)).not.2 h)
    split_ifs
    · exact ih (fun k hk => hC k (List.mem_cons_of_mem _ hk)) (fun k hk => len k (List.mem_cons_of_mem _ hk))
        ((List.mem_cons.1 hi).resolve_left (Ne.symm n)) ne h
    · obtain ⟨a, b, c⟩ := next (note x.named j)
      exact ⟨a, b.trans (later _), fun m => (c m).imp_left fun m => (mem_note.1 m).resolve_right (Ne.symm n)⟩
    · exact stop
theorem hear_true (hC : ∀ j ∈ C, 1 ≤ j) (nd : C.Nodup) (len : ∀ j ∈ C, (seed j).length = 64 ∧ (pc j).length = x.shape.parcelLen g j l)
    (h : ∀ j ∈ C, x.fronts[j - 1]! ≠ [] → x.Convicts O g j l (seed j) (pc j)) :
    let z := hear O g l C (C.flatMap fun i => seed i ++ pc i) x
    (∀ i, 1 ≤ i → z.fronts[i - 1]! = if i ∈ C then [] else x.fronts[i - 1]!) ∧
      ∀ p, p ∈ z.named ↔ p ∈ x.named ∨ p ∈ C ∧ x.fronts[p - 1]! ≠ [] := by
  induction C generalizing x with
  | nil => simp [hear]
  | cons j C ih =>
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    have hj := hC j List.mem_cons_self
    have later (N : List ℕ) {k : ℕ} (hk : k ∈ C) :=
      out_other (x := x) (hC k (List.mem_cons_of_mem _ hk)) hj (fun e => nj (e ▸ hk)) N
    have next (N : List ℕ) := ih (x := { x with named := N }.leaveOut j) (fun k hk => hC k (List.mem_cons_of_mem _ hk)) nd
      (fun k hk => by rw [(thins_out x N j).shape]; exact len k (List.mem_cons_of_mem _ hk)) fun k hk ne =>
        ((thins_out x N j).convicts (later N hk)).2 (h k (List.mem_cons_of_mem _ hk) ((later N hk).symm.trans_ne ne))
    have fronts (N : List ℕ) (i : ℕ) (hi : 1 ≤ i) : (if i ∈ C then [] else ({ x with named := N }.leaveOut j).fronts[i - 1]!) =
        if i ∈ j :: C then [] else x.fronts[i - 1]! := by
      rw [out_front]
      by_cases a : i = j
      · simp [a]
      · simp [a, show i - 1 ≠ j - 1 by omega]
    have names (N : List ℕ) (p : ℕ) : (p ∈ C ∧ ({ x with named := N }.leaveOut j).fronts[p - 1]! ≠ []) ↔ p ∈ C ∧ x.fronts[p - 1]! ≠ [] :=
      and_congr_right fun hp => by rw [later N hp]
    rw [hear_cons (len j List.mem_cons_self)]
    by_cases c1 : x.fronts[j - 1]! = []
    · rw [if_pos c1]
      obtain ⟨a, b⟩ := ih (x := x) (fun k hk => hC k (List.mem_cons_of_mem _ hk)) nd (fun k hk => len k (List.mem_cons_of_mem _ hk))
        fun k hk => h k (List.mem_cons_of_mem _ hk)
      refine ⟨fun i hi => (a i hi).trans ?_, fun p => (b p).trans (or_congr_right ?_)⟩
      · by_cases e : i = j
        · simp [e, c1]
        · simp [e]
      exact ⟨fun m => ⟨List.mem_cons_of_mem _ m.1, m.2⟩, fun m => ⟨(List.mem_cons.1 m.1).resolve_left fun e => m.2 (e ▸ c1), m.2⟩⟩
    · rw [if_neg c1, if_pos (h j List.mem_cons_self c1)]
      obtain ⟨a, b⟩ := next (note x.named j)
      refine ⟨fun i hi => (a i hi).trans (fronts _ i hi), fun p => (b p).trans ?_⟩
      show (p ∈ note x.named j ∨ _) ↔ _
      rw [names, mem_note, List.mem_cons, or_and_right, or_assoc]
      exact or_congr_right (or_congr_left ⟨fun e => ⟨e, e ▸ c1⟩, And.left⟩)
end

theorem judge_thins (c : Checking) (l : ℕ) (b : Bytes) : Thins c (c.judge O g l b) ∧ (c.Ok g → (c.judge O g l b).Ok g) := by
  unfold Checking.judge
  dsimp only
  split
  · exact ⟨(hear_thins ..).1, (hear_thins ..).2.1⟩
  · exact ⟨.refl c, id⟩
theorem judge_shut (h : c.Ok g) (l : ℕ) (b : Bytes) {k : ℕ} (hk : k < g.s.n) (s : Shut c k) : Shut (c.judge O g l b) k := by
  unfold Checking.judge
  dsimp only
  split
  exacts [hear_shut _ _ h hk s, s]
theorem judge_keeps (hi : 1 ≤ i) {b : Bytes} (h : ∀ seed pc, seed ++ pc <:+: b → ¬ c.Convicts O g i l seed pc) :
    Kept i l c (c.judge O g l b) := by
  unfold Checking.judge
  dsimp only
  split
  · exact hear_keeps (fun j hj => (mem_parties.1 (List.mem_of_mem_filter hj)).1) hi fun seed pc s =>
      h seed pc (s.trans (List.drop_suffix ..).isInfix)
  · exact ⟨rfl, .inl⟩
/-- A reply in its form is heard. -/
theorem judge_reply {v : Bytes} {seed pc : ℕ → Bytes} (hl : l ∈ g.s.parties) (j : c.Joined l) (hv : v.length = g.s.n)
    (len : ∀ i ∈ g.s.parties, v[i - 1]! = (2 : Fin 256) → (seed i).length = 64 ∧ (pc i).length = c.shape.parcelLen g i l) :
    let C := g.s.parties.filter (v[· - 1]! = (2 : Fin 256))
    c.judge O g l (reply g v seed pc) = hear O g l C (C.flatMap fun i => seed i ++ pc i) c := by
  intro C
  have e : (g.s.parties.filter fun i => (reply g v seed pc)[i - 1]! = (2 : Fin 256)) = C := List.filter_congr fun i hi => by
    have := mem_parties.1 hi
    rw [reply, Refine.RangeKeys.append_get!, if_pos (by omega)]
  have n : (reply g v seed pc).length = g.s.n + (C.map fun i => 64 + c.shape.parcelLen g i l).sum := by
    rw [reply, List.length_append, hv, List.length_flatMap]
    refine congrArg (_ + List.sum ·) (List.map_congr_left fun i hi => ?_)
    obtain ⟨a, b⟩ := len i (List.mem_of_mem_filter hi) (of_decide_eq_true (List.mem_filter.1 hi).2)
    rw [List.length_append, a, b]
  unfold Checking.judge
  dsimp only
  rw [e, if_pos ⟨hl, j, n⟩, reply, List.drop_left' hv]

theorem count_dealers {salt k} (e : z.count O g salt = .ok k) : k.1.dealers = g.s.parties.filter fun p => z.fronts[p - 1]! ≠ [] := by
  unfold Checking.count at e
  dsimp only at e
  split at e <;> cases e
  rfl
theorem barred (hi : i ∈ g.s.parties) (ok : z.Ok g) (a : z.fronts[i - 1]! = []) (s : z.out[i - 1]! = true) : Barred O g z i := by
  have lt : i - 1 < g.s.n := by have := mem_parties.1 hi; omega
  intro L salt k e m
  have t : ∀ z : Checking, z.Ok g → z.fronts[i - 1]! = [] → Shut z (i - 1) → (L.foldl (later O g) z).fronts[i - 1]! = [] := by
    clear e
    induction L with
    | nil => exact fun _ _ a _ => a
    | cons r L ih =>
      intro z ok a s
      obtain ⟨j, _ | ⟨u, _ | v⟩⟩ := r
      · exact ih _ (out_ok ok ok.2.2.2.2.2.2.1 j) ((thins_out z z.named j).empty a) (out_shut ok z.named j lt s)
      · exact ih _ ((judge_thins z j u).2 ok) ((judge_thins z j u).1.empty a) (judge_shut ok j u lt s)
      rw [List.foldl_cons, later, Checking.take]
      split
      swap
      · exact ih _ ok a s
      obtain ⟨hj, -, ⟨-, free⟩, l1, l2, -⟩ := ‹_ ∧ _›
      have := mem_parties.1 hj
      have marked := s.resolve_left (not_not.2 a)
      have n : i - 1 ≠ j - 1 := fun e => Bool.false_ne_true (free.symm.trans (e ▸ marked))
      exact ih _ (Check.put_ok ok (by omega) fun _ => ⟨l1, l2⟩)
        (((Check.set_get _ _ _ (by have := ok.2.2.2.2.1; omega)).trans (if_neg n)).trans a) (.inr marked)
  rw [count_dealers e] at m
  exact of_decide_eq_true (List.mem_filter.1 m).2 (t _ ok a (.inr s))
theorem hear_marks (C : List ℕ) (rest : Bytes) {x : Checking} (h : x.Ok g) {k : ℕ} (hk : k < g.s.n) : let z := hear O g l C rest x
    z.out[k]! = true ↔ x.out[k]! = true ∨ x.fronts[k]! ≠ [] ∧ z.fronts[k]! = [] := by
  induction C generalizing rest x with
  | nil => exact (or_iff_left fun c => c.1 c.2).symm
  | cons j C ih =>
    rw [hear]
    split_ifs with c1 c2
    · exact ih _ h
    · have := ih (rest.drop (64 + x.shape.parcelLen g j l)) (out_ok h (note_nodup (l := j) h.2.2.2.2.2.2.1) j)
      dsimp only at this ⊢
      rw [this, out_marks h _ hk, out_front]
      split
      · subst k
        exact iff_of_true (.inl rfl) (.inr ⟨c1, (hear_thins ..).1.empty ((out_front ..).trans (if_pos rfl))⟩)
      · rfl
    · exact (or_iff_left fun c => c.1 c.2).symm
theorem judge_bars (h : c.Ok g) (hi : i ∈ g.s.parties) (l : ℕ) (b : Bytes) : let z := c.judge O g l b
    let Drops := c.fronts[i - 1]! ≠ [] ∧ z.fronts[i - 1]! = []
    (z.out[i - 1]! = true ↔ c.out[i - 1]! = true ∨ Drops) ∧ (Drops → Barred O g z i) := by
  intro z Drops
  have marks : z.out[i - 1]! = true ↔ c.out[i - 1]! = true ∨ Drops := by
    unfold Drops z Checking.judge
    dsimp only
    split
    · exact hear_marks _ _ h (by have := mem_parties.1 hi; omega)
    · exact (or_iff_left fun c => c.1 c.2).symm
  exact ⟨marks, fun d => barred hi ((judge_thins c l b).2 h) d.2 (marks.2 (.inr d))⟩
theorem dropped (h : c.Ok g) (hi : i ∈ g.s.parties) : Dropped O g c i (c.leaveOut i) := by
  have := mem_parties.1 hi
  refine ⟨out_ok h h.2.2.2.2.2.2.1 i, rfl, rfl, fun salt k e => (count_dealers e).trans (List.filter_congr fun p hp => ?_),
    barred hi (out_ok h h.2.2.2.2.2.2.1 i) ((out_front ..).trans (if_pos rfl)) ((out_marks h _ (by omega)).trans (if_pos rfl))⟩
  have := mem_parties.1 hp
  rw [out_front]
  by_cases a : p = i
  · simp [a]
  · simp [a, show p - 1 ≠ i - 1 by omega]

end Refine.Freshet.Prepare.Blame
