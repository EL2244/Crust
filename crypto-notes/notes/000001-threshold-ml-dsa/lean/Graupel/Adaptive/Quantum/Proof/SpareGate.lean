import Graupel.Adaptive.Quantum.Proof.Tools
/-! # The state of the gate when values are entered in any order -/
noncomputable section
namespace Graupel.Falls.Gate
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {s s' a a' b b' : State} {e : Edge} {v : Key}

set_option maxRecDepth 20000 in
theorem State.edge_eq (s : State) (e : Edge) :
    s.edge e = (s.value e).elim ((unif Key).map fun v => (v, s.enter e v)) fun v => .pure (v, s) := by
  unfold State.edge State.enter
  cases h : s.value e
  · simp only [Option.elim, Option.isSome_none, Bool.false_eq_true, if_false]
    refine congrArg (PMF.map · _) (funext fun v => ?_)
    cases s.star e.2.1 e.2.2
    · rfl
    · dsimp only
  · rfl
theorem enter_star : (s.enter e v).star = s.star ∧ (s.enter e v).freed = s.freed := by
  unfold State.enter; split_ifs; · exact ⟨rfl, rfl⟩
  dsimp only; split; split_ifs; all_goals exact ⟨rfl, rfl⟩
theorem enter_value (h : s.value e = none) : (s.enter e v).value = update s.value e (some v) := by
  unfold State.enter; rw [if_neg (by simp [h])]
  dsimp only; split; split_ifs; all_goals rfl
theorem sum_congr' {d i} {P : Finset Party} (h : ∀ j ∈ P, s.value (edgeOf d i j) = s'.value (edgeOf d i j)) : s.sum d i P = s'.sum d i P := by
  unfold State.sum
  rw [List.filterMap_congr fun j _ => show (if j ∈ P then s.value (edgeOf d i j) else none) = if j ∈ P then s'.value (edgeOf d i j) else none by
    split_ifs with m; exacts [h j m, rfl]]
/-- The key after a new value. -/
theorem enter_key (h : s.value e = none) (d i) : (s.enter e v).key d i =
    if (d, i) = e.2 ∧ ∃ y ∈ s.star d i, ∃ j, s.Closes e y.1 j then
      some ((s.enter e v).sum d i (((s.star d i).elim ∅ (·.1)).erase i)) else s.key d i := by
  have val := enter_value (v := v) h
  have same (P : Finset Party) : (s.enter e v).sum d i P = State.sum { s with value := update s.value e (some v) } d i P :=
    sum_congr' fun j _ => by rw [val]
  rw [same]
  unfold State.enter; rw [if_neg (by simp [h])]
  obtain ⟨p, d', i'⟩ := e
  dsimp only
  by_cases q : (d, i) = (d', i')
  · cases q
    cases c : s.star d i with
    | none => simp
    | some y => simp only [Option.mem_def, Option.some.injEq, exists_eq_left', true_and, Option.elim]; split_ifs <;> simp
  · rw [if_neg fun c => q c.1]
    split; swap; · rfl
    split_ifs; swap; · rfl
    by_cases u : d = d'
    · subst u; simp [update_of_ne fun w : i = i' => q (w ▸ rfl)]
    · simp [update_of_ne u]
/-- Between s and s', the last unread value for the key of i on d was read. -/
def Shuts (s s' : State) (d : Digest) (i : Party) : Prop := ∃ y ∈ s.star d i,
  (∃ j ∈ y.1.erase i, s.value (edgeOf d i j) = none) ∧ ∀ j ∈ y.1.erase i, (s'.value (edgeOf d i j)).isSome
/-- The state s' comes from s by new values alone. -/
structure Fills (s s' : State) : Prop where
  star : s'.star = s.star
  freed : s'.freed = s.freed
  keeps : ∀ e v, s.value e = some v → s'.value e = some v
  key : ∀ d i, s'.key d i = if Shuts s s' d i then some (s'.sum d i (((s.star d i).elim ∅ (·.1)).erase i)) else s.key d i
theorem Fills.refl (s : State) : Fills s s :=
  ⟨rfl, rfl, fun _ _ => id, fun _ _ => (if_neg fun ⟨_, _, ⟨j, m, n⟩, all⟩ => by simpa [n] using all j m).symm⟩
theorem Fills.enter (f : Fills s s') (h : s'.value e = none) (v : Key) : Fills s (s'.enter e v) := by
  have val := enter_value (v := v) h
  have old : s.value e = none := by cases c : s.value e; exacts [rfl, nomatch (f.keeps _ _ c).symm.trans h]
  refine ⟨enter_star.1.trans f.star, enter_star.2.trans f.freed, fun z w c => ?_, fun d i => ?_⟩
  · rw [val, update_of_ne (by rintro rfl; exact nomatch old.symm.trans c)]; exact f.keeps z w c
  rw [enter_key h, f.star]
  split_ifs with c u u
  · rfl
  · obtain ⟨q, y, hy, j, m, w, all⟩ := c
    obtain ⟨p, d', i'⟩ := e; cases q
    refine absurd ⟨y, hy, ⟨j, m, w ▸ old⟩, fun k n => ?_⟩ u
    rw [val]
    by_cases z : edgeOf d i k = (p, d, i)
    · rw [z, update_self]; rfl
    · rw [update_of_ne z]; exact all k (mem_erase.2 ⟨by rintro rfl; exact z w.symm, n⟩)
  · obtain ⟨y, hy, ex, all⟩ := u
    have off : ∀ j ∈ y.1.erase i, edgeOf d i j ≠ e := fun j m w => c ⟨w ▸ rfl, y, hy, j, w ▸ m, w ▸ rfl, fun k n => by
      subst w
      have := all k (mem_of_mem_erase n)
      rwa [val, update_of_ne fun z => (mem_erase.1 n).1 (Mirror.World.edge_inj (mem_erase.1 m).1 z.symm)] at this⟩
    rw [f.key, if_pos ⟨y, hy, ex, fun j m => by have := all j m; rwa [val, update_of_ne (off j m)] at this⟩, Option.mem_def.1 hy]
    exact congrArg some (sum_congr' fun j m => by rw [val, update_of_ne (off j m)])
  · refine (f.key d i).trans (if_neg fun ⟨y, hy, ex, all⟩ => u ⟨y, hy, ex, fun j m => ?_⟩)
    rw [val, update_apply]; split_ifs
    exacts [rfl, all j m]
/-- Two states with equal keys and equal values toward each message that waits keep equal keys. -/
theorem Fills.key_eq (f : Fills a a') (g : Fills b b') (star : a.star = b.star) (key : a.key = b.key)
    (old : ∀ d i, ∀ y ∈ a.star d i, ∀ j ∈ y.1.erase i, b.value (edgeOf d i j) = a.value (edgeOf d i j))
    (new : ∀ d i, ∀ y ∈ a.star d i, ∀ j ∈ y.1.erase i, b'.value (edgeOf d i j) = a'.value (edgeOf d i j)) : a'.key = b'.key := by
  funext d i
  rw [f.key, g.key, ← star, ← key]
  cases c : a.star d i with
  | none => rw [if_neg fun ⟨_, u, _⟩ => by simp [c] at u, if_neg fun ⟨_, u, _⟩ => by simp [← star, c] at u]
  | some y =>
    refine if_congr ?_ (congrArg some (sum_congr' fun j m => (new d i y c j m).symm)) rfl
    simp only [Shuts, ← star, c, Option.mem_def, Option.some.injEq, exists_eq_left']
    exact and_congr (exists_congr fun j => and_congr_right fun m => by rw [old d i y c j m])
      (forall₂_congr fun j m => by rw [new d i y c j m])
/-- Enters the values V at the points of l that meet p and have none yet. -/
def State.load (p : Edge → Prop) (V : Edge → Key) (l : List Edge) (s : State) : State :=
  l.foldl (fun s e => if p e ∧ s.value e = none then s.enter e (V e) else s) s
theorem load_cons (p : Edge → Prop) (V : Edge → Key) (z : Edge) (l : List Edge) (s : State) :
    s.load p V (z :: l) = State.load p V l (if p z ∧ s.value z = none then s.enter z (V z) else s) := rfl
theorem load_spec (p : Edge → Prop) (V : Edge → Key) : ∀ (l : List Edge) {s₀ : State} (s : State), Fills s₀ s →
    Fills s₀ (s.load p V l) ∧ ∀ e, (s.load p V l).value e = if e ∈ l ∧ p e ∧ s.value e = none then some (V e) else s.value e
  | [], _, _, f => ⟨f, fun _ => by simp [State.load]⟩
  | z :: l, _, s, f => by
    by_cases c : p z ∧ s.value z = none
    · have := load_spec p V l _ (f.enter c.2 (V z))
      rw [State.load, List.foldl_cons, if_pos c]
      refine ⟨this.1, fun e => (this.2 e).trans ?_⟩
      rw [enter_value c.2]
      by_cases q : e = z
      · subst q; simp [c]
      · simp [q]
    · have := load_spec p V l _ f
      rw [State.load, List.foldl_cons, if_neg c]
      refine ⟨this.1, fun e => (this.2 e).trans ?_⟩
      by_cases q : e = z
      · subst q; rw [if_neg fun u => c u.2, if_neg fun u => c u.2]
      · simp [q]
theorem load_congr {p : Edge → Prop} {V V' : Edge → Key} (l : List Edge) : ∀ s : State, (∀ e, p e → s.value e = none → V e = V' e) →
    s.load p V l = s.load p V' l := by
  induction l with
  | nil => exact fun _ _ => by simp only [State.load, List.foldl_nil]
  | cons z l ih =>
    intro s h
    rw [load_cons, load_cons]
    by_cases c : p z ∧ s.value z = none
    · rw [if_pos c, if_pos c, h z c.1 c.2]
      refine ih _ fun e u n => h e u ?_
      rw [enter_value c.2, update_apply] at n; split_ifs at n; exact n
    · rw [if_neg c, if_neg c]; exact ih s h

/-! ## The relation between the two gates -/
/-- The left gate a holds all values of the pairs in S, and v repeats them. The right gate b holds some of them, and L the others.
Toward each message that waits, both hold the same values. -/
structure Paired (S : Party × Party → Prop) (L : Edge → Option Key) (sent : List (Digest × Party)) (v : Edge → Key) (a b : State) : Prop where
  star : a.star = b.star
  key : a.key = b.key
  freed : a.freed = b.freed
  hidden : ∀ e, ¬ S e.1 → b.value e = a.value e
  shown : ∀ e, S e.1 → a.value e = some (v e) ∧ (b.value e = some (v e) ∨ b.value e = none ∧ L e = some (v e))
  loaded : ∀ e, a.value e = none → L e = none
  waits : ∀ d i, ∀ y ∈ a.star d i, (d, i) ∈ sent ∧ ∀ j ∈ y.1.erase i, b.value (edgeOf d i j) = a.value (edgeOf d i j)
variable {S S' : Party × Party → Prop} {L L' : Edge → Option Key} {sent : List (Digest × Party)} {c c' : Edge → Key}
theorem Paired.free (t : Paired S L sent c a b) (d i x o) : Paired S L sent c (a.free d i x o) (b.free d i x o) :=
  { t with freed := by simp only [State.free, t.freed] }
theorem Paired.ask {Z : Type} {V : Z → Type} (t : Paired S L sent c a b) (cell : Cell → Prog Z V Opener) (d i κ x) :
    b.ask cell d i κ x = a.ask cell d i κ x := by simp only [State.ask, t.star, t.key, t.freed]
/-- Both gates read the same new value. -/
theorem Paired.enter (t : Paired S L sent c a b) (h : a.value e = none) (v : Key) : Paired S L sent c (a.enter e v) (b.enter e v) := by
  have n : ¬ S e.1 := fun u => nomatch (t.shown e u).1.symm.trans h
  have h' := (t.hidden e n).trans h
  have same (z) (q : b.value z = a.value z) : (b.enter e v).value z = (a.enter e v).value z := by
    rw [enter_value h, enter_value h', update_apply, update_apply, q]
  have off (z : Edge) (u : S z.1) : z ≠ e := by rintro rfl; exact n u
  refine ⟨enter_star.1.trans (t.star.trans enter_star.1.symm), ((Fills.refl a).enter h v).key_eq ((Fills.refl b).enter h' v) t.star t.key
    (fun d i y u => (t.waits d i y u).2) fun d i y u j m => same _ ((t.waits d i y u).2 j m),
    enter_star.2.trans (t.freed.trans enter_star.2.symm), fun z u => same z (t.hidden z u), fun z u => ?_, fun z u => t.loaded z ?_,
    fun d i y u => ?_⟩
  · rw [enter_value h, enter_value h', update_of_ne (off z u), update_of_ne (off z u)]; exact t.shown z u
  · rw [enter_value h, update_apply] at u; split_ifs at u; exact u
  · rw [enter_star.1] at u; exact ⟨(t.waits d i y u).1, fun j m => same _ ((t.waits d i y u).2 j m)⟩
/-- The right gate enters values that the left gate holds. -/
theorem Paired.load (t : Paired S L sent c a b) (l : List Edge) (y : Digest × Party) :
    Paired S L (y :: sent) c a (b.load (S ·.1) c l) ∧ ∀ e ∈ l, (b.load (S ·.1) c l).value e = a.value e := by
  obtain ⟨f, val⟩ := load_spec (S ·.1) c l b (.refl b)
  have same (z) (q : b.value z = a.value z) : (b.load (S ·.1) c l).value z = a.value z := by
    exact (val z).trans ((if_neg fun u => by simp [(t.shown z u.2.1).1, u.2.2] at q).trans q)
  refine ⟨⟨t.star.trans f.star.symm, (Fills.refl a).key_eq f t.star t.key (fun d i y u => (t.waits d i y u).2)
    fun d i y u j m => same _ ((t.waits d i y u).2 j m), t.freed.trans f.freed.symm, fun z u => same z (t.hidden z u), fun z u => ?_, t.loaded,
    fun d i y u => ⟨List.mem_cons_of_mem _ (t.waits d i y u).1, fun j m => same _ ((t.waits d i y u).2 j m)⟩⟩, fun z m => ?_⟩
  · refine ⟨(t.shown z u).1, ?_⟩
    rw [val]; split_ifs; exacts [.inl rfl, (t.shown z u).2]
  · by_cases u : S z.1
    · rw [val, (t.shown z u).1]
      split_ifs with q; · rfl
      exact (t.shown z u).2.resolve_right fun w => q ⟨m, u, w.1⟩
    · exact same z (t.hidden z u)
/-- The left gate after it has read all values of the pairs in S' but those at the points of rest. -/
structure Reads (S' : Party × Party → Prop) (a : State) (L : Edge → Option Key) (rest : List Edge) (a' : State) (c' : Edge → Key)
    (L' : Edge → Option Key) : Prop where
  fills : Fills a a'
  shown : ∀ e, S' e.1 → e ∉ rest → a'.value e = some (c' e)
  hidden : ∀ e, ¬ S' e.1 → a'.value e = a.value e
  old : ∀ e, a.value e ≠ none → L' e = L e
  new : ∀ e, a.value e = none → L' e = a'.value e
/-- At the end of a corruption the right gate enters the values toward all messages so far. -/
theorem Paired.gathered (t : Paired S L sent c a b) (more : ∀ p, S p → S' p) (r : Reads S' a L [] a' c' L') {l : List Edge}
    (all : ∀ y ∈ sent, ∀ j, edgeOf y.1 y.2 j ∈ l) : Paired S' L' sent c' a' (b.load (S' ·.1) c' l) ∧
      ∀ e, S' e.1 → b.value e = none → L' e = some (c' e) := by
  obtain ⟨f, val⟩ := load_spec (S' ·.1) c' l b (.refl b)
  have full (z : Edge) (u : S' z.1) : a'.value z = some (c' z) := r.shown z u nofun
  have up (z w) (q : b.value z = some w) : a'.value z = some w := r.fills.keeps z w (by
    by_cases u : S z.1
    · exact (t.shown z u).2.elim (fun e => (t.shown z u).1.trans (e.symm.trans q)) fun e => nomatch e.1.symm.trans q
    · exact (t.hidden z u).symm.trans q)
  have gap (z : Edge) (u : S' z.1) (q : b.value z = none) : L' z = some (c' z) := by
    by_cases n : a.value z = none
    · exact (r.new z n).trans (full z u)
    · have u' : S z.1 := by_contra fun w => n ((t.hidden z w).symm.trans q)
      have := (t.shown z u').2.resolve_left fun w => nomatch w.symm.trans q
      exact (r.old z n).trans (this.2.trans ((r.fills.keeps z _ (t.shown z u').1).symm.trans (full z u)))
  have hid (z : Edge) (u : ¬ S' z.1) : (b.load (S' ·.1) c' l).value z = a'.value z := by
    rw [val, if_neg fun w => u w.2.1, r.hidden z u]; exact t.hidden z fun w => u (more _ w)
  have near (z) (m : z ∈ l) : (b.load (S' ·.1) c' l).value z = a'.value z := by
    by_cases u : S' z.1; swap; · exact hid z u
    rw [val]; split_ifs with q; · exact (full z u).symm
    cases w : b.value z; exacts [absurd ⟨m, u, w⟩ q, (up z _ w).symm]
  refine ⟨⟨r.fills.star.trans (t.star.trans f.star.symm), r.fills.key_eq f t.star t.key (fun d i y u => (t.waits d i y u).2)
    fun d i y u j _ => near _ (all _ (t.waits d i y u).1 j), r.fills.freed.trans (t.freed.trans f.freed.symm), hid, fun z u => ⟨full z u, ?_⟩,
    fun z u => ?_, fun d i y u => ?_⟩, gap⟩
  · rw [val]; split_ifs; · exact .inl rfl
    cases w : b.value z; exacts [.inr ⟨rfl, gap z u w⟩, .inl ((up z _ w).symm.trans (full z u))]
  · have n : a.value z = none := by cases w : a.value z; exacts [rfl, nomatch (r.fills.keeps z _ w).symm.trans u]
    exact (r.new z n).trans u
  · rw [r.fills.star] at u; exact ⟨(t.waits d i y u).1, fun j _ => near _ (all _ (t.waits d i y u).1 j)⟩
end Graupel.Falls.Gate
