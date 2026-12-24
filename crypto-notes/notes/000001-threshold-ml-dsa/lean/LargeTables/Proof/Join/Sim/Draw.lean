import LargeTables.Proof.Join.Sim.DrawTasks

/-! # The turns on messages for a collected batch -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Named Stock)
open MoulinTables (Name Item Shares)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key} {f : F.setting.Func} {g : F.Dg}
  {o : F.Order} {m : ℕ} {j : p.Party} {w : Stock F.rings}

/-- The vault holds the values x for an item. -/
def InVault (V : Vault p) (x : One F) : Item → Prop
  | .attempt a => V.nonces a = x.1.1 ∧ V.masks a = x.1.2.1 | .kit κ => V.kits κ = x.2.1 | .coin n => V.coins n = x.1.2.2.1
theorem inVault_set (V : Vault p) (x : One F) (z : Item) : InVault (setVault V x z) x z := by cases z <;> simp [InVault, setVault]
theorem InVault.set {V : Vault p} {x : One F} {z : Item} (h : InVault V x z) (x' : One F) {z' : Item} (ne : z ≠ z') : InVault (setVault V x' z') x z := by
  cases z <;> cases z' <;> simp_all [InVault, setVault, update_of_ne]
theorem makes_fold (d : Items F) (l : List (F.Index × Item)) (nd : l.Pairwise fun y y' => y.2 ≠ y'.2) (w : Stock F.rings) :
    let w' := l.foldl (fun w y => afterMake w y.2 (setVault w.vault (d y.1) y.2)) w
    w' = { w with desk := { w.desk with book := { w.desk.book with made := w.desk.book.made ∪ {z | z ∈ l.map (·.2)} } }, vault := w'.vault } ∧
    (∀ y ∈ l, InVault w'.vault (d y.1) y.2) ∧ ∀ (x : One F) z, z ∉ l.map (·.2) → InVault w.vault x z → InVault w'.vault x z := by
  induction l generalizing w with
  | nil => simp
  | cons y l ih =>
    obtain ⟨ne, nd⟩ := List.pairwise_cons.1 nd
    obtain ⟨a, b, c⟩ := ih nd (afterMake w y.2 (setVault w.vault (d y.1) y.2))
    refine ⟨a.trans ?_, fun y' h => ?_, fun x z hz h => c x z (fun h => hz (List.mem_cons_of_mem _ h)) (h.set _ fun e => hz (e ▸ List.mem_cons_self))⟩
    · simp only [afterMake, List.foldl_cons, List.map_cons, List.mem_cons]
      congr 3; ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_setOf_eq]; tauto
    · rcases List.mem_cons.1 h with rfl | h
      · refine c _ _ (fun h => ?_) (inVault_set ..)
        obtain ⟨y'', h, e⟩ := List.mem_map.1 h
        exact ne _ h e.symm
      · exact b _ h
theorem sameAt_graft (T m : Mine F.rings) (z z' : Item) : SameAt (graft T m z) (if z' = z then T else m) z' := by
  split_ifs with h
  · subst h; cases z' <;> simp [SameAt, graft]
  · cases z <;> cases z' <;> simp_all [SameAt, graft, update_of_ne]
theorem SameAt.trans' {a b c : Mine F.rings} {z : Item} (h : SameAt a b z) (h' : SameAt b c z) : SameAt a c z := by
  cases z <;> simp_all [SameAt]
theorem holds_fold (T : p.Party → Mine F.rings) (L : List Item) (w : Stock F.rings) (hm : ∀ z ∈ L, z ∈ w.desk.book.made) :
    Held j L T w (L.foldl (fun w z => afterHold w j z fun i mm => graft (T i) mm z) w) := by
  induction L generalizing w with
  | nil => exact ⟨rfl, ⟨rfl, rfl⟩, by simp, fun _ _ => rfl, rfl, fun z => by cases z <;> simp [SameAt], by simp⟩
  | cons z L ih =>
    have h := ih (afterHold w j z fun i mm => graft (T i) mm z) fun y hy => hm y (List.mem_cons_of_mem _ hy)
    refine ⟨h.shared, h.desk, h.book.trans ?_, fun i hi => (h.others i hi).trans (update_of_ne hi ..), h.key.trans ?_, fun y => ?_, fun y => (h.wires y).trans ?_⟩
    · simp only [afterHold, Book.setMarks, update_self, update_idem]
      congr 1
      · ext y; simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons]
        exact ⟨fun h => h.imp_right .inr, fun h => h.elim .inl fun h => h.elim (fun e => .inl (e ▸ hm z List.mem_cons_self)) .inr⟩
      · congr 1; funext y
        by_cases a : y ∈ L
        · simp [a]
        · by_cases b : y = z
          · simp [b]
          · simp [a, b]
    · simp only [afterHold, update_self]; cases z <;> rfl
    · have := h.mine y
      by_cases a : y ∈ L
      · simpa [a] using this
      · rw [if_neg a] at this
        refine this.trans' ?_
        simpa [afterHold, a] using sameAt_graft (T j) (w.desk.mine j) z y
    · by_cases a : y ∈ L
      · simp [a]
      · by_cases b : y = z
        · simp [b, afterHold]
        · simp [a, b, afterHold]
theorem Held.congr {L L' : List Item} {T : p.Party → Mine F.rings} {w w' : Stock F.rings} (h : Held j L T w w') (e : ∀ z, z ∈ L ↔ z ∈ L') : Held j L' T w w' := by
  obtain ⟨a, b, c, d, k, l, n⟩ := h
  simp only [e] at c l n
  exact ⟨a, b, c, d, k, l, n⟩
theorem effects_fold (d : Items F) {T : p.Party → Mine F.rings} (l : List (F.Index × Item)) (w : Stock F.rings)
    (h : ∀ y ∈ l, (namedFor f g o m y.1 y.2).learn C' key.2 w.vault (drawnOf (d y.1) y.2) = fun i mm => graft (T i) mm y.2) :
    l.foldl (fun w y => effect C' key f g o m j (true, y) (d y.1) w) w = (l.map (·.2)).foldl (fun w z => afterHold w j z fun i mm => graft (T i) mm z) w := by
  induction l generalizing w with
  | nil => rfl
  | cons y l ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, effect, h y List.mem_cons_self]
    exact ih _ fun y' hy => h y' (List.mem_cons_of_mem _ hy)
theorem fills (hm : size? o = some m) {d : Items F} {V : Vault p} (h : ∀ y ∈ pairs g o, InVault V (d y.1) y.2) {a : F.Index} {z : Item} (hz : z ∈ o.items g)
    (ha : z ∈ three F g a) : Fills g m d V (drawnOf (d a) z) a z := by
  have own : InVault V (d a) z := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (pairs_snd (g := g) (o := o) ▸ hz)
    rw [three_index ha (pairs_three hy)]; exact h y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  cases o <;> cases hm <;> rcases ha with rfl | rfl | rfl
  · exact ⟨fun a' ha' => (h (a', .attempt _) (by simp [pairs, ha'])).1, own.2, rfl⟩
  · exact own
  · simp [Order.items] at hz
  · simp [Order.items] at hz
  · simp [Order.items] at hz
  · exact ⟨fun a' ha' => h (a', .kit _) (by simp [pairs, ha']), rfl⟩

/-- The first collect draws all items. -/
theorem held_first (ok : F.Ok) (hC : #C' = p.f) (out : Outputs C' X f g o) (hm : size? o = some m) (hj : j ∉ C) (hk : w.desk.book.key ≠ none) (hs : w.shared)
    (new : ∀ z ∈ o.items g, w.desk.book.mark j z = none ∧ z ∉ w.desk.book.made ∧ w.wires z = none) :
    Paired (fun d w' => Held j (o.items g) (target C' key f g o m d) w w') (fun _ => False) (sample (itemsLaw F))
      (wiredAll C C' N ν key (turnsOf f g o m j) w) := by
  let Pre (l : List (Task F)) (w : Stock F.rings) : Prop := w.desk.book.key ≠ none ∧ w.shared ∧ l.Pairwise Ordered ∧ ∀ t ∈ l,
    (t.2.2 ∈ o.items g ∧ t.2.2 ∈ three F g t.2.1) ∧ (t.1 = false → t.2.2 ∉ w.desk.book.made) ∧
      (t.1 = true → w.desk.book.mark j t.2.2 = none ∧ w.wires t.2.2 = none ∧ (t.2.2 ∈ w.desk.book.made ∨ ∃ a, (false, a, t.2.2) ∈ l))
  have main := steps (itemsLaw F) (fun t => wiredOne C C' N ν key (toTurn f g o m j t)) (fun l => wiredAll C C' N ν key (l.map (toTurn f g o m j)))
    (fun _ => rfl) (fun _ _ _ => wiredAll_cons ..) (fun t d => effect C' key f g o m j t (d t.2.1))
    (fun t d d' => update d' t.2.1 (pick t.1 t.2.2 (d t.2.1) (d' t.2.1))) Pre ?_ (tasks g o) (fun t _ => ⟨?_, fun d d' => ?_⟩) ?_ w ⟨hk, hs, tasks_ordered, ?_⟩
  · rw [turns_eq]
    refine main.mono (fun d w' h => .inl ?_) fun _ h => h
    obtain ⟨a, b, -⟩ := makes_fold d (pairs g o) (by have := items_nodup (g := g) (o := o); rwa [← pairs_snd, List.Nodup, List.pairwise_map] at this) w
    rw [h, tasks, List.foldl_append, List.foldl_map, List.foldl_map]
    show Held j _ _ w ((held g o).foldl _ ((pairs g o).foldl (fun w y => afterMake w y.2 (setVault w.vault (d y.1) y.2)) w))
    generalize (pairs g o).foldl (fun w y => afterMake w y.2 (setVault w.vault (d y.1) y.2)) w = w₁ at a b
    rw [effects_fold d (T := target C' key f g o m d) _ _ fun y hy =>
      learn_named ok hC out hm (mem_held.1 hy).1 (mem_held.1 hy).2 (fills hm b (mem_held.1 hy).1 (mem_held.1 hy).2)]
    have := (holds_fold (j := j) (target C' key f g o m d) ((held g o).map (·.2)) w₁ fun z hz => by
      rw [a, pairs_snd]; exact .inr (mem_held_snd.1 hz)).congr fun _ => mem_held_snd
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := this
    rw [pairs_snd] at a
    generalize List.foldl _ w₁ _ = w₂ at *
    rw [a] at c₁ c₂ c₃ c₄ c₅ c₆ c₇
    exact ⟨c₁, c₂, by simpa only [Set.union_assoc, Set.union_self] using c₃, c₄, c₅, c₆, c₇⟩
  · rintro ⟨_ | _, a, z⟩ l w ⟨hk, hs, pw, h⟩ <;> obtain ⟨ord, pw⟩ := List.pairwise_cons.1 pw <;> obtain ⟨mem, h₁, h₂⟩ := h _ List.mem_cons_self
    · refine ⟨Paired.same ?_ (.of_eq (id_map _).symm) (make_new hk (h₁ rfl)), fun d => ⟨hk, hs, pw, fun t ht => ?_⟩⟩
      · exact Paired.map (Paired.sample ((coupled_make w.vault a z).mono (fun _ _ e => by rw [e]; rfl) le_rfl le_rfl))
      · obtain ⟨m₀, m₁, m₂⟩ := h t (List.mem_cons_of_mem _ ht)
        refine ⟨m₀, fun e => ?_, fun e => ⟨(m₂ e).1, (m₂ e).2.1, (m₂ e).2.2.elim (fun h => .inl (.inr h)) fun ⟨a', h⟩ => ?_⟩⟩
        · rintro (e' | e')
          exacts [(ord t ht).2 e.symm e'.symm, m₁ e e']
        · rcases List.mem_cons.1 h with h | h
          exacts [.inl (.inl (congrArg (·.2.2) h)), .inr ⟨a', h⟩]
    · obtain ⟨k₁, k₂, k₃⟩ := h₂ rfl
      have made : z ∈ w.desk.book.made := k₃.elim id fun ⟨a', h⟩ => by
        rcases List.mem_cons.1 h with h | h
        · cases h
        · cases (ord _ h).1 rfl
      have it : (namedFor f g o m a z).item = z := namedFor_item a z
      refine ⟨?_, fun d => ⟨hk, hs, pw, fun t ht => ?_⟩⟩
      · show Paired _ _ _ (wiredOne C C' N ν key (.hold j (namedFor f g o m a z)) w)
        rw [hold_eq hk ⟨hj, hs, by rw [it]; exact made, by rw [it]; exact k₁, fun _ => namedFor_right ok hm mem.1 mem.2⟩, ← id_map (sample (itemsLaw F)), it, k₂]
        exact Paired.map (Paired.sample ((coupled_hold w.vault a z).mono (fun _ _ e => by rw [Option.getD_none, e]; rfl) le_rfl le_rfl))
      · obtain ⟨m₀, m₁, m₂⟩ := h t (List.mem_cons_of_mem _ ht)
        have tr : t.1 = true := (ord t ht).1 rfl
        have ne : t.2.2 ≠ z := ((ord t ht).2 tr.symm).symm
        refine ⟨m₀, m₁, fun e => ⟨?_, ?_, (m₂ e).2.2.imp id fun ⟨a', h⟩ => ⟨a', (List.mem_cons.1 h).resolve_left fun h => by cases h⟩⟩⟩
        · simpa [effect, afterHold, Book.setMarks, update_of_ne ne] using (m₂ e).1
        · simpa [effect, afterHold, update_of_ne ne] using (m₂ e).2.1
  · rw [itemsLaw_eq]; exact (mixes_pick _ _).each _
  · simp only [update_self, effect_own]
  · refine List.Pairwise.imp_of_mem (fun {t t'} h h' ord d d' => ?_) tasks_ordered
    by_cases e : t'.2.1 = t.2.1
    · simp only [e, update_self]; exact effect_apart (tasks_mem h).2 (e ▸ (tasks_mem h').2) ord _ _
    · simp only [update_of_ne e]
  · intro t ht
    have mem := tasks_mem ht
    refine ⟨mem, fun _ => (new _ mem.1).2.1, fun _ => ⟨(new _ mem.1).1, (new _ mem.1).2.2, .inr ?_⟩⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.1 (pairs_snd (g := g) (o := o) ▸ mem.1)
    exact ⟨y.1, List.mem_append_left _ (List.mem_map.2 ⟨y, hy, by rw [← e]⟩)⟩
theorem makes_old (hk : w.desk.book.key ≠ none) (L : List Item) (h : ∀ z ∈ L, z ∈ w.desk.book.made) (rest) :
    wiredAll C C' N ν key (L.map .make ++ rest) w = wiredAll C C' N ν key rest w := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    rw [List.map_cons, List.cons_append, wiredAll_cons, make_old hk (h z List.mem_cons_self), pure_bind]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)
theorem holds_old (hj : j ∉ C) {T : p.Party → Mine F.rings} (l : List (F.Index × Item)) (nd : l.Pairwise fun y y' => y.2 ≠ y'.2) (w : Stock F.rings)
    (hk : w.desk.book.key ≠ none) (hs : w.shared)
    (old : ∀ y ∈ l, w.desk.book.mark j y.2 = none ∧ y.2 ∈ w.desk.book.made ∧ w.wires y.2 = some fun i mm => graft (T i) mm y.2) :
    (wiredAll C C' N ν key (l.map fun y => .hold j (namedFor f g o m y.1 y.2)) w).Same
      (pure ((l.map (·.2)).foldl (fun w z => afterHold w j z fun i mm => graft (T i) mm z) w)) := by
  induction l generalizing w with
  | nil => exact .refl _
  | cons y l ih =>
    obtain ⟨ne, nd⟩ := List.pairwise_cons.1 nd
    obtain ⟨k₁, k₂, k₃⟩ := old y List.mem_cons_self
    have it : (namedFor f g o m y.1 y.2).item = y.2 := namedFor_item ..
    rw [List.map_cons, wiredAll_cons, hold_eq hk ⟨hj, hs, by rw [it]; exact k₂, by rw [it]; exact k₁, fun e => by rw [it, k₃] at e; cases e⟩, it, k₃,
      bind_map_left]
    simp only [Option.getD_some]
    refine (Prog.Same.sample_const _ _).trans (ih nd (afterHold w j y.2 fun i mm => graft (T i) mm y.2) hk hs fun y' hy => ?_)
    obtain ⟨m₁, m₂, m₃⟩ := old y' (List.mem_cons_of_mem _ hy)
    have e := (ne y' hy).symm
    exact ⟨by simpa [afterHold, Book.setMarks, update_of_ne e] using m₁, m₂, by simpa [afterHold, update_of_ne e] using m₃⟩
/-- A later collect reads what the first one fixed. -/
theorem held_again (hj : j ∉ C) (hk : w.desk.book.key ≠ none) (hs : w.shared) {T : p.Party → Mine F.rings}
    (old : ∀ z ∈ o.items g, w.desk.book.mark j z = none ∧ z ∈ w.desk.book.made ∧ w.wires z = some fun i mm => graft (T i) mm z) :
    Paired (fun (_ : Unit) w' => Held j (o.items g) T w w') (fun _ => False) (pure ()) (wiredAll C C' N ν key (turnsOf f g o m j) w) := by
  have e : turnsOf f g o m j = (o.items g).map .make ++ (held g o).map fun y => .hold j (namedFor f g o m y.1 y.2) := by
    simp only [turnsOf, held, List.map_flatMap, List.map_map]; rfl
  rw [e, makes_old hk _ fun z hz => (old z hz).2.1]
  exact Paired.same (Paired.pure (.inl ((holds_fold T _ w fun z hz => (old z (mem_held_snd.1 hz)).2.1).congr fun _ => mem_held_snd))) (.refl _)
    (holds_old hj _ held_apart w hk hs fun y hy => old _ (mem_held.1 hy).1)

end LargeTables.Run.Sim
