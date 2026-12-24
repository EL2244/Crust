import Graupel.Keygen.Links.Proof.Own.Net
/-! # What holds of the runs, the tags and the cuts while tests are ideal -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Probed
open Common Moulin.Engine Classical Finset Function
open Apart (nameOf_between)
variable {G : Setup} {J : Joint G} {ρ : Rules G} {S : Run G → Prop}

abbrev tagCell (o : Option Bool) (z : TagIn G) : Cell J := (o, .inl (.inl (.inl z)))
abbrev lastIn (i j : Party G) (d : Digest G) : TagIn G := (.final, i, j, between i j d, [])
/-- The tag at z that both parties find if no side is cut. -/
def plainAt (v : Store J) (z : TagIn G) : Option Key := (v.2 (tagCell none z)).map (·.1.1.1)
theorem cell_eq (M : Crossed.Sides J.plan) (i : Party G) (z : TagIn G) :
    cell M (byParty i z) = tagCell (if M.cut (sideOf i z) then some (sideOf (J := J) i z).2 else none) z := by
  simp only [cell, byParty, side, sideOf, Graupel.Keygen.Links.Joint.plan, Sum.elim_inl, Function.comp, Option.map_eq_map, Option.map_some,
    Option.mem_def, Option.some.injEq, exists_eq_left']
theorem side_fst (k i j : Party G) (e d x) : (sideOf (J := J) k (e, i, j, between i j d, x)).1 = (nameOf d, min i j, max i j) := by
  rw [← nameOf_between i j d]; rfl
theorem side_ne {i j : Party G} (h : i ≠ j) (e d x) : (sideOf (J := J) i (e, i, j, d, x)).2 ≠ (sideOf (J := J) j (e, i, j, d, x)).2 := by
  show decide (some i = some (max i j)) ≠ decide (some j = some (max i j))
  rcases le_total i j with c | c <;> simp [c, h, h.symm]
/-- Both sides of the pair have read, and neither is cut. -/
def Clear (v : Store J) (n : Name G) (i j : Party G) : Prop := ∀ b, v.1.read ((n, min i j, max i j), b) ∧ ¬ v.1.cut ((n, min i j, max i j), b)
theorem Clear.symm {v : Store J} {n i j} (h : Clear v n i j) : Clear v n j i := by rwa [Clear, min_comm, max_comm]
theorem Clear.at {v : Store J} {i j d} (h : Clear v (nameOf d) i j) (k e x) :
    tagAt v k (e, i, j, between i j d, x) = plainAt v (e, i, j, between i j d, x) := by
  rw [tagAt, cell_eq, if_neg fun c => (h _).2 (by rw [← side_fst k i j e d x]; exact c)]; rfl
/-- A tag that its receiver finds shows that neither side is cut. -/
theorem found {v : Store J} {P : TagIn G → Prop} (src : ∀ o z, v.2 (tagCell o z) ≠ none → z.2.1 ≠ z.2.2.1 ∧ o = (cell v.1 (byParty z.2.1 z)).1 ∧
    v.1.read (sideOf z.2.1 z) ∧ P z) {i j e d x} (h : tagAt v i (e, j, i, between j i d, x) ≠ none) (r : v.1.read (sideOf i (e, j, i, between j i d, x))) :
    Clear v (nameOf d) j i := by
  rw [tagAt, cell_eq] at h
  obtain ⟨h₁, h₂, h₃, -⟩ := src _ _ (mt (fun q => by rw [q]; rfl) h)
  have ne := side_ne (J := J) h₁ e (between j i d) x
  rw [cell_eq] at h₂
  have no : ¬ v.1.cut (sideOf i (e, j, i, between j i d, x)) ∧ ¬ v.1.cut (sideOf j (e, j, i, between j i d, x)) := by
    dsimp only at h₂ ne
    split_ifs at h₂ with a b
    exacts [absurd (Option.some.inj h₂).symm ne, ⟨a, ‹_›⟩]
  intro b
  by_cases q : b = (sideOf (J := J) i (e, j, i, between j i d, x)).2
  · rw [← side_fst i j i e d x, q]; exact ⟨r, no.1⟩
  · rw [← side_fst j j i e d x, show b = (sideOf (J := J) j (e, j, i, between j i d, x)).2 by
      revert q ne; generalize (sideOf (J := J) j _).2 = x; generalize (sideOf (J := J) i _).2 = y; revert x y b; decide]
    exact ⟨h₃, no.2⟩
variable (S) in
structure Known (N : ℕ → Option (Party G → ℕ ⊕ ℕ)) (l : List (Run G)) (v : Store J) (last : ℕ → Option (List Key)) : Prop where
  sound : ∀ c : ℕ, ∀ a ∈ l[c]?, S a
  own : ∀ c, ∀ ns ∈ N c, ∃ a ∈ l[c]?, ns a.party = .inl c
  name : ∀ c : ℕ, ∀ a ∈ l[c]?, a.dg.2 ≠ [] → ∃ ns ∈ N c, nameOf a.dg = (a.dg.1, ns)
  clear : ∀ c : ℕ, ∀ a ∈ l[c]?, 2 ≤ a.dg.2.length → ∀ j ∈ (a.dg.1.old ∪ a.dg.1.new).erase a.party, j ∉ G.C → Clear v (nameOf a.dg) a.party j
  source : ∀ o z, v.2 (tagCell o z) ≠ none → z.2.1 ≠ z.2.2.1 ∧ o = (cell v.1 (byParty z.2.1 z)).1 ∧ v.1.read (sideOf z.2.1 z) ∧
    (z.1 = .final → ∃ c : ℕ, ∃ a ∈ l[c]?, a.kept.isSome ∧ z = lastIn a.party z.2.2.1 a.dg)
  unborn : ∀ c, l[c]? = none → last c = none
  final : ∀ c : ℕ, ∀ a ∈ l[c]?, Bare a.dg.1 → ((last c).isSome ↔ a.kept.isSome) ∧ ∀ ts ∈ last c, ∀ j ≠ a.party, j ∉ G.C →
    ∃ t, plainAt v (lastIn a.party j a.dg) = some t ∧ ts[((univ.erase a.party).sort (· ≤ ·)).idxOf j]? = some t
/-- Each run that passed its check stays as it is. -/
def Stays (l l' : List (Run G)) : Prop := ∀ c : ℕ, ∀ a ∈ l[c]?, a.kept.isSome → a ∈ l'[c]?
theorem stays_append (l : List (Run G)) (b) {c : ℕ} {a} (e : a ∈ l[c]?) : a ∈ (l ++ [b])[c]? :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
theorem stays_set (hS : Sounds ρ S) {l : List (Run G)} {c : ℕ} {a} (e : a ∈ l[c]?) (s : S a) (w : a.wait.isSome) (b) : Stays l (l.set c b) :=
  fun k x m h => (List.getElem?_set_ne fun q => by subst q; cases e.symm.trans m; simp [hS.idle s h] at w).trans m
theorem Grow.plain {v v' : Store J} (q : Grow v v') {z t} (h : plainAt v z = some t) : plainAt v' z = some t := by
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [plainAt, q.table _ _ e]; rfl
theorem Grow.clear {v v' : Store J} (q : Grow v v') {n i j} (h : Clear v n i j) : Clear v' n i j :=
  fun b => ⟨q.read _ (h b).1, q.cut ▸ (h b).2⟩
theorem Grow.cell {v v' : Store J} (q : Grow v v') (y) : cell v'.1 y = cell v.1 y := by rw [Probed.cell, q.cut]; rfl
namespace Known
variable {N : ℕ → Option (Party G → ℕ ⊕ ℕ)} {l l' : List (Run G)} {v v' : Store J} {last : ℕ → Option (List Key)} {c : ℕ} {a b : Run G}
  (I : Known S N l v last)
include I
theorem sourced {P} (q : Adds P v v') (k : Stays l l')
    (hP : ∀ z, P z → z.1 = .final → ∃ c : ℕ, ∃ a ∈ l'[c]?, a.kept.isSome ∧ z = lastIn a.party z.2.2.1 a.dg) (o z) (h : v'.2 (tagCell o z) ≠ none) :
    z.2.1 ≠ z.2.2.1 ∧ o = (cell v'.1 (byParty z.2.1 z)).1 ∧ v'.1.read (sideOf z.2.1 z) ∧
      (z.1 = .final → ∃ c : ℕ, ∃ a ∈ l'[c]?, a.kept.isSome ∧ z = lastIn a.party z.2.2.1 a.dg) := by
  rw [q.1.cell]
  rcases q.2 o z h with h | ⟨h₁, h₂, h₃, h₄⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := I.source o z h
    exact ⟨h₁, h₂, q.1.read _ h₃, fun e => (h₄ e).imp fun c ⟨a, m, x⟩ => ⟨a, k c a m x.1, x⟩⟩
  · exact ⟨h₂, h₃, h₄, hP z h₁⟩
theorem grow (q : Adds (fun _ => False) v v') : Known S N l v' last :=
  ⟨I.sound, I.own, I.name, fun c a e n j m h => q.1.clear (I.clear c a e n j m h), I.sourced q (fun _ _ m _ => m) nofun, I.unborn,
    fun c a e h => ⟨(I.final c a e h).1, fun ts m j x y => ((I.final c a e h).2 ts m j x y).imp fun _ z => ⟨q.1.plain z.1, z.2⟩⟩⟩
theorem cuts {M : Crossed.Sides J.plan} (r : M.read = v.1.read) (h : ∀ t, v.1.read t → (M.cut t ↔ v.1.cut t)) : Known S N l (M, v.2) last :=
  ⟨I.sound, I.own, I.name, fun c a e n j m x b => have y := I.clear c a e n j m x b; ⟨r ▸ y.1, mt (h _ y.1).1 y.2⟩, fun o z x => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := I.source o z x
    exact ⟨h₁, by rw [h₂, cell_eq, cell_eq]; simp only [h _ h₃], r ▸ h₃, h₄⟩, I.unborn, I.final⟩
theorem start (d : a.dg.2 = []) (k : a.kept = none) (s : S a) : Known S N (l ++ [a]) v last := by
  have cases {c : ℕ} {b} (e : b ∈ (l ++ [a])[c]?) : b ∈ l[c]? ∨ b = a ∧ l[c]? = none := by
    rcases lt_or_ge c l.length with o | o
    · exact .inl ((List.getElem?_append_left o).symm.trans e)
    · rw [Option.mem_def, List.getElem?_append_right o, List.getElem?_singleton] at e
      split_ifs at e; cases e; exact .inr ⟨rfl, List.getElem?_eq_none o⟩
  refine ⟨fun c b e => (cases e).elim (I.sound c b) (·.1 ▸ s), fun c ns n => (I.own c ns n).imp fun _ x => ⟨stays_append _ _ x.1, x.2⟩,
    fun c b e => (cases e).elim (I.name c b) fun x n => absurd (x.1 ▸ d) n, fun c b e => (cases e).elim (I.clear c b) fun x n => ?_,
    fun o z x => (I.source o z x).imp_right (.imp_right (.imp_right fun y e => (y e).imp fun _ ⟨b, m, y⟩ => ⟨b, stays_append _ _ m, y⟩)),
    fun c e => I.unborn c ?_, fun c b e => (cases e).elim (I.final c b) fun x _ => ?_⟩
  · simp [x.1, d] at n
  · simp only [List.getElem?_eq_none_iff, List.length_append] at e ⊢; omega
  · simp [x.1, k, I.unborn c x.2]
theorem begin {ns} (n : N c = none) (e : a ∈ l[c]?) (o : ns a.party = .inl c) : Known S (update N c (some ns)) l v last := by
  refine ⟨I.sound, fun k x m => ?_, fun k b m d => (I.name k b m d).imp fun _ h => ⟨?_, h.2⟩, I.clear, I.source, I.unborn, I.final⟩
  · by_cases h : k = c
    · subst h; rw [update_self] at m; cases m; exact ⟨a, e, o⟩
    · exact I.own k x ((update_of_ne h ..).symm.trans m)
  · exact (update_of_ne (fun q => by cases (q ▸ h.1).symm.trans n) ..).trans h.1
theorem named (e : a ∈ l[c]?) {ns r} (n : ns ∈ N c) (hr : a.dg.2 = [] → r.nonces = ns) : nameOf (a.dg.1, r :: a.dg.2) = (a.dg.1, ns) := by
  rcases h : a.dg.2 with _ | ⟨x, y⟩
  · exact congrArg (a.dg.1, ·) (hr h)
  · obtain ⟨_, n', e'⟩ := I.name c a e (by simp [h])
    cases Option.mem_unique n n'
    simpa only [nameOf, h, List.getLast?_cons_cons] using e'
theorem reply (hS : Sounds ρ S) (e : a ∈ l[c]?) {ns r} (n : ns ∈ N c) (hr : a.dg.2 = [] → r.nonces = ns) (w : a.wait.isSome) (p : b.party = a.party)
    (d : b.dg = (a.dg.1, r :: a.dg.2)) (s : S b) {m : Option (Message J.engine)} (hm : m = none → b.kept = none)
    (q : Adds (fun z => z.1 = .final → b.kept.isSome ∧ z = lastIn a.party z.2.2.1 b.dg) v v')
    (one : a.dg.2.length = 1 → ∀ j ∈ (a.dg.1.old ∪ a.dg.1.new).erase a.party, j ∉ G.C → ∃ x,
      tagAt v' a.party (.one, j, a.party, between j a.party a.dg, x) ≠ none ∧ v'.1.read (sideOf a.party (.one, j, a.party, between j a.party a.dg, x)))
    (said : ∀ u ∈ m, Bare a.dg.1 → (u.listed = [] ∧ u.tags ≠ [] ↔ b.kept.isSome) ∧ (b.kept.isSome → ∀ j ≠ a.party, j ∉ G.C → ∃ t,
      tagAt v' a.party (lastIn a.party j b.dg) = some t ∧ u.tags[((univ.erase a.party).sort (· ≤ ·)).idxOf j]? = some t)) :
    Known S N (l.set c b) v' (m.elim last fun u => if u.listed = [] ∧ u.tags ≠ [] then update last c u.tags else last) := by
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have here : b ∈ (l.set c b)[c]? := List.getElem?_set_self lt
  have cases {k : ℕ} {x} (m : x ∈ (l.set c b)[k]?) : c = k ∧ x = b ∨ c ≠ k ∧ x ∈ l[k]? := (Classical.em (c = k)).imp
    (fun h => ⟨h, Option.mem_unique m (h ▸ here)⟩) fun h => ⟨h, (List.getElem?_set_ne h).symm.trans m⟩
  have name : nameOf b.dg = (a.dg.1, ns) := d ▸ I.named e n hr
  have src := I.sourced q (stays_set hS e (I.sound c a e) w b) fun z h f => ⟨c, b, here, p ▸ h f⟩
  have clear (h : 2 ≤ b.dg.2.length) : ∀ j ∈ (a.dg.1.old ∪ a.dg.1.new).erase a.party, j ∉ G.C → Clear v' (nameOf b.dg) a.party j := fun j x y => by
    have len : 1 ≤ a.dg.2.length := by rw [d] at h; simpa using h
    obtain ⟨_, n', e'⟩ := I.name c a e (List.ne_nil_of_length_pos len)
    cases Option.mem_unique n n'
    rw [name, ← e']
    rcases len.eq_or_lt with z | z
    · obtain ⟨_, h₁, h₂⟩ := one z.symm j x y
      exact (found src h₁ h₂).symm
    · exact q.1.clear (I.clear c a e z j x y)
  have off {k} (h : c ≠ k) : (m.elim last fun u => if u.listed = [] ∧ u.tags ≠ [] then update last c u.tags else last) k = last k := by
    cases m; · rfl
    dsimp only [Option.elim]; split_ifs; exacts [update_of_ne h.symm .., rfl]
  refine ⟨fun k x m => (cases m).elim (·.2 ▸ s) (I.sound k x ·.2), fun k x m => ?_, fun k x m => (cases m).elim ?_ (I.name k x ·.2),
    fun k x m => (cases m).elim ?_ fun h z j y u => q.1.clear (I.clear k x h.2 z j y u), src, fun k x => ?_, fun k x y z => ?_⟩
  · obtain ⟨a', h₁, h₂⟩ := I.own k x m
    by_cases h : c = k
    · subst h; cases Option.mem_unique e h₁; exact ⟨b, here, p ▸ h₂⟩
    · exact ⟨a', (List.getElem?_set_ne h).trans h₁, h₂⟩
  · rintro ⟨rfl, rfl⟩ -; exact ⟨ns, n, by rw [name, d]⟩
  · rintro ⟨rfl, rfl⟩ h; rw [p]; simpa only [d] using clear h
  · have h : c ≠ k := by rintro rfl; cases x.symm.trans here
    exact (off h).trans (I.unborn k ((List.getElem?_set_ne h).symm.trans x))
  rcases cases y with ⟨rfl, rfl⟩ | ⟨h, y⟩
  swap
  · rw [off h]
    exact ⟨(I.final k x y z).1, fun ts m j o u => ((I.final k x y z).2 ts m j o u).imp fun _ z => ⟨q.1.plain z.1, z.2⟩⟩
  have z' : Bare a.dg.1 := by rwa [d] at z
  have old : last c = none := by
    have := (I.final c a e z').1
    rcases h : a.kept with _ | k
    · simpa [h] using this
    · simp [hS.idle (I.sound c a e) (by simp [h])] at w
  rcases m with _ | u
  · simp [old, hm rfl]
  obtain ⟨h₁, h₂⟩ := said u rfl z'
  dsimp only [Option.elim]
  split_ifs with o
  swap; · simp [old, ← h₁, o]
  refine ⟨by simp [← h₁, o], fun ts m j y y' => ?_⟩
  rw [update_self] at m; cases m
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (h₁.1 o)
  rw [p] at y ⊢
  rw [← (clear (hS.kept s z k hk).1 j (by simp [z'.2, y]) y').at a.party]
  exact h₂ (h₁.1 o) j y y'
end Known
end MoulinUnaided.EngineWire.Probed
