import Refine.Yedoma.Statement.Books
import Refine.Yedoma.Proof.Pool.Lists
/-! # Lists of parts that keep names, classes and slots -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Rust yedoma Classical
variable {p : Profile} {B : Books} {l m : List Known}

/-- What no call changes in a part. -/
def core (x : Known) : Name × New × ℕ := (x.name, x.new, x.bits)
/-- The parts of l are among those of m, up to their states. -/
def Sub (l m : List Known) : Prop := (l.map core).Subperm (m.map core)
def Good (p : Profile) (l : List Known) : Prop := ∀ x ∈ l, x.new.Fits p ∧ x.bits < p.slots ∧ x.name.index < 256

theorem Sub.refl (l : List Known) : Sub l l := List.Subperm.refl _
theorem Sub.trans {k : List Known} (a : Sub k l) (b : Sub l m) : Sub k m := List.Subperm.trans a b
theorem Sub.of_eq (h : l.map core = m.map core) : Sub l m := by unfold Sub; rw [h]
theorem Sub.of_sublist (h : l.Sublist m) : Sub l m := (h.map core).subperm
theorem Sub.good (h : Sub l m) (g : Good p m) : Good p l := by
  intro x hx
  obtain ⟨y, hy, e⟩ := List.mem_map.1 (h.subset (List.mem_map_of_mem (f := core) hx))
  simp only [core, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  rw [← e1, ← e2, ← e3]; exact g y hy
theorem Sub.nodup (h : Sub l m) (g : (m.map (·.name)).Nodup) : (l.map (·.name)).Nodup := by
  obtain ⟨k, hp, hs⟩ := h
  have e : ∀ l : List Known, l.map (·.name) = (l.map core).map (·.1) := fun l => by simp [core]
  rw [e] at g ⊢
  exact (hp.map _).nodup_iff.1 (g.sublist (hs.map _))
theorem Sub.names (h : Sub l m) {x : Known} (hx : x ∈ l) : ∃ y ∈ m, y.name = x.name := by
  obtain ⟨y, hy, e⟩ := List.mem_map.1 (h.subset (List.mem_map_of_mem (f := core) hx))
  exact ⟨y, hy, congrArg (·.1) e⟩
theorem Sub.length (h : Sub l m) : l.length ≤ m.length := by simpa using List.Subperm.length_le h
theorem sub_map (f : Known → Known) (h : ∀ x, core (f x) = core x) (l : List Known) : Sub (l.map f) l :=
  .of_eq (by simp [Function.comp_def, h])
theorem core_modify (l : List Known) (i : ℕ) (s : Pool.State) : (l.modify i ({ · with state := s })).map core = l.map core := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_modify]
  split <;> rfl
theorem core_mapIdx (l : List Known) (f : ℕ → Known → Known) (h : ∀ j x, core (f j x) = core x) : (l.mapIdx f).map core = l.map core := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [h]
theorem sub_mark (B : Books) (i : ℕ) (s : Pool.State) : Sub (B.mark i s).parts B.parts := .of_eq (core_modify ..)
theorem sub_swapOut (l : List Known) (i : ℕ) : Sub (swapOut l i) l := by
  by_cases h : i < l.length
  · exact ((swapOut_perm l i h).map core).subperm.trans ((List.eraseIdx_sublist l i).map core).subperm
  · refine .of_sublist ?_
    unfold swapOut
    cases l.getLast? with
    | none => exact .refl _
    | some z => simp only [Option.elim_some]; rw [List.set_eq_of_length_le (by omega)]; exact List.dropLast_sublist _
theorem find_some {x : Name} {i : ℕ} (h : B.find x = some i) : i < B.parts.length ∧ B.parts[i]! ∈ B.parts ∧ B.parts[i]!.name = x := by
  obtain ⟨y, e, hy⟩ := lastWith_some h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [getElem!_pos B.parts i hi]
  exact ⟨hi, List.getElem_mem hi, hy⟩

theorem slots_pos (hp : p.Valid) : 0 < p.slots := by have := hp.packs; omega
theorem bitSlot_lt (hp : p.Valid) {i n : ℕ} (h : i < n) : p.bitSlot i n < p.slots := by
  have hs := slots_pos hp
  unfold Profile.bitSlot upTo
  apply Nat.div_lt_of_lt_mul
  have := Nat.lt_div_mul_add (a := n + p.slots - 1) hs
  omega
theorem slot_lt (hp : p.Valid) {x : New} (h : x.Fits p) : x.slot < p.slots := by
  have := slots_pos hp
  unfold New.Fits at h; split at h <;> omega

/-- B' differs from B in parts and counts alone, and its parts are among those of B. -/
def Thinner (B' B : Books) : Prop := B' = { B with parts := B'.parts, counts := B'.counts } ∧ Sub B'.parts B.parts
theorem Thinner.refl (B : Books) : Thinner B B := ⟨rfl, .refl _⟩
theorem Thinner.trans {A C : Books} (a : Thinner A B) (b : Thinner B C) : Thinner A C :=
  ⟨by rw [a.1, b.1], a.2.trans b.2⟩
theorem Thinner.sound {A : Books} (a : Thinner A B) (h : B.Sound p) : A.Sound p := by
  have g : Good p A.parts := a.2.good h.parts
  rw [a.1]; exact ⟨h.sets, h.numbers, g, h.ready, h.ended⟩
theorem Thinner.apart {A : Books} (a : Thinner A B) (h : B.Apart) : A.Apart := a.2.nodup h
theorem thinner_mark (B : Books) (i : ℕ) (s : Pool.State) : Thinner (B.mark i s) B := ⟨rfl, sub_mark ..⟩
theorem thinner_swap (B : Books) (i : ℕ) : Thinner { B with parts := swapOut B.parts i } B := ⟨rfl, sub_swapOut ..⟩
theorem thinner_spend (B : Books) (x : Name) : Thinner (B.spend x) B :=
  ⟨rfl, sub_map _ (fun y => by split <;> rfl) _⟩
theorem thinner_foldl {α β : Type} (f : β → α → β) (g : β → Books) (h : ∀ b a, Thinner (g (f b a)) (g b)) (l : List α) (b : β) :
    Thinner (g (l.foldl f b)) (g b) := by
  induction l generalizing b with
  | nil => exact .refl _
  | cons a l ih => exact (ih _).trans (h b a)
theorem thinner_release (fault : Bool) (a : Books × List Name) (x : Name) : Thinner (Books.release fault a x).1 a.1 := by
  unfold Books.release
  cases a.1.find x with
  | none => exact .refl _
  | some i => simp only [Option.elim_some]; split; exacts [thinner_swap .., thinner_mark ..]
theorem release_rest (fault : Bool) (l : List Name) (a : Books × List Name) :
    (l.foldl (Books.release fault) a).1.counts = a.1.counts ∧ (l.foldl (Books.release fault) a).2.length ≤ a.2.length + l.length := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    have h : (Books.release fault a x).1.counts = a.1.counts ∧ (Books.release fault a x).2.length ≤ a.2.length + 1 := by
      unfold Books.release
      cases a.1.find x with
      | none => simp
      | some i => simp only [Option.elim_some]; split <;> simp [Books.mark]
    have := ih (Books.release fault a x)
    simp only [List.foldl_cons, List.length_cons]
    exact ⟨this.1.trans h.1, by omega⟩

theorem bind_keeps (hp : p.Valid) (g : Good p B.parts) {o : Order} (ho : o.Sized p) (s : Outcomes) {k : ℕ} (hk : k < o.attempts.length) :
    Thinner (B.bind p o s k).2 B ∧ ∀ r ∈ (B.bind p o s k).1, r.Fits p := by
  have hc := ho.counts
  unfold Books.bind
  dsimp only
  generalize hf : B.find _ = f
  have hC : Thinner (f.elim B fun i => { B with parts := swapOut B.parts i }) B := by
    cases f with
    | none => exact .refl _
    | some i => exact thinner_swap ..
  generalize (f.elim B fun i => ({ B with parts := swapOut B.parts i } : Books)) = C at hC ⊢
  split
  · next i j _ e =>
    refine ⟨(thinner_mark ..).trans hC, ?_⟩
    have a := g _ (find_some hf).2.1
    have b := hC.2.good g _ (find_some e).2.1
    rintro r ⟨⟩
    refine ⟨rfl, rfl, ?_, ?_, slot_lt hp b.1, slot_lt hp a.1⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl)
      · simp only [Order.index]; omega
      · exact b.2.2
      · exact a.2.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl)
      · exact bitSlot_lt hp hk
      · exact b.2.1
      · exact a.2.1
  · exact ⟨hC, nofun⟩
theorem bind_thinner (o : Order) (s : Outcomes) (k : ℕ) : Thinner (B.bind p o s k).2 B := by
  unfold Books.bind
  dsimp only
  generalize B.find _ = f
  have hC : Thinner (f.elim B fun i => { B with parts := swapOut B.parts i }) B := by
    cases f with
    | none => exact .refl _
    | some i => exact thinner_swap ..
  generalize (f.elim B fun i => ({ B with parts := swapOut B.parts i } : Books)) = C at hC ⊢
  split
  · exact (thinner_mark ..).trans hC
  · exact hC
/-- One turn of bindAll. -/
def bindStep (p : Profile) (o : Order) (s : Outcomes) (a : List Ready × Books) (k : ℕ) : List Ready × Books :=
  match Books.bind p a.2 o s k with
  | (some r, B) => (a.1 ++ [r], B)
  | (none, B) => (a.1, { B with counts.void := B.counts.void + 1 })
theorem bindAll_eq (o : Order) (s : Outcomes) : B.bindAll p o s = (List.range o.attempts.length).foldl (bindStep p o s) ([], B) := rfl
theorem bindStep_thinner (o : Order) (s : Outcomes) (a : List Ready × Books) (k : ℕ) : Thinner (bindStep p o s a k).2 a.2 := by
  have h := bind_thinner (p := p) (B := a.2) o s k
  unfold bindStep
  split
  · next e => rwa [e] at h
  · next e => rw [e] at h; exact Thinner.trans ⟨rfl, .refl _⟩ h
theorem bindAll_thinner (o : Order) (s : Outcomes) : Thinner (B.bindAll p o s).2 B :=
  thinner_foldl (bindStep p o s) (·.2) (bindStep_thinner o s) _ ([], B)
theorem bindAll_ready (hp : p.Valid) (g : Good p B.parts) {o : Order} (ho : o.Sized p) (s : Outcomes) :
    ∀ r ∈ (B.bindAll p o s).1, r.Fits p := by
  rw [bindAll_eq]
  have : ∀ (l : List ℕ) (a : List Ready × Books), (∀ k ∈ l, k < o.attempts.length) → Good p a.2.parts → (∀ r ∈ a.1, r.Fits p) →
      ∀ r ∈ (l.foldl (bindStep p o s) a).1, r.Fits p := by
    intro l
    induction l with
    | nil => exact fun a _ _ h => h
    | cons k l ih =>
      intro a hl ga ha
      refine ih _ (fun j hj => hl j (List.mem_cons_of_mem _ hj)) ((bindStep_thinner o s a k).2.good ga) ?_
      have h := (bind_keeps hp ga ho s (hl k List.mem_cons_self)).2
      unfold bindStep
      split
      · next r C e =>
        rw [e] at h
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact ha x hx
        · rw [List.mem_singleton.1 hx]; exact h r rfl
      · exact ha
  exact this _ _ (fun k hk => List.mem_range.1 hk) g nofun

theorem mem_made {o : Order} {s : Outcomes} {k : profile.Kind} {good : List Bool} {x : Known} (h : x ∈ B.made p o s k good) :
    ∃ i, ∃ hi : i < (o.news k).length, x.name = ⟨s.digest, o.index k i⟩ ∧ x.new = (o.news k)[i] ∧ x.bits = p.bitSlot i (o.news k).length := by
  obtain ⟨⟨y, i⟩, hy, rfl⟩ := List.mem_map.1 h
  obtain ⟨hi, e⟩ := List.mem_zipIdx' (List.mem_filter.1 hy).1
  exact ⟨i, hi, rfl, e, rfl⟩
theorem made_nodup (o : Order) (s : Outcomes) (k : profile.Kind) (good : List Bool) : ((B.made p o s k good).map (·.name)).Nodup := by
  unfold Books.made
  rw [List.map_map]
  have h : (((o.news k).zipIdx.filter (good[·.2]!)).map (·.2)).Nodup :=
    List.Nodup.sublist (List.filter_sublist.map _) (by simpa using List.nodup_range' ..)
  have e : ((fun x : Known => x.name) ∘ fun x : New × ℕ => (⟨⟨s.digest, o.index k x.2⟩, ⟨s.rid, o.index k x.2, B.preparers, o.online⟩, k, x.1,
      p.bitSlot x.2 (o.news k).length, .locked⟩ : Known)) = (fun i => (⟨s.digest, o.index k i⟩ : Name)) ∘ (·.2) := rfl
  rw [e, ← List.map_map]
  refine h.map fun a b e => ?_
  simp only [Name.mk.injEq, true_and] at e
  cases k <;> simp only [Order.index] at e <;> omega

end Refine.Yedoma.Proof.Coordinator
