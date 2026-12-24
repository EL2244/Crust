import Refine.Yedoma.Proof.Coordinator.Needs
import Refine.Yedoma.Proof.Coordinator.Fits
/-! # The calls on the books keep them sound -/
noncomputable section
namespace Refine.Yedoma.Proof.Coordinator
open Aeneas Aeneas.Std Rust yedoma Classical
variable {p : Profile} {B : Books}

/-- The books once the listed names are forgotten, and the size of the batch. -/
def cleared (B : Books) : Books := { B with stale := B.stale.drop B.asked, asked := 0 }
def sizeOf (p : Profile) (B : Books) (n : ℕ) : ℕ := Planning.whole (max (n - B.ready.length) 1) p.slots
theorem order_cases (p : Profile) (B : Books) (busy : Bool) (n : ℕ) (salts : List Common.Bytes) :
    (∃ e, B.order p busy n salts = (.error e, B)) ∨ sizeOf p B n ≤ 64 ∧ ∃ g ≤ 64, B.order p busy n salts =
      (.ok { ((cleared B).plan p (sizeOf p B n)).1 with gates := g }, ((cleared B).plan p (sizeOf p B n)).2) := by
  unfold Books.order
  dsimp only
  split
  · exact .inl ⟨_, rfl⟩
  · next h =>
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨by unfold sizeOf; omega, _, Nat.min_le_right _ _, rfl⟩
theorem sizeOf_facts (hp : p.Valid) (n : ℕ) : p.slots ∣ sizeOf p B n ∧ 0 < sizeOf p B n := by
  have hs := slots_pos hp
  refine ⟨Dvd.intro_left _ rfl, Nat.mul_pos (Nat.div_pos ?_ hs) hs⟩
  omega
theorem order_small {busy n salts} (h : B.Small) : (B.order p busy n salts).2.Small := by
  rcases order_cases p B busy n salts with ⟨e, he⟩ | ⟨-, g, -, he⟩ <;> rw [he]
  · exact h
  obtain ⟨t, parts, e, hb⟩ := plan_books (p := p) (B := cleared B) (sizeOf p B n)
  have len : parts.length = B.parts.length := by simpa [cleared] using congrArg List.length e
  rw [hb]
  refine ⟨?_, h.2⟩
  have := h.1
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cleared, List.length_drop] at *
  omega
theorem order_sound {busy n salts} (hp : p.Valid) (h : B.Sound p) : (B.order p busy n salts).2.Sound p := by
  rcases order_cases p B busy n salts with ⟨e, he⟩ | ⟨h64, g, -, he⟩ <;> rw [he]
  · exact h
  obtain ⟨t, parts, e, hb⟩ := plan_books (p := p) (B := cleared B) (sizeOf p B n)
  obtain ⟨s, f, -, -, ht⟩ := plan_fair (B := cleared B) hp (sizeOf_facts hp n).1 (sizeOf_facts hp n).2 h64 h.numbers.2
  rw [hb] at ht ⊢
  exact ⟨h.sets, ⟨Nat.zero_le _, ht ▸ f.turn⟩, (Sub.of_eq e).good h.parts, h.ready, h.ended⟩
theorem order_apart {busy n salts} (h : B.Apart) : (B.order p busy n salts).2.Apart := by
  rcases order_cases p B busy n salts with ⟨e, he⟩ | ⟨-, g, -, he⟩ <;> rw [he]
  · exact h
  obtain ⟨t, parts, e, hb⟩ := plan_books (p := p) (B := cleared B) (sizeOf p B n)
  rw [hb]
  exact (Sub.of_eq e).nodup h
theorem plansFit : PlansFit := by
  intro p B busy n salts o B' hp h run
  have sound := order_sound (busy := busy) (n := n) (salts := salts) hp h
  have apart := order_apart (p := p) (B := B) (busy := busy) (n := n) (salts := salts)
  rw [run] at sound apart
  rcases order_cases p B busy n salts with ⟨e, he⟩ | ⟨h64, g, hg, he⟩ <;> rw [he] at run
  · cases run
  obtain ⟨t, parts, e, hb⟩ := plan_books (p := p) (B := cleared B) (sizeOf p B n)
  obtain ⟨s, f, pos, ho, -⟩ := plan_fair (B := cleared B) hp (sizeOf_facts hp n).1 (sizeOf_facts hp n).2 h64 h.numbers.2
  rw [ho, hb] at run
  obtain ⟨⟨⟩, rfl⟩ := Prod.mk.inj run
  have sized : (planned p (cleared B) s g).Sized p := planned_sized f h64 h.parts hg
  refine ⟨sound, sized, fun ha => ⟨apart ha, ⟨?_, fun x hx => ?_, sized.range, planned_once f ha g⟩, ⟨h.sets.1, ?_⟩,
    planned_fits f hp h.parts ha g e⟩⟩
  · have := sized.counts
    simp only [planned, blocks_length] at this ⊢
    omega
  · have a := sized.new x hx
    have := hp.sizes
    have := hp.packs
    unfold New.Fits at a
    split at a <;> omega
  · simp only [planned]
    split
    · exact ⟨and_eq_of_none h.sets.2.2.2.2.1, h.sets.2.2.1⟩
    · exact ⟨UScalar.eq_of_val_eq (by simp), by simp [card, listed]⟩
theorem empty_sound {a b c : U32} (h : card a = p.m ∧ a.val < 2 ^ p.n ∧ Books.Admits p a b c) :
    (Books.empty a b c).Sound p ∧ (Books.empty a b c).Apart :=
  ⟨⟨h, by simp [Books.empty], nofun, nofun, nofun⟩, List.nodup_nil⟩
theorem ask_keeps (h : B.Sound p) (ha : B.Apart) : B.ask.2.Sound p ∧ B.ask.2.Apart :=
  ⟨⟨h.sets, ⟨Nat.min_le_left _ _, h.numbers.2⟩, h.parts, h.ready, nofun⟩, ha⟩
/-- The books after the new parts are noted. -/
def noted (p : Profile) (B : Books) (o : Order) (s : Outcomes) : Books :=
  { B with parts := B.parts ++ B.made p o s .Kept s.kept ++ B.made p o s .Fresh s.fresh }
theorem pass_parts (o : Order) (s : Outcomes) : Sub (B.pass p o s).parts (noted p B o s).parts :=
  (sub_map _ (fun x => by split <;> rfl) _).trans (bindAll_thinner o s).2
theorem pass_sound {o : Order} {s : Outcomes} (hp : p.Valid) (h : B.Sound p) (ho : o.Sized p) : (B.pass p o s).Sound p := by
  have hc := ho.counts
  have g : Good p (noted p B o s).parts := by
    intro x hx
    simp only [noted, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact h.parts x hx
    all_goals
      obtain ⟨i, hi, e1, e2, e3⟩ := mem_made hx
      rw [e1, e2, e3]
      refine ⟨ho.new _ ?_, bitSlot_lt hp hi, ?_⟩
    · exact List.mem_append_left _ (by simp [Order.news])
    · simp only [Order.news, if_true] at hi; simp only [Order.index]; omega
    · exact List.mem_append_right _ (by simp [Order.news])
    · simp only [Order.news, reduceCtorEq, if_false] at hi; simp only [Order.index]; omega
  have t := (bindAll_thinner (p := p) (B := noted p B o s) o s).1
  have r := bindAll_ready (B := noted p B o s) hp g ho s
  have e : B.pass p o s = { B with
      parts := (B.pass p o s).parts, counts := (B.pass p o s).counts, gates := (B.pass p o s).gates
      ready := ((noted p B o s).bindAll p o s).1.reverse ++ B.ready, ended := some (s.digest, o) } := by
    show Books.pass p B o s = _
    unfold Books.pass
    dsimp only [noted] at t ⊢
    rw [t]
  rw [e]
  refine ⟨h.sets, h.numbers, (pass_parts o s).good g, fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact r x (List.mem_reverse.1 hx)
    · exact h.ready x hx
  · rintro _ ⟨⟩; exact ho
theorem pass_apart {o : Order} {s : Outcomes} (ha : B.Apart) (new : ∀ x ∈ B.parts, x.name.batch ≠ s.digest) : (B.pass p o s).Apart := by
  refine (pass_parts o s).nodup ?_
  simp only [noted, List.map_append, List.append_assoc]
  refine List.nodup_append.2 ⟨ha, List.nodup_append.2 ⟨made_nodup .., made_nodup .., ?_⟩, ?_⟩
  · intro a h1 b h2 e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h1
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h2
    obtain ⟨i, hi, e1, -⟩ := mem_made hx
    obtain ⟨j, hj, e2, -⟩ := mem_made hy
    rw [e1, e2] at e
    simp only [Order.news, if_true] at hi
    simp only [Name.mk.injEq, Order.index, true_and] at e
    omega
  · intro a h1 b h2 e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h1
    rw [← List.map_append] at h2
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h2
    refine new x hx ?_
    rw [e]
    rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨i, hi, e1, -⟩ := mem_made hy <;> rw [e1]
theorem fail_keeps (h : B.Sound p) : B.fail.Sound p ∧ (B.Apart → B.fail.Apart) := by
  have s : Sub B.fail.parts B.parts := .of_sublist List.filter_sublist
  refine ⟨⟨h.sets, ⟨?_, h.numbers.2⟩, s.good h.parts, fun r hr => h.ready r (List.mem_filter.1 hr).1, nofun⟩, s.nodup⟩
  have := h.numbers.1
  simp only [Books.fail, List.length_append]; omega
theorem discard_keeps (h : B.Sound p) : B.discard.Sound p ∧ B.discard.Apart :=
  ⟨⟨h.sets, ⟨Nat.zero_le _, h.numbers.2⟩, nofun, nofun, nofun⟩, List.nodup_nil⟩
theorem close_shape (r : Request) (kept : List Name) (spent : U32) (fault : Bool) :
    ∃ parts more gone approved, Sub parts B.parts ∧ more.length ≤ r.gates.length ∧
      gone.length ≤ r.attempts.length + kept.length + r.gates.length ∧
      B.close r kept spent fault = { B with parts := parts, gates := B.gates ++ more, stale := B.stale ++ gone, approved := approved } := by
  have t := thinner_foldl (Books.release fault) (·.1) (thinner_release fault) kept (B, r.attempts)
  have u := release_rest fault kept (B, r.attempts)
  unfold Books.close
  generalize kept.foldl (Books.release fault) (B, r.attempts) = a at t u
  obtain ⟨C, gone⟩ := a
  dsimp only at t u ⊢
  have f : ∀ q : Name × ℕ → Bool, (r.gates.zipIdx.filter q).length ≤ r.gates.length := fun q => by
    simpa using List.length_filter_le q r.gates.zipIdx
  refine ⟨C.parts, _, _, _, t.2, ?_, ?_, by rw [t.1, u.1]⟩
  · simpa using f _
  · have g : ∀ (c : Prop) [Decidable c] (l : List (Name × U32)), (if c then [] else l).length ≤ l.length := fun c _ l => by
      split <;> simp
    refine (g _ _).trans ?_
    simp only [List.length_map, List.length_append]
    exact Nat.add_le_add u.2 (f _)
theorem close_keeps {r kept spent fault} (h : B.Sound p) :
    (B.close r kept spent fault).Sound p ∧ (B.Apart → (B.close r kept spent fault).Apart) := by
  obtain ⟨parts, more, gone, approved, s, -, -, e⟩ := close_shape (B := B) r kept spent fault
  rw [e]
  refine ⟨⟨h.sets, ⟨?_, h.numbers.2⟩, s.good h.parts, h.ready, h.ended⟩, s.nodup⟩
  have := h.numbers.1
  simp only [List.length_append]; omega
theorem close_loose {r : Request} {kept : List Name} {spent fault} (h : B.Small) (ha : r.attempts.length ≤ 16) (hg : r.gates.length ≤ 2)
    (hk : kept.length ≤ 16) : Loose (B.close r kept spent fault) := by
  obtain ⟨parts, more, gone, approved, s, h1, h2, e⟩ := close_shape (B := B) r kept spent fault
  rw [e]
  refine ⟨?_, (loose_of_small h).2⟩
  have := h.1
  have := s.length
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.length_append] at *
  omega
theorem taken_keeps (h : B.Sound p) : B.taken.Sound p ∧ (B.Apart → B.taken.Apart) ∧ (∀ r ∈ B.next, r.Fits p) ∧ B.next.length = B.wanted ∧
    B.wanted ≤ 16 ∧ ∀ m, (B.request m).gates.length = B.gated := by
  refine ⟨⟨h.sets, h.numbers, h.parts, fun r hr => h.ready r (List.mem_of_mem_take hr), h.ended⟩, id,
    fun r hr => h.ready r (List.mem_of_mem_drop (List.mem_reverse.1 hr)), ?_, ?_, fun m => ?_⟩
  · simp only [Books.next, List.length_reverse, List.length_drop, Books.wanted]; omega
  · simp only [Books.wanted]; omega
  · simp only [Books.request, List.length_drop, Books.gated]; omega
theorem spend_keeps (l : List Name) (h : B.Sound p) : (l.foldl Books.spend B).Sound p ∧ (B.Apart → (l.foldl Books.spend B).Apart) :=
  have t := thinner_foldl Books.spend id thinner_spend l B
  ⟨t.sound h, t.apart⟩

end Refine.Yedoma.Proof.Coordinator
