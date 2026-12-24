import Ogive.Proof.Three.TidyGrow
/-! # Pools and blocks stay tidy -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front
set_option maxRecDepth 8000
variable {Γ : Setting} {v : Way} {a : Rho × Mat} {x₀ : Option Pair} {β β' : Books Γ} {e e' : Extra Γ}

theorem seated_inj {S : Seats Γ} (h : Seated .three S) : Injective S := StrictMono.injective h
theorem honest_place {S : Seats Γ} (h : Seated .three S) : ∃ l, S l ≠ Γ.u := by
  by_contra k; push Not at k
  exact absurd (seated_inj h ((k 0).trans (k 1).symm)) (by decide)
theorem isSome_ext {X : Type} {o o' : Option X} (h : ∀ k, o = some k → o' = some k) (k : o.isSome) : o'.isSome := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 k; rw [h y hy]; rfl
/-- A mark after free is an attempt of the list or an old mark. -/
theorem free_mark {i i' : Γ.Party} {l : List Attempt} {y x} (h : (e.free i l).mark i' y = some x) : i' = i ∧ x ∈ l ∧ y = (x.pid, x.j) ∨ e.mark i' y = some x := by
  by_cases k : i' = i
  · subst k
    simp only [Extra.free, update_self] at h
    cases m : l.find? fun a => (a.pid, a.j) = y with
    | none => rw [m] at h; exact .inr h
    | some z => rw [m] at h; cases h; exact .inl ⟨rfl, List.mem_of_find?_eq_some m, (of_decide_eq_true (List.find?_some (p := fun a : Attempt => decide ((a.pid, a.j) = y)) m)).symm⟩
  · simp only [Extra.free, update_of_ne k] at h; exact .inr h
theorem unmark_mark {i i' : Γ.Party} {l y x} (h : (e.unmark i l).mark i' y = some x) : (i' = i → y ∉ l) ∧ e.mark i' y = some x := by
  by_cases k : i' = i
  · subst k
    simp only [Extra.unmark, update_self] at h
    split_ifs at h with m; exact ⟨fun _ => m, h⟩
  · simp only [Extra.unmark, update_of_ne k] at h; exact ⟨fun m => (k m).elim, h⟩
theorem mem_blockAt {P : Pool Γ} {pid b K w ct x} : x ∈ blockAt P pid b K w ct ↔ ∃ t : Fin 64, t.val < K ∧ x = ⟨pid, b + t, P.toss, w t, ct⟩ := by
  simp only [blockAt, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, eq_comm (a := x)]
namespace TidyBlocks
variable (t : TidyBlocks β e) (g : Grows β e β' e')
include t g
theorem pools' (h : β'.pools = β.pools) (pid P) (k : β'.pools pid = some P) : Seated .three P.S ∧ β'.key.isSome ∧ β'.base pid + P.J ≤ β'.tosses := by
  rw [h] at k; obtain ⟨s, m, n⟩ := t.pools pid P k
  exact ⟨s, isSome_ext g.key m, by rw [g.base pid (by rw [k]; rfl)]; exact n.trans g.tosses⟩
theorem sent' {i pid b K x} (k : β.sent (i, pid, b) = some (K, x)) :
    ∃ P ∈ β'.pools pid, Sits i P ∧ 1 ≤ K ∧ K ≤ 64 ∧ b + K ≤ P.J ∧ b + K ≤ e'.next (i, pid) ∧ (padsOf K x.2).isSome :=
  let ⟨P, m, s, h₁, h₂, h₃, h₄, h₅⟩ := t.sent i pid b K x k; ⟨P, g.pools _ _ m, s, h₁, h₂, h₃, h₄.trans (g.next _), h₅⟩
theorem opens' {i pid b o} (k : β.opens (i, pid, b) = some o) :
    ∃ x P, β'.sent (i, pid, b) = some (o.K, x) ∧ β'.seat i pid = some P ∧ o.cm P.p = x.1 ∧ o.sum = below o.K o.sum :=
  let ⟨x, P, h₁, h₂, h₃⟩ := t.opens i pid b o k; ⟨x, P, g.sent _ _ h₁, seat_ext g.pools h₂, h₃⟩
theorem plan' {pid b K w} (k : e.plan (pid, b) = some (K, w)) : w = below K w ∧ ∃ P ∈ β'.pools pid, ∃ cm sum, β'.Complete P.S pid b K cm sum :=
  let ⟨h, P, m, cm, sum, c⟩ := t.plan pid b K w k; ⟨h, P, g.pools _ _ m, cm, sum, complete_mono g.opens c⟩
theorem taken' {y} (k : y ∈ e.taken) : (β'.opens y).isSome ∧ (e'.plan y.2).isSome := ⟨g.opens.isSome (t.taken y k).1, g.plan.isSome (t.taken y k).2⟩
theorem mark' {i y x} (k : e.mark i y = some x) : y = (x.pid, x.j) ∧ Held β' e' i x := ⟨(t.mark i y x k).1, (t.mark i y x k).2.mono g⟩
end TidyBlocks
section
variable {i : Γ.Party} {pid ct : Hash} {b K : ℕ} {P : Pool Γ} {cm sum}
theorem opens_note (t : TidyBlocks β e) (g : Grows β e β' e') (pre : Pre β e (.open i pid b K cm sum)) (s : β.seat i pid = some P)
    (c : (β.sent (i, pid, b)).map (·.2.1) = some (cm P.p)) (i' pid' b' o) (k : (noteOpen β i pid b ⟨K, cm, sum, ct⟩).opens (i', pid', b') = some o) :
    ∃ x P, β'.sent (i', pid', b') = some (o.K, x) ∧ β'.seat i' pid' = some P ∧ o.cm P.p = x.1 ∧ o.sum = below o.K o.sum := by
  rcases update_some k with ⟨m, rfl⟩ | ⟨-, k⟩
  · cases m
    obtain ⟨⟨x, h⟩, -, u⟩ := pre
    rw [h] at c
    exact ⟨x, P, g.sent _ _ h, seat_ext g.pools s, (Option.some.inj c).symm, u⟩
  · exact t.opens' g k
theorem contents_note (t : TidyBlocks β e) (c : ∀ y o, β.opens y = some o → o.ct = ct → y.2 = (pid, b) ∧ o = ⟨K, cm, sum, ct⟩) (y y' o o')
    (k : (noteOpen β i pid b ⟨K, cm, sum, ct⟩).opens y = some o) (k' : (noteOpen β i pid b ⟨K, cm, sum, ct⟩).opens y' = some o') (h : o.ct = o'.ct) :
    y.2 = y'.2 ∧ o = o' := by
  rcases update_some k with ⟨rfl, rfl⟩ | ⟨-, k⟩ <;> rcases update_some k' with ⟨rfl, rfl⟩ | ⟨-, k'⟩
  exacts [⟨rfl, rfl⟩, (c _ _ k' h.symm).imp .symm .symm, c _ _ k h, t.contents _ _ _ _ k k' h]
/-- A content that is complete after an Open was complete before, or is the content of this Open. -/
theorem complete_note (pre : Pre β e (.open i pid b K cm sum)) (t : TidyBlocks β e) (s : β.seat i pid = some P) {pid' b' P' K' cm' sum'}
    (m : β.pools pid' = some P') (k : (noteOpen β i pid b ⟨K, cm, sum, ct⟩).Complete P'.S pid' b' K' cm' sum') :
    β.Complete P'.S pid' b' K' cm' sum' ∨ (pid', b') = (pid, b) ∧ (noteOpen β i pid b ⟨K, cm, sum, ct⟩).Complete P.S pid b K cm sum := by
  by_cases h : (pid', b') = (pid, b)
  · cases h
    obtain ⟨⟨x, h⟩, -⟩ := pre
    obtain ⟨P₀, m', ⟨hu, p, hp⟩, -⟩ := t.sent _ _ _ _ _ h
    obtain rfl : P₀ = P' := Option.some.inj (Option.mem_def.1 m' ▸ m)
    obtain ⟨o, ho, h₁, h₂, h₃⟩ := k p (hp ▸ hu)
    rw [hp] at ho
    obtain rfl : o = ⟨K, cm, sum, ct⟩ := Option.some.inj ((Option.mem_def.1 ho).symm.trans (update_self ..))
    cases h₁; cases h₂; cases h₃
    exact .inr ⟨rfl, (seat_eq s m).1 ▸ k⟩
  · refine .inl fun l hl => ?_
    obtain ⟨o, ho, h'⟩ := k l hl
    exact ⟨o, (update_of_ne (fun m => h (congrArg (·.2) m)) _ _).symm.trans ho, h'⟩
end
theorem tidyBlocks (t : Tidy v β e) {x r} (pre : Pre β e x) (h : Next v a x₀ β e x r β' e') (fine : e'.Fine) : TidyBlocks β' e' := by
  have g := grows t pre h fine
  have b := t.blocks
  cases h with
  | dead h => exact (h fine).elim
  | idle => exact b
  | deal => exact { b with pools := b.pools' g rfl }
  | toss pid S J named toss =>
    obtain ⟨key, new, s, -, cap⟩ := pre
    refine { b with
      cap := cap, pools := fun p P k => ?_, bases := fun p p' P P' k k' ne => ?_, sent := fun _ _ _ _ _ k => b.sent' g k, opens := fun _ _ _ _ k => b.opens' g k
      plan := fun _ _ _ _ k => b.plan' g k, planned := fun p c P K cm sum k m => ?_, mark := fun _ _ _ k => b.mark' g k }
    · rcases update_some k with ⟨rfl, rfl⟩ | ⟨ne, k⟩
      · exact ⟨s, key, le_of_eq (congrArg (· + J) (update_self ..))⟩
      · obtain ⟨h₁, h₂, h₃⟩ := b.pools p P k
        exact ⟨h₁, h₂, by dsimp only; rw [update_of_ne ne]; omega⟩
    · dsimp only
      rcases update_some k with ⟨rfl, rfl⟩ | ⟨n, u⟩ <;> rcases update_some k' with ⟨rfl, rfl⟩ | ⟨n', u'⟩
      · exact (ne rfl).elim
      · rw [update_self, update_of_ne n']; exact .inr (b.pools _ _ u').2.2
      · rw [update_self, update_of_ne n]; exact .inl (b.pools _ _ u).2.2
      · rw [update_of_ne n, update_of_ne n']; exact b.bases _ _ _ _ u u' ne
    · rcases update_some k with ⟨rfl, rfl⟩ | ⟨-, k⟩
      · obtain ⟨l, hl⟩ := honest_place s
        obtain ⟨o, ho, -⟩ := m l hl
        obtain ⟨y, -, h, -⟩ := b.opens _ _ _ _ ho
        obtain ⟨_, h, -⟩ := b.sent _ _ _ _ _ h
        rw [new] at h; cases h
      · exact b.planned p c P K cm sum k m
  | commitNo => exact { b with sent := fun _ _ _ _ _ k => b.sent' g k }
  | @commit i pid c K P x _ s pads =>
    obtain ⟨P₀, m, sit, h₁, h₂, h₃, h₄⟩ := pre
    refine { b with sent := fun _ _ _ _ _ k => ?_, ranges := fun i' p c' c'' K' x' k k' lt => ?_, opens := fun _ _ _ _ k => b.opens' g k }
    · rcases update_some k with ⟨n, u⟩ | ⟨-, k⟩
      · cases n; cases u; exact ⟨P₀, m, sit, h₁, h₂, h₄, by dsimp only; rw [update_self], pads⟩
      · exact b.sent' g k
    · obtain ⟨y, k'⟩ := Option.isSome_iff_exists.1 k'
      rcases update_some k with ⟨n, u⟩ | ⟨-, u⟩ <;> rcases update_some k' with ⟨n', u'⟩ | ⟨-, u'⟩
      · cases n; cases n'; omega
      · cases n; obtain ⟨_, -, -, _, -, -, _, -⟩ := b.sent _ _ _ y.1 y.2 u'; omega
      · cases n'; obtain ⟨_, -, -, _, -, -, _, -⟩ := b.sent _ _ _ _ _ u; omega
      · exact b.ranges _ _ _ _ _ _ u (by rw [u']; rfl) lt
  | «open» ct y s c same no =>
    exact { b with
      opens := opens_note b g pre s c, contents := contents_note b same, plan := fun _ _ _ _ k => b.plan' g k
      planned := fun _ _ _ _ _ _ m k => (complete_note pre b s m k).elim (b.planned _ _ _ _ _ _ m) fun h => (no h.2).elim
      taken := fun _ k => b.taken' g k, mark := fun _ _ _ k => b.mark' g k }
  | complete ct y w s c same yes cut =>
    refine { b with
      opens := opens_note b g pre s c, contents := contents_note b same, plan := fun _ _ _ _ k => ?_
      planned := fun _ _ _ _ _ _ m k => (complete_note pre b s m k).elim (fun k => g.plan.isSome (b.planned _ _ _ _ _ _ m k)) fun h => ?_
      taken := fun _ k => b.taken' g k, mark := fun _ _ _ k => b.mark' g k }
    · rcases update_some k with ⟨n, u⟩ | ⟨-, k⟩
      · cases n; cases u
        obtain ⟨P₀, m, S, -⟩ := seat_pool s
        exact ⟨cut, P₀, m, _, _, S ▸ yes⟩
      · exact b.plan' g k
    · rw [h.1]; dsimp only; rw [update_self]; rfl
  | @take i pid c K sd P o l w s ho plan =>
    refine { b with taken := fun y k => ?_, mark := fun i' y x k => ?_ }
    · rcases List.mem_cons.1 k with rfl | k
      · exact ⟨by show (β.opens _).isSome; rw [ho]; rfl, by show (e.plan _).isSome; rw [plan]; rfl⟩
      · exact b.taken' g k
    · rcases free_mark k with ⟨rfl, m, rfl⟩ | k
      · obtain ⟨u, hu, rfl⟩ := mem_blockAt.1 m
        obtain ⟨⟨o', ho', rfl⟩, -⟩ := pre
        obtain rfl : o' = o := Option.some.inj (Option.mem_def.1 ho' ▸ ho)
        obtain ⟨P₀, m, -, toss, -⟩ := seat_pool s
        exact ⟨rfl, c, o', _, P₀, u, List.mem_cons_self, ho, plan, m, hu, by rw [← toss, show below o'.K w u = w u from if_pos hu]⟩
      · exact b.mark' g k
  | list => exact { b with mark := fun _ _ _ k => b.mark' g (unmark_mark k).2 }
  | opening => exact { b with mark := fun _ _ _ k => b.mark' g (unmark_mark k).2 }
  | shows h =>
    refine { b with mark := fun i' y x k => ?_ }
    rcases free_mark k with ⟨rfl, m, rfl⟩ | k
    · obtain ⟨_, -, -, -, -, -, -, -, -, -, held⟩ := t.lists.lists _ _ _ (at_iff.1 h).1
      exact ⟨rfl, (held x (List.mem_of_mem_drop m)).1.mono g⟩
    · exact b.mark' g k
  | _ => exact { b with }
end Ogive.Three.Proof
