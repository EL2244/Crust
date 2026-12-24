import EarnedProperties.Witness.FallsBase
/-! # One signer set: wins by falls, what a fall shows, and a session of honest parties -/
noncomputable section
namespace EarnedProperties.Wit.One
open Classical Finset Function Common RimeCapped Row RimeEarned Fixed
open RimeCapped.Wit (Can Is Ora Steady can_bind can_map can_pure can_sample can_call can_via can_each test_bind)
open scoped ENNReal
variable {ρ : Row} {pr : Price} {D : RimeCapped.Draws ρ} {a : Rho × Mat} {x : Fin ρ.T → Pair} {g : (z : _) → ValA D z} {s s' : Fixed.State ρ} {l : Fin ρ.T}
  {α β : Type}

/-- The answers as the party l reads them. -/
abbrev ora (g : (z : _) → ValA D z) (l : Fin ρ.T) : Ora D := .of (fun y => g (.inl y)) (fun c => g (.inr (.inl c))) fun d => g (.inr (.inr (l, d)))
theorem can_as {p : RimeCapped.Code D α} {v} (c : Can (By g) (p.via (asParty D l)) v) : Can (ora g l).rel p v :=
  (can_via.1 c).mono fun | .inl _, _, k => ⟨can_call.1 k, trivial⟩ | .inr (.inl _), _, k => can_call.1 k | .inr (.inr _), _, k => can_call.1 k
theorem fits (f : ∀ z, g z ∈ (lawA D z).support) (l) : (ora g l).Fits := ⟨fun c => f (.inr (.inl c)), fun _ _ _ e e' => e.trans e'.symm⟩
variable (pr a x g) in
abbrev Goes (p : Lead D α) := Leads g (Fixed.answer pr D a x) p
abbrev seen (s : Fixed.State ρ) (l : Fin ρ.T) : RimeCapped.State ρ := { (s.seats l).state with key := s.key, gid := s.gid }
theorem goes_ask {m v} (c : Goes pr a x g (call (Fixed.Move.ask l m)) s v s') (b : barred D m = none) :
    ∃ t p k, Can (ora g l).rel (party pr D l a (x l) m (seen s l, (s.seats l).purse)) (v, t, p) ∧ s' = { s with seats := update s.seats l ⟨t, p, k⟩ } := by
  have c := c.call
  rw [Fixed.answer, b, Option.elim_none] at c
  obtain ⟨⟨⟨r, t, p⟩, k⟩, d, e⟩ := can_map.1 c
  cases e
  exact ⟨t, p, k, can_as (can_unlog d), rfl⟩
/-- The two states agree on all that the wins read. -/
structure Alike (s s' : Fixed.State ρ) : Prop where
  top : s'.key = s.key ∧ s'.gid = s.gid ∧ s'.fallen = s.fallen
  seat : ∀ l, (s'.seats l).state.books = (s.seats l).state.books ∧ (s'.seats l).state.approved = (s.seats l).state.approved ∧
    (s'.seats l).state.flagged = (s.seats l).state.flagged ∧ (s'.seats l).purse = (s.seats l).purse
theorem Alike.refl (s : Fixed.State ρ) : Alike s s := ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
theorem Alike.put {s₀} (A : Alike s₀ s) (k) : Alike s₀ { s with seats := update s.seats l ⟨seen s l, (s.seats l).purse, k⟩ } := ⟨A.top, fun l' => by
  by_cases e : l' = l
  · subst e; simpa only [update_self] using A.seat l'
  · simpa only [update_of_ne e] using A.seat l'⟩
theorem goes_hash {s₀} (y s v s') (A : Alike s₀ s) (c : Goes pr a x g (send D l (.hash y)) s v s') : v = g (.inl y) ∧ Alike s₀ s' := by
  obtain ⟨t, p, k, d, rfl⟩ := goes_ask c rfl
  obtain ⟨w, d, e⟩ := can_map.1 d
  obtain ⟨_, d', rfl⟩ := can_map.1 (show Can (ora g l).rel ((·, seen s l) <$> Code.hash D y) w from d)
  cases e
  exact ⟨(can_call.1 d').1, A.put k⟩
theorem goes_cell {s₀ z v} (A : Alike s₀ s) (c : Goes pr a x g (send D l (.ask z)) s v s') : v = g (.inr (.inl z)) ∧ Alike s₀ s' := by
  obtain ⟨t, p, k, d, rfl⟩ := goes_ask c rfl
  obtain ⟨w, d, e⟩ := can_map.1 d
  obtain ⟨_, d', rfl⟩ := can_map.1 (show Can (ora g l).rel ((·, seen s l) <$> Code.ask D z) w from d)
  cases e
  exact ⟨can_call.1 d', A.put k⟩
theorem Alike.clear (A : Alike s s') {cp w msg y} : l ∈ s'.clear cp w msg y ↔ l ∈ s.clear cp w msg y := by
  obtain ⟨a1, a2, a3, a4⟩ := A.seat l
  simp only [mem_clear, A.top.2.2, a1, a2, a3, a4]
/-- The parties of W fall, and nothing else changes. -/
theorem goes_falls {W : Finset (Fin ρ.T)} {f : Fin ρ.T → Lead D β} {val : Fin ρ.T → β}
    (hf : ∀ l s v s', Goes pr a x g (f l) s v s' → v = val l ∧ s' = if l ∈ W then { s with fallen := insert l s.fallen } else s) {v}
    (c : Goes pr a x g (each _ f) s v s') : v = val ∧ s' = { s with fallen := s.fallen ∪ W } := by
  obtain ⟨⟨F, rfl, h1, h2⟩, e⟩ := c.each (I := fun u => ∃ F, u = { s with fallen := F } ∧ s.fallen ⊆ F ∧ F ⊆ s.fallen ∪ W) (P := fun _ _ => True)
    (E := fun l w u => w = val l ∧ (l ∈ W → l ∈ u.fallen)) (fun l u w u' ⟨F, e, h1, h2⟩ _ c => by
      obtain ⟨rfl, rfl⟩ := hf l u w u' c
      subst e
      split_ifs with q
      · exact ⟨⟨_, rfl, h1.trans (subset_insert ..), insert_subset (mem_union_right _ q) h2⟩, ⟨rfl, fun _ => mem_insert_self ..⟩,
          fun _ _ => ⟨id, fun _ z => ⟨z.1, fun y => mem_insert_of_mem (z.2 y)⟩⟩⟩
      · exact ⟨⟨_, rfl, h1, h2⟩, ⟨rfl, fun y => absurd y q⟩, fun _ _ => ⟨id, fun _ => id⟩⟩) ⟨_, rfl, Subset.refl _, subset_union_left⟩ fun _ => trivial
  exact ⟨funext fun l => (e l).1, by rw [Subset.antisymm h2 (union_subset h1 fun l q => (e l).2 q)]⟩
theorem goes_forge {o W x' msg F v} (c : Goes pr a x g (forge D o W x' a msg) (Fixed.start F) v s') : s'.fallen = F ∪ W ∧
    ((∀ l ∉ W, x l = x') → v = blanked (fun y => g (.inl y)) a msg ∧ Alike { Fixed.start (F ∪ W) with key := some 0 } s') := by
  obtain ⟨y, w, c1, c⟩ := c.bind
  obtain ⟨rfl, rfl⟩ := goes_falls (W := W) (val := fun l => if l ∈ W then x l else x') (fun l s v s' c => by
    split_ifs at c ⊢
    · obtain ⟨b, d, rfl⟩ := c.map
      cases d.call; exact ⟨rfl, rfl⟩
    · exact c.pure) c1
  obtain ⟨_, w, c2, c⟩ := c.bind
  obtain ⟨_, c2⟩ := c2.discard
  cases c2.call
  obtain ⟨e, A⟩ := Leads.blank goes_hash (.refl _) c
  refine ⟨A.top.2.2, fun h => ⟨e, ?_⟩⟩
  have e' (l) : (if l ∈ W then x l else x') = x l := by split_ifs with q; exacts [rfl, (h l q).symm]
  simpa only [e', images, add_neg_cancel, Fixed.start, Option.isSome_none, Bool.false_eq_true, if_false] using A
theorem can_end {new b msg} (k : s.key = some 0) (c : Can (By g) (endA D a new (blanked (fun y => g (.inl y)) a msg, s)) b) :
    ∃ y, b ↔ new (blanked (fun y => g (.inl y)) a msg) s y := by
  rw [endA, k, Option.elim_some] at c
  obtain ⟨_, h⟩ := can_blank (g := g) (hash := fun z => call (R := ValA D) (Sum.inl z)) (H := fun y => g (.inl y)) (new := fun _ y => new (blanked (fun y => g (.inl y)) a msg) s y)
    (fun _ => ⟨fun _ h => can_call.1 h⟩) c
  exact h
theorem can_new {new : Forgery → Fixed.State ρ → Bytes → Prop} {b : Prop} {o} (c : Can (By g) (endA D a new (o, s)) b) (h : b) : ∃ y, new o s y := by
  rw [endA] at c
  cases e : s.key <;> rw [e] at c
  · exact (can_pure.1 c ▸ h).elim
  obtain ⟨r, -, c⟩ := can_bind.1 c
  obtain ⟨_, -, c⟩ := can_bind.1 c
  exact ⟨_, (can_pure.1 c ▸ h).2⟩
theorem small {cp w msg y e} (h : l ∈ s.clear cp w msg y) (he : ρ.T - 1 ≤ e) : #(s.clear cp w msg y)ᶜ ≤ e := by
  have := card_pos.2 ⟨l, h⟩
  rw [card_compl, Fintype.card_fin]; omega
theorem none_clear {cp w msg y e} (h : ∀ l, l ∉ s.clear cp w msg y) (he : e < ρ.T) : ¬ #(s.clear cp w msg y)ᶜ ≤ e := by
  rw [eq_empty_of_forall_notMem h, compl_empty, card_univ, Fintype.card_fin]; omega
/-- A lower bound from the draws of the searches. -/
theorem le_chance {cp w e} {𝒜 : Fixed.Attacker D} {P : (Fin ρ.T → Option (Pair × List ρ.Samples)) → Prop}
    (h : ∀ v, P v → ∃ y ∈ every v, ∀ a (g : (z : _) → ValA D z) o s b, Goes pr a (fun l => (y l).1) g (𝒜 (a, fun l => (y l).2)) (Fixed.start ∅) o s →
      Can (By g) (endA D a (fun o s y => #(s.clear cp w o.1 y)ᶜ ≤ e) (o, s)) b → b) :
    (mean (each ρ.T fun _ => D.search 64) fun v => ind (P v)).toReal ≤ Fixed.chance pr D cp w ∅ e 𝒜 := by
  rw [Fixed.chance_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (worth_le_one ..)) ?_
  rw [playWith, worth_sample]
  refine le_mean _ fun a _ => ?_
  rw [worth_bind, Draws.each (fun _ => .sample _)]
  refine mean_mono _ fun v _ => ind_le_worth fun p g _ b c => ?_
  obtain ⟨y, e, k⟩ := h v p
  rw [show every v = some y from e, Option.elim_some] at c
  obtain ⟨r, c, c'⟩ := can_bind.1 c
  exact k a g r.1 r.2 b c c'
/-- The runs of the game, on given answers. -/
theorem can_play {new} {𝒜 : Fixed.Attacker D} {b} (c : Can (By g) (playWith pr D ∅ 𝒜 new) b) : (none ∈ (D.search 64).support ∧ b = False) ∨
    ∃ a, ∃ y : Fin ρ.T → Pair × List ρ.Samples, (∀ l, some (y l) ∈ (D.search 64).support) ∧ ∃ o s,
      Goes pr a (fun l => (y l).1) g (𝒜 (a, fun l => (y l).2)) (Fixed.start ∅) o s ∧ Can (By g) (endA D a new (o, s)) b := by
  obtain ⟨a, -, c⟩ := can_bind.1 c
  obtain ⟨v, m, c⟩ := can_bind.1 c
  have m (l) : v l ∈ (D.search 64).support := can_sample.1 (can_each.1 m l)
  rcases e : every v with _ | y <;> rw [e] at c
  · obtain ⟨l, q⟩ := every_eq_none.1 e
    exact .inl ⟨q ▸ m l, c⟩
  · obtain ⟨r, c, c'⟩ := can_bind.1 c
    exact .inr ⟨a, y, fun l => congrFun (every_eq_some.1 e) l ▸ m l, r.1, r.2, c, c'⟩
theorem fallsWin : FallsWin := fun ρ pr D cp w o x msg => by
  refine ⟨fun pick hp => le_chance fun v ⟨y, e, k⟩ => ⟨y, e, fun a g r s b c c' => ?_⟩,
    le_chance fun v p => (Option.isSome_iff_exists.1 p).imp fun y e => ⟨e, fun a g r s b c c' => ?_⟩, fun e he => ?_⟩
  · obtain ⟨u, s₁, c1, c⟩ := Leads.bind c
    cases c1.call
    obtain ⟨rfl, A⟩ := (goes_forge (F := insert o ∅) c).2 fun l q => by rw [show l = pick (y o).1 by simpa using q]; exact k
    obtain ⟨z, q⟩ := can_end A.top.1 c'
    refine q.2 (small (l := pick (y o).1) (A.clear.2 (mem_clear.2 ⟨by simp [Fixed.start, hp], Nat.zero_le _, Nat.zero_le _, ?_⟩)) le_rfl)
    split_ifs <;> exact List.not_mem_nil
  · obtain ⟨rfl, A⟩ := (goes_forge c).2 fun l q => absurd (mem_univ l) q
    obtain ⟨z, q⟩ := can_end A.top.1 c'
    exact q.2 ((card_le_univ _).trans_eq (Fintype.card_fin _))
  · rw [Fixed.chance_eq, worth_zero fun g _ b c h => ?_]; · rfl
    rcases can_play c with ⟨-, rfl⟩ | ⟨a, y, -, r, s, c, c'⟩
    · exact h
    obtain ⟨z, q⟩ := can_new c' h
    exact none_clear (fun l k => (mem_clear.1 k).1 ((goes_forge c).1 ▸ mem_union_right _ (mem_univ l))) he q
theorem forge_calls {c : Fixed.Move ρ → Bool} {j k : ℕ} (h : ∀ m, (c m).toNat ≤ if m.isOracle then k else j) (o W x a msg) :
    (forge D o W x a msg).Calls c (ρ.T * j + (j + 4 * k)) :=
  Prog.Calls.bind (a := ρ.T * j) (.each fun _ => .ite (((Prog.Calls.call _).mono (h _)).map) (by trivial)) fun _ =>
    Prog.Calls.bind (a := j) (((Prog.Calls.call _).mono (h _)).map) fun _ => calls_blank (fun _ => (Prog.Calls.call _).mono (h _)) ..
theorem chooser_counted (o pick x msg) : Fixed.Counted D (chooser D o pick x msg) 4 (ρ.T + 2) := fun _ =>
  ⟨(Prog.Calls.bind_le (a := 0) (.call_zero rfl 0) (fun _ => forge_calls (j := 0) (k := 1) (fun m => by cases m.isOracle <;> simp) ..) (by omega)).law,
    (Prog.Calls.bind_le (.call_one _) (fun _ => forge_calls (j := 1) (k := 0) (fun m => by cases m.isOracle <;> simp) ..) (by omega)).law⟩

/-! ## Sure events -/
theorem sees_one {k} (S : Steady D k) {B : Rho × Mat → Lead D α} {E : α × Fixed.State ρ → Prop}
    (h : ∀ a x (g : (z : _) → ValA D z), (∀ z, g z ∈ (lawA D z).support) → ∀ v s, Goes pr a x g (B a) (Fixed.start ∅) v s → E (v, s)) : sees pr D B E = 1 := by
  rw [sees, pr_aside _ (lawA D) (fun _ => rfl) (by rintro (_ | _) <;> rfl), worth_one fun g f b c => ?_]; · rfl
  obtain ⟨a, -, c⟩ := can_bind.1 c
  obtain ⟨v, m, c⟩ := can_bind.1 c
  rcases e : every v with _ | y <;> rw [e] at c
  · obtain ⟨l, q⟩ := every_eq_none.1 e
    exact absurd (q ▸ can_sample.1 (can_each.1 m l)) S.search
  · obtain ⟨r, d, rfl⟩ := can_map.1 c
    exact h a _ g f r.1 r.2 d
theorem goes_named {extra gid} {f : Lead D α} {v} (c : Goes pr a x g (do discard (call (Fixed.Move.deal extra)); call (Fixed.Move.name gid); f) (Fixed.start ∅) v s') :
    Goes pr a x g f { Fixed.start ∅ with key := some (∑ l, images a x l + extra), gid := some gid } v s' := by
  obtain ⟨_, w, c1, c⟩ := c.bind
  obtain ⟨_, c1⟩ := c1.discard
  cases c1.call
  obtain ⟨_, w, c2, c⟩ := c.bind
  cases c2.call
  simpa only [Fixed.start, Option.isSome_none, Bool.false_eq_true, if_false, Option.isSome_some, and_self, if_true] using c
theorem fallShows : FallShows := fun ρ pr D k l gid label S => sees_one S fun a x g f r s c => by
  obtain ⟨_, w, c1, c⟩ := (goes_named c).bind
  have c1 := c1.call
  rw [Fixed.answer, if_neg (by exact notMem_empty l)] at c1
  cases c1
  obtain ⟨_, w, c2, c⟩ := c.bind
  obtain ⟨o, c2⟩ := c2.discard
  have c2 := c2.call
  simp only [Fixed.answer, barred, party, turned, step, RimeCapped.answer, Option.elim_none, Option.elim_some, serve_map, can_map] at c2
  obtain ⟨_, ⟨_, ⟨⟨o', k'⟩, d, rfl⟩, rfl⟩, e⟩ := c2
  cases e
  obtain ⟨fresh, lab, mem, d1, d2⟩ := log_first (z := fun fresh => .inr (.inl (.token gid l fresh))) (f := fun _ lab => (do
    let tk ← Code.own D lab
    let y ← need (every (← (each _ fun j => D.nonce a.2 <$> Code.ask D (.draw tk 0 j) : RimeCapped.Code D _)))
    let (sd, sd') ← Code.ask D (.seeds tk)
    let (cm, p) ← Code.ask D (.low gid l sd); let (cm', p') ← Code.ask D (.high gid l sd')
    let p ← need p; let p' ← need p'
    pure ((cm, cm', fun j => index (image a.2 (y j)) + pad (p j) (p' j).1), (⟨tk, sd, sd', cm, cm', fun j => (p' j).2, y⟩ : Committed ρ)) : Step D _).run) d
  obtain rfl := can_call.1 d1
  obtain ⟨tk, d3, d4⟩ := RimeCapped.Wit.can_lbind.1 (can_as d2)
  obtain rfl : tk = _ := can_call.1 d3
  obtain rfl : o' = (ora g l).commit l a.2 gid _ := Is.eq (Is.lbind (.each fun _ => (RimeCapped.Wit.is_ask _ _).map _) (.obind (.need _) fun _ _ =>
    (RimeCapped.Wit.is_ask _ _).lbind ((RimeCapped.Wit.is_ask _ _).lbind ((RimeCapped.Wit.is_ask _ _).lbind
      (.obind (.need _) fun _ _ => .obind (.need _) fun _ _ => .opure _))))) _ d4
  obtain ⟨⟨b, u⟩, kk⟩ := Option.ne_none_iff_exists'.1 (S.commit (fits f l) l a.2 gid (g (.inr (.inr (l, g (.inr (.inl (.token gid l fresh))))))))
  obtain ⟨_, w, c3, c⟩ := c.bind
  cases c3.call
  obtain ⟨tks, w, c4, c⟩ := c.bind
  cases c.pure.1
  refine ⟨rfl, u, by simp only [update_self, kk]; rfl, ?_⟩
  rw [Leads.mapM (I := fun s => l ∈ s.fallen) (val := fun | .inr (.inl (.token j i b)) => some (g (.inr (.inr (l, g (.inr (.inl (.token j i b))))))) | _ => none)
    (fun z s v s' i c => ?_) _ (mem_insert_self ..) c4, (RimeCapped.Wit.commit_facts kk).2.2.1]
  · exact List.mem_map.2 ⟨_, by simpa only [update_self] using mem, rfl⟩
  · rcases z with _ | z | _
    · exact ⟨c.pure.1, c.pure.2 ▸ i⟩
    swap; · exact ⟨c.pure.1, c.pure.2 ▸ i⟩
    cases z with
    | token =>
      obtain ⟨_, w, c1, c⟩ := c.bind
      obtain ⟨rfl, A⟩ := goes_cell (.refl _) c1
      have c := c.call
      rw [Fixed.answer, if_pos (A.top.2.2 ▸ i)] at c
      obtain ⟨_, d, e⟩ := can_map.1 c
      cases e
      exact ⟨congrArg some (can_call.1 d), A.top.2.2 ▸ i⟩
    | _ => exact ⟨c.pure.1, c.pure.2 ▸ i⟩
end EarnedProperties.Wit.One
