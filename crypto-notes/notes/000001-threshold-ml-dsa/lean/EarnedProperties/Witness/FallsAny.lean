import EarnedProperties.Witness.FallsBase
/-! # Any signer set: wins by falls, and what a fall shows -/
noncomputable section
namespace EarnedProperties.Wit.Many
open Classical Finset Function Common RimeCapped Row Sets
open RimeEarned (Price Purse Answer)
open RimeCapped.Any (Party PieceSet Signers Masked Tag Key Checks Keyed nearest)
open RimeEarned.AnySet (Request Purses turned after)
open RimeCapped.Wit (Can Is can_bind can_map can_pure can_sample can_call can_via can_each test_bind)
open RimeCapped.Any.Wit (Ora Steady)
open scoped ENNReal
variable {G : Sharing} {pr : Price} {D : Any.Draws G} {late : Bool} {a : Rho × Mat} {key : Key G} {ch : Checks G} {g : (z : _) → Val D z} {s s' : Sets.State G}
  {l : Party G} {α β : Type}

def ora (g : (z : _) → Val D z) : Ora D :=
  ⟨fun y => g (.inl y), fun c => g (.inr (.inl c)), fun i l x => g (.inr (.inr (.tag i l x))), fun i l x => g (.inr (.inr (.mask i l x))), .univ⟩
theorem can_ora {p : Any.Code D α} {v} (c : Can (By g) p v) : Can (ora g).rel p v := c.mono fun z v k => by
  refine ⟨?_, trivial⟩
  rcases z with _ | _ | _ | _ | _
  exacts [k, k, trivial, k, k]
theorem fits (f : ∀ z, g z ∈ (lawOf D z).support) : (ora g).Fits := fun c => f (.inr (.inl c))
variable (pr late a key ch g) in
abbrev Goes (p : Lead D α) := Leads g (Sets.answer pr D late a key ch) p
theorem goes_ask {m v} (c : Goes pr late a key ch g (call (Sets.Move.ask m)) s v s') : ∃ t p k,
    Can (By g) (Sets.party pr D late a key ch m (s.at (target m), (s.seats (target m)).purse)) (v, t, p) ∧ s' = s.with (target m) ⟨t, p, k⟩ := by
  obtain ⟨⟨⟨r, t, p⟩, k⟩, d, e⟩ := can_map.1 c.call
  cases e
  exact ⟨t, p, k, via_self (Sets.party pr D late a key ch m _) ▸ can_unlog d, rfl⟩
/-- The two states agree on all that the win reads. -/
structure Alike (s s' : Sets.State G) : Prop where
  top : s'.key = s.key ∧ s'.gid = s.gid ∧ s'.fallen = s.fallen
  seat : ∀ l, (s'.seats l).state.books = (s.seats l).state.books ∧ (s'.seats l).state.approved = (s.seats l).state.approved ∧ (s'.seats l).purse = (s.seats l).purse
theorem Alike.refl (s : Sets.State G) : Alike s s := ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem Alike.put {s₀} (A : Alike s₀ s) (k) : Alike s₀ (s.with l ⟨s.at l, (s.seats l).purse, k⟩) := ⟨A.top, fun l' => by
  by_cases e : l' = l
  · subst e; simpa only [update_self] using A.seat l'
  · simpa only [update_of_ne e] using A.seat l'⟩
theorem goes_hash {s₀} (y s v s') (A : Alike s₀ s) (c : Goes pr late a key ch g (send D l (.hash y)) s v s') : v = g (.inl y) ∧ Alike s₀ s' := by
  obtain ⟨t, p, k, d, rfl⟩ := goes_ask c
  obtain ⟨w, d, e⟩ := can_map.1 d
  obtain ⟨_, d', rfl⟩ := can_map.1 (show Can (By g) ((·, s.at l) <$> Any.Code.hash D y) w from d)
  cases e
  exact ⟨can_call.1 d', A.put k⟩
theorem goes_cell {s₀ z v} (A : Alike s₀ s) (c : Goes pr late a key ch g (send D l (.ask z)) s v s') : v = g (.inr (.inl z)) ∧ Alike s₀ s' := by
  obtain ⟨t, p, k, d, rfl⟩ := goes_ask c
  obtain ⟨w, d, e⟩ := can_map.1 d
  obtain ⟨_, d', rfl⟩ := can_map.1 (show Can (By g) ((·, s.at l) <$> Any.Code.ask D z) w from d)
  cases e
  exact ⟨can_call.1 d', A.put k⟩
theorem goes_forge {o W x msg F v} (c : Goes pr late a key ch g (forge D o W x a msg) (Sets.start F) v s') : s'.fallen = F ∪ W ∧
    ((∀ U : PieceSet G, W ⊆ U.1 → key.piece U = x) → v = blanked (fun y => g (.inl y)) a msg ∧ Alike { Sets.start (F ∪ W) with key := some 0 } s') := by
  obtain ⟨y, w, c1, c⟩ := c.bind
  obtain ⟨⟨F', rfl, h1, h2⟩, e⟩ := c1.each (I := fun u => ∃ F', u = Sets.start F' ∧ F ⊆ F' ∧ F' ⊆ F ∪ W) (P := fun _ _ => True)
    (E := fun l w u => l ∈ W → w = store key l ∧ l ∈ u.fallen) (fun l u w u' ⟨F', e, h1, h2⟩ _ c => by
      subst e
      split_ifs at c with q
      · obtain ⟨b, d, rfl⟩ := c.map
        cases d.call
        exact ⟨⟨_, rfl, h1.trans (subset_insert ..), insert_subset (mem_union_right _ q) h2⟩, fun _ => ⟨rfl, mem_insert_self ..⟩,
          fun _ _ => ⟨id, fun _ z y => ⟨(z y).1, mem_insert_of_mem (z y).2⟩⟩⟩
      · obtain ⟨rfl, rfl⟩ := c.pure
        exact ⟨⟨_, rfl, h1, h2⟩, fun y => absurd y q, fun _ _ => ⟨id, fun _ => id⟩⟩) ⟨_, rfl, Subset.refl _, subset_union_left⟩ fun _ => trivial
  obtain rfl := Subset.antisymm h2 (union_subset h1 fun l q => (e l q).2)
  obtain ⟨_, w, c2, c⟩ := c.bind
  obtain ⟨_, c2⟩ := c2.discard
  cases c2.call
  obtain ⟨e', A⟩ := Leads.blank goes_hash (.refl _) c
  refine ⟨A.top.2.2, fun h => ⟨e', ?_⟩⟩
  have k (U : PieceSet G) : (if h : ∃ l ∈ W, l ∉ U.1 then (y h.choose).piece U else x) = key.piece U := by
    split_ifs with q
    · rw [(e _ q.choose_spec.1).1]; exact if_pos q.choose_spec.2
    · exact (h U fun l hl => not_not.1 fun z => q ⟨l, hl, z⟩).symm
  simpa only [k, images, add_neg_cancel, Sets.start, Option.isSome_none, Bool.false_eq_true, if_false] using A
theorem can_end {new b msg} (k : s.key = some 0) (c : Can (By g) (endA D a new (blanked (fun y => g (.inl y)) a msg, s)) b) :
    b ↔ new (blanked (fun y => g (.inl y)) a msg) s := by
  rw [endA, k, Option.elim_some] at c
  obtain ⟨_, _, h⟩ := can_blank (g := g) (hash := Any.Code.hash D) (H := fun y => g (.inl y)) (new := fun _ _ => new (blanked (fun y => g (.inl y)) a msg) s)
    (fun _ => ⟨fun _ h => can_call.1 h⟩) c
  exact h
theorem can_new {new : Forgery → Sets.State G → Prop} {b : Prop} {o} (c : Can (By g) (endA D a new (o, s)) b) (h : b) : new o s := by
  rw [endA] at c
  cases e : s.key <;> rw [e] at c
  · exact (can_pure.1 c ▸ h).elim
  obtain ⟨r, -, c⟩ := can_bind.1 c
  obtain ⟨_, -, c⟩ := can_bind.1 c
  exact (can_pure.1 c ▸ h).2
/-- The fallen parties alone count. -/
theorem Alike.sized {W e o} (A : Alike { Sets.start W with key := some 0 } s) (h : #W ≤ e) (p : Pass late W key ch) : Sized late e key ch o s := by
  have d (i) : i ∈ s.down ↔ i ∈ W := by
    obtain ⟨a1, -, a3⟩ := A.seat i
    rw [mem_down, A.top.2.2, a1, a3]
    exact ⟨fun z => z.elim id fun z => z.elim (fun z => absurd z (Nat.not_lt_zero _)) fun z => absurd z (lt_irrefl _), .inl⟩
  refine ⟨(card_le_card fun i hi => ?_).trans h, fun n i hi => p n i (mt (d i).2 hi)⟩
  rcases (mem_filter.1 hi).2 with z | z
  · exact (d i).1 z
  · rw [(A.seat i).2.1] at z; exact nomatch z
theorem le_chance {e} {𝒜 : Sets.Attacker D} {P : Key G → Checks G → Prop} (h : ∀ key ch, P key ch → ∀ a (g : (z : _) → Val D z) o s b,
    Goes pr late a key ch g (𝒜 (a, ch)) (Sets.start ∅) o s → Can (By g) (endA D a (Sized late e key ch) (o, s)) b → b) :
    (mean D.key fun k => mean D.checks fun s => ind (P k s)).toReal ≤ Sets.chance pr D late ∅ e 𝒜 := by
  rw [Sets.chance_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (worth_le_one ..)) ?_
  simp only [playWith, worth_sample]
  refine le_mean _ fun a _ => mean_mono _ fun key _ => mean_mono _ fun ch _ => ind_le_worth fun p g _ b c => ?_
  obtain ⟨r, c, c'⟩ := can_bind.1 c
  exact h key ch p a g r.1 r.2 b c c'
theorem fallsWinAny : FallsWinAny := fun G pr D late o x msg => by
  refine ⟨fun pick hp => le_chance fun key ch ⟨k, p⟩ a g r s b c c' => ?_, fun S hT => ⟨le_chance fun key ch p a g r s b c c' => ?_, fun e he => ?_⟩⟩
  · obtain ⟨u, s₁, c1, c⟩ := Leads.bind c
    cases c1.call
    obtain ⟨rfl, A⟩ := (goes_forge (F := insert o ∅) c).2 fun U q => by
      rw [← Subtype.ext (eq_of_subset_of_card_le q (by rw [U.2, (pick _).2]))]; exact k
    rw [union_eq_right.2 (by simpa using hp _)] at A
    exact (can_end A.top.1 c').2 (A.sized (pick _).2.le p)
  · obtain ⟨rfl, A⟩ := (goes_forge c).2 fun U q => absurd (card_le_card q) (by rw [S.2, U.2]; omega)
    rw [empty_union] at A
    exact (can_end A.top.1 c').2 (A.sized S.2.le p)
  · rw [Sets.chance_eq, worth_zero fun g _ b c h => ?_]; · rfl
    obtain ⟨a, -, c⟩ := can_bind.1 c
    obtain ⟨key, -, c⟩ := can_bind.1 c
    obtain ⟨ch, -, c⟩ := can_bind.1 c
    obtain ⟨⟨r, s⟩, c, c'⟩ := can_bind.1 c
    have := (card_le_card (s := S.1) fun i hi => mem_filter.2 ⟨mem_univ _, .inl (mem_down.2 (.inl ((goes_forge c).1 ▸ mem_union_right _ hi)))⟩).trans (can_new c' h).1
    rw [S.2] at this; omega
theorem forge_calls {c : Sets.Move G → Bool} {j k : ℕ} (h : ∀ m, (c m).toNat ≤ if m.isOracle then k else j) (o W x a msg) :
    (forge D o W x a msg).Calls c (G.N * j + (j + 4 * k)) :=
  Prog.Calls.bind (a := G.N * j) (.each fun _ => .ite (((Prog.Calls.call _).mono (h _)).map) (by trivial)) fun _ =>
    Prog.Calls.bind (a := j) (((Prog.Calls.call _).mono (h _)).map) fun _ => calls_blank (fun _ => (Prog.Calls.call _).mono (h _)) ..
theorem chooser_counted (o pick x msg) : Sets.Counted D (chooser D o pick x msg) 4 (G.N + 2) := fun _ =>
  ⟨(Prog.Calls.bind_le (a := 0) (.call_zero rfl 0) (fun _ => forge_calls (j := 0) (k := 1) (fun m => by cases m.isOracle <;> simp) ..) (by omega)).law,
    (Prog.Calls.bind_le (.call_one _) (fun _ => forge_calls (j := 1) (k := 0) (fun m => by cases m.isOracle <;> simp) ..) (by omega)).law⟩

/-! ## Sure events -/
theorem sees_one {B : Lead D α} {E : Key G → α × Sets.State G → Prop} (h : ∀ a key ch (g : (z : _) → Val D z), (∀ z, g z ∈ (lawOf D z).support) → ∀ v s,
    Goes pr late a key ch g B (Sets.start ∅) v s → E key (v, s)) : sees pr D late B E = 1 := by
  rw [sees, pr_aside _ (lawOf D) (fun _ => rfl) (by rintro (_ | _) <;> rfl), worth_one fun g f b c => ?_]; · rfl
  obtain ⟨a, -, c⟩ := can_bind.1 c
  obtain ⟨key, -, c⟩ := can_bind.1 c
  obtain ⟨ch, -, c⟩ := can_bind.1 c
  obtain ⟨r, d, rfl⟩ := can_map.1 c
  exact h a key ch g f r.1 r.2 d
theorem goes_named {gid} {f : Lead D α} {v} (c : Goes pr late a key ch g (do discard (call (Sets.Move.deal 0)); call (Sets.Move.name gid); f) (Sets.start ∅) v s') :
    Goes pr late a key ch g f { Sets.start ∅ with key := some (∑ U, images a key U + 0), gid := some gid } v s' := by
  obtain ⟨_, w, c1, c⟩ := c.bind
  obtain ⟨_, c1⟩ := c1.discard
  cases c1.call
  obtain ⟨_, w, c2, c⟩ := c.bind
  cases c2.call
  simpa only [Sets.start, Option.isSome_none, Bool.false_eq_true, if_false, Option.isSome_some, and_self, if_true] using c
theorem fallShowsAny : FallShowsAny := fun G pr D late k l gid label S => sees_one fun a key ch g f r s c => by
  obtain ⟨_, w, c1, c⟩ := (goes_named c).bind
  have c1 := c1.call
  rw [Sets.answer, if_neg (by exact notMem_empty l)] at c1
  cases c1
  obtain ⟨_, w, c2, c⟩ := c.bind
  obtain ⟨o, c2⟩ := c2.discard
  have c2 := c2.call
  simp only [Sets.answer, atSeat, target, Sets.party, RimeEarned.AnySet.turned, step, ↓reduceIte, Option.elim_none, Option.elim_some, serve_map, can_map] at c2
  obtain ⟨_, ⟨_, ⟨⟨o', k'⟩, d, rfl⟩, rfl⟩, e⟩ := c2
  cases e
  obtain ⟨fresh, lab, mem, d1, d2⟩ := log_first (z := fun fresh => .inr (.inl (.token gid l fresh))) (f := fun _ lab => (do
    let tk : Dig ← Any.Code.keyed D (.own l lab)
    let y ← need (every (← (each _ fun j => D.nonce a.2 <$> Any.Code.ask D (.draw tk 0 j) : Any.Code D _)))
    let (sd, sd') ← Any.Code.ask D (.seeds tk)
    let (cm, p) ← Any.Code.ask D (.low gid l sd); let (cm', p') ← Any.Code.ask D (.high gid l sd')
    let p ← need p; let p' ← need p'
    pure ((cm, cm', fun j => index (image a.2 (y j)) + pad (p j) (p' j).1), (⟨tk, sd, sd', cm, cm', fun j => (p' j).2, y⟩ : Committed G.ρ)) : Any.Step D _).run) d
  obtain rfl := can_call.1 d1
  rw [via_self] at d2
  obtain ⟨tk, d3, d4⟩ := RimeCapped.Wit.can_lbind.1 d2
  obtain rfl : tk = _ := can_call.1 d3
  obtain rfl : o' = (ora g).commit l a.2 gid _ := Is.eq (Is.lbind (.each fun _ => (Any.Wit.is_ask _ _).map _) (.obind (.need _) fun _ _ =>
    (Any.Wit.is_ask _ _).lbind ((Any.Wit.is_ask _ _).lbind ((Any.Wit.is_ask _ _).lbind
      (.obind (.need _) fun _ _ => .obind (.need _) fun _ _ => .opure _))))) _ (can_ora d4)
  obtain ⟨⟨b, u⟩, kk⟩ := Option.ne_none_iff_exists'.1 (S.commit (fits f) l a.2 gid (g (.inr (.inr (.own l (g (.inr (.inl (.token gid l fresh)))))))))
  have tk : u.tk = g (.inr (.inr (.own l (g (.inr (.inl (.token gid l fresh))))))) := by
    simp only [Ora.commit, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at kk
    obtain ⟨_, -, _, -, _, -, -, rfl⟩ := kk
    rfl
  obtain ⟨_, w, c3, c⟩ := c.bind
  cases c3.call
  obtain ⟨tks, w, c4, c⟩ := c.bind
  cases c.pure.1
  refine ⟨rfl, u, by simp only [update_self, kk]; rfl, ?_⟩
  rw [Leads.mapM (I := fun s => l ∈ s.fallen) (val := fun | .inr (.inl (.token j i b)) => some (g (.inr (.inr (.own l (g (.inr (.inl (.token j i b)))))))) | _ => none)
    (fun z s v s' i c => ?_) _ (mem_insert_self ..) c4, tk]
  · exact List.mem_map.2 ⟨_, by simpa only [update_self] using mem, rfl⟩
  · rcases z with _ | z | _
    · exact ⟨c.pure.1, c.pure.2 ▸ i⟩
    swap; · exact ⟨c.pure.1, c.pure.2 ▸ i⟩
    cases z with
    | token =>
      obtain ⟨_, w, c1, c⟩ := c.bind
      obtain ⟨rfl, A⟩ := goes_cell (.refl _) c1
      have c := c.call
      rw [Sets.answer, if_pos (by exact A.top.2.2 ▸ i)] at c
      obtain ⟨_, d, e⟩ := can_map.1 c
      cases e
      exact ⟨congrArg some (can_call.1 d), A.top.2.2 ▸ i⟩
    | _ => exact ⟨c.pure.1, c.pure.2 ▸ i⟩
end EarnedProperties.Wit.Many
