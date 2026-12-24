import SeedEngine.Proof.Game.MidHash
/-! What each call on the helper keeps. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- What a later state of the functionality keeps. -/
structure FKeeps (F F' : G.Func) : Prop where
  hid : F'.hid = F.hid
  known : F.known.isSome → F'.known = F.known
  records : ∀ rid B, F.records rid = some B → ∃ B', F'.records rid = some B' ∧ B'.req = B.req ∧ B'.car = B.car ∧ B'.las = B.las

theorem FKeeps.same {F F' : G.Func} (a : F'.hid = F.hid) (b : F'.known = F.known) (c : F'.records = F.records) : FKeeps F F' :=
  ⟨a, fun _ => b, fun _ B h => ⟨B, c ▸ h, rfl, rfl, rfl⟩⟩

theorem FKeeps.noted {F F' : G.Func} {rid : G.Dg} {B' : G.Record} (a : F'.hid = F.hid) (b : F'.known = F.known)
    (c : F'.records = update F.records rid (some B'))
    (d : ∀ B, F.records rid = some B → B'.req = B.req ∧ B'.car = B.car ∧ B'.las = B.las) : FKeeps F F' :=
  ⟨a, fun _ => b, fun r B h => by
    by_cases e : r = rid
    · subst e; exact ⟨B', by rw [c, update_self], d B h⟩
    · exact ⟨B, by rw [c, update_of_ne e, h], rfl, rfl, rfl⟩⟩

theorem mem_lift_leaves {α : Type} {E : α → Prop} {p : Prog G.Hash (Hash.Ans G) α} (hp : Common.Leaves E p) (T : Tape G) :
    ∀ r ∈ (lawWith (tape X) (lift p) T).support, E r.1 := by
  rw [lift, lawWith_via]; exact lawWith_leaves hp T

theorem user_keeps (c : G.User) (F : G.Func) : Common.Leaves (fun r => FKeeps F r.2) (user X c F) := by
  cases c with
  | draw i =>
    rw [user]; split
    · exact fun _ => FKeeps.same rfl rfl rfl
    · exact FKeeps.same rfl rfl rfl
  | start i x priv =>
    rw [user]; split
    · exact FKeeps.same rfl rfl rfl
    · split
      · intro rid
        show FKeeps F (Prod.snd (ite _ _ _))
        split
        · exact FKeeps.noted rfl rfl rfl fun B h => by simp [h]
        · exact FKeeps.same rfl rfl rfl
      · exact FKeeps.same rfl rfl rfl
  | _ => exact FKeeps.same rfl rfl rfl

theorem adversary_keeps (c : G.Adv) (F : G.Func) : Common.Leaves (fun r => FKeeps F r.2) (adversary M c F) := by
  cases c with
  | hash z => exact fun _ => FKeeps.same rfl rfl rfl
  | fix k =>
    refine ⟨rfl, fun h => ?_, fun _ B h => ⟨B, h, rfl, rfl, rfl⟩⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
    simp [ha]
  | points => exact FKeeps.same rfl rfl rfl
  | «show» rid S => exact FKeeps.same rfl rfl rfl
  | go i n =>
    show FKeeps F _
    dsimp only
    repeat' split
    all_goals exact FKeeps.same rfl rfl rfl
  | name rid e =>
    show FKeeps F _
    dsimp only
    split
    · rename_i B hB
      split
      · exact FKeeps.noted rfl rfl rfl fun B' h => by cases hB.symm.trans h; exact ⟨rfl, rfl, rfl⟩
      · exact FKeeps.same rfl rfl rfl
    · exact FKeeps.same rfl rfl rfl
  | spoil rid =>
    show FKeeps F (Prod.snd _)
    split
    · rename_i B hB
      split
      · exact FKeeps.noted rfl rfl rfl fun B' h => by cases hB.symm.trans h; exact ⟨rfl, rfl, rfl⟩
      · exact FKeeps.same rfl rfl rfl
    · exact FKeeps.same rfl rfl rfl
  | enter i n e o =>
    rw [adversary]
    split
    · split
      · rename_i B hB
        split
        · split
          · exact fun _ => FKeeps.noted rfl rfl rfl fun B' h => by cases hB.symm.trans h; exact ⟨rfl, rfl, rfl⟩
          · exact FKeeps.same rfl rfl rfl
        · exact FKeeps.same rfl rfl rfl
      · exact FKeeps.same rfl rfl rfl
    · exact FKeeps.same rfl rfl rfl
  | judge i n o =>
    show FKeeps F _
    dsimp only
    split
    · split
      · rename_i B hB
        split
        · split
          · exact FKeeps.noted rfl rfl rfl fun B' h => by cases hB.symm.trans h; exact ⟨rfl, rfl, rfl⟩
          · exact FKeeps.same rfl rfl rfl
        · exact FKeeps.same rfl rfl rfl
      · exact FKeeps.same rfl rfl rfl
    all_goals exact FKeeps.same rfl rfl rfl

/-- What a later state of the helper keeps. -/
structure Stays (X : G.Profile) (s s' : Vault G × Tape G) : Prop where
  tape : Later X s.2 s'.2
  F : FKeeps s.1.F s'.1.F
  side : s'.1.side = s.1.side
  kside : s.1.kside.isSome → s'.1.kside = s.1.kside
  log : ∀ rid y l, s.1.log rid y = some l → s'.1.log rid y = some l
  early : s.1.early → s'.1.early
  foul : s.1.foul → s'.1.foul

theorem Stays.refl (s : Vault G × Tape G) : Stays X s s :=
  ⟨.refl _, .same rfl rfl rfl, rfl, fun _ => rfl, fun _ _ _ h => h, id, id⟩

theorem Stays.trans {s s' s'' : Vault G × Tape G} (a : Stays X s s') (b : Stays X s' s'') : Stays X s s'' where
  tape := a.tape.trans b.tape
  F := ⟨b.F.hid.trans a.F.hid, fun h => (b.F.known (a.F.known h ▸ h)).trans (a.F.known h), fun rid B h => by
    obtain ⟨B', h', e⟩ := a.F.records rid B h
    obtain ⟨B'', h'', e'⟩ := b.F.records rid B' h'
    exact ⟨B'', h'', e'.1.trans e.1, e'.2.1.trans e.2.1, e'.2.2.trans e.2.2⟩⟩
  side := b.side.trans a.side
  kside h := (b.kside (a.kside h ▸ h)).trans (a.kside h)
  log rid y l h := b.log _ _ _ (a.log _ _ _ h)
  early h := b.early (a.early h)
  foul h := b.foul (a.foul h)

theorem inner_stays (c : Ext G) (s : Vault G × Tape G) : ∀ r ∈ (inner X M true c s).support, Stays X s r.2 := by
  obtain ⟨V, T⟩ := s
  rcases c with (c | c) | c
  · by_cases hc : ∃ i, c = .draw i
    · obtain ⟨i, rfl⟩ := hc
      rw [← law_usr, run_draw]
      split
      · intro r hr
        obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact ⟨tape_later _ _ w hw, .same rfl rfl rfl, rfl, fun _ => rfl, fun _ _ _ h => h, id, id⟩
      · intro r hr
        rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .refl _
    · rw [← law_usr, run_usr fun i e => hc ⟨i, e⟩]
      intro r hr
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨run_later _ _ w hw, mem_lift_leaves (user_keeps c V.F) T w hw, rfl, fun _ => rfl, fun _ _ _ h => h, id, id⟩
  · rw [← law_adv, run_adv']
    intro r hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨run_later _ _ w hw, mem_lift_leaves (adversary_keeps c V.F) T w hw, rfl, fun _ => rfl, fun _ _ _ h => h, id, .inl⟩
  · cases c with
    | sides k =>
      rw [inner_eq, vault₀, lawWith_map, lawWith_call, PMF.map_comp]
      intro r hr
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨tape_later _ _ w hw, .same rfl rfl rfl, rfl, fun h => ?_, fun _ _ _ h => h, id, .inl⟩
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
      exact show some (V.kside.getD k) = V.kside by rw [show V.kside = some a from ha]; rfl
    | reveal rid S v z ask =>
      rw [← law_help, run_reveal']
      intro r hr
      rw [(PMF.mem_support_pure_iff _ _).1 hr]
      refine ⟨.refl _, .same rfl rfl rfl, rfl, fun _ => rfl, fun n y l h => ?_, .inl, .inl⟩
      show update V.log rid _ n y = _
      by_cases e : n = rid
      · subst e
        rw [update_self]
        have h : V.log n y = some l := h
        split <;> simp [h]
      · rw [update_of_ne e]; exact h
    | world rid test =>
      rw [inner_eq, vault₀, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]
      intro r hr
      obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨.refl _, .same rfl rfl rfl, rfl, fun _ => rfl, fun _ _ _ h => h, id, .inl⟩

theorem plays_stay {β : Type} (p : Plays G β) (s : Vault G × Tape G) :
    ∀ r ∈ (lawWith (inner X M true) p s).support, Stays X s r.2 :=
  lawWith_inv (Inv := Stays X s) (fun c u hu r hr => hu.trans (inner_stays c u r hr)) p (.refl s)

theorem Stays.streams {s s' : Vault G × Tape G} (h : Stays X s s') (k : s.1.F.known.isSome) (k' : s.1.kside.isSome) :
    s'.1.streams = s.1.streams := by
  funext P
  simp only [Vault.streams, h.side, h.kside k']
  congr 1
  funext rid
  simp only [Func.streams, h.F.hid, h.F.known k]

theorem Stays.lucky {s s' : Vault G × Tape G} (h : Stays X s s') (k : s.1.F.known.isSome) (k' : s.1.kside.isSome) {b : Bool}
    (w : CoinLucky s b) : CoinLucky s' b := by
  obtain ⟨rid, B, l, o, hB, hl, lk, len, tab, luck⟩ := w
  obtain ⟨B', hB', e₁, e₂, e₃⟩ := h.F.records rid B hB
  have e : s'.1.world rid B' = s.1.world rid B := by
    have := h.streams k k'
    simp only [Vault.world, Record.hand, e₁, e₂, e₃, this,
      show s'.1.F.streams = s.1.F.streams from funext fun P => congrArg Prod.fst (congrFun this P)]
  exact ⟨rid, B', l, o, hB', h.log _ _ _ hl, e₁ ▸ lk, e₁ ▸ len, h.tape.tab _ _ tab, by rw [e, e₁]; exact luck⟩

end SeedEngine.Proof.Game
