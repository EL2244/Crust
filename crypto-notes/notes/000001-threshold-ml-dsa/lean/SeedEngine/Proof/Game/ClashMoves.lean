import SeedEngine.Proof.Game.Front
import SeedEngine.Proof.Game.ClashTools
/-! What one step of the functionality with the helper keeps. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- Two records of one name, request and values. -/
def Record.Like (B B' : G.Record) : Prop := B'.x = B.x ∧ B'.req = B.req ∧ B'.car = B.car ∧ B'.las = B.las

/-- What a step of the functionality keeps. -/
structure Moves (X : G.Profile) (F F' : G.Func) : Prop where
  hid : F'.hid = F.hid
  known : ∀ k, F.known = some k → F'.known = some k
  salt : ∀ i, (F'.salt i).isSome → (F.salt i).isSome ∨ F.known.isSome
  old : ∀ rid B, F.records rid = some B → ∃ B', F'.records rid = some B' ∧ Record.Like B B'
  new : ∀ rid B', F.records rid = none → F'.records rid = some B' → X.parse B'.x = some B'.req ∧ ∃ i, (F.salt i).isSome

theorem Moves.of_eq {F F' : G.Func} (h : F'.hid = F.hid) (k : F'.known = F.known) (s : F'.salt = F.salt)
    (r : F'.records = F.records) : Moves X F F' :=
  ⟨h, fun _ e => k ▸ e, fun _ e => .inl (s ▸ e), fun _ B e => ⟨B, r ▸ e, rfl, rfl, rfl, rfl⟩,
    fun _ _ e e' => by rw [r, e] at e'; cases e'⟩

theorem Moves.refl (F : G.Func) : Moves X F F := .of_eq rfl rfl rfl rfl

theorem Moves.of_note {F F' : G.Func} {rid : G.Dg} {B B' : G.Record} (h : F'.hid = F.hid) (k : F'.known = F.known)
    (s : F'.salt = F.salt) (e : F.records rid = some B) (r : F'.records = update F.records rid (some B')) (l : Record.Like B B') :
    Moves X F F' := by
  refine ⟨h, fun _ e => k ▸ e, fun _ e => .inl (s ▸ e), fun n C i => ?_, fun n C i i' => ?_⟩
  · by_cases hn : n = rid
    · subst hn
      obtain rfl := Option.some.inj (e.symm.trans i)
      exact ⟨B', by rw [r, update_self], l⟩
    · exact ⟨C, by rw [r, update_of_ne hn, i], rfl, rfl, rfl, rfl⟩
  · by_cases hn : n = rid
    · rw [hn, e] at i; cases i
    · rw [r, update_of_ne hn, i] at i'; cases i'

theorem Moves.of_start {F F' : G.Func} {rid : G.Dg} {B : G.Record} {pr} {i : G.H} (h : F'.hid = F.hid) (k : F'.known = F.known)
    (s : ∀ j, (F'.salt j).isSome → (F.salt j).isSome ∨ F.known.isSome) (hi : (F.salt i).isSome)
    (r : F'.records = update F.records rid (some { (F.records rid).getD B with priv := pr })) (p : X.parse B.x = some B.req) :
    Moves X F F' := by
  refine ⟨h, fun _ e => k ▸ e, s, fun n C e => ?_, fun n C e e' => ?_⟩
  · by_cases hn : n = rid
    · subst hn
      exact ⟨_, by rw [r, update_self], by simp [e, Record.Like]⟩
    · exact ⟨C, by rw [r, update_of_ne hn, e], rfl, rfl, rfl, rfl⟩
  · by_cases hn : n = rid
    · subst hn
      rw [r, update_self, Option.some.injEq, e] at e'
      exact ⟨by rw [← e']; exact p, i, hi⟩
    · rw [r, update_of_ne hn, e] at e'; cases e'

theorem user_moves (c : G.User) (F : G.Func) : Common.Leaves (fun r => Moves X F r.2) (user X c F) := by
  cases c with
  | store | give | result | peek => exact Moves.of_eq rfl rfl rfl rfl
  | draw i =>
    simp only [user]
    split_ifs with h
    · exact fun a => ⟨rfl, fun _ e => e, fun _ _ => .inr h.2, fun _ B e => ⟨B, e, rfl, rfl, rfl, rfl⟩,
        fun _ _ e e' => by cases e.symm.trans e'⟩
    · exact Moves.refl F
  | start i x priv =>
    simp only [user]
    split
    · exact Moves.refl F
    · rename_i y hy
      split_ifs with h
      · intro rid
        have salt : ∀ j, (update F.salt i none j).isSome → (F.salt j).isSome ∨ F.known.isSome := fun j e => by
          by_cases hj : j = i
          · simp [hj] at e
          · exact .inl (by rwa [update_of_ne hj] at e)
        show Moves X F _
        split_ifs with hB
        · exact .of_start (i := i) rfl rfl salt (by rw [h.2.1]; rfl) rfl hy
        · exact ⟨rfl, fun _ e => e, salt, fun _ B e => ⟨B, e, rfl, rfl, rfl, rfl⟩, fun _ _ e e' => by cases e.symm.trans e'⟩
      · exact Moves.refl F

theorem adversary_moves (c : G.Adv) (F : G.Func) : Common.Leaves (fun r => Moves X F r.2) (adversary M c F) := by
  cases c with
  | hash z => exact fun _ => Moves.refl F
  | fix k =>
    exact ⟨rfl, fun _ e => by simp [e], fun _ e => .inl e, fun _ B e => ⟨B, e, rfl, rfl, rfl, rfl⟩,
      fun _ _ e e' => by cases e.symm.trans e'⟩
  | points | «show» => exact Moves.refl F
  | go i n =>
    show Moves X F _
    dsimp only
    repeat' split
    all_goals exact .of_eq rfl rfl rfl rfl
  | name rid e =>
    show Moves X F _
    dsimp only
    repeat' split
    · have e := ‹F.records _ = some _›
      exact .of_note rfl rfl rfl e rfl ⟨rfl, rfl, rfl, rfl⟩
    all_goals exact .refl F
  | enter i n e offset =>
    simp only [adversary]
    repeat' split
    · have e := ‹F.records _ = some _›
      exact fun u => .of_note rfl rfl rfl e rfl ⟨rfl, rfl, rfl, rfl⟩
    all_goals exact Moves.refl F
  | spoil rid =>
    show Moves X F (Prod.snd _)
    repeat' split
    · have e := ‹F.records _ = some _›
      exact .of_note rfl rfl rfl e rfl ⟨rfl, rfl, rfl, rfl⟩
    all_goals exact .refl F
  | judge i n o =>
    show Moves X F _
    dsimp only
    repeat' split
    · have e := ‹F.records _ = some _›
      exact .of_note rfl rfl rfl e rfl ⟨rfl, rfl, rfl, rfl⟩
    all_goals exact .of_eq rfl rfl rfl rfl

theorem lift_leaves {α : Type} {P : α → Prop} {p : Prog G.Hash (Hash.Ans G) α} (hp : Common.Leaves P p) (T : Tape G) :
    ∀ r ∈ (lawWith (tape X) (lift p) T).support, P r.1 := by
  rw [lift, lawWith_via]; exact lawWith_leaves hp T

/-- What a step with the helper keeps. Only a call that reveals places changes the log and the flag of early coins. -/
structure Steps (X : G.Profile) (M : G.Program → G.Matching) (c : Ext G) (V : Vault G) (T : Tape G) (V' : Vault G) (T' : Tape G) :
    Prop where
  F : Moves X V.F V'.F
  side : V'.side = V.side
  kside : ∀ k, V.kside = some k → V'.kside = some k
  foul : V'.foul = (V.foul ∨ ¬ Fair M V c)
  log : (V'.log = V.log ∧ V'.early = V.early) ∨ ∃ rid S v z ask, ∃ m : G.Msg, c = .inr (.reveal rid S v z ask) ∧ T' = T ∧ V'.F = V.F ∧
    V'.log = update V.log rid (fun y => if y ∈ S then (V.log rid y).or (some (v, z, m y)) else V.log rid y) ∧
    V'.early = (V.early ∨ ∃ b, .coin b ∈ S ∧ V.log rid (.coin b) = none ∧ T.tab (.coin rid b (m (.coin b))) ≠ none)

theorem vault_steps (c : Ext G) (V : Vault G) (T : Tape G) :
    ∀ r ∈ (lawWith (tape X) (vault X M true c V) T).support, Steps X M c V T r.1.2 r.2 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
  have user (c : G.User) : ∀ u ∈ (lawWith (tape X) (lift (user X c V.F)) T).support, Moves X V.F u.1.2 :=
    lift_leaves (user_moves c V.F) T
  rcases c with (c | c) | c
  · cases c with
    | draw i =>
      simp only [vault₀] at hw
      split_ifs at hw with h
      · obtain ⟨u, -, rfl⟩ := mem_lawWith_map.1 hw
        exact ⟨⟨rfl, fun _ e => e, fun _ _ => .inr h.2, fun _ B e => ⟨B, e, rfl, rfl, rfl, rfl⟩,
          fun _ _ e e' => by cases e.symm.trans e'⟩, rfl, fun _ e => e, rfl, .inl ⟨rfl, rfl⟩⟩
      · rw [mem_lawWith_pure.1 hw]
        exact ⟨.refl _, rfl, fun _ e => e, rfl, .inl ⟨rfl, rfl⟩⟩
    | _ =>
      obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hw
      exact ⟨user _ u hu, rfl, fun _ e => e, rfl, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hw
    exact ⟨lift_leaves (adversary_moves c V.F) T u hu, rfl, fun _ e => e, rfl, .inl ⟨rfl, rfl⟩⟩
  · cases c with
    | sides k =>
      obtain ⟨u, -, rfl⟩ := mem_lawWith_map.1 hw
      exact ⟨.refl _, rfl, fun _ e => by simp [e], rfl, .inl ⟨rfl, rfl⟩⟩
    | reveal rid S v z ask =>
      simp only [vault₀, reveals, if_true, pure_bind, lawWith_call_seq, tape, PMF.pure_bind, lawWith_pure,
        PMF.mem_support_pure_iff] at hw
      subst hw
      refine ⟨.refl _, rfl, fun _ e => e, rfl, .inr ⟨rid, S, v, z, ask, _, rfl, rfl, rfl, rfl, ?_⟩⟩
      refine congrArg (V.early ∨ ·) (congrArg Exists (funext fun b => ?_))
      cases b <;> rfl
    | world rid test =>
      obtain ⟨u, -, rfl⟩ := mem_lawWith_map.1 hw
      exact ⟨.refl _, rfl, fun _ e => e, rfl, .inl ⟨rfl, rfl⟩⟩

theorem inner_steps (c : Ext G) (s : Vault G × Tape G) :
    ∀ r ∈ (inner X M true c s).support, Steps X M c s.1 s.2 r.2.1 r.2.2 ∧ Later X s.2 r.2.2 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨vault_steps c s.1 s.2 w hw, run_later _ _ w hw⟩

/-- What holds at each state of a run with the helper. -/
structure Vault.Fit (X : G.Profile) (V : Vault G) : Prop where
  salt : ∀ i, (V.F.salt i).isSome → V.F.known.isSome
  records : ∀ rid B, V.F.records rid = some B → X.parse B.x = some B.req ∧ V.F.known.isSome
  log : ¬ V.foul → ∀ rid y, V.log rid y ≠ none → (V.F.records rid).isSome ∧ V.kside.isSome
  early : ¬ V.foul → V.early → ∃ x y, X.parse x = some y ∧ y.prog.Linked

theorem Vault.fit_first (ω : Omega G) : (Vault.first ω).Fit X :=
  ⟨fun _ h => by simp [Vault.first] at h, fun _ _ h => by simp [Vault.first] at h, fun _ _ _ h => absurd rfl h, fun _ h => h.elim⟩

theorem isSome_of_keeps {α : Type} {o o' : Option α} (h : ∀ k, o = some k → o' = some k) (e : o.isSome) : o'.isSome := by
  obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.1 e
  rw [h k rfl]; rfl

theorem Moves.records {F F' : G.Func} (h : Moves X F F') {rid : G.Dg} (e : (F.records rid).isSome) : (F'.records rid).isSome := by
  obtain ⟨B, e⟩ := Option.isSome_iff_exists.1 e
  obtain ⟨B', e', -⟩ := h.old rid B e
  rw [e']; rfl

theorem Steps.fit {c V T V' T'} (h : Steps X M c V T V' T') (hV : V.Fit X) : V'.Fit X := by
  have known := isSome_of_keeps h.F.known
  refine ⟨fun i e => known ((h.F.salt i e).elim (hV.salt i) id), fun rid B' e => ?_, fun b rid y e => ?_, fun b e => ?_⟩
  · rcases o : V.F.records rid with _ | B
    · obtain ⟨p, i, hi⟩ := h.F.new rid B' o e
      exact ⟨p, known (hV.salt i hi)⟩
    · obtain ⟨B'', e', l⟩ := h.F.old rid B o
      obtain rfl := Option.some.inj (e.symm.trans e')
      exact ⟨by rw [l.1, l.2.1]; exact (hV.records rid B o).1, known (hV.records rid B o).2⟩
  · rw [h.foul, not_or, not_not] at b
    have old : V.log rid y ≠ none → (V'.F.records rid).isSome ∧ V'.kside.isSome := fun i =>
      ⟨h.F.records (hV.log b.1 rid y i).1, isSome_of_keeps h.kside (hV.log b.1 rid y i).2⟩
    rcases h.log with ⟨l, -⟩ | ⟨n, S, v, z, ask, m, rfl, -, -, l, -⟩
    · exact old (l ▸ e)
    · rw [l] at e
      by_cases hn : rid = n
      · subst hn
        rw [update_self] at e
        split_ifs at e with hy
        · rcases b.2 with rfl | ⟨B, hB, -, -, k, -⟩
          · cases hy
          · exact ⟨h.F.records (by rw [hB]; rfl), isSome_of_keeps h.kside k⟩
        · exact old e
      · exact old (by rwa [update_of_ne hn] at e)
  · rw [h.foul, not_or, not_not] at b
    rcases h.log with ⟨-, l⟩ | ⟨n, S, v, z, ask, m, rfl, -, -, -, l⟩
    · exact hV.early b.1 (l ▸ e)
    · rw [l] at e
      rcases e with e | ⟨i, hi, -⟩
      · exact hV.early b.1 e
      · rcases b.2 with rfl | ⟨B, hB, -, -, -, -, -, k, -⟩
        · cases hi
        · refine ⟨B.x, B.req, (hV.records n B hB).1, by_contra fun c => (k _ hi).2.1.1 ?_⟩
          simp [Program.when, c]

theorem run_vault_fit {α : Type} (p : Plays G α) {s : Vault G × Tape G} (hs : s.1.Fit X) :
    ∀ r ∈ (lawWith (inner X M true) p s).support, r.2.1.Fit X :=
  lawWith_inv (Inv := fun u : Vault G × Tape G => u.1.Fit X) (fun c u hu r hr => (inner_steps c u r hr).1.fit hu) p hs

end SeedEngine.Proof.Game
