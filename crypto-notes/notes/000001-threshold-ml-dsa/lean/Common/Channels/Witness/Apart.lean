import Common.Channels.Witness.Tags
import Common.Channels.Proof.Apart.GlueSplit
import Common.Channels.Proof.Apart.Spared
/-! # A check passes with no cut, and a cut stops it

Parties 0 and 1 hold shares that sum to zero, and party 2 watches, as in `Witness/Game`. Streams are a random function of side,
handle and input. -/
noncomputable section
namespace Common.Channels.Witness
open Classical Finset Function Common.Threshold Suite Apart
variable {ρ : Rounds plainTypes.Id} (Γ : Suite ρ) (a : ρ.At) (δ : ℕ → ρ.D)

abbrev Cutting := Cutter (checking a δ) Γ Unit
def uncut (A : Adversary (Real (checking a δ) Γ) Unit) : Cutting Γ a δ := fun w => (A w).via fun x => .ask (.inl x) .ret
/-- It first cuts party 0 from party 1 under the key of the check. -/
def cutFirst (A : Cutting Γ a δ) : Cutting Γ a δ := fun w => .ask (.inr fun i h => i = 0 ∧ h = (Γ.keyOf a.1, 0, 1)) fun _ => A w
/-- Some party passed the check. -/
def anyPassed : LogGoal (checking a δ) Unit := fun _ w => pure (∃ i n notes, Event.step (τ := plainTypes) i n (.inr true) True notes ∈ w.events)
def chanceOf (win : LogGoal (checking a δ) Unit) (A : Cutting Γ a δ) : ℝ :=
  Env.closed.Pr (aside (fun _ => unif Γ.Stream) (game (free a δ) ∅ win A))
/-- **With no cut, an honest relay passes** at all three parties. -/
def UncutPasses : Prop := ∀ (ρ : Rounds ℕ) (Γ : Suite ρ) (a : ρ.At) (δ : ℕ → ρ.D), a.2 = {0, 1} → ρ.watchers a.1 = {2} → 3 ≤ ρ.N → δ 0 + δ 1 = 0 →
  chanceOf Γ a δ (passedAt a δ {0, 1, 2}) (uncut Γ a δ (relay Γ a δ)) = 1
/-- **After a cut, no adversary makes any party pass**, but for the guesses. -/
def CutStops : Prop := ∀ (ρ : Rounds ℕ) (Γ : Suite ρ) (a : ρ.At) (δ : ℕ → ρ.D) (A : Cutting Γ a δ) n q, 0 ∈ a.2 → 1 ∈ a.2 → Apart.Budget A n q 1 →
  chanceOf Γ a δ (anyPassed a δ) (cutFirst Γ a δ A) ≤ guesses (τ := plainTypes) Γ n q 1 + n / Fintype.card Γ.Tag
/-- **The relay meets the budget**, also after a cut. -/
def CutBudget : Prop := ∀ (ρ : Rounds ℕ) (Γ : Suite ρ) (a : ρ.At) (δ : ℕ → ρ.D),
  Apart.Budget (uncut Γ a δ (relay Γ a δ)) 7 0 1 ∧ Apart.Budget (cutFirst Γ a δ (uncut Γ a δ (relay Γ a δ))) 7 0 1

variable {Γ a δ}
theorem budget_cut {A : Cutting Γ a δ} {n q} (B : Apart.Budget A n q 1) : Apart.Budget (cutFirst Γ a δ A) n q 1 :=
  ⟨fun w => ⟨Nat.zero_le _, fun _ => B.steps w⟩, fun w => ⟨Nat.zero_le _, fun _ => B.hashes w⟩, B.acts⟩
theorem cut_budget : CutBudget := fun ρ Γ a δ => by
  have : Apart.Budget (uncut Γ a δ (relay Γ a δ)) 7 0 1 := by
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · iterate 7 refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
      trivial
    · iterate 7 refine ⟨le_rfl, fun _ => ?_⟩
      trivial
  exact ⟨this, budget_cut this⟩

/-! ## The relay on a random function -/
abbrev Drawn (Γ : Suite ρ) (a : ρ.At) (δ : ℕ → ρ.D) := On (checking a δ) (Γ.random : Γ.Source Empty fun _ => Unit)
abbrev rules (Γ : Suite ρ) (a : ρ.At) (δ : ℕ → ρ.D) : Model (Drawn Γ a δ) := wired (τ := plainTypes) (free a δ)
abbrev carried {β : Type} (p : Prog (Move (Real (checking a δ) Γ)) Move.Reply β) : Prog (Move (Drawn Γ a δ)) Move.Reply β :=
  p.via (carry (τ := plainTypes))
def Inside (z z' : Γ.Net × Table Γ) : Prop := (∀ x y, z.1.G x = some y → z'.1.G x = some y) ∧ ∀ x y, z.2 x = some y → z'.2 x = some y
theorem Inside.trans {a b c : Γ.Net × Table Γ} (h : Inside a b) (k : Inside b c) : Inside a c :=
  ⟨fun x y e => k.1 x y (h.1 x y e), fun x y e => k.2 x y (h.2 x y e)⟩
theorem Inside.refl (z : Γ.Net × Table Γ) : Inside z z := ⟨fun _ _ => id, fun _ _ => id⟩
def drawn (z : Γ.Net × Table Γ) (x : Γ.Input) : Γ.Stream := (z.2 (Γ.handle x.2.1 x.2.2.1 x, x)).getD (0, 0, default)
theorem ground_drawn {β : Type} {i : ℕ} {p : Γ.Code β} (hp : Addressed i p) {z r}
    (h : r ∈ results (p.serve (serve Γ.random (fun _ => False) i) z)) : Inside z r.1.2 ∧ ∀ z', Inside r.1.2 z' →
      r.1.1 ∈ (fixed (answers (drawn z') (hashes (z'.1, fun _ => none))) p).support := by
  induction p generalizing z with
  | ret a => obtain rfl := mem_lawWith_pure.1 h; exact ⟨.refl _, fun _ _ => by simp [fixed]⟩
  | draw d k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact (ih b (hp b) h).imp id fun m z' w => (PMF.mem_support_bind_iff ..).2 ⟨b, hb, m z' w⟩
  | ask y k ih =>
    obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
    obtain ⟨w, m⟩ := ih _ (hp.2 _) h
    suffices Inside z x.1.2 ∧ ∀ z', Inside x.1.2 z' → x.1.1 = answers (drawn z') (hashes (z'.1, fun _ => none)) y from
      ⟨this.1.trans w, fun z' w' => by rw [fixed, ← this.2 z' (w.trans w')]; exact m z' w'⟩
    cases y with
    | stream j x' =>
      simp only [serve, if_false, Suite.random] at hx
      obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hx
      have := mem_lookup hu
      exact ⟨⟨fun _ _ => id, this.2⟩, fun z' w' => by
        simp only [answers, drawn, ← show Γ.handle i j x' = _ from hp.1, w'.2 _ _ this.1, Option.getD_some]⟩
    | G c j r' =>
      obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hx
      have := mem_lookup hu
      exact ⟨⟨this.2, fun _ _ => id⟩, fun z' w' => by simp only [answers, hashes, w'.1 _ _ this.1, Option.getD_some]⟩
    | key => exact hp.1.elim
theorem code_drawn {β : Type} {i : ℕ} {bad} {p : Γ.Code β} {z r}
    (h : r ∈ results (((checking a δ).code Γ p).serve ((Drawn Γ a δ).link bad i) ((), z))) :
    ∃ u ∈ results (p.serve (serve Γ.random bad i) z), r.1 = (u.1.1, (), u.1.2) := by
  induction p generalizing z with
  | ret b => obtain rfl := mem_lawWith_pure.1 h; exact ⟨_, mem_lawWith_pure.2 rfl, rfl⟩
  | draw d k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨u, hu, e⟩ := ih b h
    exact ⟨u, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, hu⟩, e⟩
  | ask y k ih =>
    obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hx
    obtain ⟨u, hu, e⟩ := ih _ h
    exact ⟨u, mem_lawWith_seq.2 ⟨v, hv, hu⟩, e⟩
theorem step_drawn {β : Type} {i : ℕ} {x k} {g : Config (Drawn Γ a δ)} {w} (hg : ∀ j, ¬ g.log.Corrupt j)
    (hx : x.isLeft → ∀ t, ¬ g.log.Started i 0 t) (hw : w ∈ results ((carried (β := β) (.ask (.step i 0 x) k)).serve (rules Γ a δ).answer g)) :
    let e : Γ.Proof := x.elim (fun _ => .none) (·.2); let y := actOf a δ i (x.map id (·.1))
    ∃ o g', w ∈ results ((carried (k (some (o, [])))).serve (rules Γ a δ).answer g') ∧ g'.log = g.log.add (.step i 0 x o []) ∧
      (∀ j, ¬ g'.log.Corrupt j) ∧ (∀ j ≠ i, g'.state j = g.state j) ∧ Inside g.shared.2 g'.shared.2 ∧ ∀ z, Inside g'.shared.2 z →
        Step (drawn z) (hashes (z.1, fun _ => none)) i e y (g.state i).2 (some (o, [])) (g'.state i).2 := by
  intro e y
  have hb : g.log.Corrupt = fun _ => False := funext fun j => eq_false (hg j)
  obtain ⟨r, h, hw⟩ := mem_lawWith_seq.1 (show w ∈ results ((rules Γ a δ).answer (.step i 0 x) g >>= _) from hw)
  rw [Model.answer, if_pos ⟨hg i, trivial, hx⟩, hb] at h
  obtain ⟨c, -, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨s, hs, h⟩ := mem_lawWith_seq.1 h
  obtain rfl := mem_lawWith_pure.1 h
  erw [serve_seq] at hs
  obtain ⟨s₁, h₁, hs⟩ := mem_lawWith_seq.1 hs
  obtain ⟨u₁, k₁, e₁⟩ := code_drawn h₁
  obtain ⟨⟨_, _⟩, _⟩ := s₁
  cases e₁
  have hs : s ∈ results ((((checking a δ).code Γ (emitAll (Suite.emit i 0 e) (Suite.answer u₁.1.1.1 e y []).2 u₁.1.1.2)) >>= fun m =>
      pure ((((verdictOf y (Suite.answer u₁.1.1.1 e y []).1, m.1), []), (), m.2))).serve ((Drawn Γ a δ).link (fun _ => False) i) ((), u₁.1.2)) := hs
  rw [serve_seq] at hs
  obtain ⟨s₂, h₂, hs⟩ := mem_lawWith_seq.1 hs
  obtain ⟨u₂, k₂, e₂⟩ := code_drawn h₂
  obtain ⟨⟨_, _⟩, _⟩ := s₂
  cases e₂
  obtain rfl := mem_lawWith_pure.1 hs
  have all : ∀ (t : List (Act ρ ρ.V ρ.D)) (l : Γ.Local), Addressed i (emitAll (Suite.emit i 0 e) t l) := fun t => by
    induction t with
    | nil => exact fun _ => trivial
    | cons x t ih => exact fun l => (addressed_emit ..).bind fun _ => (ih _).bind fun _ => trivial
  obtain ⟨w₁, m₁⟩ := ground_drawn (addressed_hear ..) k₁
  obtain ⟨w₂, m₂⟩ := ground_drawn (all ..) k₂
  refine ⟨_, _, hw, rfl, fun j c => hg j ((List.mem_cons.1 c).resolve_left nofun), fun j c => by dsimp only; erw [@update_of_ne _ _ (_) _ _ c],
    w₁.trans w₂, fun z w => ⟨_, u₁.1.1.2, _, rfl, m₁ z (w₂.trans w), ?_⟩⟩
  dsimp only
  erw [@update_self _ _ (_)]
  exact m₂ z w
theorem uncut_passes : UncutPasses := fun ρ Γ a δ hS hW hN hδ => by
  refine (congrArg Env.closed.Pr (aside_uncut (τ := plainTypes) _ _ _ _)).trans ?_
  refine pr_one fun w h => ?_
  obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
  obtain rfl := mem_lawWith_pure.1 h
  replace hx : x ∈ results ((carried (relay Γ a δ ((), fun _ => none))).serve (rules Γ a δ).answer
      (⟨⟨(), (∅ : Finset ℕ).toList.map .corrupt⟩, fun _ => ((), .init Γ), (), .init Γ, fun _ => none⟩ : Config (Drawn Γ a δ))) := hx
  have no {p : Prop} (h : false = true) : p := nomatch h
  obtain ⟨_, y₁, k, g₁, c, t₁, -, f₁⟩ := step_drawn (by simp [Log.Corrupt]) (by simp [Log.Started]) hx
  obtain ⟨_, y₂, k, g₂, c, t₂, w₂, f₂⟩ := step_drawn c (by simp [Log.Started, g₁, Log.add]) k
  obtain ⟨_, y₃, k, g₃, c, t₃, w₃, f₃⟩ := step_drawn c no k
  obtain ⟨_, y₄, k, g₄, c, t₄, w₄, f₄⟩ := step_drawn c no k
  obtain ⟨p₀, y₅, k, g₅, c, t₅, w₅, f₅⟩ := step_drawn c no k
  obtain ⟨p₁, y₆, k, g₆, c, t₆, w₆, f₆⟩ := step_drawn c no k
  obtain ⟨p₂, y₇, k, g₇, -, -, w₇, f₇⟩ := step_drawn c no k
  obtain rfl := mem_lawWith_pure.1 k
  have v₅ := w₆.trans w₇; have v₄ := w₅.trans v₅; have v₃ := w₄.trans v₄; have v₂ := w₃.trans v₃
  rw [t₁ 1 (by decide)] at f₂
  rw [t₂ 0 (by decide)] at f₃
  rw [t₃ 1 (by decide)] at f₄
  rw [t₄ 0 (by decide)] at f₅
  rw [t₅ 1 (by decide)] at f₆
  rw [t₆ 2 (by decide), t₅ 2 (by decide), t₄ 2 (by decide), t₃ 2 (by decide), t₂ 2 (by decide), t₁ 2 (by decide)] at f₇
  have all := relayed hS hW hN hδ (f₁ _ (w₂.trans v₂)) (f₂ _ v₂) (f₃ _ v₃) (f₄ _ v₄) (f₅ _ v₅) (f₆ _ w₇) (f₇ _ (.refl _))
  obtain ⟨_, e₀⟩ := all _ (.head _)
  obtain ⟨_, e₁⟩ := all _ (.tail _ (.head _))
  obtain ⟨_, e₂⟩ := all _ (.tail _ (.tail _ (.head _)))
  cases e₀; cases e₁; cases e₂
  intro i hi
  refine ⟨0, [], ?_⟩
  simp only [plain, g₇, g₆, g₅, Log.add, List.map_cons, List.mem_cons]
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  exacts [.inr (.inr (.inl rfl)), .inr (.inl rfl), .inl rfl]

/-! ## After the cut -/
theorem board_spared (h0 : 0 ∈ a.2) {A : Adversary (checking a δ).onBoard Unit} (hA : Only (Sparing (τ := plainTypes) 0 a) (A ((), fun _ => none))) :
    (free a δ).adv .closed ∅ (anyPassed a δ).onBoard A = 0 := by
  let I (g : Config (checking a δ).onBoard) : Prop := (∀ j, ¬ g.log.Corrupt j) ∧ (∀ y ∈ g.shared.2.offer 0, y.1 ≠ a) ∧
    g.shared.2.counted a 0 = none ∧ ∀ i n notes, Event.step (τ := plainTypes) i n (.inr true) True notes ∉ g.log.events
  have keeps (x g) (hx : Sparing (τ := plainTypes) 0 a x) (hg : I g) : Leaves (fun r => I r.2) ((free a δ).answer x g) := by
    have hb : g.log.Corrupt = fun _ => False := funext fun j => eq_false (hg.1 j)
    rcases x with x | ⟨i, n, x⟩ | i | ⟨c, y⟩
    · exact x.elim
    · rw [Model.answer]
      split_ifs
      swap; · exact hg
      intro c
      have e : ((checking a δ).onBoard.step i n x c (g.state i)).serve ((checking a δ).onBoard.link g.log.Corrupt i) g.shared =
          pure (((verdictOf _ (g.shared.2.act g.log.Corrupt i (actOf a δ i x)).1, []), ()), g.shared.1,
            (g.shared.2.act g.log.Corrupt i (actOf a δ i x)).2) := by
        show (Prog.ret (ite _ _ _)).bind _ = _
        rw [if_neg (hg.1 i)]; rfl
      show Leaves _ (Prog.bind (Prog.serve _ _ _) _)
      rw [e]
      refine ⟨fun j c => hg.1 j ((List.mem_cons.1 c).resolve_left nofun), fun y m => hg.2.1 y (by rwa [← (act_offer (τ := plainTypes) (bad := g.log.Corrupt) (i := i) (actOf a δ i x)).1]), ?_,
        fun i' n' t m => (List.mem_cons.1 m).elim (fun e => ?_) (hg.2.2.2 i' n' t)⟩
      · have k := hg.2.2.1
        rcases x with _ | _ | _ <;> simp only [actOf, Board.act]
        · exact k
        · split
          · split_ifs with c
            · refine (put_of_ne (τ := plainTypes) _ _ fun e => ?_).trans k
              obtain rfl := e.2
              exact hg.2.1 _ ‹_› c.1
            · exact k
          · exact k
        · split_ifs <;> exact k
      · obtain ⟨rfl, -, rfl, e, -⟩ := Event.step.inj e
        simp only [actOf, Board.act] at e
        split_ifs at e with c
        · obtain ⟨_, -, c⟩ := c.2
          obtain ⟨σ, hσ, -⟩ := c 0 (mem_filter.2 ⟨h0, hg.1 0⟩)
          cases hg.2.2.1.symm.trans hσ
        · exact e.mp trivial
    · rw [Model.answer, if_neg fun h => h.1]; exact hg
    · rw [Model.answer]
      split_ifs with h
      swap; · exact hg
      rcases y with y | y | y
      · exact y.elim
      · cases c with
        | none => exact hg
        | some i => exact absurd (h i rfl) (hg.1 i)
      · rcases y with _ | _ | _ | ⟨i, σ, _⟩
        iterate 3 exact hg
        refine ⟨hg.1, fun y m => ?_, hg.2.2⟩
        by_cases c : i = 0
        · subst c; exact hx rfl y (by simpa [Board.look] using m)
        · exact hg.2.1 y (by simpa [Board.look, Ne.symm c] using m)
  have all (p : Prog (Move (checking a δ).onBoard) Move.Reply Unit) (hp : Only (Sparing (τ := plainTypes) 0 a) p) (g) (hg : I g) :
      Leaves (fun r => I r.2) (p.serve (free a δ).answer g) := by
    induction p generalizing g with
    | ret => exact hg
    | draw d k ih => exact fun b => ih b (hp b) g hg
    | ask x k ih => exact (keeps x g hp.1 hg).bind fun r hr => ih _ (hp.2 _) _ hr
  have : mean (lawWith Env.closed.answer ((free a δ).game ∅ (anyPassed a δ).onBoard A) ()) (fun r => ind r.1) = 0 := by
    refine (mean_ind_eq_zero ..).2 fun w h => ?_
    obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
    obtain rfl := mem_lawWith_pure.1 h
    have := lawWith_leaves (all _ hA ⟨⟨(), (∅ : Finset ℕ).toList.map .corrupt⟩, fun _ => (), (), .init ρ⟩
      ⟨by simp [Log.Corrupt], nofun, rfl, by simp⟩) () x hx
    exact fun ⟨i, n, t, m⟩ => this.2.2.2 i n t m
  rw [Model.adv, Env.pr_eq_mean]
  erw [mean_pure, this]
  rfl
theorem cut_stops (h : Apart.Realizes) : CutStops := fun ρ Γ a δ A n q h0 h1 B => by
  have := h plainTypes _ _ _ ρ _ Γ (free a δ) .closed ∅ (anyPassed a δ) _ n q 1 (budget_cut B)
  rwa [board_spared (A := Apart.simulator 1 (cutFirst Γ a δ A)) h0 (Only.map Prod.fst (serve_spares (τ := plainTypes) 1 (A _)
    (.init, ⟨⊥ ⊔ fun i h => i = 0 ∧ h = (Γ.keyOf a.1, 0, 1), fun _ => none⟩) ⟨1, mem_erase.2 ⟨one_ne_zero, h1⟩, nofun, Or.inr (And.intro rfl rfl)⟩)), zero_add] at this
end Common.Channels.Witness
