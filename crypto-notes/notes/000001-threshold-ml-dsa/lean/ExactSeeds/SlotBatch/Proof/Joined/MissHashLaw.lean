import ExactSeeds.SlotBatch.Proof.Joined.MissTools
import LowerBounds.Exact.Proof.Law
/-! # Supports of the layers below the simulator of the engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Adv Both Hash known user)
open LowerBounds.Exact (law)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
open LowerBounds.Exact (Plain law_bind law_pure law_map law_ret law_draw law_sample)

section Closed
variable {α β σ Q : Type} {R : Q → Type}
theorem law_serve (k : (x : Q) → σ → Plain (R x × σ)) (p : Prog Q R α) (s : σ) :
    law (p.serve k s) = lawWith (fun x s => law (k x s)) p s := by
  induction p generalizing s with
  | ret a => exact law_ret _
  | draw l f ih => exact (law_draw _ _).trans (congrArg _ (funext fun b => ih b s))
  | ask x f ih => exact (law_bind _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem mem_law_pure {a r : α} : r ∈ (law (pure a : Plain α)).support ↔ r = a := by simp
theorem mem_law_map {f : α → β} {p : Plain α} {r : β} : r ∈ (law (f <$> p)).support ↔ ∃ a ∈ (law p).support, f a = r := by
  rw [law_map, PMF.mem_support_map_iff]
theorem mem_law_bind {f : α → Plain β} {p : Plain α} {r : β} :
    r ∈ (law (p >>= f)).support ↔ ∃ a ∈ (law p).support, r ∈ (law (f a)).support := by
  rw [law_bind, PMF.mem_support_bind_iff]
end Closed

theorem mem_bottom {l₀ : Low J h} {want : Option J.E.Dg} {c : J.E.User ⊕ Prep.Ask J.E (J.ρ h)} {d : J.Desk h × Flags J}
    {r : Two (User.Ans J.E) Prep.Ask.Ans c × J.Desk h × Flags J} : r ∈ (bottom l₀ want c d).support ↔
    ∃ y ∈ (law (base (truth J h) (Ends l₀.s l₀.pages) want c d.1)).support,
      (y.1, y.2, d.2.low want c d.1 y.1 y.2) = r := mem_law_map
theorem mem_mid {l₀ : Low J h} {want : Option J.E.Dg} {c : J.E.Both} {l : Low J h} {r : Both.Ans J.E c × Low J h} :
    r ∈ (mid l₀ want c l).support ↔ ∃ x ∈ (lawWith (bottom l₀ want) (middle c l.pages) (l.desk, l.φ)).support,
      (x.1.1, (⟨x.1.2, x.2.1, x.2.2⟩ : Low J h)) = r := by
  simp only [mid, under, PMF.mem_support_map_iff]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e]; rfl⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩
/-- A call of an honest party goes to the preparation. -/
theorem mem_mid_user {l₀ : Low J h} {want : Option J.E.Dg} {c : J.E.User} {l : Low J h} {r : User.Ans J.E c × Low J h}
    (hr : r ∈ (mid l₀ want (.inl c) l).support) :
    ∃ y ∈ (law (base (truth J h) (Ends l₀.s l₀.pages) want (.inl c) l.desk)).support,
      r = (y.1, ⟨l.pages, y.2, l.φ.low want (.inl c) l.desk y.1 y.2⟩) := by
  obtain ⟨x, hx, rfl⟩ := mem_mid.1 hr
  obtain ⟨x', hx', rfl⟩ := mem_lawWith_map.1 hx
  rw [lawWith_call] at hx'
  obtain ⟨y, hy, rfl⟩ := mem_bottom.1 hx'
  exact ⟨y, hy, rfl⟩
/-- A call of the oracle goes to the preparation. -/
theorem mem_adv_hash {l₀ : Low J h} {want : Option J.E.Dg} {z : J.E.Hash} {l : Low J h} {r : Hash.Ans J.E z × Low J h}
    (hr : r ∈ (adv l₀ want (.hash z) l).support) :
    ∃ y ∈ (law (base (truth J h) (Ends l₀.s l₀.pages) want (.inr (.hash z)) l.desk)).support,
      r = (y.1, ⟨l.pages, y.2, l.φ.low want (.inr (.hash z)) l.desk y.1 y.2⟩) := by
  obtain ⟨x, hx, rfl⟩ := mem_mid.1 hr
  have e : middle (.inr (.hash z)) l.pages = (·, l.pages) <$>
      call (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) (.inr (.hash z)) := by
    simp only [middle, Prep.simulator, via_map, via_call]
  rw [e] at hx
  obtain ⟨x', hx', rfl⟩ := mem_lawWith_map.1 hx
  rw [lawWith_call] at hx'
  obtain ⟨y, hy, rfl⟩ := mem_bottom.1 hx'
  exact ⟨y, hy, rfl⟩

theorem stays : Stays J h := by
  intro l₀ want c l r hr
  obtain ⟨x, hx, rfl⟩ := mem_mid.1 hr
  refine lawWith_inv (Inv := fun d : J.Desk h × Flags J => (l.φ.clash → d.2.clash) ∧ d.2.guessed = l.φ.guessed)
    (fun c d i y hy => ?_) _ ⟨id, rfl⟩ x hx
  obtain ⟨y, -, rfl⟩ := mem_bottom.1 hy
  exact ⟨fun k => .inl (i.1 k), i.2⟩

theorem unfolds : Unfolds J h := by
  intro c w r hr l₀
  obtain ⟨y, hy, rfl⟩ := mem_law_map.1 hr
  rw [law_serve] at hy
  have e : layers c w.1 = (SeedEngine.Setting.frontBy J.X J.matching J.sampled c w.1.sim).serve middle w.1.pages := by
    unfold layers; congr 1
  rw [e, lawWith_serve, PMF.mem_support_map_iff] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have k := lawWith_abs (h := under (bottom l₀ (wanted w.1.sim c)) middle) Low.of (h' := mid l₀ (wanted w.1.sim c))
    (fun _ _ => rfl) (SeedEngine.Setting.frontBy J.X J.matching J.sampled c w.1.sim) (w.1.pages, w.1.desk, w.2)
  refine ⟨(x.1, .of x.2), ?_, rfl, rfl⟩
  exact (congrArg PMF.support k).subset ((PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩)

/-! ## The oracle -/

/-- What one call of the oracle does to the table and the offers. -/
def Answered (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (z : J.E.Hash) (T : J.Table)
    (o : J.E.Dg → Option (J.Offer h)) (a : Hash.Ans J.E z) (T' : J.Table) (o' : J.E.Dg → Option (J.Offer h)) : Prop :=
  (T z = some a ∧ T' = T ∧ o' = o) ∨ (T z = none ∧ T' = update T z (some a) ∧ (∀ g, outOf z a ≠ some g → o' g = o g) ∧
    ∀ r g e, z = .chain r g e → (∃ y, ends T r g e y) → ∃ y g', ends T r g e y ∧ outOf z a = some g' ∧ o' g' = some y)
theorem mem_answers {ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop} {z : J.E.Hash} {T : J.Table}
    {o : J.E.Dg → Option (J.Offer h)} {r : Hash.Ans J.E z × J.Table × (J.E.Dg → Option (J.Offer h))}
    (hr : r ∈ (law (answers (truth J h) ends z (T, o))).support) : Answered ends z T o r.1 r.2.1 r.2.2 := by
  unfold answers at hr
  split at hr
  · rename_i v e
    obtain rfl := mem_law_pure.1 hr
    exact .inl ⟨e, rfl, rfl⟩
  · rename_i e
    obtain ⟨y, hy, rfl⟩ := mem_law_map.1 hr
    refine .inr ⟨e, rfl, ?_⟩
    have plain {p : PMF (Hash.Ans J.E z)} (hy : y ∈ (LowerBounds.Exact.law ((·, o) <$> sample p)).support) : y.2 = o := by
      obtain ⟨_, -, rfl⟩ := mem_law_map.1 hy; rfl
    cases z with
    | chain n g s =>
      simp only [fresh] at hy
      split at hy
      · rename_i k
        obtain ⟨g', -, hy⟩ := mem_law_bind.1 hy
        obtain ⟨c, -, hy⟩ := mem_law_bind.1 hy
        obtain rfl := mem_law_pure.1 hy
        refine ⟨fun g'' ne => update_of_ne (fun e => ne (congrArg some e.symm)) _ _, fun _ _ _ e _ => ?_⟩
        cases e
        exact ⟨_, g', k.choose_spec, rfl, by dsimp only; exact update_self ..⟩
      · rename_i k
        refine ⟨fun _ _ => congrFun (plain hy) _, fun _ _ _ e k' => ?_⟩
        cases e
        exact absurd k' k
    | name _ | coin _ _ _ | link _ _ _ _ _ => exact ⟨fun _ _ => congrFun (plain hy) _, fun _ _ _ e => nomatch e⟩
end ExactSeeds.SlotBatch.Joined.Proof.Miss
