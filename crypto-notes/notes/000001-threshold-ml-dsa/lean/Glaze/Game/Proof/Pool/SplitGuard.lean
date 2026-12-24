import Glaze.Game.Proof.Pool.SplitPads
/-! # The coins as guards over cells

The layer of coins is cut in two. The guards keep what is public of each pool, and pass the other work to the cell of each attempt. -/
noncomputable section
namespace Glaze.Game.Hybrid.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

abbrev OnCells.Ans (Γ : Setting) : ((B32 × ℕ) × Act Γ) ⊕ Rest Γ → Type := Two (fun _ => Score × Triple) Rest.Ans
abbrev OnCells (Γ : Setting) := Prog (((B32 × ℕ) × Act Γ) ⊕ Rest Γ) (OnCells.Ans Γ)
def onCell (id : B32) (n : ℕ) (a : Act Γ) : OnCells Γ (Score × Triple) := call (R := OnCells.Ans Γ) (.inl ((id, n), a))
/-- A pool with the shares of the cheaters alone. -/
def veil (p : Coins Γ) : Coins Γ := { p with shares := p.shares.map fun u n l => if l ∈ C then u n l else 0 }
def guards : (x : CoinOp Γ ⊕ Rest Γ) → CoinSt Γ → OnCells Γ (Two CoinOp.Ans Rest.Ans x × CoinSt Γ)
  | .inr x, s => (·, s) <$> call (R := OnCells.Ans Γ) (.inr x)
  | .inl (.make id S B last named), s => pure ((), if s.coins id = none ∧ #S = Γ.ρ.T ∧ B * Γ.ρ.K < 2 ^ 16 ∧ last ∈ S ∧ last ∉ C then
      { s with coins := update s.coins id (some { set := S, blocks := B, last, named }) } else s)
  | .inl (.take i id S B), s => (s.coins id).elim (pure (none, s)) fun p => if p.set = S ∧ p.blocks = B ∧ i ∈ S ∧ i ∉ p.taken then
      (fun u => (some (u · i), { s with coins := update s.coins id (some { p with taken := insert i p.taken, shares := some u }) })) <$>
        p.shares.elim ((fun _ n l => if l ∈ C then if n < p.blocks * Γ.ρ.K then p.named n l else 0 else 0) <$>
          each (p.blocks * Γ.ρ.K) fun n => onCell id n (.deal (lotOf p n))) pure
      else pure (none, s)
  | .inl (.touch i id l n), s => if i ∈ C ∨ l ∈ C then (fun _ => ((), s)) <$> call (R := OnCells.Ans Γ) (.inr (.inl (.known id i l n)))
      else if i = l then pure ((), s) else (fun _ => ((), s)) <$> onCell id n (.touch i l)
  | .inl (.share i id n), s => (s.coins id).elim (pure (0, s)) fun p => if i ∉ C ∧ i ∈ p.taken ∧ n < p.blocks * Γ.ρ.K then
      (fun a => (a.1, s)) <$> onCell id n (.share i) else pure (0, s)
  | .inl (.link i id lam), s => (s.coins id).elim (pure (0, s)) fun p => if i ∉ C ∧ i ∈ p.taken ∧ (s.lam (id, i)).getD lam = lam then
      (fun c => (fun n => if h : n < p.blocks * Γ.ρ.K then (c ⟨n, h⟩).2 else 0, { s with lam := update s.lam (id, i) (some lam) })) <$>
        each (p.blocks * Γ.ρ.K) fun n => onCell id n (.link i lam) else pure (0, s)
  | .inl (.named id), s => pure ((s.coins id).elim 0 fun p n => if n < p.blocks * Γ.ρ.K then p.named n p.last + ∑ l ∈ p.set ∩ C, p.named n l else 0, s)
/-- What the coins have dealt for an attempt. -/
def dealtAt (coins : B32 → Option (Coins Γ)) (ℓ : B32 × ℕ) : Option (Lot Γ × (Party Γ.ρ → Coin)) :=
  (coins ℓ.1).bind fun p => p.shares.bind fun u => if ℓ.2 < p.blocks * Γ.ρ.K then some (lotOf p ℓ.2, u ℓ.2) else none
/-- The cells `v.1` over the base `v.2` hold what the coins `s` over the base `b` hold. -/
structure Holds (s : CoinSt Γ) (b : BaseSt Γ) (v : (B32 × ℕ → Drawn Γ) × BaseSt Γ) : Prop where
  dealt : ∀ ℓ, (v.1 ℓ).1.dealt = dealtAt s.coins ℓ
  real : ∀ ℓ, (v.1 ℓ).1.real = s.real ℓ
  lam : ∀ ℓ i, ∀ z ∈ (v.1 ℓ).1.lam i, s.lam (ℓ.1, i) = some z
  pads : Padded b (Prod.snd ∘ v.1) v.2
/-- The guards `s'` hold what is public of the coins `s`. -/
structure Veiled (s s' : CoinSt Γ) : Prop where
  coins : ∀ id, s'.coins id = (s.coins id).map (veil C)
  lam : s'.lam = s.lam
  good : ∀ id, ∀ p ∈ s.coins id, p.last ∈ p.set \ C ∧ ∀ i ∈ p.taken, i ∈ p.set ∧ p.shares ≠ none
/-- The cells over the base. -/
abbrev celled (set split : Bool) := under (fun x => base C true set (.inr x)) (Cells.onCells (R := Rest.Ans) Prod.fst (drawn C split))
variable {C} {set split : Bool} {s s' : CoinSt Γ} {b : BaseSt Γ} {v : (B32 × ℕ → Drawn Γ) × BaseSt Γ}
theorem law_onCell (id : B32) (n : ℕ) (a : Act Γ) : lawWith (celled C set split) (onCell id n a) v =
    (lawWith (ro fun _ => Common.unif Coin) (act C split a (v.1 (id, n)).1) (v.1 (id, n)).2).map fun r =>
      (r.1.1, update v.1 (id, n) (r.1.2, r.2), v.2) := by
  rw [onCell, lawWith_call, celled, under_cell, drawn, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext ?_ rfl))
  dsimp only [comp_apply]; congr; exact Subsingleton.elim ..
theorem Holds.put (h : Holds s b v) {ℓ : B32 × ℕ} {e : Mem Γ} {T b' real} (h₁ : e.dealt = (v.1 ℓ).1.dealt) (h₂ : e.real = real ℓ)
    (h₃ : ∀ ℓ' ≠ ℓ, real ℓ' = s.real ℓ') (h₄ : ∀ i, ∀ z ∈ e.lam i, s.lam (ℓ.1, i) = some z)
    (h₅ : Padded b' (update (Prod.snd ∘ v.1) ℓ T) v.2) : Holds { s with real := real } b' (update v.1 ℓ (e, T), v.2) := by
  refine ⟨fun ℓ' => ?_, fun ℓ' => ?_, fun ℓ' => ?_, by simpa only [comp_update] using h₅⟩ <;> by_cases c : ℓ' = ℓ
  · subst c; simp only [update_self, h₁, h.dealt]
  · simp only [update_of_ne c, h.dealt]
  · subst c; simp only [update_self, h₂]
  · simp only [update_of_ne c, h.real, h₃ _ c]
  · subst c; simpa only [update_self] using h₄
  · simpa only [update_of_ne c] using h.lam ℓ'
theorem Holds.start (h : Holds s b v) (ℓ : B32 × ℕ) : Padded b (update (Prod.snd ∘ v.1) ℓ (v.1 ℓ).2) v.2 :=
  (update_eq_self ℓ (Prod.snd ∘ v.1)).symm ▸ h.pads
theorem Holds.other (h : Holds s b v) (x : Rest Γ) : Exact (fun r r' => r.1 = r'.1 ∧ Holds s r.2 r'.2) (base C true set (.inr x) b)
    (celled C set split (.inr x) v) := by
  rw [celled, under_pass, ← PMF.map_id (base C true set _ b)]
  exact (h.pads.other x).maps fun r r' e => ⟨e.1, h.dealt, h.real, h.lam, e.2⟩
theorem Holds.link (h : Holds s b v) {id : B32} {n : ℕ} {p : Coins Γ} (hp : s.coins id = some p) (hu : p.shares ≠ none)
    (hn : n < p.blocks * Γ.ρ.K) {i : Party Γ.ρ} (hi : i ∈ p.set \ C) {lam : Four} (hl : s.lam (id, i) = some lam) :
    Exact (fun r r' => triple lam r.1 = r'.1.2 ∧ Holds s r.2 r'.2) (lawWith (base C true set) (part (R := Rest.Ans) C p id i n) b)
      (lawWith (celled C set split) (onCell id n (.link i lam)) v) := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hu
  have d : (v.1 (id, n)).1.dealt = some (lotOf p n, u n) := by simp only [h.dealt, dealtAt, hp, hu, Option.bind_some, if_pos hn]
  have l : ((v.1 (id, n)).1.lam i).getD lam = lam := by
    rcases e : (v.1 (id, n)).1.lam i with _ | z
    exacts [rfl, Option.some.inj ((h.lam _ i z e).symm.trans hl)]
  rw [law_onCell, act, d, Option.elim_some, if_pos ⟨hi, l⟩, lawWith_map, PMF.map_comp, ← PMF.map_id (lawWith (base C true set) _ b)]
  refine ((h.start _).part hu (mem_sdiff.1 hi).2).maps fun r r' e =>
    ⟨congrArg _ e.1, h.put d.symm (h.real _) (fun _ _ => rfl) (fun j z c => ?_) e.2⟩
  by_cases a : j = i
  · subst a; simp only [update_self, Option.mem_def] at c; rw [hl, c]
  · simp only [update_of_ne a] at c; exact h.lam _ j z c
/-- The relation after one call. -/
abbrev After {A : Type} (C : Finset (Party Γ.ρ)) (r : (A × CoinSt Γ) × BaseSt Γ)
    (r' : (A × CoinSt Γ) × (B32 × ℕ → Drawn Γ) × BaseSt Γ) : Prop :=
  r.1.1 = r'.1.1 ∧ Veiled C r.1.2 r'.1.2 ∧ Holds r.1.2 r.2 r'.2
variable (g : Veiled C s s') (h : Holds s b v)
include g h
theorem tie_touch (i id l n) : Exact (After C) (lawWith (base C true set) (coinLayer (R := Rest.Ans) C split (.inl (.touch i id l n)) s) b)
    (lawWith (celled C set split) (guards C (.inl (.touch i id l n)) s') v) := by
  simp only [coinLayer, guards, lawWith_map, padCall, lawWith_call]
  split_ifs with a c
  · rw [lawWith_map, lawWith_call]
    have := h.other (C := C) (set := set) (split := split) (.inl (.known id i l n))
    simp only [base, keyHost, if_pos a] at this
    exact this.maps fun r r' e => ⟨rfl, g, e.2⟩
  · simp only [base, padHost, if_pos c, PMF.pure_map]
    exact Coupled.pure ⟨rfl, g, h⟩
  · rw [lawWith_map, law_onCell, act, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]
    exact ((h.start _).pad c (fun z => a (.inl z)) fun z => a (.inr z)).maps fun r r' e =>
      ⟨rfl, g, h.put rfl (h.real _) (fun _ _ => rfl) (h.lam _) e.2⟩
theorem tie_share (i id n) : Exact (After C) (lawWith (base C true set) (coinLayer (R := Rest.Ans) C split (.inl (.share i id n)) s) b)
    (lawWith (celled C set split) (guards C (.inl (.share i id n)) s') v) := by
  simp only [coinLayer, guards, g.coins]
  rcases hp : s.coins id with _ | p
  · exact Coupled.pure ⟨rfl, g, h⟩
  simp only [Option.elim_some, Option.map_some, veil]
  by_cases a : i ∉ C ∧ i ∈ p.taken ∧ n < p.blocks * Γ.ρ.K
  swap
  · rw [if_neg a, if_neg a]; exact Coupled.pure ⟨rfl, g, h⟩
  obtain ⟨hi, hu⟩ := (g.good id p hp).2 i a.2.1
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hu
  have d : (v.1 (id, n)).1.dealt = some (lotOf p n, u n) := by simp only [h.dealt, dealtAt, hp, hu, Option.bind_some, if_pos a.2.2]
  rw [if_pos a, if_pos a, lawWith_map, law_onCell, act, d, Option.elim_some,
    if_pos (show i ∈ (lotOf p n, u n).1.set \ C from mem_sdiff.2 ⟨hi, a.1⟩), PMF.map_comp]
  cases split
  · simp only [Bool.false_eq_true, if_false, lawWith_map, PMF.map_comp]
    exact ((h.start _).part hu a.1).maps fun r r' e =>
      ⟨congrArg (fun c : Coin => c.1) e.1, g, h.put rfl (h.real _) (fun _ _ => rfl) (h.lam _) e.2⟩
  · have g' (real) : Veiled C { s with real := real } s' := ⟨g.coins, g.lam, g.good⟩
    simp only [if_true, lawWith_map, lawWith_sample, PMF.map_comp, cell, h.real]
    rcases c : s.real (id, n) with _ | r
    · simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]
      exact .both _ fun r => ⟨rfl, g' _, h.put d.symm (by simp only [comp_apply, update_self])
        (fun _ z => by simp only [comp_apply, ne_eq, z, not_false_iff, update_of_ne]) (h.lam _) (h.start _)⟩
    · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, g, h.put d.symm c.symm (fun _ _ => rfl) (h.lam _) (h.start _)⟩
theorem tie_link (i id lam) : Exact (After C) (lawWith (base C true set) (coinLayer (R := Rest.Ans) C split (.inl (.link i id lam)) s) b)
    (lawWith (celled C set split) (guards C (.inl (.link i id lam)) s') v) := by
  simp only [coinLayer, guards, g.coins, g.lam]
  rcases hp : s.coins id with _ | p
  · exact Coupled.pure ⟨rfl, g, h⟩
  simp only [Option.elim_some, Option.map_some, veil]
  by_cases a : i ∉ C ∧ i ∈ p.taken ∧ (s.lam (id, i)).getD lam = lam
  swap
  · rw [if_neg a, if_neg a]; exact Coupled.pure ⟨rfl, g, h⟩
  obtain ⟨hi, hu⟩ := (g.good id p hp).2 i a.2.1
  rw [if_pos a, if_pos a, lawWith_map, lawWith_map]
  have h' : Holds { s with lam := update s.lam (id, i) (some lam) } b v := ⟨h.dealt, h.real, fun ℓ j z c => by
    have e := h.lam ℓ j z c
    by_cases q : (ℓ.1, j) = (id, i)
    · rw [q] at e ⊢; simpa only [update_self, e, Option.getD_some, Option.some.injEq, eq_comm] using a.2.2
    · exact (update_of_ne q ..).trans e, h.pads⟩
  refine (Exact.loop (E := fun _ c a => triple lam c = a.2) (Inv := Holds { s with lam := update s.lam (id, i) (some lam) })
    (fun n b v h => h.link hp hu n.2 (mem_sdiff.2 ⟨hi, a.1⟩) (update_self ..)) h').maps fun r r' e => ⟨?_, ⟨g.coins, rfl, g.good⟩, e.2⟩
  simp only [e.1]
end Glaze.Game.Hybrid.Apart
