import Ml87.Glaze.Joined.Proof.Pool.SplitPads
-- A copy of `Glaze.Joined.Proof.Pool.SplitGuard` at the constants of ML-DSA-87.
/-! # The coins as guards over cells -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Glaze.Game.Hybrid.Apart
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

abbrev Lower.Ans (Γ : Setting) : (Name Γ × Option Four) ⊕ Rest Γ → Type := Two (fun _ => Four) Rest.Ans
abbrev OnCells.Ans (Γ : Setting) : ((Sid × ℕ) × Act Γ) ⊕ (Name Γ × Option Four) ⊕ Rest Γ → Type := Two (fun _ => Four) (Lower.Ans Γ)
abbrev OnCells (Γ : Setting) := Prog (((Sid × ℕ) × Act Γ) ⊕ (Name Γ × Option Four) ⊕ Rest Γ) (OnCells.Ans Γ)
def onCell (id : Sid) (g : ℕ) (a : Act Γ) : OnCells Γ Four := call (R := OnCells.Ans Γ) (.inl ((id, g), a))
def onMask (h : Name Γ) (o : Option Four) : OnCells Γ Four := call (R := OnCells.Ans Γ) (.inr (.inl (h, o)))
def onRest (x : Rest Γ) : OnCells Γ x.Ans := call (R := OnCells.Ans Γ) (.inr (.inr x))
/-- A session that keeps only the link of the share of `last`. -/
def veil (p : Late Γ) : Late Γ :=
  { p with shares := p.shares.map fun u i g => if i = p.last then (0, linking ((p.vouched p.last).elim 0 (·.lam)) (u i g)) else u i g }
def lotOf (p : Late Γ) (g : ℕ) : Lot Γ := ⟨p.set \ C, (p.due.getD 0 g).1, p.order.line⟩
def guards : (x : CoinOp Γ ⊕ Rest Γ) → CoinSt Γ → OnCells Γ (Two CoinOp.Ans Rest.Ans x × CoinSt Γ)
  | .inr x, s => (·, s) <$> onRest x
  | .inl (.net (.finish id named)), s =>
    (do pure (← s.coins id, ← (← s.coins id).due, ← (← s.coins id).vouched (← s.coins id).last) : Option _).elim (pure ((), s)) fun (p, due, v) =>
      if p.shares = none ∧ ∀ l ∈ p.set, l ∉ C → p.vouched l = some v then
        let u := p.dealt (· ∈ C) due named (padWith 0 fun g : Fin p.order.quartets => (0, v.links.getD g 0))
        (fun _ => ((), { s with coins := update s.coins id (some (veil { p with shares := some u })) })) <$>
          each p.order.quartets fun g => onCell id g (.deal (lotOf C p g) p.last (fun l => (named l g).1) v.lam)
      else pure ((), s)
  | .inl (.net x), s => (fun r => (r.1, { s with coins := r.2 })) <$> sample ((late Γ).net (· ∈ C) x s.coins)
  | .inl (.own i x), s => sample (owning C i s x)
  | .inl (.touch i id l g), s => (fun _ => ((), s)) <$> if i = l then onMask (id, i) none else
      if i ∈ C ∨ l ∈ C then (·.1) <$> onRest (.inl (.known id i l g)) else onCell id g (.touch i l)
  | .inl (.share i id n), s => (s.coins id).elim (pure (0, s)) fun p => if p.shares ≠ none ∧ i ∈ p.set \ C ∧ n < p.order.size then
      (fun a => (a 0, s)) <$> onCell id (n / 4) (.share i (Fin.ofNat _ n)) else pure (0, s)
  | .inl (.link i id lam), s => (s.coins id).elim (pure (0, s)) fun p => if i ∈ p.set \ C ∧ s.lam (id, i) = none then
      (fun c => (padWith 0 c, { s with lam := update s.lam (id, i) (some lam) })) <$> each p.order.quartets fun g => onCell id g (.link (p.set \ C) i lam)
      else pure (0, s)
  | .inl (.tie i id shift), s => (·, s) <$> onMask (id, i) (some shift)
/-- What a session has dealt for a quartet. -/
def dealtOf (g : ℕ) (p : Late Γ) : Option (Lot Γ × (Party Γ.ρ → Four)) :=
  p.shares.bind fun u => if g < p.order.quartets then some (lotOf C p g, fun i => (u i g).1) else none
abbrev Cellar (Γ : Setting) := (Sid × ℕ → Drawn Γ) × Masks Γ × BaseSt Γ
/-- The cells over a base hold what the coins `s` over the base `b` hold. -/
structure Holds (s : CoinSt Γ) (b : BaseSt Γ) (v : Cellar Γ) : Prop where
  dealt : ∀ ℓ, (v.1 ℓ).1.dealt = (s.coins ℓ.1).bind (dealtOf C ℓ.2)
  real : ∀ id n, (v.1 (id, n / 4)).1.real (Fin.ofNat _ n) = s.real (id, n)
  lams : ∀ ℓ, ∀ z ∈ (v.1 ℓ).1.lams, ∃ i, s.lam (ℓ.1, i) = some z
  pads : Padded s.tied v.2.1 b (Prod.snd ∘ v.1) v.2.2
/-- What holds of a session, beside the columns on which its members linked. -/
structure Good (lam : Party Γ.ρ → Option Columns) (p : Late Γ) : Prop where
  last : p.last ∈ p.set \ C
  vouched : ∀ l ∉ C, ∀ v ∈ p.vouched l, lam l = some v.lam ∧ l ∈ p.sealed
  linked : ∀ l, lam l ≠ none → l ∈ p.set \ C
  passed : p.shares ≠ none → ∀ l ∈ p.set \ C, p.vouched l ≠ none
/-- The guards `s'` hold what is public of the coins `s`. -/
structure Veiled (s s' : CoinSt Γ) : Prop where
  coins : ∀ id, s'.coins id = (s.coins id).map veil
  lam : s'.lam = s.lam
  good : ∀ id, ∀ p ∈ s.coins id, Good C (fun i => s.lam (id, i)) p
  empty : ∀ id i, s.coins id = none → s.lam (id, i) = none
/-- The masks over the base, and the cells over both. -/
abbrev masking (set split : Bool) := under (fun x => base C true set (.inr x)) (Cells.onCells (R := Rest.Ans) Prod.fst (masked (Γ := Γ) split))
abbrev celled (set split : Bool) := under (masking C set split) (Cells.onCells (R := Lower.Ans Γ) Prod.fst (drawn (Γ := Γ) split))
variable {C} {set split : Bool} {s s' : CoinSt Γ} {b : BaseSt Γ} {v : Cellar Γ}
theorem law_onCell (id : Sid) (n : ℕ) (a : Act Γ) : lawWith (celled C set split) (onCell id n a) v =
    (lawWith (ro fun _ => Common.unif Quartet) (act split a (v.1 (id, n)).1) (v.1 (id, n)).2).map fun r =>
      (r.1.1, update v.1 (id, n) (r.1.2, r.2), v.2) := by
  rw [onCell, lawWith_call, celled, under_cell, drawn, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext ?_ rfl))
  dsimp only [comp_apply]; congr; exact Subsingleton.elim ..
theorem law_onMask (h : Name Γ) (o : Option Four) : lawWith (celled C set split) (onMask h o) v =
    (masked split (h, o) (v.2.1 h)).map fun r => (r.1, v.1, update v.2.1 h r.2, v.2.2) := by
  rw [onMask, lawWith_call, celled, under_pass, masking, under_cell, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
  dsimp only [comp_apply]; congr; exact Subsingleton.elim ..
theorem Holds.put (h : Holds C s b v) {ℓ : Sid × ℕ} {e : Mem Γ} {T b' real} (h₁ : e.dealt = (v.1 ℓ).1.dealt)
    (h₂ : ∀ n, n / 4 = ℓ.2 → e.real (Fin.ofNat _ n) = real (ℓ.1, n)) (h₃ : ∀ id n, (id, n / 4) ≠ ℓ → real (id, n) = s.real (id, n))
    (h₄ : ∀ z ∈ e.lams, ∃ i, s.lam (ℓ.1, i) = some z) (h₅ : Padded s.tied v.2.1 b' (update (Prod.snd ∘ v.1) ℓ T) v.2.2) :
    Holds C { s with real := real } b' (update v.1 ℓ (e, T), v.2) := by
  refine ⟨fun ℓ' => ?_, fun id n => ?_, fun ℓ' => ?_, by simpa only [comp_update] using h₅⟩
  · by_cases c : ℓ' = ℓ
    · subst c; simp only [update_self, h₁, h.dealt]
    · simp only [update_of_ne c, h.dealt]
  · by_cases c : (id, n / 4) = ℓ
    · subst c; simp only [update_self, h₂ n rfl]
    · simp only [update_of_ne c, h.real, h₃ _ _ c]
  · by_cases c : ℓ' = ℓ
    · subst c; simpa only [update_self] using h₄
    · simpa only [update_of_ne c] using h.lams ℓ'
theorem Holds.same (h : Holds C s b v) (ℓ : Sid × ℕ) (n : ℕ) (e : n / 4 = ℓ.2) : (v.1 ℓ).1.real (Fin.ofNat _ n) = s.real (ℓ.1, n) := by
  rw [← h.real, e]
theorem Holds.start (h : Holds C s b v) (ℓ : Sid × ℕ) : Padded s.tied v.2.1 b (update (Prod.snd ∘ v.1) ℓ (v.1 ℓ).2) v.2.2 :=
  (update_eq_self ℓ (Prod.snd ∘ v.1)).symm ▸ h.pads
theorem Holds.other (h : Holds C s b v) (x : Rest Γ) : Exact (fun r r' => r.1 = r'.1 ∧ Holds C s r.2 r'.2) (base C true set (.inr x) b)
    (lawWith (celled C set split) (onRest x) v) := by
  rw [onRest, lawWith_call, celled, under_pass, masking, under_pass, PMF.map_comp, ← PMF.map_id (base C true set _ b)]
  exact (h.pads.other x).maps fun r r' e => ⟨e.1, h.dealt, h.real, h.lams, e.2⟩
theorem Holds.link (h : Holds C s b v) {id : Sid} {n : ℕ} {p : Late Γ} (hp : s.coins id = some p) (hu : p.shares = none)
    {i : Party Γ.ρ} (hi : i ∉ C) {lam : Columns} (hl : s.lam (id, i) = some lam) :
    Exact (fun r r' => linking lam r.1 = r'.1 ∧ Holds C s r.2 r'.2) (lawWith (base C true set) (part (R := Rest.Ans) C p.set id i n) b)
      (lawWith (celled C set split) (onCell id n (.link (p.set \ C) i lam)) v) := by
  have d : (v.1 (id, n)).1.dealt = none := by simp only [h.dealt, dealtOf, hp, hu, Option.bind_some, Option.bind_none]
  rw [law_onCell, act, if_pos d, lawWith_map, PMF.map_comp, ← PMF.map_id (lawWith (base C true set) _ b)]
  refine ((h.start _).part p.set hi).maps fun r r' e => ⟨congrArg _ e.1, h.put rfl (h.same _) (fun _ _ _ => rfl) (fun z c => ?_) e.2⟩
  rcases List.mem_cons.1 c with rfl | c
  exacts [⟨i, hl⟩, h.lams _ z c]
/-- The relation after one call. -/
abbrev After {A : Type} (C : Finset (Party Γ.ρ)) (r : (A × CoinSt Γ) × BaseSt Γ) (r' : (A × CoinSt Γ) × Cellar Γ) : Prop :=
  r.1.1 = r'.1.1 ∧ Veiled C r.1.2 r'.1.2 ∧ Holds C r.1.2 r.2 r'.2
/-- One call keeps the relation. -/
abbrev Keeps (C : Finset (Party Γ.ρ)) (set split : Bool) (s s' : CoinSt Γ) (b : BaseSt Γ) (v : Cellar Γ) (x : CoinOp Γ ⊕ Rest Γ) : Prop :=
  Exact (After C) (lawWith (base C true set) (coinLayer (R := Rest.Ans) C split x s) b) (lawWith (celled C set split) (guards C x s') v)
variable (g : Veiled C s s') (h : Holds C s b v)
include g h
theorem keeps_touch (i id l n) : Keeps C set split s s' b v (.inl (.touch i id l n)) := by
  simp only [Keeps, coinLayer, guards, lawWith_map, padCall, lawWith_call]
  split_ifs with c a
  · subst c
    rw [law_onMask, PMF.map_comp]
    exact (h.pads.touch id i n).maps fun r r' e => ⟨rfl, g, h.dealt, h.real, h.lams, e⟩
  · have := h.other (set := set) (split := split) (.inl (.known id i l n))
    simp only [base, keyHost, if_pos (And.intro c a)] at this
    rw [lawWith_map, PMF.map_comp]
    exact this.maps fun r r' e => ⟨rfl, g, e.2⟩
  · rw [law_onCell, act, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]
    exact ((h.start _).pad c (fun z => a (.inl z)) fun z => a (.inr z)).maps fun r r' e =>
      ⟨rfl, g, h.put rfl (h.same _) (fun _ _ _ => rfl) (h.lams _) e.2⟩
theorem keeps_tie (i id shift) : Keeps C set split s s' b v (.inl (.tie i id shift)) := by
  simp only [Keeps, coinLayer, guards, lawWith_map, law_onMask, PMF.map_comp]
  by_cases c : (id, i) ∈ s.tied
  · have e : v.2.1 (id, i) = none := (h.pads.own _).trans (if_pos c)
    rw [if_neg (not_not.2 c), masked, e, Option.elim_none, PMF.pure_map]
    refine Coupled.pure ⟨rfl, g, ?_⟩
    simpa only [comp_apply, ← e, update_eq_self] using h
  · rw [if_pos c, lawWith_map, padCall, lawWith_call]
    exact (h.pads.tie c shift).maps fun r r' e => ⟨e.1, ⟨g.coins, g.lam, g.good, g.empty⟩, h.dealt, h.real, h.lams, e.2⟩
theorem keeps_share (i id n) : Keeps C set split s s' b v (.inl (.share i id n)) := by
  simp only [Keeps, coinLayer, guards, g.coins]
  rcases hp : s.coins id with _ | p
  · exact Coupled.pure ⟨rfl, g, h⟩
  simp only [Option.elim_some, Option.map_some, veil]
  rcases hu : p.shares with _ | u
  · rw [if_neg fun z => z.1 rfl]; exact Coupled.pure ⟨rfl, g, h⟩
  rw [Option.elim_some]
  by_cases a : i ∈ p.set \ C ∧ n < p.order.size
  swap
  · rw [if_neg a, if_neg fun z => a z.2]; exact Coupled.pure ⟨rfl, g, h⟩
  have lt : n / 4 < p.order.quartets := by have := a.2; unfold Order.quartets; omega
  have d : (v.1 (id, n / 4)).1.dealt = some (lotOf C p (n / 4), fun i => (u i (n / 4)).1) := by
    simp only [h.dealt, dealtOf, hp, hu, Option.bind_some, if_pos lt]
  rw [if_pos a, if_pos (c := _ ∧ _) ⟨nofun, a⟩, lawWith_map, law_onCell, act, d, Option.elim_some, if_pos (show i ∈ (lotOf C p (n / 4), fun i => (u i (n / 4)).1).1.crew from a.1), PMF.map_comp]
  cases split
  · simp only [Bool.false_eq_true, if_false, lawWith_map, PMF.map_comp]
    exact ((h.start _).part p.set (mem_sdiff.1 a.1).2).maps fun r r' e =>
      ⟨congrArg (fun c : Quartet => (u i (n / 4) + c).1 (Fin.ofNat _ n)) e.1, g, h.put rfl (h.same _) (fun _ _ _ => rfl) (h.lams _) e.2⟩
  · have after (r real) (e₁ : real (id, n) = some r) (e₂ : ∀ z ≠ (id, n), real z = s.real z) : Veiled C { s with real } s' ∧ Holds C { s with real } b
        (update v.1 (id, n / 4) ({ (v.1 (id, n / 4)).1 with real := update (v.1 (id, n / 4)).1.real (Fin.ofNat _ n) (some r) }, (v.1 (id, n / 4)).2), v.2) := by
      refine ⟨⟨g.coins, g.lam, g.good, g.empty⟩, h.put rfl (fun n' e => ?_) (fun _ _ z => e₂ _ fun e => z (by cases e; rfl)) (h.lams _) (h.start _)⟩
      by_cases z : n' = n
      · subst z; simp only [update_self, e₁]
      · have : Fin.ofNat 4 n' ≠ Fin.ofNat 4 n := fun y => z (by have := congrArg Fin.val y; simp only [Fin.val_ofNat] at this e; omega)
        simp only [update_of_ne this, h.same (id, n / 4) n' e]
        exact (e₂ _ fun y => z (Prod.mk.inj y).2).symm
    simp only [d] at after
    simp only [if_true, lawWith_map, lawWith_sample, PMF.map_comp, cell, h.real]
    rcases c : s.real (id, n) with _ | r
    · simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]
      exact .both _ fun r => ⟨rfl, after r _ (by simp only [comp_apply, update_self]) fun _ z => by simp only [comp_apply, ne_eq, z, not_false_iff, update_of_ne]⟩
    · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, after r _ c fun _ _ => rfl⟩
theorem keeps_link (i id lam) : Keeps C set split s s' b v (.inl (.link i id lam)) := by
  simp only [Keeps, coinLayer, guards, g.coins, g.lam]
  rcases hp : s.coins id with _ | p
  · exact Coupled.pure ⟨rfl, g, h⟩
  simp only [Option.elim_some, Option.map_some, veil]
  by_cases a : i ∈ p.set \ C ∧ s.lam (id, i) = none
  swap
  · rw [if_neg a, if_neg a]; exact Coupled.pure ⟨rfl, g, h⟩
  have good := g.good id p hp
  have hu : p.shares = none := by
    by_contra z
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (good.passed z i a.1)
    exact nomatch a.2.symm.trans (good.vouched i (mem_sdiff.1 a.1).2 w hw).1
  have old (z) (x) (e : s.lam z = some x) : update s.lam (id, i) (some lam) z = some x :=
    (update_of_ne (fun c => by rw [c, a.2] at e; cases e) ..).trans e
  rw [if_pos a, if_pos a, lawWith_map, lawWith_map]
  have h' : Holds C { s with lam := update s.lam (id, i) (some lam) } b v :=
    ⟨h.dealt, h.real, fun ℓ z c => (h.lams ℓ z c).imp fun _ => old _ _, h.pads⟩
  refine (Exact.loop (E := fun _ c a => linking lam c = a) (Inv := Holds C { s with lam := update s.lam (id, i) (some lam) })
    (fun n b v h => h.link hp hu (mem_sdiff.1 a.1).2 (update_self ..)) h').maps fun r r' e =>
      ⟨congrArg (padWith 0) (funext e.1), ⟨g.coins, rfl, fun id' p' hp' => ?_, fun id' j z => ?_⟩, e.2⟩
  · have q := g.good id' p' hp'
    refine ⟨q.last, fun l hl w hw => ⟨old _ _ (q.vouched l hl w hw).1, (q.vouched l hl w hw).2⟩, fun l z => ?_, q.passed⟩
    by_cases c : (id', l) = (id, i)
    · cases c; cases hp.symm.trans hp'; exact a.1
    · exact q.linked l (by simpa only [update_of_ne c] using z)
  · exact (update_of_ne (fun c => by cases c; cases hp.symm.trans z) ..).trans (g.empty _ _ z)
end Glaze.Game.Joined.Hybrid.Apart
