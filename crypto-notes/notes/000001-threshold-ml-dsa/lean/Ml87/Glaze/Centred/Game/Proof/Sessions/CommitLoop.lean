import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsOps
-- A copy of `Glaze.Centred.Game.Proof.Sessions.CommitLoop` at the constants of ML-DSA-87.
/-! # Sessions: the attempts of a block at Commit -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

/-- The draw of one attempt, as the vault keeps it. -/
abbrev Drawn := (ℤ × Measure (Vec 257)) × Pair
/-- One attempt of Commit in the real party. -/
def commitL (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) (b : ℕ) (V : Vault Γ) (sd : B32) (n : Fin B.K) :
    Calls Γ (Option Drawn × Pad 11) := do
  match ← ask (.twist id (B.number b n)), V.listed (id, B.number b n) with
  | some w, some p => do
    let d ← sample (committed (Γ.row B.row) a.2 (Γ.Δ.rest V.key S i) p (w i))
    pure (some d, cellsAt B.rules.ten (image a.2 d.2) + (← ora (.cellPad id i b sd n)))
  | _, _ => pure (none, 0)
/-- One attempt of Commit in the simulator. -/
def commitR (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) (b : ℕ) (n : Fin B.K) :
    Prog (Ask Γ ⊕ Low U Z) (Two Ask.Ans Low.Ans) (Pad 11) := do
  let ω ← call (R := Two Ask.Ans Low.Ans) (.inl (.twist id (B.number b n)))
  ω.elim (pure ()) fun ω => call (R := Two Ask.Ans Low.Ans) (.inr (.grow id (B.number b n) S B i (ω i)))
  sample (Common.unif (Pad 11))
theorem both_low (i : Party Γ.ρ) (x s u) : under (lowHost U Z g N d a) (both U Z j i) (.inr x) (s, u) =
    (lowHost U Z g N d a x u).map fun r => (r.1, s, r.2) := by
  rw [under]; simp only [both, low, lawWith_map, lawWith_call, PMF.map_comp]; rfl
variable {U Z} (i : Party Γ.ρ) (id : B32) (b : ℕ) (V : Vault Γ) (sd : B32) (z₀ : Pools Γ) (T₀ : Table Γ) (s₀ : Sim Γ) (c₀ : Core U Z)
  (t₀ : Track Γ) (st₀ : Stock Γ) (p q : Pool Γ)
/-- The two states after the attempts that `D` holds. -/
def Midway (D : Fin p.order.K → Option ((Option Drawn × Pad 11) × Pad 11)) (u : Pools Γ × Table Γ)
    (v : Sim Γ × (Core U Z × Track Γ) × Stock Γ) : Prop :=
  ∃ tw, u.1 = update z₀ id (some { p with twists := tw }) ∧ v.1 = { s₀ with pools := update s₀.pools id (some { q with twists := tw }) } ∧
    (∀ m w, p.twists m = some w → tw m = some w) ∧ Grown c₀ v.2.1.1 ∧ v.2.1.2.read = t₀.read ∧
    (∀ x, (∀ n, D n ≠ none → x ≠ .draw id (p.order.number b n) i) → v.2.1.2.law x = t₀.law x ∧ v.2.2 x = st₀ x) ∧
    (∀ y, (∀ n, D n ≠ none → y ≠ .cellPad id i b sd n) → u.2 y = T₀ y) ∧
    ∀ n x, D n = some x → ∃ ω r e, tw (p.order.number b n) = some ω ∧ V.listed (id, p.order.number b n) = some e ∧ x.1 = (some r, x.2) ∧
      u.2 (.cellPad id i b sd n) = some (x.2 - cellsAt p.order.rules.ten (image a.2 r.2)) ∧
      v.2.2 (.draw id (p.order.number b n) i) = some (.drawn ((e.1, ω i, r.1), r.2)) ∧
      v.2.1.2.law (.draw id (p.order.number b n) i) = some (drawLaw d a p.set p.order i (ω i))
variable {i id b V sd z₀ T₀ s₀ c₀ t₀ st₀ p q}
theorem midway_step (key : V.key = d.heldBy i) (hp : p.tag ≠ none ∧ b < p.order.blocks) (hq : q.tag ≠ none ∧ p.order = q.order)
    (held : ∀ n : Fin p.order.K, ∃ e, V.listed (id, p.order.number b n) = some e ∧ st₀ (.draw id (p.order.number b n) i) = some (.listed e) ∧
      t₀.law (.draw id (p.order.number b n) i) = some (listLaw d p.set p.order i)) (fresh : ∀ n, T₀ (.cellPad id i b sd n) = none)
    (m D u v) (hD : D m = none) (h : Midway d a i id b V sd z₀ T₀ s₀ c₀ t₀ st₀ p q D u v) :
    Coupled (fun r r' => Midway d a i id b V sd z₀ T₀ s₀ c₀ t₀ st₀ p q (update D m (some (r.1, r'.1))) r.2 r'.2) 1 0
      (lawWith (linkHost g i) (commitL a i id p.set p.order b V sd m) u)
      (lawWith (under (lowHost U Z g N d a) (both U Z j i)) (commitR U Z i id p.set p.order b m) v) := by
  obtain ⟨z, T⟩ := u; obtain ⟨s, ⟨c, t⟩, st⟩ := v
  obtain ⟨tw, rfl, rfl, ext, hc, hr, hl, hT, hx⟩ := h
  dsimp only at hc hr hl hT hx
  obtain ⟨e, he, h1, h2⟩ := held m
  have other (n) (h : D n ≠ none) : n ≠ m := fun c => h (c ▸ hD)
  have k1 := hl (.draw id (p.order.number b m) i) fun n hn c => other n hn (Fin.ext (number_right (Name.draw.inj c).2.1).symm)
  have k2 := (hT (.cellPad id i b sd m) fun n hn c => other n hn (Fin.ext (Ora.cellPad.inj c).2.2.2.2.symm)).trans (fresh m)
  have lt : p.order.number b m < q.order.size := by rw [← hq.2]; exact number_lt hp.2 m.2
  rw [commitL, commitR, lawWith_seq, lawWith_call_seq, link_ask]
  simp only [under, both, PMF.bind_map]
  refine coupled_bind (twist_tie U Z j g N d a c t st (some i) (p := { p with twists := tw }) (q := { q with twists := tw })
    T update_on update_on rfl ⟨hp.1, number_lt hp.2 m.2⟩ ⟨hq.1, lt⟩) ?_
  rintro _ _ ⟨ω, tw', c', e1, e2, e3, rfl, rfl⟩
  simp only [comp_apply, update_idem]
  simp only [he, Option.elim_some, lawWith_sample_seq, lawWith_call_seq, key, rest_heldBy, both_low,
    low_grow U Z g N d a c' t st _ _ _ _ _ _ (k1.2.trans h1), growth, PMF.map_comp, PMF.bind_map]
  refine coupled_same _ fun r _ => ?_
  simp only [comp_apply, lawWith_seq, lawWith_sample]
  erw [link_ora]
  simp only [tabled, k2, Option.elim_none, PMF.map_comp, PMF.bind_map]
  refine coupled_bind (f' := PMF.pure ∘ _) (coupled_shift (cellsAt p.order.rules.ten (image a.2 r.2))) ?_
  rintro y _ rfl
  refine Coupled.pure ⟨tw', rfl, rfl, fun n w h => e2 n w (ext n w h), hc.trans e3, hr, fun x hx => ?_, fun y hy => ?_, fun n x hn => ?_⟩
  · have ne := hx m (by simp)
    have := hl x fun n hn => hx n (by rwa [update_of_ne (other n hn)])
    exact ⟨(update_off ne).trans this.1, (update_off ne).trans this.2⟩
  · exact (update_off (hy m (by simp))).trans (hT y fun n hn => hy n (by rwa [update_of_ne (other n hn)]))
  · by_cases c : n = m
    · subst c; rw [update_self] at hn; cases hn
      refine ⟨ω, r, e, e1, he, rfl, ?_, ?_, ?_⟩ <;> dsimp only [comp_apply] <;> rw [update_on]
      · exact congrArg some (add_sub_cancel_left ..).symm
      · rw [k1.1, h2]; rfl
    · rw [update_of_ne c] at hn
      obtain ⟨ω', r', e', f1, f2, f3, f4, f5, f6⟩ := hx n x hn
      have ne : Name.draw id (p.order.number b n) i ≠ .draw id (p.order.number b m) i := fun e =>
        c (Fin.ext (number_right (Name.draw.inj e).2.1))
      exact ⟨ω', r', e', e2 _ _ f1, f2, f3, (update_off fun e => c (Fin.ext (Ora.cellPad.inj e).2.2.2.2)).trans f4, (update_off ne).trans f5,
        (update_off ne).trans f6⟩
/-- All attempts of the block. -/
theorem midway_all (key : V.key = d.heldBy i) (hp : p.tag ≠ none ∧ b < p.order.blocks) (hq : q.tag ≠ none ∧ p.order = q.order)
    (held : ∀ n : Fin p.order.K, ∃ e, V.listed (id, p.order.number b n) = some e ∧ st₀ (.draw id (p.order.number b n) i) = some (.listed e) ∧
      t₀.law (.draw id (p.order.number b n) i) = some (listLaw d p.set p.order i)) (fresh : ∀ n, T₀ (.cellPad id i b sd n) = none)
    (h1 : z₀ id = some p) (h2 : s₀.pools id = some q) (h3 : p.twists = q.twists) :
    Coupled (fun r r' => Midway d a i id b V sd z₀ T₀ s₀ c₀ t₀ st₀ p q (fun n => some (r.1 n, r'.1 n)) r.2 r'.2) 1 0
      (lawWith (linkHost g i) (each _ (commitL a i id p.set p.order b V sd)) (z₀, T₀))
      (lawWith (under (lowHost U Z g N d a) (both U Z j i)) (each _ (commitR U Z i id p.set p.order b)) (s₀, (c₀, t₀), st₀)) :=
  coupled_each _ _ _ (midway_step j g N d a key hp hq held fresh) ⟨p.twists, by rw [← h1, update_eq_self],
    by rw [h3, ← h2, update_eq_self], fun _ _ h => h, Grown.refl _, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, nofun⟩

end Glaze.Game.Sess
