import Ml87.Glaze.Joined.Proof.Session.StepsOps
-- A copy of `Glaze.Joined.Proof.Session.CommitLoop` at the constants of ML-DSA-87.
/-! # Sessions: the attempts of a block at Commit -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

/-- The draw of one attempt, as the vault keeps it. -/
abbrev Drawn := (ℤ × Measure (Vec 257)) × Pair
/-- One attempt of Commit in the real party, on the toss of the block. -/
def commitL (i : Party Γ.ρ) (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) (b : ℕ) (V : Vault Γ) (sd : B32) (w : Option (Party Γ.ρ → Spin Γ.R)) (n : Fin B.K) :
    Calls Γ (Option Drawn × Pad 11) := do
  match w, V.listed (id, B.number b n) with
  | some w, some p => do
    let d ← sample (committed B.line a.2 (Γ.Δ.rest V.key S i) p ((w i).at n))
    pure (some d, cells (image a.2 d.2) + (← ora (.cellPad id i b sd n)))
  | _, _ => pure (none, 0)
/-- One attempt of Commit in the simulator. -/
def commitR (i : Party Γ.ρ) (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) (b : ℕ) (ω : Option (Party Γ.ρ → Spin Γ.R)) (n : Fin B.K) : OnLow U Z (Pad 11) := do
  ω.elim (pure ()) fun ω => low (.grow id (B.number b n) S B i ((ω i).at n))
  sample (Common.unif (Pad 11))
variable {U Z} (i : Party Γ.ρ) (id : Sid) (b : ℕ) (V : Vault Γ) (sd : B32) (z₀ : Pools Γ) (T₀ : Table Γ) (c₀ : Core U Z)
  (t₀ : Track Γ) (st₀ : Stock Γ) (S : Finset (Party Γ.ρ)) (B : Order Γ) (ω : Party Γ.ρ → Spin Γ.R)
/-- The two states after the attempts that `D` holds. -/
def Midway (D : Fin B.K → Option ((Option Drawn × Pad 11) × Pad 11)) (u : Pools Γ × Table Γ) (v : (Core U Z × Track Γ) × Stock Γ) : Prop :=
  u.1 = z₀ ∧ v.1.1 = c₀ ∧ (v.1.2.read = t₀.read ∧ v.1.2.dealt = t₀.dealt) ∧
    (∀ x, (∀ n, D n ≠ none → x ≠ .draw id (B.number b n) i) → v.1.2.law x = t₀.law x ∧ v.2 x = st₀ x) ∧
    (∀ y, (∀ n, D n ≠ none → y ≠ .cellPad id i b sd n) → u.2 y = T₀ y) ∧
    ∀ n x, D n = some x → ∃ r e, V.listed (id, B.number b n) = some e ∧ x.1 = (some r, x.2) ∧
      u.2 (.cellPad id i b sd n) = some (x.2 - cells (image a.2 r.2)) ∧
      v.2 (.draw id (B.number b n) i) = some (.drawn ((e.1, (ω i).at n, r.1), r.2)) ∧
      v.1.2.law (.draw id (B.number b n) i) = some (drawLaw d a S B i ((ω i).at n))
variable {i id b V sd z₀ T₀ c₀ t₀ st₀ S B ω} (key : V.key = d.heldBy i)
  (held : ∀ n : Fin B.K, ∃ e, V.listed (id, B.number b n) = some e ∧ st₀ (.draw id (B.number b n) i) = some (.listed e) ∧
    t₀.law (.draw id (B.number b n) i) = some (listLaw d S B i)) (fresh : ∀ n, T₀ (.cellPad id i b sd n) = none)
include key held fresh
theorem midway_step (m D u v) (hD : D m = none) (h : Midway d a i id b V sd z₀ T₀ c₀ t₀ st₀ S B ω D u v) :
    Coupled (fun r r' => Midway d a i id b V sd z₀ T₀ c₀ t₀ st₀ S B ω (update D m (some (r.1, r'.1))) r.2 r'.2) 1 0
      (lawWith (linkHost g i) (commitL a i id S B b V sd (some ω) m) u) (lawWith (lowHost U Z g N d a) (commitR U Z i id S B b (some ω) m) v) := by
  obtain ⟨z, T⟩ := u; obtain ⟨⟨c, t⟩, st⟩ := v
  obtain ⟨rfl, rfl, hr, hl, hT, hx⟩ := h
  dsimp only at hr hl hT hx
  obtain ⟨e, he, h1, h2⟩ := held m
  have other (n) (h : D n ≠ none) : n ≠ m := fun c => h (c ▸ hD)
  have k1 := hl (.draw id (B.number b m) i) fun n hn c => other n hn (B.number_fin_inj (Name.draw.inj c).2.1).2.symm
  have k2 := (hT (.cellPad id i b sd m) fun n hn c => other n hn (Fin.ext (Ora.cellPad.inj c).2.2.2.2.symm)).trans (fresh m)
  simp only [commitL, commitR, he, Option.elim_some, lawWith_sample_seq, low, lawWith_call_seq, key, rest_heldBy,
    low_grow U Z g N d a c t st _ _ _ _ _ _ (k1.2.trans h1), growth, PMF.map_comp, PMF.bind_map]
  refine coupled_same _ fun r _ => ?_
  simp only [comp_apply, lawWith_seq, lawWith_sample]
  erw [link_ora]
  simp only [tabled, k2, Option.elim_none, PMF.map_comp, PMF.bind_map]
  refine coupled_bind (f' := PMF.pure ∘ _) (coupled_shift (cells (image a.2 r.2))) ?_
  rintro y _ rfl
  refine Coupled.pure ⟨rfl, rfl, hr, fun x hx => ?_, fun y hy => ?_, fun n x hn => ?_⟩
  · have ne := hx m (by simp)
    have := hl x fun n hn => hx n (by rwa [update_of_ne (other n hn)])
    exact ⟨(update_off ne).trans this.1, (update_off ne).trans this.2⟩
  · exact (update_off (hy m (by simp))).trans (hT y fun n hn => hy n (by rwa [update_of_ne (other n hn)]))
  · by_cases c : n = m
    · subst c; rw [update_self] at hn; cases hn
      refine ⟨r, e, he, rfl, ?_, ?_, ?_⟩ <;> dsimp only [comp_apply] <;> rw [update_on]
      · exact congrArg some (add_sub_cancel_left ..).symm
      · rw [k1.1, h2]; rfl
    · rw [update_of_ne c] at hn
      obtain ⟨r', e', f2, f3, f4, f5, f6⟩ := hx n x hn
      have ne : Name.draw id (B.number b n) i ≠ .draw id (B.number b m) i := fun e => c (B.number_fin_inj (Name.draw.inj e).2.1).2
      exact ⟨r', e', f2, f3, (update_off fun e => c (Fin.ext (Ora.cellPad.inj e).2.2.2.2)).trans f4, (update_off ne).trans f5, (update_off ne).trans f6⟩
/-- All attempts of the block. -/
theorem midway_all : Coupled (fun r r' => Midway d a i id b V sd z₀ T₀ c₀ t₀ st₀ S B ω (fun n => some (r.1 n, r'.1 n)) r.2 r'.2) 1 0
      (lawWith (linkHost g i) (each _ (commitL a i id S B b V sd (some ω))) (z₀, T₀))
      (lawWith (lowHost U Z g N d a) (each _ (commitR U Z i id S B b (some ω))) ((c₀, t₀), st₀)) :=
  coupled_each _ _ _ (midway_step g N d a key held fresh) ⟨rfl, rfl, ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, nofun⟩

end Glaze.Game.Joined.Sess
