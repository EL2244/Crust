import Pingo.Game.Engine.Steps
import Pingo.Game.Engine.Local
import Pingo.Game.Engine.Start
/-! The two hosts of the link from the ideal world, move by move. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}
open Pingo.Engine.Proof (Both host eager)

/-- The game of `scheme` over its oracles. -/
def gameHost (Γ : Family) : (x : Move (scheme Γ)) → Config (scheme Γ) × Table Γ → PMF (x.Reply × Config (scheme Γ) × Table Γ) :=
  under (ro (laws Γ)) (model (scheme Γ)).answer
/-- The calls of a step of party `i` in this game. -/
def partyHost (bad : Party Γ → Prop) (i : Party Γ) :
    (x : Ora Γ ⊕ Ask Γ) → Ideal Γ × Table Γ → PMF (Two Ora.Ans Ask.Ans x × Ideal Γ × Table Γ) :=
  under (ro (laws Γ)) ((scheme Γ).link bad i)

variable {g : Config (scheme Γ)} {t : Table Γ} {i : Party Γ} {n : ℕ}

theorem game_oracle (z : Ora Γ) : gameHost Γ (.oracle z) (g, t) = (ro (laws Γ) z t).map fun r => (r.1, g, r.2) :=
  ext_mean fun ψ => by simp only [gameHost, under, Model.answer, mean_map, mean_lawWith_map, lawWith_call]
theorem game_corrupt (i : Party Γ) : gameHost Γ (.corrupt i) (g, t) = .pure (none, g, t) :=
  ext_mean fun ψ => by simp [gameHost, under, Model.answer, mean_map, mean_lawWith_pure, model, Model.static]
theorem game_ideal (c : Option (Party Γ)) (x : Ask Γ) : gameHost Γ (.ideal c x) (g, t) =
    .pure (if ∀ i ∈ c, g.log.Corrupt i then
      (some (g.shared.answer g.log.Corrupt c x).1, { g with shared := (g.shared.answer g.log.Corrupt c x).2 }, t) else (none, g, t)) :=
  ext_mean fun ψ => by
    simp only [gameHost, under, Model.answer, mean_map, mean_pure]
    split_ifs <;> simp only [mean_lawWith_map, mean_lawWith_pure]
theorem game_refused {x : Command (types Γ) ⊕ In Γ} (h : ¬ (¬ g.log.Corrupt i ∧ (x.isLeft → ∀ c, ¬ g.log.Started i n c))) :
    gameHost Γ (.step i n x) (g, t) = .pure (none, g, t) :=
  ext_mean fun ψ => by
    simp only [gameHost, under, Model.answer, mean_map, mean_pure]
    rw [if_neg fun k => h ⟨k.1, k.2.2⟩, mean_lawWith_pure]
theorem game_step {x : Command (types Γ) ⊕ In Γ} (h : ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ c, ¬ g.log.Started i n c)) :
    gameHost Γ (.step i n x) (g, t) = (lawWith (partyHost g.log.Corrupt i) ((g.state i).step i n x) (g.shared, t)).map fun r =>
      (some (r.1.1, []), ⟨g.log.add (.step i n x r.1.1 []), update g.state i r.1.2, r.2.1⟩, r.2.2) :=
  ext_mean fun ψ => by
    simp only [gameHost, under, Model.answer, mean_map]
    rw [if_pos ⟨h.1, trivial, h.2⟩]
    simp only [mean_lawWith_sample, mean_pure, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_pure]
    refine mean_congr _ fun r _ => ?_
    congr; exact Subsingleton.elim _ _

variable {bad : Party Γ → Prop} {z : Ideal Γ}
theorem party_oracle (x : Ora Γ) : partyHost bad i (.inl x) (z, t) = (ro (laws Γ) x t).map fun r => (r.1, z, r.2) :=
  ext_mean fun ψ => by simp only [partyHost, under, Scheme.link, mean_map, mean_lawWith_map, lawWith_call]
theorem party_ask (x : Ask Γ) : partyHost bad i (.inr x) (z, t) = .pure ((z.answer bad (some i) x).1, (z.answer bad (some i) x).2, t) :=
  ext_mean fun ψ => by simp only [partyHost, under, Scheme.link, mean_map, mean_lawWith_pure, mean_pure]

/-- The ideal world with its record. -/
abbrev leftHost (ρ : Engine.Proof.Fairs (κ.setting C)) := watched (host (eager ρ))
/-- Its state. -/
abbrev World' (κ : Arith Γ) (C : Finset (Party Γ)) := Watch (κ.setting C) × Both (κ.setting C)

/-- The tables agree apart from names, and the second holds the names of the engine's world. -/
def Tables (u : Both (κ.setting C)) (a a' : Table Γ) : Prop :=
  (∀ y, (∀ x, y ≠ poolAt x) → a y = a' y) ∧ ∀ x, u.2.2 (.name x) = a' (poolAt x)

theorem Tables.ro {u : Both (κ.setting C)} {a a' : Table Γ} (h : Tables u a a') {y : Ora Γ} (hy : ∀ x, y ≠ poolAt x) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tables u r.2 r'.2) 1 0 (ro (laws Γ) y a) (ro (laws Γ) y a') :=
  cmono (ro_coupled (Equiv.refl _) (PMF.map_id _) (Option.map_id'.trans (h.1 y hy))) fun r r' ⟨e, e1, e2⟩ => by
    refine ⟨e, fun y' hy' => ?_, fun x => ?_⟩
    · rw [e1, e2]
      by_cases k : y' = y
      · subst k; rw [update_self, update_self]; exact congrArg some e
      · rw [update_of_ne k, update_of_ne k]; exact h.1 y' hy'
    · rw [e2, update_of_ne (hy x).symm]; exact h.2 x

/-- A step that names no pool and reads bits of a passed name alone runs alike on both sides. -/
theorem quiet_run {α : Type} {ρ : Engine.Proof.Fairs (κ.setting C)} {T : Tapes Γ} {u : World' κ C} {out} {pid : Option Dig} {Z : α → Prop}
    {p : Code Γ α} (hp : Within (Quiet pid) Z p) (hz : z.tapes = mixT (κ := κ) C T u.2.2.1.hid)
    (hb : ∀ q, u.2.2.1.bits q = bitsAt κ z.tapes q) (hq : ∀ q ∈ pid, u.2.2.1.runs.Passed q) {a a' : Table Γ}
    (ht : Tables u.2 a a') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Z r.1 ∧ r.2.2 = u ∧ r'.2.1 = z ∧ Tables u.2 r.2.1 r'.2.2) 1 0
      (lawWith (under (leftHost ρ) (inner T i out)) p (a, u)) (lawWith (partyHost bad i) p (z, a')) := by
  refine run_within (Inv := fun (s : Table Γ × World' κ C) (s' : Ideal Γ × Table Γ) => s.2 = u ∧ s'.1 = z ∧ Tables u.2 s.1 s'.2) hp ?_ ⟨rfl, rfl, ht⟩
  rintro x hx ⟨a, u'⟩ ⟨z', a'⟩ ⟨e1, e2, ht⟩
  obtain rfl : u = u' := e1.symm
  obtain rfl : z = z' := e2.symm
  rcases x with y | y
  · rw [party_oracle]
    simp only [under, inner, lawWith_sample, PMF.map_comp]
    exact cmap (ht.ro hx) fun r r' e => ⟨e.1, rfl, rfl, e.2⟩
  · rw [party_ask]
    cases y with
    | read A c =>
      by_cases k : ∃ q b l j m, c = .bit q b l j m
      · obtain ⟨q, b, l, j, m, rfl⟩ := k
        have pass := hq q (hx _ _ _ _ _ rfl)
        refine fun F F' _ hF => ?_
        simp only [under, inner, mean_map, mean_pure, one_mul, add_zero]
        split_ifs with e
        · simp only [mean_lawWith_map, asks, lawWith_call, watched, host, mean_map, mean_pure, if_pos pass]
          refine hF _ _ ⟨?_, rfl, rfl, ht⟩
          simp only [Ideal.answer, Option.mem_def, Option.some.injEq, exists_eq_left', if_pos e, Option.getD_some, hb, hz]
          exact cellOf_mix ..
        · rw [mean_lawWith_pure]
          refine hF _ _ ⟨?_, rfl, rfl, ht⟩
          simp only [Ideal.answer, Option.mem_def, Option.some.injEq, exists_eq_left', if_neg e]
          rfl
      · have e : inner (κ := κ) (C := C) T i out (.inr (.read A c)) a = pure (if i ∈ A then T A c else default, a) := by
          cases c <;> first | rfl | exact absurd ⟨_, _, _, _, _, rfl⟩ k
        refine fun F F' _ hF => ?_
        simp only [under, e, mean_map, mean_pure, one_mul, add_zero, mean_lawWith_pure]
        refine hF _ _ ⟨?_, rfl, rfl, ht⟩
        simp only [Ideal.answer, Option.mem_def, Option.some.injEq, exists_eq_left', hz]
        rw [mixT_other fun _ _ _ _ _ e => k ⟨_, _, _, _, _, e⟩]
    | _ => exact hx.elim
end Pingo.Game.Engine
