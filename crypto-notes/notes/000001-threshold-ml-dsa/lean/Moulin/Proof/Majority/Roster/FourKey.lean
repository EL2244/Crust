import Moulin.Proof.Chain.WitShut
import Moulin.Proof.Majority.Roster.FourKeyLink
import MoulinUnaided.Proof.Box.All
import MoulinUnaided.Proof.Box.DecideTop
import MoulinUnaided.Proof.Box.GateGhost
import MoulinUnaided.Proof.Box.KeyJoin
import MoulinUnaided.Proof.Box.KeyJoinTest
import MoulinUnaided.Proof.Box.KeyRealTop
open Common.Hop Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common Shared.Gauss MoulinUnaided.Box.KeyReal
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {s : State G} {b : List ℕ}

theorem but_out {r} (h : r ∈ (s.but b).fair) : r ∉ b := by simpa using (List.mem_filter.1 h).2
abbrev offPlay (last : Unit → State G → Box.X Bool) (A : Attacker G Unit) : Box.X Bool :=
  play (pure ((), State.init, [])) (FirmUp.noting answer offs) (fun a s => last a (s.1.but s.2)) A
theorem run_marked {last : Unit → State G → Box.X Bool} {E : State G → Prop}
    (h : ∀ s, fixed O (last () s) true ≤ if E s then 1 else 0) (A : Attacker G Unit) :
    fixed O (offPlay last A) true ≤ chanceMarked O A fun s _ b => E (s.but b) := by
  rw [offPlay, play, pure_bind, fixed_run O _ fun a (s : State G × List ℕ) => last a (s.1.but s.2)]
  refine val_le_rel (fun s t => s = (t.1, t.2.2)) (fun a s t e => e ▸ h _) (fun x s t F F' e h => ?_) _ _ _ rfl
  rw [marked, FirmUp.noting, fixed_map, mean_map, mean_map, e]
  exact mean_mono _ fun r _ => h _ _ _ rfl
theorem marked_logged (A : Attacker G Unit) (E : State G → Log → Prop) :
    chanceMarked O A (fun s l _ => E s l) ≤ chanceLogged O A E := by
  refine val_le_rel (fun s t => t = (s.1, s.2.1)) (fun a s t e => e ▸ le_rfl) (fun x s t F F' e h => ?_) _ _ _ rfl
  rw [marked, logged, mean_map, mean_map, e]
  exact mean_mono _ fun r _ => h _ _ _ rfl
theorem marked_split (A : Attacker G Unit) (E : State G → List ℕ → Prop) : chanceMarked O A (fun s _ b => E s b) ≤
    chanceMarked O A (fun s l b => E s b ∧ ¬ l.fooled) + chanceMarked O A fun _ l _ => l.fooled := by
  simp only [chanceMarked, Hop.val, ← mean_add]
  refine mean_mono _ fun r _ => ?_
  by_cases a : E r.2.1 r.2.2.2 <;> by_cases c : r.2.2.1.fooled <;> simp [a, c]
theorem marked_checks (ok : G.Ok) (A : Attacker G Unit) {E : State G → Log → List ℕ → Prop}
    (out : ∀ (D : Duo G) l b n, D.Facts O → D.book.Mine O l → D.1.Bent b → ¬ E (D.plus O n) l b) :
    chanceMarked O A E ≤ (State.init : State G).budget * unit :=
  marked_le (couples_all couplesPlain makeHolds batchHolds handHolds netHolds waveHolds) (keeps_all gateKept netKept keepsWave)
    (gateKept.1 G O) pays ghosts untiedHolds reads ok A out

theorem brokenAt_le (ok : G.Ok) (s : State G) : fixed O (brokenAt () s) true ≤ if s.Broken O then 1 else 0 :=
  (inside G O s ok).1.trans_eq (fixed_broken s)
theorem broken_off (ok : G.Ok) (A : Attacker G Unit) (good : Good O) : fixed O (offPlay brokenAt A) true ≤
    (State.init : State G).budget * unit + (G.R + G.Rh) * (3 / 2 ^ 148) :=
  (run_marked (brokenAt_le ok) A).trans ((marked_split A _).trans (add_le_add
    (marked_checks ok A fun D _ _ n F M B ⟨⟨of, broken⟩, fool⟩ => broken ⟨(D.holder of).s, fun _ w e fair =>
      e ▸ F.whole_off ok M B reads tested' n fool w (but_out fair)⟩)
    ((marked_logged A fun _ l => l.fooled).trans (fooled keygenGives reshareGives G O A ok good))))
theorem never_off (ok : G.Ok) (z : G.R + G.Rh = 0) (A : Attacker G Unit) : fixed O (offPlay brokenAt A) true = 0 := by
  rw [offPlay, play, pure_bind, fixed_run O _ fun a (s : State G × List ℕ) => brokenAt a (s.1.but s.2)]
  refine le_zero_iff.1 ((val_le_falls (fun s : State G × List ℕ => if Bare s.1 then 0 else 1) (fun a s => ?_)
    (fun x s => ?_) _ _).trans_eq (if_pos ⟨rfl, rfl, rfl⟩))
  · split_ifs with h
    · exact (brokenAt_le ok _).trans (if_neg fun ⟨_, n⟩ => n ⟨0, fun x (hx : x ∈ s.1.reports) =>
        absurd (h.2.2 ▸ hx) List.not_mem_nil⟩).le
    · exact PMF.coe_le_one ..
  · rw [FirmUp.noting, fixed_map, mean_map]
    refine mean_le _ fun o e => ?_
    by_cases h : Bare s.1
    · rw [if_pos h, if_pos (bare_kept z h x o e)]
    · rw [if_neg h]; split_ifs; exacts [zero_le, le_rfl]
theorem keyOff_broken (ok : G.Ok) (A : Attacker G Unit) : (offGame brokenAt).chance A ≤ (G.R + G.Rh) / 2 ^ 146 + checks G := by
  rw [offGame, chance_on, ← budget_init]
  by_cases z : G.R + G.Rh = 0
  · have := lazy_le Box.Ora.law (offPlay brokenAt A) (pure false) (pure false) 0 0 fun O => (never_off ok z A).le.trans zero_le
    rw [zero_mul, zero_add, add_zero, show lazy Box.Ora.law (pure false : Box.X Bool) (fun _ => none) = PMF.pure false from rfl,
      PMF.pure_apply, if_neg nofun, le_zero_iff] at this
    rw [this, ENNReal.toReal_zero]
    positivity
  have one : (1 : ℝ) ≤ G.R + G.Rh := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z
  have u := unit_ne_top
  refine (ENNReal.toReal_mono (by finiteness) (rarely _ _ fun O good => broken_off ok A good)).trans ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul (a := _ + _), ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  nlinarith

theorem unfit_off (ok : G.Ok) (A : Attacker G Unit) :
    fixed O (offPlay unfitAt A) true ≤ (State.init : State G).budget * unit :=
  (run_marked (fun s => (inside G O s ok).2.trans_eq (fixed_unfit s)) A).trans
    (marked_checks ok A fun D _ _ n F M B ⟨of, unfit⟩ => by
      rcases unfit with ⟨x, hx, y, hy, a, b, c⟩ | unfit
      · have := (F.recs x hx).live.symm.trans ((a.trans b.symm) ▸ (F.recs y hy).live)
        exact c (congrArg (fun z : PK × Vec 6 Fq => (z.1.rho, z.2)) (Option.some.inj this))
      · exact unfit ⟨(D.holder of).s, fun _ w e fair => e ▸ F.fit_off ok M B reads tested' n w (but_out fair)⟩)
theorem keyOff_unfit (ok : G.Ok) (A : Attacker G Unit) : (offGame unfitAt).chance A ≤ checks G := by
  rw [offGame, chance_on, ← budget_init]
  have := lazy_le Box.Ora.law (offPlay unfitAt A) (pure false) (pure false) 0 _ fun O => (unfit_off ok A).trans le_add_self
  rw [zero_mul, zero_add, show lazy Box.Ora.law (pure false : Box.X Bool) (fun _ => none) = PMF.pure false from rfl,
    PMF.pure_apply, if_neg nofun, zero_add] at this
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) unit_ne_top) this
theorem keyOff : KeyOff := fun _ A ok => ⟨keyOff_broken ok A, keyOff_unfit ok A⟩
end MoulinUnaided.Box
