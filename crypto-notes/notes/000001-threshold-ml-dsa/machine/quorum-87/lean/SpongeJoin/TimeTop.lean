import SpongeJoin.Top
import SpongeJoin.TimeEnd
import SpongeJoin.TimeBud
/-! What the join gives, with the clock. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX E2E.AC Fields MM Spec Classical Orc
open E2E.AK hiding under
open Perm (mlkemAt tables)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} (C : Clock) (A : AdvA (Timed XQ) Forgery)

/-- The cost f of commands, with x for a corruption. Ticks are free. -/
abbrev costT (f : Cmd XQ → Nat) (x : Nat) (c : Adaptive (Timed XQ)) : Nat := c.cost (fun c => (c.cmd.map f).getD 0) x
section
variable (hC : ∀ e, ∃ n, n < 2 ^ 31 ∧ (code e).cost = some n) {q h n : Nat}
include hC
attribute [local irreducible] judge gamePA chance envLaw tblLaw in
theorem to_ptT (hW : ∀ d, (W d).Fit) (hq : A.Budget (costT Cmd.isXof 0) q) (hn : A.Budget (costT Cmd.isCall 1) n) :
    chance (stepTA (codeMachine code) C) (W, start _, {}) (fun o s => wonT (codeMachine code) s.1 C Fips.verify o s.2) A ≤
      fac (q + 2 ^ 31 * n + 2 ^ 10) * (envLaw.E fun E => (tblLaw goodPads E).E fun pad =>
        runP (gamePA (overT C) code W {} E pad A (judge (·.2.1.flag) (okT code C) Orc.strict)) ind) + 1 / 2 ^ 278 +
      ((q + 2 ^ 31 * n + 57 : Nat) : Rat) / 2 ^ 528 := by
  obtain ⟨s1, s2⟩ := strict_leA _ (W, start _, ({} : Time)) A (·.2.1.flag) (okT code C)
    (late_budget (overT C) code _ A (fun e => (hC e).imp fun _ k => ⟨Nat.le_of_lt k.1, k.2⟩) hq hn _)
  rw [wonT_eq, stepTA_eq]
  exact Rat.le_trans s1 (Rat.add_le_add_right.2 (to_ptA0 (overT C) code W {} A hW _ s2))
theorem padT_within {β : Type} (f : Forgery → Shade → β) (pad) (hq : A.Budget (costT Cmd.isXof 0) q) (hh : A.Budget (costT isHead 0) h)
    (hn : A.Budget (costT Cmd.isCall 1) n) :
    CWithinA (padTA code room C W A f pad) (h + 2 ^ 32 * n) (q + 2 ^ 32 * n) (2 * n) n := fun E =>
  have key : ∀ {c : RCmd K → Nat} {a m k : Nat}, Costs c a m → 2 * k ≤ m →
      (padTA code room C W A f pad E).Budget (CCmdA.cost c k) (a * q + (2 * a * 2 ^ 31 + m) * n + a * 2 ^ 31 * 0) := fun k l =>
    budget_map (via_budgetT k hC (fun W U => red_budget k code room W U _ hC E pad) (fun _ _ _ _ _ _ _ => rfl) l A q n hq hn _) _
  ⟨Budget.mono (budget_map (via_budgetT costs_all.1 hC (red_head hC) (fun _ _ _ _ _ _ _ => rfl) (by omega) A h n hh hn _) _)
      (by simp only [List.length_nil]; omega),
    (key costs_all.2.1 (by omega)).mono (by omega), (key costs_all.2.2.1 (by omega)).mono (by omega), (key costs_all.2.2.2 (by omega)).mono (by omega)⟩
end
attribute [local irreducible] playTA AX.up Orc.under redTA stepP judge calmOrA in
theorem game_underT [Kit] (hR : Refines code room Rep) (hB : Blind Rep) {E pad Ω} (hE : envLaw.Supp E) (hp : Tuned Ω E pad) (hW : ∀ d, (W d).Fit)
    {z : Size} (h1 : A.Budget (costT Cmd.isCall 1) z.n) (h2 : A.Budget (costT Cmd.isMake 0) z.k) (h3 : A.Budget (costT Cmd.isKeyRun 0) z.r)
    (h4 : A.Budget (costT Cmd.isKeygen 0) z.g) (h5 : A.Budget (costT Cmd.isFirst 0) z.u) :
    (under Ω (gamePA (overT C) code W {} E pad A (judge (·.2.1.flag) (okT code C) Orc.strict))).E ind ≤
      (under Ω ((rprogA (setupOf W) z.cap z.n false (fun _ _ => True)
        (timedA C.model fun _ => padTA code room C W A (fun o x => forgery o x.s) pad E) (calmOrA C.model (SG.fewA z.g rforgedA)) E).via
        (boxPA codec z.k z.r) ({}, {}))).E hit := by
  have l := fun n => Nat.le_of_eq (Nat.zero_add n)
  rw [endA_eq, gamePA, timedA, padTA, endA_time, under_bind, under_bind, setupOf_eq hW]
  exact sim_timeA hR hE hp clocked_overT beside_few hB _ _ (fun o w s x c h0 y b gs fs u v r k i => calm_few i ▸ endT_le hE hp r k o) A _ {}
    { W := W, W0 := W } {} [] hW _ _ _ _ _ _ (relA_init hW) syncA_init few_start _ _ _ _ _ h1 h2 h3 h4 h5 (l _) (l _) (l _) (l _) (l _)
end Threshold.Moulin.Ora
