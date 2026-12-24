import SpongeJoin.Head
import SpongeJoin.FSim
import SpongeJoin.FLate
import SpongeJoin.MJoinOpen
/-! What the join gives. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical Orc
open E2E.AK hiding under
open Perm (mlkemAt tables)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com}
section
variable (hC : ∀ e, ∃ n, n < 2 ^ 31 ∧ (code e).cost = some n) {q h n : Nat}
include hC
theorem to_pt (hW : ∀ d, (W d).Fit) (A : Adv XQ) (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isCall n) :
    succ (codeMachine code) W Fips.verify A ≤ fac (q + 2 ^ 31 * n + 2 ^ 10) *
      (envLaw.E fun E => (tblLaw goodPads E).E fun pad => runP (gameP code W E pad A) ind) + 1 / 2 ^ 278 +
      ((q + 2 ^ 31 * n + 31 : Nat) : Rat) / 2 ^ 400 :=
  to_pt0 code W hW _ (fun e => (hC e).imp fun _ k => ⟨Nat.le_of_lt k.1, k.2⟩) A q n hq hn
theorem to_ptA (hW : ∀ d, (W d).Fit) (A : AdvA (Cmd XQ) Forgery) (hq : A.Budget (·.cost Cmd.isXof 0) q) (hn : A.Budget (·.cost Cmd.isCall 1) n) :
    chance (stepA (codeMachine code)) (W, start _, ()) (fun o s => won (codeMachine code) s.1 s.2.1 Fips.verify o) A ≤
      fac (q + 2 ^ 31 * n + 2 ^ 10) * (envLaw.E fun E => (tblLaw goodPads E).E fun pad =>
        runP (gamePA (over1 fun _ _ _ _ => ()) code W () E pad A (strictA code)) ind) + 1 / 2 ^ 278 +
      ((q + 2 ^ 31 * n + 31 : Nat) : Rat) / 2 ^ 400 := by
  rw [stepA_eq, won_judge, show strictA code = _ from won_judge Orc.strict]
  obtain ⟨s1, s2⟩ := strict_leA _ (W, start _, ()) A (·.2.1.flag) (fun o s => ¬ s.2.1.NoGood s.1 ∧ s.2.1.Born (codeMachine code) o.1.nat ∧
    ¬ s.2.1.Signed s.1 o.1.nat o.2.1.nat)
    (late_budget (over1 fun _ _ _ _ => ()) code _ A (fun e => (hC e).imp fun _ k => ⟨Nat.le_of_lt k.1, k.2⟩) hq hn _)
  exact Rat.le_trans s1 (Rat.add_le_add_right.2 (to_ptA0 _ code W () A hW _ s2))
theorem padR_within (U E pad) (A : Adv XQ) (hq : A.Budget Cmd.isXof q) (hh : A.Budget isHead h) (hn : A.Budget Cmd.isCall n) :
    RWithin (fun _ => padR code room W U E pad A) (h + 2 ^ 31 * n) (q + 2 ^ 31 * n) (2 * n) n := fun _ =>
  have key : ∀ {c : RCmd K → Nat} {a m : Nat}, Costs c a m → (padR code room W U E pad A).Budget c (a * q + (a * 2 ^ 31 + m) * n) :=
    fun {_ a m} k => budget_map (Budget.via (red_budget k code room W U _ hC E pad) ((hq.scale a).add (hn.scale (a * 2 ^ 31 + m))) _) _
  ⟨Budget.mono (budget_map (Budget.via (red_head hC W U) ((hh.scale 1).add (hn.scale (1 * 2 ^ 31 + 0))) _) _) (by omega),
    (key costs_all.2.1).mono (by omega), (key costs_all.2.2.1).mono (by omega), (key costs_all.2.2.2).mono (by omega)⟩
theorem padA_within (E pad) (A : AdvA (Cmd XQ) Forgery) (hq : A.Budget (·.cost Cmd.isXof 0) q) (hh : A.Budget (·.cost isHead 0) h)
    (hn : A.Budget (·.cost Cmd.isCall 1) n) :
    WithinA (fun _ => padA code room E pad W A) (h + 2 ^ 32 * n) (q + 2 ^ 32 * n) (2 * n) n := fun _ =>
  have key : ∀ {c : RCmd K → Nat} {a m k : Nat}, Costs c a m → 2 * k ≤ m →
      (padA code room E pad W A).Budget (RCmdA.cost c k) (a * q + (2 * a * 2 ^ 31 + m) * n + a * 2 ^ 31 * 0) := fun k l =>
    budget_map (via_budget k hC (fun W U => red_budget k code room W U _ hC E pad) l A q n hq hn _) _
  ⟨Budget.mono (budget_map (via_budget costs_all.1 hC (red_head hC) (by omega) A h n hh hn _) _) (by simp only [List.length_nil]; omega),
    (key costs_all.2.1 (by omega)).mono (by omega), (key costs_all.2.2.1 (by omega)).mono (by omega), (key costs_all.2.2.2 (by omega)).mono (by omega)⟩
end
variable [Kit]
theorem refines_blind (h : Refines code fits Rep) : ∃ Rep, Refines code fits Rep ∧ Blind Rep := refines_blind0 h
theorem end_few {E pad Ω w x h0 y b gs fs u v} {z : Size} (hE : envLaw.Supp E) (hp : Tuned Ω E pad) (r : RelA code Rep E pad Ω w x h0 y b gs fs u v)
    (o : Forgery) (i : SG.Few z.g y.s) : (under Ω (onto (askE E pad) (strictA code o (x.W, w, ())))).E ind ≤
      (under Ω (endA z E BorneA (SG.fewA z.g rforgedA) (.ret (forgery o x.s)) y b)).E hit := by
  have k := forged_le (Z := z) hE hp r o (c := ¬ w.NoGood x.W) (pr := BorneA y.U y.s) fun a c => borneA (r.borne c a)
  rw [← fewA_pos i] at k
  rw [show strictA code = _ from won_judge Orc.strict]
  exact k
variable (hR : Refines code room Rep)
include hR
theorem refines_opened : Refines (fun e => On.opened (code e)) room Rep := refines_opened0 hR
variable {E pad Ω} (hE : envLaw.Supp E) (hp : Tuned Ω E pad) (hW : ∀ d, (W d).Fit) {z : Size}
include hE hp hW
theorem game_under (A : Adv XQ) (h1 : A.Budget Cmd.isCall z.n) (h2 : A.Budget Cmd.isMake z.k) (h3 : A.Budget Cmd.isKeyRun z.r)
    (h4 : A.Budget Cmd.isKeygen z.g) : (under Ω (gameP code W E pad A)).E ind ≤
      (under Ω ((rprog (setupOf W) z.lim.cap z.n false (Borne (setupOf W)) (fun _ => padR code room W (setupOf W) E pad A)
        (rforged (SG.Spent (setupOf W) z.g)) E).via (boxP codec z.k z.r) ({}, {}))).E hit := by
  have k := game_under0 (hW := hW) (L := z.lim) hR hE hp A h1 h2 h3 h4
  rw [setupOf_eq hW]
  unfold model rprog at k
  unfold rprog padR
  exact k
attribute [local irreducible] endA playA onto in
theorem game_underA (hB : Blind Rep) (A : AdvA (Cmd XQ) Forgery) (h1 : A.Budget (·.cost Cmd.isCall 1) z.n) (h2 : A.Budget (·.cost Cmd.isMake 0) z.k)
    (h3 : A.Budget (·.cost Cmd.isKeyRun 0) z.r) (h4 : A.Budget (·.cost Cmd.isKeygen 0) z.g) (h5 : A.Budget (·.cost Cmd.isFirst 0) z.u) :
    (under Ω (gamePA (over1 fun _ _ _ _ => ()) code W () E pad A (strictA code))).E ind ≤
      (under Ω ((rprogA (setupOf W) z.cap z.n false BorneA (fun _ => padA code room E pad W A) (SG.fewA z.g rforgedA) E).via
        (boxPA codec z.k z.r) ({}, {}))).E hit := by
  rw [endA_eq, gamePA, padA, endA_bind, under_bind, under_bind, setupOf_eq hW]
  exact sim_runA hR hE hp hB beside_few (fun r => (under Ω (onto (askE E pad) (strictA code r.1 r.2))).E ind)
    (fun r => (under Ω (endA z E BorneA (SG.fewA z.g rforgedA) (.ret (forgery r.1.1.1 r.1.1.2.s)) r.1.2 r.2)).E hit) 0
    (fun o w t x h0 y b gs fs u v r _ _ _ i => end_few hE hp r o i) A _ () { W := W, W0 := W } hW _ _ _ _ _ _
    (relA_init hW) few_start _ _ _ _ _ h1 h2 h3 h4 h5 (by dsimp only; omega) (Nat.le_of_eq (Nat.zero_add _))
    (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_of_eq (Nat.zero_add _))
end Threshold.Moulin.Ora
