import Moulin.QStmt
import Moulin.JCoinsA
import Moulin.QGroupB
import Lang.CostBudget
/-! The verifier does not run out of its streams. -/
namespace Threshold.Moulin
open Skel Skel.Dist Skel.Prog Skel.Q Classical
open E2E (Y)
open Orc (grpPts grpBad grpOf)

theorem pvia_bind {Q A Q' A' τ α β : Type} (f : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (k : α → Prog Q A β) (t : τ) :
    (T.bind k).via f t = (T.via f t).bind fun r => (k r.1).via f r.2 := by
  induction T generalizing t with
  | ret a => rfl
  | ask q k' ih => simp only [Prog.bind, Prog.via, prog_bind_assoc, ih]
  | coin d k' ih => simp only [Prog.bind, Prog.via, ih]
theorem lift_step {σ α : Type} (m : Machine XQ σ) (W : Num → Com) (w : World σ) (U : Prog XQ Y α) :
    (asXof U).via (step m W) w = U.map (·, w) := by
  induction U with
  | ret a => rfl
  | ask p k ih =>
    simp only [asXof, Prog.via, step, Prog.bind, Prog.map] at ih ⊢
    simp only [ih]
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
/-- A game on the meaning of A reads the table first. -/
theorem den_via {σ β : Type} [DecidableEq XQ] {G : Reg XQ Y} (m : Machine XQ σ) (W : Num → Com) (w : World σ) (A : QAdv G)
    (fin : Forgery × World σ → Orc β) : ((A.den asXof).via (step m W) w).bind fin =
      (readAll G.y0 G.pts).bind fun h => ((A.born h G.v0).via (step m W) w).bind fin := by
  unfold QP.den
  rw [pvia_bind, lift_step, Orc.map_bind', prog_bind_assoc]
/-- Whether the verifier runs out. -/
def runsOut : Option (Bytes × Bytes × Bytes) → Orc Bool
  | some o => (Fips.verify o.1 o.2.1 o.2.2).map (· == none)
  | none => .ret false

theorem none_leQ {α : Type} [DecidableEq XQ] {R : Reg XQ Y} (T : QP R XQ Y α) (sel : α → Option (Bytes × Bytes × Bytes)) (n : Nat)
    (hT : T.Budget (fun _ => 1) 1 n) :
    val (MM.univ Y) [] (T.bind fun a => .ofProg (runsOut (sel a))) ≤ ((n : Rat) + 2) * ((4 * n + (31 : Nat)) * (1 / 2 ^ 400)) := by
  refine Grp.groups (P := grpPts) (bad := grpBad) ⟨MM.nodup_univ, MM.mem_univ⟩
    (fun ⟨b, x⟩ => by cases b <;> exact Orc.nodup_pts ..)
    (fun ⟨b, x⟩ ⟨b', x'⟩ z h h' => by
      cases b <;> cases b' <;> simp only [grpPts, Orc.mem_pts] at h h'
      · rw [← h.2.1, ← h'.2.1]
      · exact absurd (h.1.symm.trans h'.1) (by decide)
      · exact absurd (h.1.symm.trans h'.1) (by decide)
      · rw [← h.2.1, ← h'.2.1])
    (fun ⟨b, x⟩ => by
      cases b
      · rw [grpPts, Orc.length_pts]
        exact Rat.le_trans (le_of_eq' (Orc.iid_hash 256 fun s => ind (decide ((Sig.sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8))
          (s.drop 8) 207 fun _ => 0).2 < 256)))) Orc.ball_short_le
      · rw [grpPts, Orc.length_pts]
        exact Rat.le_trans (le_of_eq' (Orc.iid_hash 1008 fun s => ind (decide ((Fips.coeffs s).length < 256))))
          (Rat.le_trans Orc.short_le (by decide +kernel)))
    (by decide +kernel) (fun p => [(true, p.2.1), (false, p.2.1)])
    (fun ⟨b, x⟩ => by
      cases b
      · exact ⟨(.shake256, x, 0), Orc.mem_pts.2 ⟨rfl, rfl, Nat.zero_lt_succ _⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · exact ⟨(.shake128, x, 0), Orc.mem_pts.2 ⟨rfl, rfl, Nat.zero_lt_succ _⟩, List.mem_cons_self⟩)
    (fun a => grpOf (sel a)) (fun a => by cases sel a <;> simp [grpOf]) T hT _ fun h a => ?_
  cases sel a with
  | none => exact ind_nonneg _
  | some o =>
    obtain ⟨r, hr⟩ := (Orc.verify_noCoin o.1 o.2.1 o.2.2).gives h
    rw [runsOut, Grp.pv_gives ind (hr.map _)]
    cases r with
    | none => rw [Orc.none_bad h _ _ _ hr]; exact Rat.le_refl
    | some r => exact ind_nonneg _

variable {code : Entry → Lang.Proc} {W : Num → Com} {G : Reg XQ Y}
theorem none_den {σ : Type} (i j : DecidableEq XQ) (m : Machine XQ σ) (C : Nat)
    (hK : ∀ e s x, Prog.Budget (fun _ => 1) (m.exec e s x) C) (A : QAdv G) (q n : Nat)
    (hq : A.Budget Cmd.isXof 1 q) (hn : A.Budget Cmd.isCall 0 n) (sel : Forgery × World σ → Option (Bytes × Bytes × Bytes)) :
    ((((@QP.den _ _ _ _ _ _ i asXof A).via (step m W) (start σ)).bind fun r => runsOut (sel r)).run
      (@lazy _ _ j (MM.univ Y)) []).E (fun r => ind r.1) ≤ 4 * ((q + C * n + 40 : Nat) : Rat) ^ 2 / 2 ^ 400 := by
  obtain rfl : i = j := Subsingleton.elim _ _
  have e : ((A.den asXof).via (step m W) (start σ)).bind (fun r => runsOut (sel r)) =
      ((A.via (step m W) (fun _ => []) (start σ)).bind fun r => .ofProg (runsOut (sel r))).den id := by
    rw [den_via]
    unfold QP.den
    simp only [id, QP.born_bind_ofProg, QP.born_via]
  rw [e]
  have b : (A.via (step m W) (fun _ => []) (start σ)).Budget (fun _ => 1) 1 (q + C * n) :=
    QP.Budget.via (cq := 1 + C * 0) _ (Blk.step_budget m W C hK) (hq.add (hn.scale C)) _
  refine Rat.le_trans (none_leQ _ sel _ b) ?_
  rw [Rat.natCast_add (q + C * n) 40]
  have n0 : (0 : Rat) ≤ ((q + C * n : Nat) : Rat) := Rat.natCast_nonneg
  generalize ((q + C * n : Nat) : Rat) = x at *
  have p0 : (0 : Rat) ≤ ((2 : Rat) ^ 400)⁻¹ := by decide +kernel
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  generalize ((2 : Rat) ^ 400)⁻¹ = p at *
  have a := Rat.mul_nonneg n0 p0
  simp only [Rat.natCast_ofNat]
  grind
/-- The key, the message and the signature that the verifier is given. -/
noncomputable def tested {σ : Type} (m : Machine XQ σ) (W : Num → Com) (r : Forgery × World σ) : Option (Bytes × Bytes × Bytes) :=
  if r.2.flag then none else if ¬ r.2.NoGood W ∧ r.2.Born m r.1.1.nat ∧ ¬ r.2.Signed W r.1.1.nat r.1.2.1.nat then
    some (r.1.1.nat, r.1.2.1.nat, r.1.2.2.nat) else none
theorem split_none {σ : Type} (m : Machine XQ σ) (A : Adv XQ) :
    succ m W Fips.verify A ≤ succ m W Orc.strict A + (((A.via (step m W) (start σ)).bind fun r => runsOut (tested m W r)).run
      (@lazy _ _ (fun a b => propDecidable (a = b)) (MM.univ Y)) []).E fun r => ind r.1 := by
  unfold succ Dist.Pr
  rw [E_run_bind, E_run_bind, E_run_bind, ← E_add]
  refine E_mono _ fun r => ?_
  simp only [won, tested]
  split
  · simp [Prog.run, runsOut]
  · split
    · simp only [runsOut, Orc.strict, E_run_map]
      rw [← E_add]
      refine E_mono _ fun v => ?_
      rcases v.1 with _ | _ | _ <;> decide +kernel
    · simp [Prog.run, runsOut]

theorem strict_leQ (C : Nat) (hC : ∀ e, ∃ n, n ≤ C ∧ (code e).cost = some n) (A : QAdv G) (q n : Nat) (hq : A.Budget Cmd.isXof 1 q)
    (hn : A.Budget Cmd.isCall 0 n) : succ (codeMachine code) W Fips.verify (A.den asXof) ≤
      succ (codeMachine code) W Orc.strict (A.den asXof) + 4 * ((q + C * n + 40 : Nat) : Rat) ^ 2 / 2 ^ 400 :=
  Rat.le_trans (split_none _ _) (Rat.add_le_add_left.2 (none_den _ _ _ C (fun e _ _ =>
    let ⟨_, h1, h2⟩ := hC e; (Lang.events_budget _ _ h2).mono h1) A q n hq hn _))
end Threshold.Moulin
