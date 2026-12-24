import Leaky.Mid
import Signer.Core
/-! Budgets of the wrapper, and the games of the hard problems. -/
namespace MlDsa.Signer.Leaky
open Skel Skel.Q Skel.Dist Classical Spec Hop.Hard
open Problems (Y Env Key Rho Mat Sb Sol bytesOf tOf advMLWE succSTM envLaw xaLaw matLaw keyLaw flatT unifT)
open Quant (PAsks QAsks)
open Cover (Rets)
variable {G : Reg XQ Y}

namespace H
section
variable (E : Env) (pad : Orc.Pad) (k : Key)
/-- a bounds the cost of a query to the oracle, b that of an attempt. -/
theorem sign_budget {c : Low → Nat} {a b : Nat} (ha : ∀ p, c (.inl p) ≤ a) (hb : ∀ r, c (.inr r) ≤ b) (w : Top) (g quick ext msg rnd) :
    Prog.Budget c (wrap E pad k w (.sign g quick ext msg rnd)) (a + b * 1024) := by
  simp only [wrap]
  split
  · split
    · trivial
    · refine Prog.Budget.bind (n := a) ?_ fun μ => bud_map ?_ _
      · split
        · trivial
        · exact bud_map (askH_budget _ (ha _)) _
      · generalize @List.lookup _ _ (_) (rnd, μ) w.memo = o
        cases o with
        | none => exact upTo_budget (fun _ => askR_budget _ (hb _)) _ _
        | some l => trivial
  · trivial
theorem xof_budget {c : Low → Nat} {a : Nat} (ha : ∀ p, c (.inl p) ≤ a) (w : Top) (p) : Prog.Budget c (wrap E pad k w (.xof p)) a := by
  simp only [wrap]
  refine bud_map ?_ _
  cases Orc.known E pad p with
  | none => exact askH_budget _ (ha _)
  | some y => trivial
theorem make_budget {c : Low → Nat} {a : Nat} (ha : ∀ p, c (.inl p) ≤ a) (w : Top) :
    Prog.Budget c (wrap E pad k w .make) (if w.made then 0 else a) := by
  simp only [wrap]
  split
  · trivial
  · intro ss _
    dsimp only
    split
    · trivial
    · exact bud_map (askH_budget _ (ha _)) _
theorem wrap_made (w : Top) (q : Cmd) : Rets (fun r => r.2.made = (w.made || q.isMake == 1)) (wrap E pad k w q) := by
  cases q with
  | xof p => exact Cover.rets_map _ fun _ => (Bool.or_false _).symm
  | make =>
    simp only [wrap]
    split
    · next h => exact (Bool.or_eq_true _ _).mpr (.inl h) ▸ h
    · intro ss _
      dsimp only
      split
      · exact (Bool.or_true _).symm
      · exact Cover.rets_map _ fun _ => (Bool.or_true _).symm
  | sign g quick ext msg rnd =>
    simp only [wrap]
    split
    · split
      · exact (Bool.or_false _).symm
      · exact Cover.rets_bind _ fun _ => Cover.rets_map _ fun _ => (Bool.or_false _).symm
    · exact (Bool.or_false _).symm
  | again g | expose g => exact Cover.rets_fail _
theorem wrap_asks (w : Top) (q : Cmd) : PAsks Low.bare (wrap E pad k w q) := by
  cases q with
  | xof p =>
    simp only [wrap]
    refine asks_map ?_ _
    cases Orc.known E pad p with
    | none => exact askH_asks _
    | some y => trivial
  | make =>
    simp only [wrap]
    split
    · trivial
    · intro ss _
      dsimp only
      split
      · trivial
      · exact asks_map (askH_asks _) _
  | sign g quick ext msg rnd =>
    simp only [wrap]
    split
    · split
      · trivial
      · refine asks_bind ?_ fun μ => asks_map ?_ _
        · split
          · trivial
          · exact asks_map (askH_asks _) _
        · generalize @List.lookup _ _ (_) (rnd, μ) w.memo = o
          cases o with
          | none => exact upTo_asks (fun _ => askR_asks _) _ _
          | some l => trivial
    · trivial
  | again g | expose g => exact fun b => b.elim
end
theorem lowered_bare (E pad k) (A : AdvQ G) : Quant.QAsks Low.bare (lowered E pad k A) :=
  Quant.qasks_bind (Quant.qasks_via (p := fun _ => True) (I := fun _ => True) _ (fun _ _ _ _ => Cover.rets_true _)
    (fun t q _ _ => wrap_asks E pad k t q) (Quant.qasks_true _) trivial) fun r => Quant.qasks_ofProg (by
      unfold claim
      split
      · exact asks_map (askH_asks _) _
      · exact fun b => b.elim)
theorem lowered_req (E pad k) {A : AdvQ G} {n : Nat} (hn : A.Budget Cmd.isSign 0 n) :
    (lowered E pad k A).Budget Low.isReq 0 (1024 * n) :=
  (QP.Budget.via (c := fun q => 1024 * q.isSign) _ (fun w q => by
    cases q with
    | xof p => exact xof_budget E pad k (a := 0) (fun _ => Nat.le_refl 0) w p
    | make => exact (make_budget E pad k (a := 0) (fun _ => Nat.le_refl 0) w).mono (by split <;> exact Nat.zero_le _)
    | sign g quick ext msg rnd => exact sign_budget E pad k (a := 0) (b := 1) (fun _ => Nat.le_refl 0) (fun _ => Nat.le_refl 1) ..
    | again g | expose g => exact budget_fail _ _)
    (land_budget E pad (hn.scale 1024)) _).bind (m := 0) fun r => .ofProg (claim_budget E k (fun _ => Nat.le_refl 0) r)
theorem lowered_xof (E pad k) {A : AdvQ G} {cq q n : Nat} (hq : A.Budget Cmd.isXof cq q) (hn : A.Budget Cmd.isSign 0 n) :
    (lowered E pad k A).Budget Low.isXof cq (q + n + 2) :=
  (via_pot (c := fun x => x.isXof + x.isSign) _ (fun w : Top => if w.made then 0 else 1) (fun w x => by
    have r := wrap_made E pad k w x
    cases x with
    | xof p => exact ⟨1, Nat.le_add_right .., xof_budget E pad k (fun _ => Nat.le_refl 1) w p, r.mono fun a e => by
        rw [e]; cases w.made <;> exact Nat.le_refl _⟩
    | make => exact ⟨_, Nat.le_add_left .., make_budget E pad k (fun _ => Nat.le_refl 1) w, r.mono fun a e => by
        rw [e]; cases w.made <;> exact Nat.le_refl _⟩
    | sign g quick ext msg rnd =>
      exact ⟨1, Nat.le_add_right .., sign_budget E pad k (a := 1) (b := 0) (fun _ => Nat.le_refl 1) (fun _ => Nat.le_refl 0) ..,
        r.mono fun a e => by rw [e]; cases w.made <;> exact Nat.le_refl _⟩
    | again g | expose g => exact ⟨0, Nat.zero_le _, budget_fail _ _, Cover.rets_fail _⟩)
    (land_budget E pad (hq.add hn)) {}).bind (m := 1) fun r => .ofProg (claim_budget E k (fun _ => Nat.le_refl 1) r)
theorem simulate_budget {A : AdvQ G} {q n : Nat} (hq : A.Budget Cmd.isXof 1 q) (hn : A.Budget Cmd.isSign 0 n) (x t) :
    (simulateQ A x t).Budget (fun _ => 1) 1 (q + n + 2) :=
  QP.Budget.via _ (sim_budget _ _ _) (lowered_xof _ _ _ hq hn) _
theorem hard_budget {A : AdvQ G} {q n : Nat} (hq : A.Budget Cmd.isXof 1 q) (hn : A.Budget Cmd.isSign 0 n) (M : Mat) :
    ((hardQ A).short M).Budget (fun _ => 1) 1 (q + n + 3) ∧ ∀ t, ((hardQ A).dist M t).Budget (fun _ => 1) 1 (q + n + 3) ∧
      ∀ sb, ((hardQ A).solve sb M t).Budget (fun _ => 1) 1 (q + n + 3) :=
  ⟨fun _ _ _ _ => ((simulate_budget hq hn _ _).map _).mono (Nat.le_succ _), fun t => ⟨fun x _ =>
    (simulate_budget hq hn x t).bind (m := 1) fun r => .ofProg (by
      unfold free
      split
      · trivial
      · exact ⟨Nat.le_refl 1, fun _ => trivial⟩), fun _ _ _ => ((simulate_budget hq hn _ _).map _).mono (Nat.le_succ _)⟩⟩
section
variable (A : AdvQ G)
attribute [local irreducible] lowered
theorem dist_pr (M : Mat) (t) : ((hardQ A).den.dist M t).Pr id =
    (setUp (unifT Sb) M).E fun x => val uY [] (freeGame x.1 M t (lowered x.1 x.2.1 ⟨x.2.2, t⟩ A)) := by
  refine (@Quant.Hard.den_dist (hardQ A).toQRed (inferInstance : DecidableEq XQ) M t).trans ((coinX (G := reg G) _ _).trans ?_)
  rw [setUp_E, setUp_E]
  refine E_congr _ fun sb => E_congr _ fun xa => E_congr _ fun ρ => E_congr _ fun pad => ?_
  simp only [simulateQ, plant_xa, freeGame, simRun]
theorem solve_le : (matLaw.E fun M => flatT.E fun t => ((hardQ A).den.dist M t).Pr id) ≤ succSTM (hardQ A).den.solve := by
  unfold succSTM
  rw [E_comm (unifT Sb)]
  refine E_mono _ fun M => ?_
  rw [E_comm (unifT Sb)]
  refine E_mono _ fun t => ?_
  rw [dist_pr, setUp_E]
  refine E_mono _ fun sb => Rat.le_trans ?_ (le_of_eq' (@Quant.Hard.den_solve (hardQ A).toQRed (inferInstance : DecidableEq XQ) hpt
    (fun _ => rfl) (fun p x e => ?_) (Problems.PK.checkSol sb M t) sb M t).symm)
  · refine Rat.le_trans ?_ (le_of_eq' (coinX (G := reg G) _ _).symm)
    rw [setUp_E, E_pure]
    refine E_mono _ fun xa => E_mono _ fun ρ => E_mono _ fun pad => ?_
    simp only [simulateQ, plant_xa]
    have := Quant.val_le (a := 1) (κ := 0) Quant.Hard.full (by decide)
      (T := freeGame (Env.plant ⟨xa, sb⟩ ρ M) M t (lowered (Env.plant ⟨xa, sb⟩ ρ M) pad ⟨ρ, t⟩ A))
      (T' := ((simRun (Env.plant ⟨xa, sb⟩ ρ M) M t (lowered (Env.plant ⟨xa, sb⟩ ρ M) pad ⟨ρ, t⟩ A)).map (·.1)).bind fun x =>
        .ofProg ((Problems.PK.checkSol sb M t x).mapQ hpt)) fun h => by
      rw [Rat.one_mul, Rat.add_zero, freeGame, ev_bind_ofProg, ev_bind_ofProg, Quant.ev_map]
      refine ev_mono h (fun r => ?_) _ _
      unfold free
      split
      · exact Rat.le_trans (le_of_eq' ind_false) (pv_test h (test_ind id) _).1
      · exact Rat.le_refl
    rw [Rat.one_mul, Rat.add_zero] at this
    exact this
  · obtain ⟨d, y, i⟩ := p
    cases d <;> cases i <;> cases e
    rfl
end
theorem free_le (A : AdvQ G) : overKeys (fun E pad ρ s => val uY [] (freeGame E (E.xa ρ) (tOf (E.xa ρ) s)
    (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A))) ≤ advMLWE (hardQ A).den.dist + succSTM (hardQ A).den.solve := by
  have a := keys_eq fun E pad ρ M s => val uY [] (freeGame E M (tOf M s) (lowered E pad ⟨ρ, tOf M s⟩ A))
  have b := solve_le A
  simp only [← dist_pr] at a
  rw [a, advMLWE]
  grind
theorem short_le (A : AdvQ G) : overKeys (fun E pad ρ s => val uY [] (shortGame E (E.xa ρ) (tOf (E.xa ρ) s)
    (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A))) ≤ succMSIS (hardQ A).den.short := by
  rw [keys_eq fun E pad ρ M s => val uY [] (shortGame E M (tOf M s) (lowered E pad ⟨ρ, tOf M s⟩ A))]
  refine E_mono _ fun M => le_of_eq' (Eq.symm ?_)
  refine (@den_short (hardQ A) (inferInstance : DecidableEq XQ) M _).trans ((coinX (G := reg G) _ _).trans
    (E_congr _ fun s => (coinX (G := reg G) _ _).trans ?_))
  rw [setUp_E, setUp_E]
  refine E_congr _ fun sb => E_congr _ fun xa => E_congr _ fun ρ => E_congr _ fun pad => ?_
  simp only [simulateQ, plant_xa, shortGame, simRun]
  exact congrArg (val uY []) ((QP.bind_assoc ..).trans (congrArg (QP.bind _) (funext fun r => congrArg QP.ret (decide_eq_decide.2 Iff.rfl))))
theorem mean_le {G : Reg XQ Y} {δ : Mat → Rat} (h0 : ∀ M, 0 ≤ δ M) (hm : matLaw.E δ ≤ 1 / 2 ^ 424) (strong : Bool) (A : AdvQ G)
    {N K c : Nat} (hN : N ≤ c) (hK : K ≤ 2 * c) (hc : 1 ≤ c) {F : Env → Orc.Pad → Rho → (Nat → Int) → Rat}
    (h : ∀ E pad ρ s, Problems.Short s → F E pad ρ s ≤
      val uY [] (freeGame E (E.xa ρ) (tOf (E.xa ρ) s) (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A)) +
      (if strong then val uY [] (shortGame E (E.xa ρ) (tOf (E.xa ρ) s) (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A)) else 0) +
      N * (δ (E.xa ρ) + (1 + δ (E.xa ρ)) * (K : Rat) / 2 ^ 999)) :
    overKeys F ≤ (hardQ A).den.adv strong + (N : Rat) / 2 ^ 424 + (c : Rat) ^ 2 / 2 ^ 540 := by
  have k0 : (0 : Rat) ≤ (K : Rat) / 2 ^ 999 := by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg tiny.2.2.2
  have e : ∀ x : Rat, (1 + x) * (K : Rat) / 2 ^ 999 = (1 + x) * ((K : Rat) / 2 ^ 999) := fun x => by
    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
  have a := over_mono h
  rw [over_add, over_add] at a
  simp only [e] at a
  rw [Rat.add_assoc]
  refine ar_end a (free_le A) ?_ (over_mat (f := fun M => N * (δ M + (1 + δ M) * ((K : Rat) / 2 ^ 999))) fun M =>
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg (h0 M) (Rat.mul_nonneg (Rat.add_nonneg (by decide) (h0 M)) k0)))
    (Rat.le_trans (mean_loss Rat.natCast_nonneg k0 hm) (small' hN hK hc))
  exact over_ite strong (short_le A)
/-- All of it, in the mean over keys. -/
theorem real_le (strong : Bool) (A : AdvQ G) {q n : Nat} (hq : A.Budget Cmd.isXof 1 q) (hn : A.Budget Cmd.isSign 0 n) :
    overKeys (fun E pad ρ s => val uY [] (realGame E (E.xa ρ) s strong (lowered E pad ⟨ρ, tOf (E.xa ρ) s⟩ A))) ≤
      (hardQ A).den.adv strong + ((1024 * n : Nat) : Rat) / 2 ^ 424 + ((q + 2 ^ 10 * (n + 1) : Nat) : Rat) ^ 2 / 2 ^ 540 := by
  obtain ⟨δ, hδ, hm⟩ := lattice
  exact mean_le (fun M => (hδ M).nonneg) hm strong A (N := 1024 * n) (K := 1024 * n + (q + n + 2) + 1) (by omega) (by omega)
    (by omega) fun E pad ρ s hs => core_le E (hδ _) hs strong _ (lowered_req _ _ _ hn) (lowered_xof _ _ _ hq hn) (lowered_bare ..)
end H
end MlDsa.Signer.Leaky
