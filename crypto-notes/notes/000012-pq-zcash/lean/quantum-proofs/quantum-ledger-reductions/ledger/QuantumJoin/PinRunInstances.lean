import QuantumJoin.BuiltSystemStatements
/-! The toy run with pins at fixed data: the base set's grinding bits, digests of 256 bits, links of 8, no program before the prover. -/
open Finset hiding dens
open Classical
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 300
noncomputable section
namespace LedgerJoin
open QuantumRewinding QueryEngine
section
variable {W Y Bl Fo Ty Inst Ms Dg Lk K Rs Wit : Type} {k r ℓ t lb n : ℕ} [Fintype W] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Bl] [DecidableEq Bl] [LinearOrder (Fin (n + 4) × Y × Bl)] [Fintype Fo] [Fintype Ms] [Fintype Dg] [Fintype Lk]
  [DecidableEq (Pnt (Fin (n + 4) × Y × Fo) Dg Lk Unit r)] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs]
  [Nonempty Rs] (P : Script W Y Bl Fo Ms (Vl K k Rs) n ℓ lb) (A : Wallet Ty Inst Ms Dg Lk (Vl K k Rs) Wit r ℓ t) (hd : Ms → Dg)
/-- The prover's log holds one input at each place, so it agrees with itself as a database. -/
theorem Script.cons (w) : Cons (fun x : Fin (n + 4) × Y × Bl => x.1.1) ((P.rp A hd).log w) ((P.rp A hd).log w) := by
  have k : ∀ x y, (P.rp A hd).log w x = some y → x = (0, P.y0, P.first) ∨ x = (1, P.zs w 1, P.bl w 1) := fun x y h => by
    obtain ⟨s, rfl⟩ : ∃ s : Fin (P.rp A hd).m, (P.rp A hd).nad s w = x := by_contra fun c => by
      rw [Replay.log, dif_neg c] at h; cases h
    by_cases z : s.1 = 0
    · exact .inl (if_pos z)
    · refine .inr ((if_neg z).trans ?_)
      simp only [Script.zs, Script.bl, at_cut _ (Nat.pos_of_ne_zero z)]
  intro x y h
  refine (congrArg Finset.min (eq_singleton_iff_unique_mem.2 ⟨by simpa using h, fun x' m => ?_⟩)).trans min_singleton
  obtain ⟨p, h'⟩ : x'.1.1 = x.1.1 ∧ (P.rp A hd).log w x' = some y := by simpa only [mem_filter, mem_univ, true_and] using m
  rcases k _ _ h with rfl | rfl <;> rcases k _ _ h' with rfl | rfl
  exacts [rfl, absurd p one_ne_zero, absurd p zero_ne_one, rfl]
end
namespace PinRun
open BindingLedger BindingLedger.RealWidths BindingLedger.Spend FlatLedger.PaymentProof FlatLedger.Gate.OneCallLayout PinRoute SpendWitness
theorem pi_of [Grind] {Lk Y W : Type} [Fintype Lk] [Nonempty Lk] [Fintype W] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [LinearOrder (Fin 4 × Y × Option Bool)] [DecidableEq (Point 4 Y (Option Bool) Lk Unit)] {bit : W → Y → Bool} {y0 𝒯 x g}
    (a : Acc (Lk := Lk) bit y0 𝒯 x g) : (attack bit y0 𝒯).block.Pi ((x, (rp bit y0).log x), g) := ⟨a, Script.cons _ _ _ x, a.2⟩
attribute [local instance] JoinResults.ord
local instance base : Grind := ⟨bits6, fun i => by unfold bits6; split_ifs <;> omega⟩
/-- Bit 0 of the first history digest picks the spend. -/
abbrev pick (_ : Unit) (y : Bv 256) : Bool := y 0 == 1
abbrev toy := attack (Lk := Bv 8) pick 0 (idle (0, 0, none))
/-- The engine's labels, witnesses and hashes, read as those of the ledger at real widths. -/
def ledH : LedH toy.sys.data D := toy.led (circuits _)
def led : Led toy.sys.data D.par := ledH.led
/-- The clause on rows has its premises met: the spend's label is sound, and rows meet the constraints. -/
theorem rows : ∃ z s y, BindingLedger.Par.Label.Sound ⟨ledH.x z, ledH.q z s, ledH.Z z, ledH.ty z⟩ ∧ toy.sys.data.Rel z s y ∧ (ledH.Z z).length = 1 := by
  let z : Lab 4 (Option Bool) (Option Bool) Ms := (some (⟨[(none, m0 none)], by decide⟩, some false), 0)
  have p : (S (Bv 8)).parts z = ([(none, m0 none)], some false, True) := parts_some _ _ _ (List.forall_mem_singleton.2 one_pos)
  have i : (S (Bv 8)).item 0 (none, m0 none) = it _ false true := congrArg (Prod.mk _) (po_m0 _ _ none)
  have e : (S (Bv 8)).lab 0 ((S (Bv 8)).parts z) (m0 (some false)) = LB 0 false false := by
    rw [p, System.lab, po_m0, List.map_singleton, i]; rfl
  refine ⟨z, m0 (some false), GateIop.wt (ks false), ?_, ⟨_, ?_, rfl⟩, ?_⟩
  · show ((S (Bv 8)).lab 0 ((S (Bv 8)).parts z) (m0 (some false))).Sound
    rw [e, ← lb 0 false]
    exact (clean 0 false).sound (List.mem_cons_of_mem _ List.mem_cons_self)
  · refine GateIop.met (X := (S (Bv 8)).table 0 ((S (Bv 8)).lab 0 ((S (Bv 8)).parts z) (m0 (some false))).x ((S (Bv 8)).ports 0 (m0 (some false)))) ?_
    rw [e, po_m0]
    exact (congrArg (BindingLedger.Par.Rel _ _) (cand_ks _ false)).mpr (rel _ false)
  · show (((S (Bv 8)).parts z).1.map _).length = 1
    rw [p]; rfl
theorem bud : Compiled.Bud 4 toy.f := (pn (Bv 8) pick 0).bud _ _ _ fun _ _ => Nat.zero_le _
/-- Π holds on a basis state with two transactions, the deposit and the approved spend. -/
theorem pi : ∃ b, toy.block.Pi b ∧ toy.run.items () b = (V ((S (Bv 8)).mx (b.2 (.inr ()))) false).items ∧
    (toy.run.items () b).length = 2 := by
  let v : Cell (Bv 8) := (0, Classical.arbitrary _, fun _ => false, Classical.arbitrary _, Classical.arbitrary _, ())
  let x : Ws (Bv 8) (Bv 256) Unit := ((), (rp pick 0).run (fun _ => 0) (fun _ => v) ())
  obtain ⟨-, z, t⟩ := (pn (Bv 8) pick 0).tape (Wl (Bv 8)) hd (fun _ => 0) (fun _ => v) (w := x) rfl
  have z : bitOf pick x = false := (congrArg (pick ()) z).trans (by decide)
  have a := accepted pick 0 (idle (0, 0, none)) (x := x) _ (fun _ => v) rfl
    (fun a ha i hi => (t ⟨a, by omega⟩ ha).1 i hi ▸ (S (Bv 8)).T.ok_zero _ _ _ _ _ i) (.inl z)
  exact ⟨((x, (rp pick 0).log x), fun _ => v), pi_of a, z ▸ items pick 0 (idle (0, 0, none)) _ _, rfl⟩
/-- The validator's tests on records pass on a list of two. -/
theorem listed : ∃ w g, (Wl (Bv 8)).Listed (Oth := Unit) 4 ((toy.out w).es.map ((S (Bv 8)).record (toy.out w))) g ∧ (toy.out w).es.length = 2 :=
  let ⟨b, p, _⟩ := pi
  ⟨b.1.1, b.2, p.1.1.listed, rfl⟩
theorem all (ψ τ γ e cb Φ P) : toy.run.All (ν := Attack.num 0 (Script.β 5 0) γ e cb Φ 4 0 0 0 0 0 P) (fun _ => toy.use ψ τ) fun _ => led :=
  Attack.all (circuits _)
/-- All hypotheses of supply_bound_first_sys and supply_bound_sys hold together, with round error 1.2 · 2^-114 and all gaps 0. -/
theorem hypotheses : ∃ ψ τ γ Φ P P', (S (Bv 8)).Circuits ∧ Compiled.Bud 4 toy.f ∧ ψ ≠ 1 ∧ Thresholds (S (Bv 8)).T.bits τ γ (1.2 / 2 ^ 114) 19 Φ ∧
    toy.block.Ok 0 ∧ Amp Φ P 4 4 ∧ AdvIn (fun _ : Unit => 1) (fun _ => (toy.use ψ τ).inst) (fun i => γ (min i 5)) 6 4 0 0 ∧
    AdvRun (fun _ : Unit => 1) (fun _ => (toy.use ψ τ).inst) Φ 10 (fun _ => (toy.use ψ τ).inst.amp Φ P (4 : ℕ)) 0 0 ∧
    Amp Φ P' 2 4 ∧ 1.03 * P.e1 ≤ P'.e1 ∧ AdvRun (fun _ : Unit => 1) (fun _ => (toy.charge ψ τ γ Φ (circuits _) false).inst) Φ 10
      (fun _ => (toy.charge ψ τ γ Φ (circuits _) false).inst.amp Φ P' (2 : ℕ)) 0 0 := by
  obtain ⟨ψ, -, hψ⟩ := trace_char GF
  obtain ⟨J, n, C, t⟩ := thresholds
  have ep := fun e1 a b => ep_lin (ν := 29) (e1 := e1) (e2 := 3 / 5) (δ := 1 / 2 ^ 40) a b (by norm_num) (by norm_num)
    (by norm_num) one_pos 1
  obtain ⟨R, hP, pν, p1, p2, pδ, pm, pC, -⟩ := ep (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨R', hP', pν', p1', p2', pδ', pm', pC', -⟩ := ep (13 / 25) (by norm_num) (by norm_num)
  have one := (pn (Bv 8) pick 0).one_val (S := toy.sys) fun _ _ => rfl
  have o := Attack.use_ok bud hψ t
  exact ⟨ψ, _, _, _, R, R', circuits _, bud, hψ, t, blk _ _ _, ⟨hP, pν, by rw [p2]; norm_num, pC.ge, by norm_num [pδ], by norm_num, by norm_num [pm]⟩,
    (pn (Bv 8) pick 0).entry_zero _ (hd := hd) (S := toy.sys) (fun _ => rfl) (fun _ _ => rfl) (toy.use ψ _).std _ rfl o.std.diag _,
    advRun_zero _ (fun _ => o.inst) (by norm_num) (by norm_num) hP pν (fun _ _ _ _ _ _ _ _ _ _ => congrFun (one _ _ _) _)
      fun _ _ tb _ h _ _ => nob _ _ _ tb (pj_support h).choose_spec.2,
    ⟨hP', pν', by rw [p2']; norm_num, pC'.ge, by norm_num [pδ'], by norm_num, by norm_num [pm']⟩, by rw [p1, p1']; norm_num,
    advRun_zero _ (fun _ => Attack.charge_ok (circuits _) bud hψ t false) (by norm_num) (by norm_num) hP' pν'
      (fun _ _ _ _ _ _ _ _ _ _ => congrFun (one _ _ _) _) fun _ _ tb _ h _ _ =>
        have h := (pj_support h).choose_spec.2
        nob' _ _ _ tb ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩⟩
end PinRun
end LedgerJoin
#print axioms LedgerJoin.PinRun.rows
#print axioms LedgerJoin.PinRun.pi
#print axioms LedgerJoin.PinRun.all
#print axioms LedgerJoin.PinRun.hypotheses
