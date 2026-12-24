import SetW.SetWStatements
import QuantumJoin.PinRunInstances
/-! The toy run with the key at fixed data: W's grinding bits, digests of 256 bits, links of 8, no program before the prover. -/
open Finset hiding dens
open Classical
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 300
noncomputable section
namespace SetW.KeyRun
open QuantumRewinding QueryEngine FlatLedger.Par.Key FlatLedger.Gate.OneCallLayout FlatLedger.PaymentProof LedgerJoin LedgerJoin.KeyRoute
  FlatLedger.SpendWidths SetW.Spend
attribute [local instance 2000] bytes60
theorem pi_of [Mode] [Grind] {N : ℕ} {Lk Y W : Type} [Fintype W] [Fintype Lk] [Nonempty Lk] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [LinearOrder (Fin (N + 4) × Y × Option Bool)] [DecidableEq (Point (N + 4) 6 Y (Option Bool) Lk Unit)] {bit : W → Y → Bool} {y0 x g} (𝒯)
    (a : Acc (N := N) (Lk := Lk) bit y0 x g) :
    ((Lg Lk).block (chain4 N Y _) (out N bit y0) (bd bit y0) 4 (Pf bit y0 𝒯)).Pi ((x, (rp N bit y0).log x), g) :=
  ⟨a, Script.cons _ _ _ x, a.2⟩
attribute [local instance] Results.strict Results.ord
local instance : Fact (¬ Mode.lax) := ⟨id⟩
local instance grind : Grind := ⟨bits, fun i => by unfold bits; split_ifs <;> omega⟩
variable (N : ℕ)
/-- Bit 0 of the first history digest picks the spend. -/
abbrev pick (_ : Unit) (y : Bv 256) : Bool := y 0 == 1
/-- The run, in a ledger of at most N + 4 transactions. -/
abbrev toy := attack (N := N) (Lk := Bv 8) pick 0 (idle (0, 0, none))
abbrev block := (Lg (Bv 8)).block (chain4 N (Bv 256) _) (toy N).out (toy N).bd 4 (toy N).Pf
/-- The engine's labels, witnesses, keys and hashes, read as those of the ledger. -/
def led : KeyRoute.Led (Layout.sys (toy N)).data Z S0 := (Lg (Bv 8)).led _ _ _ ((circuits _).correct Unit)
/-- The clause on rows has its premises met: the spend's label is sound, and rows meet the constraints. -/
theorem rows : ∃ z s y, ((led N).lbl z s).Sound (fm Z) ∧ (Layout.sys (toy N)).data.Rel z s y ∧ (led N).lbl z s = LB false false True := by
  let z : Option (Hist (Option Bool) (N + 4) × Option Bool) := some (⟨[none], Nat.le_add_left 1 (N + 3)⟩, some false)
  let s := hm (Bv 8) false (fun _ => Classical.arbitrary _) 0
  have e : (Lg (Bv 8)).lbl z s = LB false false True := by
    rw [Ledger.lbl, parts1]
    exact (congrArg (Ledger.lab _ _ · _) (po_hm _ _ _)).trans (lab_eq _ _ pre1')
  have t : (Lg (Bv 8)).ty ((Lg (Bv 8)).parts z).2.1 = false := by rw [parts1]; rfl
  have r : ∃ y, ((Lg (Bv 8)).A.iop false).R (pub (LB false false True)) y := ⟨_, _, rows_met _ _ (.inr (pays false)), rfl⟩
  obtain ⟨y, r⟩ := r
  refine ⟨z, s, y, ?_, ?_, e⟩
  · show ((Lg (Bv 8)).lbl z s).Sound _
    rw [e, ← lab_eq _ _ (pr' false false)]
    exact KV.sound (K := ⟨V' false, fun _ => (prt false).2, fun _ _ => none⟩) (clean' false).1 (clean' false).2
      (List.mem_cons_of_mem _ List.mem_cons_self)
  · show ((Lg (Bv 8)).A.iop ((Lg (Bv 8)).ty ((Lg (Bv 8)).parts z).2.1)).R (pub ((Lg (Bv 8)).lbl z s)) y
    rw [t, e]; exact r
/-- The ledger inside the run. -/
def run : KeyRoute.Run (𝒯 := fun _ : Unit => (toy N).𝒯) (Zs := fun _ => Z) (fun _ => block N) (fun _ => S0) (N + 4) 4 :=
  Ledger.run (fun _ => Lg (Bv 8)) _ (fun _ => (toy N).out) (fun _ => (toy N).bd) 4 fun _ => (toy N).Pf
theorem all : (run N).All fun _ => led N := Ledger.all _ _ _ _ _ _ fun _ => (circuits _).correct Unit
/-- Π holds on a basis state with two transactions, the deposit and the approved spend. -/
theorem pi : ∃ b, (block N).Pi b ∧ ((run N).view () b).V = V' false ∧ ((run N).view () b).V.items.length = 2 := by
  let v : Cell (Bv 8) := (0, Classical.arbitrary _, fun _ => false, Classical.arbitrary _, ())
  let x : Ws (Bv 8) (Bv 256) Unit := ((), (rp N pick 0).run (fun _ => 0) (fun _ => v) ())
  obtain ⟨-, z, t⟩ := (pn N (Bv 8) pick 0).tape (Lg (Bv 8)).A hd (fun _ => 0) (fun _ => v) (w := x) rfl
  have z : bitOf pick x = false := (congrArg (pick ()) z).trans (by decide)
  have a := acc (N := N) pick 0 x (fun _ => v) _ rfl
    (fun a ha i hi => (t ⟨a, by omega⟩ ha).1 i hi ▸ (S (Bv 8)).T.ok_zero Unit _ _ _ _ i) (.inl (.inr z))
  exact ⟨((x, (rp N pick 0).log x), fun _ => v), pi_of _ a, z ▸ kvV pick 0 x _ _, rfl⟩
/-- The four finders of Lev, with one turn each, never succeed. -/
theorem finders (j m') : (run N).Twin (fun _ => 1) 0 m' 1 0 ∧ (run N).X2 (fun _ => 1) 0 j 1 0 ∧ (run N).X1 (fun _ => 1) 0 j 1 0 ∧
    (run N).X1' (fun _ => 1) 0 j (N + 2) 2 (N + 2) 1 0 :=
  have f := Spend.finders pick 0 (idle (0, 0, none)) j m' (toy N).Pf
  ⟨f.twin, f.x2, f.x1, f.x1'⟩
theorem reads : Ledger.Reads (fun _ : Unit => Lg (Bv 8)) (chain4 N (Bv 256) _) (fun _ => (toy N).out) (fun _ => (toy N).bd) 5 ()
    ((layout (Bv 8)).late (toy N)) := (layout _).reads _
/-- The choices of Section S13 meet the conditions on the free parameters, for 2^38 transactions. -/
theorem energy : ∃ P Q, Energy eps (den bits) 6 63488 62 (2 ^ 38) (2 ^ 116) (0.934 / 2 ^ 130) 6 P Q :=
  let ⟨P, Q, h⟩ := chosen (m := 227023) (by norm_num)
  ⟨P, Q, h.energy (by norm_num) le_rfl (by norm_num)⟩
theorem extra : ∃ P Q, Energy eps (den bits) 6 63488 62 (2 ^ 38 * 2.5) (2 ^ 117) (0.8 / 2 ^ 130) 8 P Q ∧
    Extra eps (den bits) 5 (2 ^ 16) (2 ^ 38) (2 ^ 38 * 2.5) (2 ^ 117) (0.8 / 2 ^ 130) P Q :=
  let ⟨P, Q, h⟩ := chosenR (m := 358955) (by norm_num)
  ⟨P, Q, h.energy (by norm_num), h.extra (by norm_num)⟩
/-- All hypotheses of safety, safety_read and the two figures hold together, for 2^38 transactions and with all hash terms 0. -/
theorem hypotheses : ∃ (N j m' : ℕ) (v : LevPar) (hj : tq (Bv 256) j ^ 2 ≤ 1) (hm : (Fintype.card (Bv 256) : ℝ) ≤ 2 * m' ^ 2), N + 4 = 2 ^ 38 ∧ 2 ^ 256 ≤ Fintype.card (Bv 256) ∧
    (S (Bv 8)).Circuits ∧ (S (Bv 8)).T.grind = bits ∧ Compiled.Bud (N + 4) (toy N).f ∧ Budget (Script.β 6 0 N) ∧ (toy N).Block 4 0 ∧
    (toy N).Finders 4 j m' v ∧ v.value (N + 4) 4 = 0 ∧ (toy N).short = 0 ∧
    (∃ P Q, Chosen 227023 P Q ∧ Energy eps (den bits) 6 63488 62 (N + 4 : ℕ) (2 ^ 116) (0.934 / 2 ^ 130) 6 P Q ∧
      (toy N).Games (circuits _) hj hm (2 ^ 116) (0.934 / 2 ^ 130) P Q 0 0 0 0) ∧
    ∃ ψ ≠ 1, ∃ P Q, ChosenR 358955 P Q ∧ Energy eps (den bits) 6 63488 62 (2 ^ 38 * 2.5) (2 ^ 117) (0.8 / 2 ^ 130) 8 P Q ∧
      Extra eps (den bits) 5 (2 ^ 16) (N + 4) (2 ^ 38 * 2.5) (2 ^ 117) (0.8 / 2 ^ 130) P Q ∧
      (toy N).GamesR (layout _) ψ (2 ^ 117) (0.8 / 2 ^ 130) P Q 0 0 0 0 := by
  obtain ⟨N, hN⟩ : ∃ N, N + 4 = 2 ^ 38 := ⟨2 ^ 38 - 4, by norm_num⟩
  obtain ⟨a, b, c, d, e, f⟩ := at_size (Lk := Bv 8) pick 0 (idle (0, 0, none)) rfl hN (Nat.zero_le _) fun _ _ => Nat.zero_le _
  obtain ⟨m', hm⟩ := big (Fintype.card (Bv 256))
  obtain ⟨ψ, -, hψ⟩ := trace_char GB
  obtain ⟨P, Q, h⟩ := chosen (m := 227023) (by norm_num)
  obtain ⟨P', Q', h'⟩ := chosenR (m := 358955) (by norm_num)
  have s := no_short (N := N) (Lk := Bv 8) pick 0 (idle (0, 0, none))
  rw [LedgerJoin.Run.pr, Fintype.sum_unique, one_mul] at s
  exact ⟨N, _, m', _, tq_ex, hm, hN, by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin], circuits _, rfl, a, b, c, d _ _,
    by simp [LevPar.value, Lv], s,
    ⟨P, Q, h, h.energy (by rw [hN]; norm_num) le_rfl (by norm_num), e _ _ _ _ _ _ h⟩,
    ψ, hψ, P', Q', h', h'.energy (by norm_num), h'.extra (by rw [hN]; norm_num), f _ hψ _ _ h'⟩
/-- win_bound_sys applied to the run: the attacker wins with positive chance, at most 2^-120. -/
theorem nested : 0 < (toy 0).wins 4 ∧ (toy 0).wins 4 ≤ 1 / 2 ^ 120 :=
  ⟨wins _ _ _ (y := 1) fun _ => rfl, (bound_nested _ _ _ rfl fun _ _ => Nat.zero_le _).trans (by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num [idle])⟩
end SetW.KeyRun
#print axioms SetW.KeyRun.rows
#print axioms SetW.KeyRun.pi
#print axioms SetW.KeyRun.all
#print axioms SetW.KeyRun.finders
#print axioms SetW.KeyRun.reads
#print axioms SetW.KeyRun.extra
#print axioms SetW.KeyRun.hypotheses
#print axioms SetW.KeyRun.nested
