import Coordinator.LLineC
import Coordinator.LLineD
import Coordinator.LLedgerTop
/-! From the programs to the statement on lines. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open Skel Skel.Prog Orc E2E.RO Fields Spec Lang Classical
noncomputable section
variable (code : Entry → Lang.Proc) (J : BatchCoord) (rd : List Nat → Line) (W : Num → Com) (w : World Store) (l : Line)
def Lost (r : Record) (as : List Bytes) (v₀ v u₀ u₁ : Bytes) (o₀ o₁ : Bool) (d d' : Bytes) : Prop :=
  let ys := l.ys.take 20; let n := ys.length; let a := as.getD n []; let c := l.core W (n + 1)
  r.Notes (ys.map (·.nat)) ∧ l.xs.length = n ∧ (∀ x ∈ as.take n, 1 < x.length) ∧ (v₀ ≠ [0] ∨ 1 < a.length ∧
      ((∃ x ∈ v, x ≠ 0) ∨ u₀ ≠ [1] ∧ (1 < l.fake.length ∧ l.fake.length ≠ a.length ∨
        ∃ j, l.fake.nat = [j] ∧ j ∉ (setOf l.task.nat).erase l.p.2) ∨
      u₁ ≠ [1] ∧ l.zs = ys ∧ l.fake.length = a.length ∧ l.shut.length = 64 * l.g ∧ o₀ = true ∧ d ≠ d' ∧
        (n = 1 ∨ o₁ = true ∧ (c a).take 64 = (c l.fake.nat).take 64)))
def runL : Orc (Bool × Line × Bytes) := do
  let h := w.procs.length; let ys := l.ys.take 20; let n := ys.length; let k := l.k % 256
  let (as, w') ← along code W w (.start l.p .batch 0 l.a l.b l.task l.coins :: ys.zipIdx.map fun y => .call h (if y.2 = 0 then .first else .step) y.1 [])
  let (hand, w₁) ← along code W w' [.call h .handed l.hand []]
  let (told, w₂) ← along code W w' [.call h .close [] []]
  let r : Record := ⟨l.task.nat, ((w.input W l.p .batch 0 l.task.nat).getD ([], [])).1.take 8812 ++ [(l.junk (2 ^ 25)).val], l.xs.map (·.nat), l.junk⟩
  let a := as.getD n []; let binds := (as.getD 1 []).drop ((as.getD 1 []).length - l.bound W); let s ← r.ledger J
  let v₀ ← s.look J.form a [k, 0] l.tags.nat (if l.kept then binds else [])
  let v₁ ← s.look J.form hand.flatten [k, 1]
  let v₂ ← s.look J.load (l.zs.getD 18 []).nat (k :: (l.sums.getD 20 []).nat) a l.sym.nat
  let v₃ ← (blank l.a (.replicate l.b 0)).run J.tell told.flatten (k :: l.shut.nat) s.phaseCoord.1 binds
  let v₄ ← (List.range (min n 16)).foldlM (turn J W l as) (v₃, v₃.2)
  let u₀ ← s.look J.form l.fake.nat [k, 0] l.tags.nat (if l.kept then binds else [])
  let u₁ ← l.same J W v₄.2 (n + 1) l.fake.nat
  let z := (w'.procs[h]?.map (·.store.1)).getD []; let c := l.core W (n + 1)
  let o₀ ← l.opens (RO.sumOf (tab l.g fun u => cut l.shut.nat (64 * u) 64)) (cut z 9216 64) (told.flatten.drop (128 * l.g)) 1
  let o₁ ← l.opens (l.sums.getD (n + 1) []).nat (cut z 9280 64) (c a) 0
  let d ← hash .shake256 (c a) 64; let d' ← hash .shake256 (c l.fake.nat) 64
  return (decide ((∃ x ∈ [w₁.flag, w₂.flag, v₀.2, v₁.2, v₂.2, u₀.2, v₄.1.2.flag, u₁.2.flag], x = true) ∨
    Lost W l r as v₀.1 (v₁.1 ++ v₂.1 ++ v₄.1.1) u₀.1 u₁.1 o₀ o₁ d d'), l, s.phaseCoord.1)
def coreN (W : Num → Com) (_ : List Nat) (w : World Store) (B : Player Unit) : Orc (Bool × Line × Bytes) := B.ask.bind fun x => runL code J W w (rd x)
end
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {J : BatchCoord} {RepB : Ops → Option (Lot × Ledger) → Bytes → Prop} {Run : Ops → Option (Lot × Ledger × Rerun) → Store → Prop} {rd : List Nat → Line}
theorem coreN_eq (W a w B) : framed code J rd W a w B = (coreN code J rd W a w B).map (·.1) := by
  unfold framed coreN runL
  simp only [Orc.bind_eq, Orc.pure_eq, Prog.map, Orc.bind_bind, Orc.ret_bind]
  repeat refine congrArg _ (funext fun _ => ?_)
  exact congrArg Prog.ret (decide_eq_decide.2 Iff.rfl)
theorem along_budget (hR : Refines code room Rep) (W w) (cs : List (Cmd XQ)) : (along code W w cs).Budget (fun _ => 1) ((1 + 2 ^ 31) * cs.length) :=
  budget_foldlM (fun _ c => budget_map ((Blk.step_budget _ W (2 ^ 31) (fun e _ _ => let ⟨_, u, v⟩ := hR.cost_le e; (events_budget _ _ v).mono u) _ c).mono
    (by cases c <;> simp [Cmd.isXof, Cmd.isCall])) _) _ _
theorem runL_budget (hR : Refines code room Rep) (hC : BatchCoords J RepB Run) (W w l) : (runL code J W w l).Budget (fun _ => 1) (2 ^ 39) := by
  have k := fun {q} (m : q ∈ [J.open, J.note, J.sheet, J.form, J.load, J.list, J.tell, J.step, J.same]) => look_budget (hC.cost q m)
  have n : (l.ys.take 20).length ≤ 20 := List.length_take_le ..
  refine Budget.mono ((along_budget hR ..).bind fun _ => (along_budget hR ..).bind fun _ => (along_budget hR ..).bind fun _ =>
    (ledger_budget hC _).bind fun _ => (k (by simp) ..).bind fun _ => (k (by simp) ..).bind fun _ => (k (by simp) ..).bind fun _ =>
    (run_budget (hC.cost _ (by simp)) ..).bind fun _ => (budget_foldlM (turn_budget hC _) ..).bind fun _ => (k (by simp) ..).bind fun _ =>
    (same_budget hC ..).bind fun _ => (budget_map (budget_hash ..) _).bind fun _ => (budget_map (budget_hash ..) _).bind fun _ =>
    (budget_hash ..).bind fun _ => budget_map (budget_hash ..) _) ?_
  simp only [List.length_cons, List.length_map, List.length_zipIdx, List.length_nil, List.length_range]
  omega
theorem runL_chain {O : Oracle} {W w l as w' hand w₁ told w₂ s v₀ v₁ v₂ v₃ v₄ u₀ u₁ o₀ o₁} {r : Record} {binds : Bytes}
    (er : r = ⟨l.task.nat, ((w.input W l.p .batch 0 l.task.nat).getD ([], [])).1.take 8812 ++ [(l.junk (2 ^ 25)).val], l.xs.map (·.nat), l.junk⟩)
    (eb : (as.getD 1 []).drop ((as.getD 1 []).length - l.bound W) = binds) :
    let n := (l.ys.take 20).length; let k := l.k % 256; let a := as.getD n []; let z := (w'.procs[w.procs.length]?.map (·.store.1)).getD []
    Gives O (along code W w (.start l.p .batch 0 l.a l.b l.task l.coins :: (l.ys.take 20).zipIdx.map fun y => .call w.procs.length (entryAt y.2) y.1 [])) (as, w') →
    Gives O (along code W w' [.call w.procs.length .handed l.hand []]) (hand, w₁) → Gives O (along code W w' [.call w.procs.length .close [] []]) (told, w₂) →
    Gives O (r.ledger J) s → Gives O (s.look J.form a [k, 0] l.tags.nat (if l.kept then binds else [])) v₀ → Gives O (s.look J.form hand.flatten [k, 1]) v₁ →
    Gives O (s.look J.load (l.zs.getD 18 []).nat (k :: (l.sums.getD 20 []).nat) a l.sym.nat) v₂ →
    Gives O ((blank l.a (.replicate l.b 0)).run J.tell told.flatten (k :: l.shut.nat) s.phaseCoord.1 binds) v₃ →
    Gives O ((List.range (min n 16)).foldlM (turn J W l as) (v₃, v₃.2)) v₄ → Gives O (s.look J.form l.fake.nat [k, 0] l.tags.nat (if l.kept then binds else [])) u₀ →
    Gives O (l.same J W v₄.2 (n + 1) l.fake.nat) u₁ →
    Gives O (l.opens (RO.sumOf (tab l.g fun u => cut l.shut.nat (64 * u) 64)) (cut z 9216 64) (told.flatten.drop (128 * l.g)) 1) o₀ →
    Gives O (l.opens (l.sums.getD (n + 1) []).nat (cut z 9280 64) (l.core W (n + 1) a) 0) o₁ →
    ∃ v, Gives O (runL code J W w l) (v, l, s.phaseCoord.1) ∧ (v = true → (∃ x ∈ [w₁.flag, w₂.flag, v₀.2, v₁.2, v₂.2, u₀.2, v₄.1.2.flag, u₁.2.flag], x = true) ∨
      Lost W l r as v₀.1 (v₁.1 ++ v₂.1 ++ v₄.1.1) u₀.1 u₁.1 o₀ o₁ (stream O .shake256 (l.core W (n + 1) a) 64) (stream O .shake256 (l.core W (n + 1) l.fake.nat) 64)) := by
  subst er eb
  intro n k a z g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13
  refine ⟨_, ?_, of_decide_eq_true⟩
  unfold runL
  simp only [Orc.bind_eq, Orc.pure_eq]
  refine g1.bind (g2.bind (g3.bind (g4.bind (g5.bind (g6.bind (g7.bind (g8.bind (g9.bind (g10.bind (g11.bind (g12.bind (g13.bind ?_))))))))))))
  exact (hash_gives ..).bind ((hash_gives ..).bind (Eq.refl _))
end Threshold.Moulin.Out.L
