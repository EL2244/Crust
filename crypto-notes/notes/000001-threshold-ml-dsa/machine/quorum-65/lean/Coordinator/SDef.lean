import Coordinator.SettleStmt
import Coordinator.YLine
import Coordinator.FGhost
import Coordinator.CIface
/-! The play in two parts, and its tests. -/
namespace Threshold.Moulin.Out.S
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang Orc
open Skel (Prog)
variable {code : Entry → Lang.Proc} {R J : Coordinator} {ask : Lang.Proc} {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {W : Num → Com}
  {O : Oracle} {c : Docket × Octets} {w : World Store} {t : RWorld K} {b : BK} {L u : Lim}

abbrev Seen := Stage Suit × Bytes × Bytes × Bytes
noncomputable section
variable (code R J ask W c w O Rep')
def named : Docket × Octets := (c.1, c.2.take 64)
def playS (m : Nat → Machine XQ Store) (y : Runner) (B : Player Suit) : Orc (Stage Suit) :=
  (c.1.opening R W w (c.1.partySlots w, none) y).bind fun r => (B.via (sue R J ask W c w m y) r.2).map (·.2)
def suit (s : Stage Suit) : Bytes × Bytes × Store := s.side.2.getD ([], [], s.phaseCoord)
def restS (s : Stage Suit) : Orc Seen := let z := suit s; let name := c.2.nat.take 64; let i := endAt c z.1 0; let j := endAt c z.1 1
  (hearAt code W w (c.1.d, i) (name ++ [i, 0])).bind fun r => (hearAt code W w (c.1.d, j) (name ++ [j, 0])).bind fun r' =>
    (hearAt code W w (c.1.d, i) (name ++ [i, 1] ++ charge c z.1 z.2.1)).map fun e => (s, r.1, r'.1, e.1)
def LostS (x : Seen) : Prop :=
  let s := x.1; let z := suit s; let d := c.1.d; let name := c.2.nat.take 64; let i := endAt c z.1 0; let j := endAt c z.1 1
  let made := s.told.headD 0 ≠ 0; let over := s.told.getD 2 0 ≠ 0
  s.flag = true ∨ z.2.1 ≠ [] ∧ ((if made then 4 else 2) ≤ s.lates ∧ ¬ over ∨ ¬ w.NoGood W ∧ c.1.Agreed W w ∧
    (∀ h ∈ c.1.hs, ∀ P, w.procs[h]? = some P → P.task.inp.take 64 = name) ∧ c.2.length = 6637 ∧ cut c.2.nat 6624 12 = head W d ∧
    z.1.length = 67 ∧ (Honest W (d, i) → fpFor x.2.1 i j = cut z.1 3 64) ∧ (Honest W (d, j) → fpFor x.2.2.1 j i = cut z.1 3 64) ∧
    ((∃ k, Honest W (d, k) ∧ s.Names k) ∨ (2 * (W d).f < s.good.length ∧ ∀ k ∈ s.good, (w.input W (d, k) .batch 0 name).isSome) ∧
      ((∃ k ∈ s.good, s.Late k) ∨ over ∧ if made then ¬ (s.Names i ∨ s.Names j ∨ s.Late j) else i ∈ s.good ∧ (z.1.getD 2 0 % 6 ∉ [1, 2] ∨ x.2.2.2 ≠ []))))
def plaintOf (a x : Bytes) : Plaint := ⟨c.1.d, 0, c.2, (charge c a x).map (Fin.ofNat 256), [], []⟩
def ghostS (x : Seen) : PP Unit := let z := suit x.1
  (ghostJ W (plaintOf c z.1 z.2.1) w (true, x.1.phaseCoord.1)).bind fun _ => F.ghostD Rep' c.1 w z.2.2
/-- The stage s is the end of a script of the phase, or of a script of the dispute after it. -/
def Cut (s : Stage Suit) : Prop := ∃ l t, (∀ v, Gives O (c.1.play code R W w (Y.script v l)) (v, t)) ∧ (s = Y.swap t (t.side, none) ∨
  ∃ (a : Octets) (z : Bytes × Stage PartySlots), Gives O (t.run ask [F.pi (a.nat, t), F.pj (a.nat, t), F.pk (a.nat, t)] []) z ∧
    s.side.2 = some (a.nat, z.1, t.phaseCoord) ∧
    (IsBytes z.1 → z.2.flag = w.flag → ∃ l', Gives O (playJ code J W (plaintOf c a.nat z.1) w (Y.script [] l')) (Y.swap s ())))
/-- Claims are bytes. -/
def Bytewise : Prop := ∀ o s D z, Rep' o (some (s, D)) z → ∀ i u k, IsBytes (claim o s D i u k)
def tailS (_ : Num → Com) (U : Setup) (a : (Docket × Octets) × Shadow) : RC (Bool × List Nat) :=
  (pleadAll U (a.1.1.d.val, yAt a.1.2.nat 0)).map (·, numbers a.1.1.hs a.2)
def finS (U : Setup) : Env → Bool × List Nat → RWorld K → BP K Bool := orUnkeyed U (fun _ y t => y.1 = true ∨ ¬ RReady U t) (·.2)
end
theorem at_of {α : Type} {T : Orc α} {p : α → Prop} {a : α} (h : Always O p T) (g : Gives O T a) : p a := by
  induction T with
  | ret b => cases g; exact h
  | ask x f ih => exact ih _ h g
  | coin d f ih => exact g.elim
theorem unsettled_eq (B m y) : unsettled code R J ask W c w B m y =
    ((playS R J ask W c w m y B).bind (restS code W c w)).map fun x => decide (LostS W c w x) := by
  unfold unsettled playS restS
  simp only [bind_eq, pure_eq, Prog.map, bind_bind, ret_bind]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg Prog.ret (decide_eq_decide.2 Iff.rfl))))))
theorem charge_nat {a : Octets} {x : Bytes} (h : IsBytes x) : (plaintOf c a.nat x).inp.nat = charge c a.nat x := by
  have e : ∀ n, endAt c a.nat n < 256 := fun n => by
    rw [endAt, Docket.who, List.getD_eq_getElem?_getD]
    cases v : c.1.S[a.nat.getD n 0 % 128]? with
    | none => simp
    | some y => exact st_isBytes_nat _ y (List.mem_of_mem_drop (List.mem_of_getElem? v))
  have k : IsBytes (charge c a.nat x) := Hon.ib_app (Hon.ib_app (Hon.ib_app (Hon.ib_cons (by decide) fun y m => st_isBytes_nat _ y (List.mem_of_mem_take m))
    (Hon.ib_cons (e 0) (Hon.ib_cons (e 1) Hon.ib_nil))) (Hon.ib_cut (st_isBytes_nat _) _ _)) h
  rw [plaintOf, Octets.nat, List.map_map]
  exact (List.map_congr_left fun y m => Nat.mod_eq_of_lt (k y m)).trans (List.map_id _)
end Threshold.Moulin.Out.S
