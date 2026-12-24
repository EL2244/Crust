import Frm.TestBox
import Frm.MacDefs
/-! Tests of the MPC layer with MACs and of its simulator, on a line over the integers. -/
namespace Frm.Test.LayMac
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Mac
open Frm.Lss (Par ksum msum tags checkEach lookup who getLog)

/-- Committee 0 shares x on the line x + ρ t, and row k is its value at t = 4 − k. Party 3 holds rows 0 and 1, party 4 row 2 and party 9
row 3. Committee 1 (parties from 10 on) shares on 2 x + ρ₀ k + ρ₁. The second column of committee 0 lies outside its dimension. -/
def line : Par Nat (Fin 4) Int where
  com i := i / 10
  rows i := if i % 10 = 3 then [0, 1] else if i % 10 = 4 then [2] else if i % 10 = 9 then [3] else []
  one c _ := c + 1
  mat c k j := if c = 0 then (if j = 0 then 4 - k else 1) else if j = 0 then k else 1
  dim c := c + 1
  κ c j := if c = 0 then -1 else j + 5
def row4 (a b c d : Int) : Fin 4 → Int | 0 => a | 1 => b | 2 => c | 3 => d
private theorem ext4 {f g : Fin 4 → Int} : f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3 :=
  ⟨fun h => by simp [h], fun ⟨a, b, c, d⟩ => funext fun | 0 => a | 1 => b | 2 => c | 3 => d⟩

private theorem code (e : Nat → Fin 4 → Int) (v : Int) : (line.Code 0 [3, 4, 9] e v ↔
    e 3 0 - e 3 1 = e 4 2 - e 9 3 ∧ e 3 1 - e 4 2 = e 4 2 - e 9 3 ∧ v = 2 * e 9 3 - e 4 2) ∧ (line.Code 0 [4, 9] e v ↔ v = 2 * e 9 3 - e 4 2) := by
  simp +decide [Par.Code, Par.row, line, msum, Mod.smul, List.range_succ]
  constructor <;> exact ⟨fun ⟨ρ, h⟩ => by omega, fun h => ⟨fun _ => e 4 2 - e 9 3, by dsimp only; omega⟩⟩
private theorem has_code (e : Nat → Fin 4 → Int) :
    ((∃ v, line.Code 0 [3, 4, 9] e v) ↔ e 3 0 - e 3 1 = e 4 2 - e 9 3 ∧ e 3 1 - e 4 2 = e 4 2 - e 9 3) ∧ ((∃ v, line.Code 0 [4, 9] e v) ↔ True) := by
  simp [code]
private theorem value (W) (e : Nat → Fin 4 → Int) (hW : W = [3, 4, 9] ∨ W = [4, 9]) (h : ∃ v, line.Code 0 W e v) : line.value 0 W e = 2 * e 9 3 - e 4 2 := by
  rw [Par.value, dif_pos h]
  rcases hW with rfl | rfl
  · exact ((code ..).1.1 (Classical.choose_spec h)).2.2
  · exact (code ..).2.1 (Classical.choose_spec h)
private theorem facts : (line.com 3 = 0 ∧ line.com 4 = 0 ∧ line.com 9 = 0) ∧ (line.rows 3 = [0, 1] ∧ line.rows 4 = [2] ∧ line.rows 9 = [3]) ∧
    (∀ (x : Int) ρ k, line.row 0 x ρ k = x + (4 - k) * ρ 0) ∧ (∀ k, line.ell 0 k = k - 3) ∧ ∀ a b : Int, Mod.smul (self := selfMod) a b = a * b := by
  simp +decide [Par.row, line, msum, Mod.smul, List.range_succ]
/-- Party i holds the records below its last digit. The t-th read of g gives the public data g + t and the value 10 g + t. -/
def src : Src Nat Nat Int Unit Nat :=
  ⟨Nat, .pure 0, fun t q => .pure (if q.2 < q.1 % 10 then some (q.2 + t, 10 * q.2 + t) else none, t + 1), fun t _ => .pure (t, t)⟩
/-- The resource R with its answers read through f and g. -/
@[reducible] def see {H B A C B' C' : Type} (f : B → B') (g : C → C') (R : Res H B A C) : Res H B' A C' :=
  ⟨R.σ, R.init, fun s q => (R.hon s q).map fun r => (f r.1, r.2), fun s q => (R.adv s q).map fun r => (g r.1, r.2)⟩

/-- The MAC values of prover i toward j, the keys that the adversary chooses, and the keys of honest verifiers. -/
def macv (i j : Nat) (k : Fin 4) (t : Nat) : Int := 1000 * i + 100 * j + 10 * k + t
def chosen : Keys Nat Int := fun j i t => j + 2 * i + t
def drawn : Keys Nat Int := fun j i t => 10 * j + i + 100 * t
/-- Some entries of a table and of the adversary's view. -/
def entries (m : Tri Nat (Fin 4) Int) : List Int := [m 4 0 1, m 9 1 1, m 9 2 0, m 3 2 0]
def sight : View Nat (Fin 4) Int Int ⊕ Nat → List Int
  | .inl none => []
  | .inl (some w) => [(w.1 (1, 0)).1 0, (w.1 (1, 0)).2 3 4 1 1, (w.1 (2, 0)).1 0, w.2 9 3 1]
  | .inr n => [n]

/-- Sets have two or more members, and requests name at most two records. -/
def bpar : BoxPar Nat Int Int := ⟨(· == 9), (2 ≤ ·.length), fun G _ => G.length ≤ 2, 77⟩
def rq (l : Nat) (W G : List Nat) : Req Nat Nat Int Int := ⟨l, W, G, fun v => v 1 + 100 * v 2⟩
/-- A delivered list with the rows a and b of party 3, c of party 4 and d of party 9. -/
def lst (a b c d : Int) (i : Nat) : Fin 4 → Int := if i = 3 then row4 a b 0 0 else if i = 4 then row4 0 0 c 0 else row4 0 0 0 d
/-- The MAC values toward i, with δ added at the sender j, row k and coordinate t. -/
def toward (i j : Nat) (k : Fin 4) (t : Nat) (δ : Int) : Tri Nat (Fin 4) Int := fun j' k' t' => macv j' i k' t' + if j' = j ∧ k' = k ∧ t' = t then δ else 0
def shown : EC Nat (Fin 4) Nat Int Int (View Nat (Fin 4) Int Int ⊕ Nat) → List Int
  | .inl b => [b.toNat]
  | .inr (.inl v) => sight v
  | .inr (.inr T) => T.flatMap fun x => [↑x.1, ↑x.2.1.lab, x.2.2.1 0, x.2.2.1 1, x.2.2.1 2, x.2.2.1 3] ++ (x.2.2.2.map entries).getD []
abbrev Calls := List ((BH Nat Nat Int Int ⊕ EA Nat (Fin 4) Nat Int Int (DN Nat (Fin 4) Int Int ⊕ Unit)) × Option (BB Nat Int ⊕ List Int))

/-- The layer refuses the requests that the resource for openings refuses, and sends nothing for them. -/
theorem engine_refuses : Says (see id shown (engine line bpar 2 1 (dealM line bpar.cor 77 (.pure drawn) (fun _ => none, none) src)))
    [hon (.info 3 5) (.pub none), hon (.info 3 1) (.pub (some 2)), hon (.info 3 1) (.pub (some 2)),
     hon (.opn 9 (rq 0 [3, 4, 9] [1])) (.bit false), hon (.opn 5 (rq 0 [3, 4, 9] [1])) (.bit false), hon (.opn 3 (rq 0 [3] [1])) (.bit false),
     hon (.opn 3 (rq 0 [3, 4, 9] [0, 1, 2])) (.bit false), hon (.opn 3 (rq 0 [3, 4, 9] [2, 3])) (.bit false), hon (.info 3 2) (.pub (some 5)),
     adv (.inr (.inr ())) [], adv (.inr (.inl (.inr ()))) [6]] := by
  steps [see, shown, sight, engine, parties, onCall, who, tags, dealM, src, bpar, rq, readAll, read1, Cache.keep]

/-- The start of an opening of x₁ + 100 x₂ = 2110 with visible coin 5. Each party sends its opening share alone and with its MAC values. -/
def start : Calls :=
  [adv (.inr (.inl (.inl (.set 1 0 (fun _ => 5, macv))))) [], stops (.inr (.inl (.inl (.set 1 0 (fun _ => 5, macv))))),
   adv (.inr (.inl (.inl (.keys chosen)))) [], stops (.inr (.inl (.inl (.keys chosen)))), adv (.inr (.inl (.inl .look))) [5, 3411, 0, 16],
   hon (.opn 3 (rq 0 [3, 4, 9] [1, 2])) (.bit true), adv (.inr (.inr ())) [3, 0, -6310, -4205, 0, 0, 3401, -63369, 0, 0, 3, 0, -6310, -4205, 0, 0]]
/-- A list is accepted only by an honest receiver, with its own opening share, on a line, and with the tags and MAC values of the others. The tenth delivery
stops the system. -/
def lists : Calls :=
  let r := rq 0 [3, 4, 9] [1, 2]
  let e := lst (-6310) (-4205) (-2100) 5
  [adv (.inl (3, r, e, toward 3 0 0 0 0)) [0], adv (.inl (4, r, e, toward 4 0 0 0 0)) [0], hon (.opn 4 r) (.bit true),
   adv (.inr (.inr ())) [4, 0, 0, 0, -2100, 0, 0, 0, -30780, 4320, 4, 0, 0, 0, -2100, 0, 3, 0, -6310, -4205, 0, 0, 3401, -63369, 0, 0, 3, 0, -6310, -4205, 0, 0],
   adv (.inl (9, r, e, toward 9 0 0 0 0)) [0], adv (.inl (4, r, e, toward 4 3 0 0 1)) [0], adv (.inl (3, r, lst (-6310) (-4205) (-2100) 6, toward 3 9 3 0 39)) [0],
   adv (.inl (3, r, lst (-6307) (-4203) (-2099) 5, toward 3 0 0 0 0)) [0], adv (.inl (4, r, lst (-6310) (-4205) (-2099) 5, toward 4 0 0 0 0)) [0],
   hon (.get 3 r) (.val none), adv (.inl (3, r, e, toward 3 0 0 0 0)) [1], hon (.get 3 r) (.val (some 2110)), hon (.get 4 r) (.val none),
   adv (.inl (4, r, e, toward 4 0 0 0 0)) [1], hon (.get 4 r) (.val (some 2110)), hon (.get 3 r) (.val (some 2110)), stops (.inl (4, r, e, toward 4 0 0 0 0))]
/-- The MAC values count on the rows of the other senders and in the first two coordinates. A corrupt sender cannot move its share and keep its values. -/
def values : Calls :=
  let r := rq 1 [4, 9] [1, 2]
  let e := lst 0 0 (-2100) 5
  [hon (.opn 4 r) (.bit true), adv (.inl (4, r, e, toward 4 9 3 0 1)) [0], adv (.inl (4, r, e, toward 4 9 3 1 1)) [0],
   adv (.inl (4, r, lst 0 0 (-2100) 6, toward 4 0 0 0 0)) [0], hon (.get 4 r) (.val none), adv (.inl (4, r, e, toward 4 9 3 2 1)) [1],
   adv (.inl (4, r, e, toward 4 9 2 0 1)) [1], adv (.inl (4, r, e, toward 4 4 2 0 1)) [1], adv (.inl (4, r, e, toward 4 3 0 0 1)) [1],
   hon (.get 4 r) (.val (some 2110)), hon (.get 4 (rq 0 [3, 4, 9] [1, 2])) (.val none), adv (.inr (.inl (.inr ()))) [4]]

local macro "runs" : tactic => `(tactic| steps [start, lists, values, see, shown, sight, entries, engine, parties, onCall, onList, MacOk, onM, onB, checkEach,
  lookup, who, tags, dealM, hold, full, src, bpar, rq, readAll, read1, Cache.keep, Cache.val, Fix.at, Fix.keys, Fix.fix, Par.share, Par.ent, facts, has_code,
  value, lst, row4, ext4, toward, macv, chosen, drawn, Nat.forall_lt_succ_right, List.cons_append, List.nil_append])
/-- The layer on the dealing gives these answers for the lists. -/
theorem engine_lists : Says (see id shown (engine line bpar 2 9 (dealM line bpar.cor 77 (.pure drawn) (fun _ => none, none) src))) (start ++ lists) := by
  runs
/-- The layer on the dealing gives these answers for the MAC values. -/
theorem engine_values : Says (see id shown (engine line bpar 2 9 (dealM line bpar.cor 77 (.pure drawn) (fun _ => none, none) src))) (start ++ values) := by
  runs

local macro "mimics" : tactic => `(tactic| steps [Simu.on, start, lists, values, see, shown, sight, entries, sim, step, SimOk, sent, visE, visM, getLog, box,
  BSt.Asked, src, bpar, rq, readAll, read1, Cache.keep, Cache.val, Fix.at, Fix.keys, facts, has_code, lst, row4, ext4, toward, macv, chosen,
  Nat.forall_lt_succ_right, List.cons_append, List.nil_append])
/-- The simulator on the resource for openings gives the same answers for the lists. -/
theorem sim_lists : Says (see id shown ((sim line bpar.cor 2 9 (fun _ => none, none) Unit Nat).on ((box bpar).on src))) (start ++ lists) := by
  mimics
/-- The simulator gives the same answers for the MAC values. -/
theorem sim_values : Says (see id shown ((sim line bpar.cor 2 9 (fun _ => none, none) Unit Nat).on ((box bpar).on src))) (start ++ values) := by
  mimics
/-- A delivery to a corrupt party counts, and is refused with no call below, whatever its state. -/
theorem corrupt_receiver (s) (v : Fix Nat (Fin 4) Int Int) (r : Req Nat Nat Int Int) (e m) :
    (parties (Pb := Nat) line bpar 2 8).net (3, s) (9, r, e, m) = .ret (false, (2, s)) ∧
      step line bpar.cor 2 Unit Nat (3, v) (.inl (9, r, e, m)) = .ret (.inl false, (2, v)) := ⟨rfl, rfl⟩

/-- The simulator's test refuses opening shares that were all sent but lie on no line. -/
theorem simOk_code :
    let r := rq 0 [3, 4, 9] [1, 2]
    let ok (a : Int) := SimOk line bpar.cor 2 (fun _ => none, none) [(4, r, row4 0 0 0 0, none), (3, r, row4 a 0 0 0, none)] (4, r, lst a 0 0 0, fun _ _ _ => 0)
    ok 0 ∧ ¬ ok 1 := by
  simp +decide [SimOk, visE, visM, Fix.at, facts, has_code, lst, row4, rq, bpar]

end Frm.Test.LayMac
