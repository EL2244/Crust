import Frm.TestProg
import Frm.KeyPoolDealt
import Frm.KeyWide
/-! Tests of dealers for pools of keys and of resharing under a wider layer. -/
namespace Frm.Test.Pool
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Key Frm.Dl

/-- The call a creates record a if made a. Only record 2 has one value under both keys, and nothing is ever read. -/
def born (made : Nat → Bool) : Born (Pt := Nat) (Pb := Nat) (X := Bool → Nat) (.pure ()) (fun s _ => .pure (none, s)) fun s (_ : Nat) => .pure (true, s) where
  entry _ _ := none
  val _ g := some fun j => if g = 2 then 7 else j.toNat
  Live _ _ := False
  born a c := if c → made a then some a else none
  Ok _ := True
  ok0 _ _ := trivial
  okS _ _ _ _ _ := trivial
  start _ _ _ := id
  read _ _ _ _ := ⟨none, rfl, nofun⟩
  keep _ _ _ _ _ _ := id
  live _ _ _ _ _ := .inl
  link _ _ _ := nofun
  stay _ _ _ _ _ _ := id
  fixed _ _ _ _ _ _ := rfl

/-- The premise asks one value under all keys of each record that is created, except the first. -/
theorem common_sides : Common (born fun a => a == 0 || a == 2) ∧ ¬ Common (born (· == 1)) := by
  refine ⟨fun s a r g v h b e => ?_, fun h => ?_⟩
  · cases supp_pure h; cases e
    have : g = 1 := by simp [born] at b; omega
    exact ⟨7, by subst this; rfl⟩
  · obtain ⟨x, e⟩ := h () 1 (true, ()) 0 _ ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩ rfl rfl
    cases (congrFun e true).trans (congrFun e false).symm

/-- Keys get coefficients of their own, and a slot gets one draw for all keys. Degree and number of coordinates bound what is drawn. -/
theorem pool_laws :
    let us : List (Bool → Zp 7) := [fun j => if j then 1 else 2]
    (∀ G : List (Zp 7) → Rat, (poolCoins (Zp 7) us [3, 4] 1 0).E (fun ρ => G [ρ 0 true, ρ 0 false, ρ 1 true]) = G [1, 2, 0] ∧
      (poolCoins (Zp 7) us [3, 4] 1 1).E (fun ρ => G [ρ 0 true, ρ 0 false, ρ 1 true]) = (unif [3, 4]).E fun x => G [x, x, 0]) ∧
    let see (d : Mac.Deal Nat Nat (Bool → Zp 7)) := [d.1 1 true, d.1 1 false, d.2 1 1 1 0 false, d.2 1 1 1 1 false, d.2 0 1 1 0 false,
      d.2 1 0 1 0 false, d.2 1 1 0 0 false]
    ∀ G : List (Zp 7) → Rat, (poolLaw (Zp 7) [1] us [3] 2 1 0).E (fun d => G (see d)) = G [1, 2, 2, 0, 0, 0, 0] ∧
      (poolLaw (Zp 7) [1] us [3] 2 1 1).E (fun d => G (see d)) = G [3, 3, 3, 0, 0, 0, 0] := by
  simp [poolCoins, poolLaw, Mac.dealLaw, Mac.betaLaw, Lss.coins, prodF, setAt, put, E_one]
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Party 3 gets the values at its point 3 of a polynomial for each key, and of one polynomial for a slot. -/
theorem pool_dealer (G : List Int → Rat) :
    let D := poolDealer (K := Int) 1 (fun i : Nat => (i : Int)) (fun _ => 0) (fun _ => false) [fun j => if j then 1 else 2] [4]
      (stdBorn (.pure fun j => if j then 10 else 20) (fun _ => 0) (fun _ => .pure fun _ => 30) List.length 1)
    ((script [.inr (.inr (.give 3)), .inr (.inr (.new 0 [3])), .inr (.inr (.hand 0 3)), .inl (3, 0), .inl (3, 1)]).out D.sys).E
      (fun l => G (l.flatMap fun a => match a with | .inl (some z) => [z.2 3 true, z.2 3 false] | _ => [])) = G [13, 26, 42, 42] := by
  unfolds [poolDealer, dealerAt, gH, Dl.gA, ensure, plain, sham, Lss.shamir, Lss.Par.row, Lss.msum, poolCoins, Lss.coins, stdBorn, Std.stdSrc, E_one,
    List.range, List.range.loop]
  rfl

def src : Src Nat Nat Int Unit Nat := ⟨Unit, .pure (), fun _ q => .pure (some (q.2, q.2), ()), fun _ _ => .pure (0, ())⟩
/-- Under the wider layer a corrupt party does not deal, and a new party has no key before it takes one. -/
theorem wide_run : Says (reshWide (L := Nat) (O := Int) Int (fun x : Int => x) (· == 9) (· == 5) (fun _ => True)
      ((box ⟨fun _ => false, fun _ => True, fun _ _ => True, 0⟩).on src))
    [adv (.inr (.inl (9, .deal [9]))) (.inr (.inl false)), adv (.inr (.inl (3, .deal [3]))) (.inr (.inl true)), hon (.info 5 0) (.pub none),
     hon (.info 9 0) (.pub (some 1))] := by
  steps [reshWide, Pub.narrow, wide, Pub.View.up, withResh, reshare, who, above, step, up, rq, tags, box, src, read1, readAll, Cache.keep]

end Frm.Test.Pool
