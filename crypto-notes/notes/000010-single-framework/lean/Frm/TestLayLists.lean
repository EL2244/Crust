import Frm.TestBox
import Frm.LssTagWhole
import Frm.LssTagSum
/-! Tests of the premises about points, sets and lists for the ordinary dealers, and of the shapes and codes of tagged layers. -/
namespace Frm.Test.LayLists
open Skel Comp Arith Frm.Lss Frm.Mac Frm.Mac.Vs Frm.Tag

def seven : List (ZP 7) := List.finRange 7
private theorem seven_full : seven.Nodup ∧ ∀ a, a ∈ seven := ⟨by decide, List.mem_finRange⟩
private theorem twice {α : Type} (a : α) (l : List α) : ¬ (a :: a :: l).Nodup := by simp
/-- The parties in bad are corrupt, the sets are listed, and the map φ of record 1 may open. -/
def par (bad : List (Fin 3)) (sets : List (List (Fin 3))) (φ : ZP 7 → ZP 7) : BoxPar (Fin 3) (ZP 7) (ZP 7) :=
  ⟨(· ∈ bad), (· ∈ sets), fun G ψ => G = [1] ∧ ψ = fun v => φ (v 1), 0⟩
def pts (a b c : Fin 7) : Fin 3 → ZP 7 | 0 => a | 1 => b | 2 => c

/-- Three parties with degree 1 over seven elements meet the premise, and each clause refuses a system that the others admit. -/
theorem setting :
    let B := par [2] [[0, 1], [0, 1, 2]] id
    let p := pts 1 2 3
    (Setting 1 p B [0, 1, 2] seven seven ∧ Setting 1 p (par [] [[0, 1]] id) [0, 1, 2] seven seven) ∧
    (¬ Setting 1 (pts 2 0 3) B [0, 1, 2] seven seven ∧ ¬ Setting 1 (pts 2 3 3) B [0, 1, 2] seven seven) ∧
    (¬ Setting 1 p B [0, 0, 1, 2] seven seven ∧ ¬ Setting 1 p B [0, 1] seven seven ∧ ¬ Setting 1 p (par [1, 2] [[0, 1]] id) [0, 1, 2] seven seven) ∧
    (¬ Setting 1 p (par [2] [[0, 1], [0, 0]] id) [0, 1, 2] seven seven ∧ ¬ Setting 1 p (par [2] [[0, 1], [0]] id) [0, 1, 2] seven seven ∧
      ¬ Setting 1 p (par [2] [[0, 1]] fun x => x * x) [0, 1, 2] seven seven) ∧
    (¬ Setting 1 p B [0, 1, 2] (0 :: seven) seven ∧ ¬ Setting 1 p B [0, 1, 2] [0] seven) ∧
    ¬ Setting 1 p B [0, 1, 2] seven (0 :: seven) ∧ ¬ Setting 1 p B [0, 1, 2] seven [0] := by
  have lin : ∀ bad sets, Linear (ZP 7) (par bad sets id) := by
    rintro _ _ _ _ ⟨rfl, rfl⟩; exact ⟨fun _ _ _ => rfl, fun _ _ h => h 1 (by simp)⟩
  refine ⟨⟨⟨by decide, by decide, by decide, by decide, by simp +decide [par], lin _ _, seven_full, seven_full⟩,
      by decide, by decide, by decide, by decide, by simp +decide [par], lin _ _, seven_full, seven_full⟩,
    ⟨fun h => h.nz 1 rfl, fun h => h.inj 1 2 (by decide) rfl⟩,
    ⟨fun h => twice _ _ h.pts.1, fun h => absurd (h.pts.2 2) (by decide), fun h => absurd h.few (by decide)⟩,
    ⟨fun h => twice _ _ (h.sets [0, 0] (by simp [par])).1, fun h => absurd (h.sets [0] (by simp [par])).2 (by decide),
      fun h => absurd ((h.lin _ _ ⟨rfl, rfl⟩).lin (fun _ => 1) (fun _ => 1) 1) (by decide)⟩,
    ⟨fun h => twice _ _ h.fld.1, fun h => absurd (h.fld.2 1) (by decide)⟩, fun h => twice _ _ h.val.1, fun h => absurd (h.val.2 1) (by decide)⟩

/-- Corrupt members count for the sets of MAC openings: the one row of a corrupt party may hold the secret. -/
theorem sets :
    let S : Par Nat Unit Int := ⟨fun _ => 0, fun i => if i = 9 then [()] else [], fun _ _ => 1, fun _ _ _ => 0, fun _ => 0, fun _ _ => 0⟩
    Sets S (· = [9]) ∧ ¬ Sets S (· = []) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro _ rfl; exact ⟨0, by decide, [(9, ())], fun _ => 1, by decide, by decide, nofun⟩
  · obtain ⟨_, -, B, a, hB, h, -⟩ := h _ rfl
    cases B with
    | nil => cases h
    | cons b => cases (hB b (by simp)).1

/-- Tags with one coordinate on one row over seven elements meet the premise, and each clause refuses lists that the others admit. -/
theorem full :
    let w : List (Fin 1 → Unit → ZP 7) := seven.map fun a _ _ => a
    Full (ZP 7) [true, false] seven w ∧ (¬ Full (ZP 7) [true, true, false] seven w ∧ ¬ Full (ZP 7) [true] seven w) ∧
      (¬ Full (ZP 7) [true, false] (0 :: seven) w ∧ ¬ Full (ZP 7) [true, false] [0] w) ∧
      (¬ Full (ZP 7) [true, false] seven ((fun _ _ => 0) :: w) ∧ ¬ Full (ZP 7) [true, false] seven [fun (_ : Fin 1) (_ : Unit) => (0 : ZP 7)]) ∧
      ¬ Full (ZP 7) [true, false] seven [fun (_ : Fin 1) (e : Empty) => (nomatch e : ZP 7)] :=
  ⟨⟨by decide, seven_full, ⟨List.pairwise_map.2 (seven_full.1.imp fun h e => h (congrFun (congrFun e 0) ())),
      fun y => List.mem_map.2 ⟨y 0 (), seven_full.2 _, funext fun | 0 => rfl⟩⟩, fun _ => 1, fun e => absurd (congrFun e ()) (by decide)⟩,
    ⟨fun h => twice _ _ h.pts.1, fun h => absurd (h.pts.2 false) (by decide)⟩, ⟨fun h => twice _ _ h.fld.1, fun h => absurd (h.fld.2 1) (by decide)⟩,
    ⟨fun h => twice _ _ h.tgs.1, fun h => absurd (congrFun (congrFun (List.mem_singleton.1 (h.tgs.2 fun _ _ => 1)) 0) ()) (by decide)⟩,
    fun h => h.big.elim fun _ n => n (funext nofun)⟩

/-- The lists of a dealer hold each element once, so that their lengths depend on the types alone, and there are such lists, with tables
by record, party and coordinate. -/
theorem lists {Pt F X O : Type} {lam N : Nat} (U V : Lists Pt F X O lam N) :
    (U.pts.length = V.pts.length ∧ U.fld.length = V.fld.length ∧ U.aux.length = V.aux.length ∧ U.bet.length = V.bet.length ∧
      U.out.length = V.out.length) ∧ ∃ U : Lists Unit Unit Unit Unit 1 2, U.bet = [fun (_ : Fin 2) _ (_ : Fin 1) => ()] := by
  have k {α : Type} {l m : List α} (a : l.Nodup ∧ ∀ x, x ∈ l) (b : m.Nodup ∧ ∀ x, x ∈ m) : l.length = m.length :=
    ((List.perm_ext_iff_of_nodup a.1 b.1).2 fun x => iff_of_true (a.2 x) (b.2 x)).length_eq
  have one {α : Type} (a : α) (h : ∀ x, x = a) : [a].Nodup ∧ ∀ x, x ∈ [a] := ⟨by simp, fun x => List.mem_singleton.2 (h x)⟩
  exact ⟨⟨k U.full.1 V.full.1, k U.full.2.1 V.full.2.1, k U.full.2.2.1 V.full.2.2.1, k U.full.2.2.2.1 V.full.2.2.2.1, k U.full.2.2.2.2 V.full.2.2.2.2⟩,
    ⟨_, _, _, _, _, one () fun _ => rfl, one () fun _ => rfl, one ((), fun _ _ => ()) fun _ => rfl, one (fun _ _ _ => ()) fun _ => rfl,
      one ((), fun _ _ => ()) fun _ => rfl⟩, rfl⟩

def rq (l : Nat) : Req Nat Nat Nat Nat := ⟨l, [3, 4, 9], [1], (· 1)⟩

/-- The receiver of a list checks the other members of the set, or of the quorum, on the request and their opening shares, and refuses with false. -/
theorem shapes :
    let e (j k : Nat) := 10 * j + k
    let o := openShape Nat Nat Nat Nat Nat
    let m := macShape Nat Nat Nat Nat Nat
    let q := quoShape Nat Nat Nat Nat Nat
    let s := sumShape Nat 1 (rq 7)
    (o.rcv (4, rq 0, e) = some 4 ∧ o.snd (4, rq 0, e) = [3, 9] ∧ o.pay (4, rq 0, e) 3 = (rq 0, e 3) ∧ o.no = false) ∧
    (m.rcv (4, rq 0, e, fun _ => e) = some 4 ∧ m.snd (4, rq 0, e, fun _ => e) = [3, 9] ∧ m.pay (4, rq 0, e, fun _ => e) 3 = (rq 0, e 3, none) ∧ m.no = false) ∧
    (q.rcv (4, rq 0, [4, 9], e) = some 4 ∧ q.snd (4, rq 0, [4, 9], e) = [9] ∧ q.pay (4, rq 0, [4, 9], e) 9 = (rq 0, e 9) ∧ q.no = false) ∧
    s.rcv (.inl (4, rq 0, 5, fun _ => 6)) = some 4 ∧ s.snd (.inl (4, rq 0, 5, fun _ => 6)) = [3, 9] ∧ s.pay (.inl (4, rq 0, 5, fun _ => 6)) 3 = rq 0 ∧
      s.rcv (.inr 9) = none ∧ s.snd (.inr 9) = [] ∧ s.no = .inl false := by
  simp [openShape, macShape, quoShape, sumShape, rq]

/-- Payloads that are their own index have the message 0 and the tag part 0, only deliveries cost 1, the index of a MAC opening is the request with
its MAC values, and only a peek counts as a read. -/
theorem codes : (whole Nat 4).mac () () = 0 ∧ (sumCode (O := ZP 7) (ZP 7) 1 Nat Nat Nat).ms ⟨0, [], [], fun _ => 1⟩ () = 0 ∧
    (Mac.deliveries (.inl (4, rq 0, fun _ (_ : Unit) => 0, fun _ _ _ => 0) : Mac.EA _ _ _ _ _ Unit), Mac.deliveries (.inr (.inr ()) : Mac.EA Nat Nat Nat Nat Nat Unit)) = (1, 0) ∧
    [.inl (.inl (4, rq 0, 5, fun _ : Fin 1 => 6)), .inl (.inr 9), .inr ()].map Vs.deliveries = [1, 0, 0] ∧ Mac.one () = 1 ∧ Lss.free () = 0 ∧
    (macCode (Pt := Nat) (O := ZP 7) (ZP 7) 1 Nat Nat).ix (⟨0, [], [], fun _ => 1⟩, fun _ => 2, none) = (⟨0, [], [], fun _ => 1⟩, none) ∧
    DN.Reads (.peek 1 2 : Lss.DN Nat Nat) ∧ ¬ DN.Reads (.set 1 2 id : Lss.DN Nat Nat) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, id⟩

end Frm.Test.LayLists
