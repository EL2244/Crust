import Frm.TestBox
import Frm.LssTagDef
/-! Tests of tags from dealt keys: the resource, the parties that verify tags, the simulator and the premises. -/
namespace Frm.Test.LayTag
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Lss Frm.Tag
open Frm.Sum (draw neg)

/-- The payload x has the index x / 10 and the message x % 10, and mac multiplies. The key from j to k is 10 j + k. -/
def code : Code Nat Nat Nat Int Int := ⟨(· / 10), (· % 10), fun a m => a * m⟩
def keys : Dist (Keys Nat Int) := .pure fun j k => 10 * j + k

/-- Messages are counted and numbered for each sender, from the oldest. -/
theorem numbers :
    let l := [(3, 7), (4, 6), (3, 5)]
    [3, 4, 5].map (cnt l) = [2, 1, 0] ∧ [0, 1, 2].map (nth l 3) = [some 5, some 7, none] ∧ [0, 1].map (nth l 4) = [some 6, none] ∧ nth l 5 0 = none := by
  simp [cnt, nth]

/-- Tags exist for messages that were sent, they verify for their sender, receiver and message, and keys show only for pairs with a corrupt party. -/
theorem macs_run : Says (macs Int code (· == 9) (.pure 1000) keys)
    [adv (.tag 3 4 0) (.tag none), hon (.send 3 25) true, adv (.tag 3 4 0) (.tag (some 1170)), adv (.tag 3 4 1) (.tag none), hon (.send 4 16) true,
     hon (.send 3 37) true, adv (.tag 3 4 1) (.tag (some 1238)), adv (.tag 4 3 0) (.tag (some 1258)), adv (.tag 5 3 0) (.tag none),
     hon (.verify 4 3 25 0 1170) true, hon (.verify 4 3 25 0 1171) false, hon (.verify 3 4 25 0 1170) false, hon (.verify 5 3 48 2 1280) true,
     adv .log (.log [(3, 37), (4, 16), (3, 25)]), adv (.key (3, 4, 2, 0)) (.key none), adv (.key (9, 4, 2, 0)) (.key (some (94, 1000))),
     adv (.key (3, 9, 2, 1)) (.key (some (39, 1000))), adv .log (.log [(3, 37), (4, 16), (3, 25)])] := by
  steps [macs, mH, mA, nth, cnt, draw, Tab.at, code, keys]

/-- A value is drawn once for each sender, receiver, index and number, whichever call uses it first. -/
theorem macs_values (G) : ((script [.inl (.send 3 25), .inr (.tag 3 9 0), .inr (.key (3, 9, 2, 0)), .inr (.key (3, 9, 2, 1)), .inr (.key (9, 3, 2, 0)),
      .inl (.verify 9 3 25 1 198), .inl (.verify 9 3 15 0 198), .inr (.key (3, 9, 1, 0))]).out (macs Int code (· == 9) (unif [3, 4]) keys).sys).E G =
    (unif [3, 4]).E fun a => (unif [3, 4]).E fun b => (unif [3, 4]).E fun c => (unif [3, 4]).E fun d =>
      G [.inl true, .inr (.tag (some (195 + a))), .inr (.key (some (39, a))), .inr (.key (some (39, b))), .inr (.key (some (93, c))),
        .inl (decide (198 = 195 + b)), .inl (decide (198 = 195 + d)), .inr (.key (some (39, d)))] := by
  unfolds [macs, mH, mA, nth, cnt, draw, Tab.at, code, keys]

/-- An entry that was not drawn counts as 0, and pairs with a corrupt party take the first key. -/
theorem tables : Tab.at Int (fun _ => none : Tab Nat Nat Int) (1, 2, 3, 4) = 0 ∧
    [(3, 4), (9, 4), (3, 9), (9, 9)].map (fun p => mixK (· == 9) (fun j k => j + 10 * k) (fun j k => 100 * j + k) p.1 p.2) = [304, 49, 93, 99] := by
  simp [Tab.at, mixK]

/-- Parties that send on a call. On an activation n they check the tag of party 3 on n + 3, flip a coin and call the resource below. -/
def toy : Proto (Nat × Nat) Bool Nat (List Nat) (Nat ⊕ TgH Nat Nat) (Nat ⊕ Bool) where
  τ := Nat
  t0 := 0
  hon t q := (inR (call (.send q.1 q.2))).map (·, t + 10)
  net t n := (inR (call (.check 3 (n + 3)))).bind fun b => .coin (.pure 1) fun c => (inL (call n)).map fun a => ([t, b.toNat, c, a], t + 1)
/-- Activations from 10 on are deliveries to their last digit, with the payloads n + j of the senders 3 and 9. -/
def shape : Shape Nat Nat Nat (List Nat) := ⟨fun n => if n < 10 then none else some (n % 10), fun _ => [3, 9], (· + ·), []⟩
/-- It answers h + 100 and counts the calls. -/
def echo : Res Nat Nat Unit Nat := ⟨Nat, .pure 0, fun s h => .pure (h + 100, s + 1), fun s _ => .pure (s, s)⟩
/-- The tag a of party 3 with the number n, and the tag b of party 9 with the number 1. -/
def tg (n : Nat) (a b : Int) (j : Nat) : Nat × Int := if j = 3 then (n, a) else (1, b)

/-- A delivery to an honest party runs the parties once all tags verify, with their own checks answered by true. Other activations need no tags. -/
theorem withMacs_run : Says ((withMacs (· == 9) toy shape).on (echo.par (macs Int code (· == 9) (.pure 1000) keys)))
    [adv (.inl (5, tg 0 0 0)) (.inl [0, 1, 1, 105]), hon (3, 18) true, adv (.inr (.inr .log)) (.inr (.inr (.log [(3, 18)]))),
     adv (.inl (15, tg 0 1281 1380)) (.inl []), adv (.inl (15, tg 0 1280 1381)) (.inl []), adv (.inl (15, tg 0 1280 1380)) (.inl [11, 1, 1, 115]),
     adv (.inl (19, tg 0 1078 1792)) (.inl []), adv (.inl (5, tg 0 0 0)) (.inl [12, 1, 1, 105]), adv (.inr (.inl ())) (.inr (.inl 3))] := by
  steps [withMacs, pass, verifyEach, toy, shape, echo, tg, macs, mH, mA, nth, cnt, draw, Tab.at, code, keys]

/-- The verification stops at the first tag that fails, and only deliveries cost 1. -/
theorem verify_cost :
    let st : Step (List Nat) (MH Nat Nat Nat) Bool := fun l q => match q with
      | .verify k j x n t => .pure (j < 5, [k, j, x, n, t] ++ l)
      | _ => .zero
    ((verifyEach 1 (· + 10) (fun j => (j + 20, j + 30)) [3, 6, 4]).run st []).atoms = [((false, [1, 6, 16, 26, 36, 1, 3, 13, 23, 33]), 1)] ∧
      [.inl (15, tg 0 0 0), .inl (5, tg 0 0 0), .inr ()].map (shape.cost Unit) = [1, 0, 0] := by
  decide +kernel

/-- The simulator shows the value alone as the tag of an honest pair, and passes a delivery on if each honest tag is one that it has shown for this
message and each corrupt tag verifies. -/
theorem sim_run : Says ((Tag.sim Int code (· == 9) (.pure 1000) keys shape Unit Nat).on (toy.on (echo.par (tags (· == 9) Nat))))
    [adv (.inl (5, tg 0 0 0)) (.inl [0, 0, 1, 105]), adv (.inr (.inr (.tag 3 5 0))) (.inr (.inr (.tag none))), hon (3, 17) true, hon (3, 18) true,
     adv (.inr (.inr .log)) (.inr (.inr (.log [(3, 18), (3, 17)]))), adv (.inl (15, tg 1 1000 1380)) (.inl []),
     adv (.inr (.inr (.tag 3 5 0))) (.inr (.inr (.tag (some 1000)))), adv (.inl (15, tg 1 1000 1380)) (.inl []), adv (.inl (15, tg 0 1000 1380)) (.inl []),
     adv (.inr (.inr (.tag 3 5 1))) (.inr (.inr (.tag (some 1000)))), adv (.inl (15, tg 1 1001 1380)) (.inl []), adv (.inl (15, tg 1 1000 1381)) (.inl []),
     adv (.inl (15, tg 1 1000 1380)) (.inl [21, 1, 1, 115]), hon (3, 22) true,
     adv (.inr (.inr (.tag 3 9 2))) (.inr (.inr (.tag (some 1078)))), adv (.inl (19, tg 2 1000 1792)) (.inl []), hon (9, 21) true, adv (.inr (.inr (.tag 9 4 0))) (.inr (.inr (.tag (some 1094)))),
     adv (.inr (.inr (.key (3, 4, 1, 0)))) (.inr (.inr (.key none))), adv (.inr (.inr (.key (9, 4, 1, 0)))) (.inr (.inr (.key (some (94, 1000))))),
     adv (.inr (.inl ())) (.inr (.inl 2))] := by
  steps [Tag.sim, Tag.step, drawStep, test, answer, tags, toy, shape, echo, tg, mA, nth, cnt, draw, Tab.at, code, keys]

/-- The simulator keeps the values that its tests and answers draw. -/
theorem sim_values (G) : ((script [.inr (.inl (15, tg 0 0 95)), .inr (.inr (.inr (.key (9, 5, 2, 1)))), .inr (.inl (25, tg 0 0 384)),
      .inr (.inr (.inr (.key (9, 5, 3, 1)))), .inr (.inr (.inr (.key (9, 5, 2, 1))))]).out
      ((Tag.sim Int code (· == 9) (unif [3, 4]) keys { shape with snd := fun _ => [9] } Unit Nat).on (toy.on (echo.par (tags (· == 9) Nat)))).sys).E G =
    (unif [3, 4]).E fun a => (unif [3, 4]).E fun b => G [.inr (.inl []), .inr (.inr (.inr (.key (some (95, a))))),
      .inr (.inl (if b = 4 then [0, 0, 1, 125] else [])), .inr (.inr (.inr (.key (some (95, b))))), .inr (.inr (.inr (.key (some (95, a)))))] := by
  simp only [Prog.out, E_bind, E_map, show ∀ G, (unif [3, 4] : Dist Int).E G = G 3 / 2 + G 4 / 2 from fun G => by simp [E, unif, lsum]; grind]
  unfolds [Tag.sim, Tag.step, drawStep, test, answer, tags, toy, shape, echo, tg, mA, draw, Tab.at, code, keys,
    show ∀ G, (unif [3, 4] : Dist Int).E G = G 3 / 2 + G 4 / 2 from fun G => by simp [E, unif, lsum]; grind]

/-- Every call on every branch has to be allowed. -/
theorem asks : Asks (· < 3) (.ask 1 fun b : Bool => .coin part fun _ => .ask 2 fun _ => .ret b) ∧ ¬ Asks (· < 3) (.ask 3 fun b : Bool => .ret b) ∧
    ¬ Asks (· < 3) (.ask 1 fun b : Bool => .ask (if b then 3 else 2) .ret) ∧ ¬ Asks (· < 3) (.coin part fun b => .ask (if b then 3 else 2) fun c : Bool => .ret c) := by
  simp [Asks]

/-- Parties that send or check on a call, and check the tag of j on x on an activation. -/
def checker (h : Bool) (j x : Nat) : Proto Nat Unit Nat Unit (Nat ⊕ TgH Nat Nat) (Nat ⊕ Bool) :=
  ⟨Unit, (), fun _ q => .ask (.inr (if h && q == 1 then .check 3 4 else .send 3 4)) fun _ => .ret ((), ()),
    fun _ n => .ask (.inl 0) fun _ => .ask (.inr (if n = 15 then .check j x else .send j x)) fun _ => .ret ((), ())⟩

/-- Parties fit a shape if they check only on deliveries, and only the senders and payloads named. -/
theorem fits :
    let s (m : Nat) : Shape Nat Nat Nat Unit := ⟨fun n => if n < m then none else some 5, fun _ => [3, 9], (· + ·), ()⟩
    Fits (checker false 3 18) (s 10) ∧ ¬ Fits (checker true 3 18) (s 10) ∧ ¬ Fits (checker false 3 18) (s 20) ∧
      ¬ Fits (checker false 4 19) (s 10) ∧ ¬ Fits (checker false 3 19) (s 10) := by
  refine ⟨⟨by simp [checker, Asks], fun _ n => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases h : n = 15 <;> simp [checker, Asks, h]
  · simpa [checker, Asks] using h.hon () 1
  all_goals simpa [checker, Asks] using h.net () 15

/-- Payloads are pairs of an index and a message, over two elements. -/
def bit : Code (Fin 2 × Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) := ⟨(·.1), (·.2), (· * ·)⟩
/-- One uniform key for the pairs in p, and the key 1 for the others. -/
def key (p : Bool → Bool → Bool) : Dist (Keys Bool (Fin 2)) := (unif [0, 1]).map fun a j k => if p j k then a else 1
private theorem half (G) : (unif [0, 1] : Dist (Fin 2)).E G = G 0 / 2 + G 1 / 2 := by simp [E, unif, lsum]; grind

/-- Uniform keys and values over two elements are sound with 1/2, and each clause refuses a system that the others admit. -/
theorem sound :
    let u : Dist (Fin 2) := unif [0, 1]
    let no (_ : Bool) := false
    Sound (Fin 2) bit no u (key fun _ _ => true) (1 / 2) ∧ Sound (Fin 2) bit no u (key fun _ _ => true) 1 ∧
      ¬ Sound (Fin 2) { bit with ix := fun _ => (0 : Fin 2) } no u (key fun _ _ => true) 1 ∧ ¬ Sound (Fin 2) bit id u (key fun _ _ => true) 1 ∧
      ¬ Sound (Fin 2) bit no (.pure 0) (key fun _ _ => true) 1 ∧ ¬ Sound (Fin 2) bit no u (key (· == ·)) (1 / 2) ∧
      ¬ Sound (Fin 2) (⟨id, fun _ => (), fun _ _ => 0⟩ : Code Nat Nat Unit (Fin 2) (Fin 2)) no u (key fun _ _ => true) (1 / 3) := by
  have m : ∀ a ω : Keys Bool (Fin 2), mixK (fun _ => false) a ω = ω := fun a ω => by funext j k; simp [mixK]
  have yes : ∀ ε : Rat, 1 / 2 ≤ ε → Sound (Fin 2) bit (fun _ => false) (unif [0, 1]) (key fun _ _ => true) ε := fun ε h =>
    ⟨fun _ _ => Prod.ext, fun G => by simp only [m, key, E_map, half]; grind,
      ⟨by decide +kernel, fun y G => by revert y; simp +decide [half, Fin.forall_fin_two]; grind⟩,
      fun _ _ => by simp +decide [Pr, half, key, bit, neg, ind, Fin.forall_fin_two]; grind,
      by simp +decide [Pr, half, ind, Fin.forall_fin_two]; grind⟩
  refine ⟨yes _ (by decide +kernel), yes _ (by decide +kernel), fun h => absurd (h.inj (0, 0) (1, 0) rfl rfl) (by decide), fun h => ?_,
    fun h => absurd (h.flat.shift 1 fun b => ind (b == 0)) (by decide +kernel), fun h => ?_, fun h => ?_⟩
  · have := h.split fun ω => ind (ω true true == ω false false); revert this; simp +decide [half, key, mixK, ind]; decide +kernel
  · have := h.other true false 0 1 1 (by decide); revert this; simp +decide [Pr, half, key, bit, neg, ind]; decide +kernel
  · have := h.point 0; revert this; simp +decide [Pr, half, ind]; decide +kernel

/-- Keys of different pairs of honest parties may depend on one another: a key and its negative over three elements are sound with 1/3. -/
theorem sound_pairs : Sound (Fin 3) (⟨(·.1), (·.2), (· * ·)⟩ : Code (Fin 3 × Fin 3) (Fin 3) (Fin 3) (Fin 3) (Fin 3)) (fun _ : Bool => false) (unif [0, 1, 2])
    ((unif [0, 1, 2]).map fun a j k => if j = k then a else -a) (1 / 3) := by
  have third (G) : (unif [0, 1, 2] : Dist (Fin 3)).E G = (G 0 + G 1 + G 2) / 3 := by simp [E, unif, lsum]; grind
  have dec (a b : Fin 3) : @decide (a = b) (Classical.propDecidable _) = (a == b) := by by_cases h : a = b <;> simp [h]
  have m (a ω : Keys Bool (Fin 3)) : mixK (fun _ => false) a ω = ω := by funext j k; simp [mixK]
  refine ⟨fun _ _ => Prod.ext, fun G => by simp only [m, E_map, third]; grind, ⟨by decide +kernel, fun y G => ?_⟩, ?_, ?_⟩
  · match y with | 0 | 1 | 2 => simp +decide [third] <;> grind
  all_goals simp only [dec]; decide +kernel

end Frm.Test.LayTag
