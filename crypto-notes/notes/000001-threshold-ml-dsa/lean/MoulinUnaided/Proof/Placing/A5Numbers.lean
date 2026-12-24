import MoulinUnaided.Layout.Placing
open MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Proof.Placing
open Finset MoulinUnaided.Box
variable {k : Kind}

structure Numbers where (top c K full tag rowed each spare copies twinsAt plainAt rest : ℕ)
def fig (k : Kind) : Numbers := ⟨match k with | .keygen => 6551 | .reshare => 9412 | _ => 0, k.c, 4 * k.blocks, k.full, 2946 / k.c,
  k.rowed, k.each, k.spare, k.copies, k.twinsAt, k.plainAt, k.blind - k.spare + 11264 * k.blocks⟩
def Numbers.main (f : Numbers) (v : ℕ) : Bool := if f.K = 0 then v < f.top else v < 2946 || v % 16384 < 16356 &&
  3 ≤ 12 * (v / 16384) + v % 16384 / 1363 && 12 * (v / 16384) + v % 16384 / 1363 < f.K + 3
def Numbers.ungap (f : Numbers) (v : ℕ) : ℕ := if f.K = 0 then v - f.top else if v < 4089 then v - 2946 else
  if v / 16384 < f.full then 1143 + 28 * (v / 16384) + (v % 16384 - 16356)
  else 1143 + 28 * f.full + (v - (16384 * f.full + 1363 * (f.K + 3 - 12 * f.full)))
def Numbers.placed (f : Numbers) (v j : ℕ) : Bool := f.main v || f.ungap v < f.tag || f.ungap v < f.rowed && j < 4 ||
  f.rowed ≤ f.ungap v && j % 3 < f.each && f.each * (f.ungap v - f.rowed) + j % 3 < f.spare
def Numbers.stack (f : Numbers) (n : ℕ) : ℕ :=
  if n < (3 + f.c) * (f.full + 1) then n / (3 + f.c) else f.full + 1 + (n - (3 + f.c) * (f.full + 1)) / 4
def Numbers.busy (f : Numbers) (a : ℕ) : Bool := let n := a / 16384; let x := a % 16384
  if n < f.copies then f.placed (16384 * f.stack n + x)
    (n - ((3 + f.c) * min (f.stack n) (f.full + 1) + 4 * (f.stack n - (f.full + 1))))
  else if n < f.twinsAt then x < 16356 && (12 ≤ f.K || 3 ≤ x / 1363 && x / 1363 < f.K + 3 || x / 1363 + 12 < f.K + 3) &&
    3 * (x % 1363) + (n - f.copies) < 2816
  else n < f.plainAt && 16384 * ((n - f.twinsAt) / 2) + x < f.rest
def Numbers.Idle (f : Numbers) (a n : ℕ) : Prop := let k := a / 16384; let x := a % 16384; let s := f.stack k
  let j := k - ((3 + f.c) * min s (f.full + 1) + 4 * (s - (f.full + 1))); let v := 16384 * s + x; let w := f.ungap v
  x + n ≤ 16384 ∧ if k < f.copies then
    (if f.K = 0 then f.top ≤ v else 2946 ≤ v ∧ v + n ≤ 4089 ∨ 4089 ≤ v ∧ (16356 ≤ x ∨ f.K + 3 ≤ 12 * s + x / 1363)) ∧
      f.tag ≤ w ∧ (f.rowed ≤ w ∨ 4 ≤ j) ∧
      (f.ungap (v + n - 1) < f.rowed ∨ f.each ≤ j % 3 ∨ f.rowed ≤ w ∧ f.spare ≤ f.each * (w - f.rowed) + j % 3)
  else if k < f.twinsAt then 16356 ≤ x ∨ x / 1363 = (x + n - 1) / 1363 ∧ (f.K < 12 ∧ (x / 1363 < 3 ∨ f.K + 3 ≤ x / 1363) ∧
    f.K + 3 ≤ x / 1363 + 12 ∨ 2816 ≤ 3 * (x % 1363) + (k - f.copies))
  else f.rest ≤ 16384 * ((k - f.twinsAt) / 2) + x
instance (f : Numbers) (a n : ℕ) : Decidable (f.Idle a n) := by unfold Numbers.Idle; infer_instance
def Rising : ℕ → List (ℕ × ℕ) → ℕ → Bool | b, [], e => b ≤ e | b, x :: l, e => b ≤ x.1 && Rising (x.1 + x.2) l e
def runs : Kind → List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)
  | .keygen => ([(11544, 4840), (27928, 1061)], 28989,
      [(40792, 8360), (60696, 4840), (77080, 4840)])
  | .reshare => ([(10885, 2952)], 13837,
      [])
  | .batch 1 => ([(14851, 1533), (31235, 1413)], 32648,
      [(98304, 1363), (99667, 1363), (101030, 1363), (103332, 424), (104695, 424), (106058, 424), (107421, 424),
      (107845, 1363), (109208, 1363), (110571, 1363), (111934, 1363), (113297, 1363), (114660, 28),
      (114688, 1363), (116051, 1363), (117414, 1363), (119716, 424), (121079, 424), (122442, 424),
      (123805, 424), (124229, 1363), (125592, 1363), (126955, 1363), (128318, 1363), (129681, 1363),
      (131044, 28), (131072, 1363), (132435, 1363), (133798, 1363), (136099, 425), (137462, 425), (138825, 425),
      (140188, 425), (140613, 223)])
  | .batch 2 => ([(69464, 161), (80529, 1391), (85848, 161), (96913, 1233)], 98146,
      [(116568, 14504), (132952, 14504), (163840, 1363), (165203, 1363), (166566, 1363), (168868, 424),
      (170231, 424), (171594, 424), (172957, 424), (174320, 424), (175683, 424), (177046, 424), (178409, 424),
      (178833, 1363), (180196, 28), (180224, 1363), (181587, 1363), (182950, 1363), (185252, 424),
      (186615, 424), (187978, 424), (189341, 424), (190704, 424), (192067, 424), (193430, 424), (194793, 424),
      (195217, 791)])
  | .batch 3 => ([(69464, 161), (81892, 28), (85848, 161), (98276, 28), (167929, 2568)], 170497,
      [])
  | .batch 4 => ([(69464, 161), (81892, 28), (85848, 161), (98276, 28), (173381, 2568)], 175949,
      [(189765, 6675), (417288, 3709)])
  | .batch 5 => ([(69464, 161), (81892, 28), (85848, 161), (98276, 28), (178833, 1391), (195217, 1177)], 196394,
      [(219992, 9384), (236376, 9384), (512856, 6500)])
  | .batch 6 => ([(69464, 161), (81892, 28), (85848, 161), (98276, 28), (180196, 28), (196580, 28), (266233, 2512)], 268745,
      [(268745, 7384)])
  | .batch 7 => ([(69464, 161), (81892, 28), (85848, 161), (98276, 28), (180196, 28), (196580, 28), (271685, 2512)], 274197,
      [(288069, 6843), (316248, 11432), (332632, 3993)])
  | .batch 8 => ([(69464, 161), (81892, 28), (85848, 161), (98276, 28), (180196, 28), (196580, 28), (277137, 1391),
      (293521, 1121)], 294642,
      [])
  | .batch _ => ([], 0, [])
def Checked (k : Kind) (need : ℕ) : Prop :=
  (∀ x ∈ (runs k).1 ++ (runs k).2.2, (fig k).Idle x.1 x.2) ∧ Rising 0 (runs k).1 (runs k).2.1 = true ∧
  k.plains ≤ ((runs k).1.map Prod.snd).sum ∧ Rising (runs k).2.1 (runs k).2.2 (16384 * k.plainAt) = true ∧
  (∀ x ∈ (runs k).2.2, x.1 / 16384 ∈ k.squares.1) ∧
  need ≤ ((runs k).2.2.map Prod.snd).sum + 16384 * k.squares.2 ∧ k.cts ≤ 176
instance {need} : Decidable (Checked k need) := by unfold Checked; infer_instance
end MoulinUnaided.Proof.Placing
